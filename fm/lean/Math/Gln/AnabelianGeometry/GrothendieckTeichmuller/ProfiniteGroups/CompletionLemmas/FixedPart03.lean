import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas
namespace WreathProductSegments
open Classical Finset

@[ext] structure W (H M : Type) where
  a : H
  s : H → M

instance grp (H M : Type) [Group H] [AddCommGroup M] : Group (W H M) where
  mul p q := ⟨p.a * q.a, fun g => p.s g + q.s (g * p.a)⟩
  one := ⟨1, 0⟩
  inv p := ⟨p.a⁻¹, fun g => - p.s (g * p.a⁻¹)⟩
  mul_assoc p q r := W.ext (mul_assoc _ _ _) (funext fun g => by
    show p.s g + q.s (g * p.a) + r.s (g * (p.a * q.a)) =
      p.s g + (q.s (g * p.a) + r.s (g * p.a * q.a))
    rw [add_assoc, mul_assoc])
  one_mul p := W.ext (one_mul _) (funext fun g => by
    show 0 + p.s (g * 1) = _
    simp)
  mul_one p := W.ext (mul_one _) (funext fun g => add_zero _)
  inv_mul_cancel p := W.ext (inv_mul_cancel _) (funext fun g => neg_add_cancel _)

instance fin (H M : Type) [Finite H] [Finite M] : Finite (W H M) :=
  Finite.of_injective (fun p => (p.a, p.s)) fun _ _ h =>
    W.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

section
variable {F H M : Type} [Group F] [Group H] [AddCommGroup M]

def Coc (π : F →* H) (C : H → F → M) : Prop := ∀ g p q, C g (p * q) = C g p + C (g * π p) q

def Coc.hom {π : F →* H} {C : H → F → M} (h : Coc π C) : F →* W H M :=
  MonoidHom.mk' (fun p => ⟨π p, fun g => C g p⟩) fun p q =>
    W.ext (map_mul π p q) (funext fun g => h g p q)

theorem Coc.one {π : F →* H} {C : H → F → M} (h : Coc π C) (g : H) : C g 1 = 0 := by
  simpa using h g 1 1

theorem Coc.pow {π : F →* H} {C : H → F → M} (h : Coc π C) (g : H) (c : F) (N : ℕ) :
    C g (c ^ N) = ∑ j ∈ range N, C (g * π c ^ j) c := by
  induction N with
  | zero => simp [h.one]
  | succ N ih => rw [pow_succ, h, ih, sum_range_succ, map_pow]

theorem Coc.shift {π : F →* H} {C : H → F → M} (h : Coc π C) (g : H) (c : F) (N j : ℕ)
    (hN : π c ^ N = 1) : C (g * π c ^ j) (c ^ N) = C g (c ^ N) := by
  have h1 := h g (c ^ j) (c ^ N)
  rw [pow_mul_comm, h, map_pow, hN, mul_one, map_pow, add_comm] at h1
  exact (add_left_cancel h1).symm

theorem Coc.conj {π : F →* H} {C : H → F → M} (h : Coc π C) (g : H) (u x : F) (hu : π u = 1) :
    C g (u⁻¹ * x * u) - C g x = C (g * π x) u - C g u := by
  have h1 := h g u⁻¹ u
  rw [inv_mul_cancel, h.one] at h1
  rw [h, h]
  simp only [map_inv, map_mul, hu, inv_one, mul_one, one_mul] at h1 ⊢
  rw [eq_neg_of_add_eq_zero_left h1.symm]; abel

theorem Coc.cocycle_list_prod_filter {π : F →* H} {C : H → F → M} (h : Coc π C) {α : Type} (u : α → F)
    (hu : ∀ a, π (u a) = 1) (P : α → Prop) (L : List α) (g : H) :
    π ((L.filter (P ·)).map u).prod = 1 ∧ C g ((L.filter (P ·)).map u).prod =
      ∑ m : Fin L.length, if P L[m.1] then C g (u L[m.1]) else 0 := by
  rw [Fin.sum_univ_fun_getElem L (fun a => if P a then C g (u a) else 0)]
  induction L with
  | nil => simp [h.one]
  | cons a L ih =>
    by_cases hp : P a
    · rw [List.filter_cons_of_pos (by simpa), List.map_cons, List.prod_cons, h, map_mul, hu,
        mul_one, ih.1, ih.2]
      simp [hp]
    · rw [List.filter_cons_of_neg (by simpa), ih.1, ih.2]
      simp [hp]

theorem Coc.uniq {ι : Type} {π : FreeGroup ι →* H} {C C' : H → FreeGroup ι → M} (h : Coc π C)
    (h' : Coc π C') (e : ∀ g i, C g (.of i) = C' g (.of i)) (g : H) (p : FreeGroup ι) :
    C g p = C' g p := by
  have : h.hom = h'.hom := FreeGroup.ext_hom _ _ fun i => W.ext rfl (funext fun g => e g i)
  exact congrArg (fun f : FreeGroup ι →* W H M => (f p).s g) this

theorem exi {ι : Type} (π : FreeGroup ι →* H) (r : H → ι → M) :
    ∃ C : H → FreeGroup ι → M, Coc π C ∧ ∀ g i, C g (.of i) = r g i := by
  let ρ : FreeGroup ι →* W H M := FreeGroup.lift fun i => ⟨π (.of i), fun g => r g i⟩
  let a : W H M →* H := MonoidHom.mk' W.a fun _ _ => rfl
  have e : a.comp ρ = π := FreeGroup.ext_hom _ _ fun i => by simp [a, ρ]
  refine ⟨fun g p => (ρ p).s g, fun g p q => ?_, fun g i => by simp [ρ]⟩
  show (ρ (p * q)).s g = _
  rw [map_mul, ← e]; rfl
end

theorem lam {ι : Type} [DecidableEq ι] (t : ι → ℤ) (S : Finset (Finset ι))
    (hl : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) (h0 : ∀ A ∈ S, ∑ i ∈ A, t i = 0) :
    ∑ i ∈ S.biUnion id, t i = 0 := by
  revert hl h0
  refine Finset.induction_on_min_value Finset.card S (by simp) fun A S _ hm ih hl h0 => ?_
  · have ih := ih (fun A a B b => hl A (mem_insert_of_mem a) B (mem_insert_of_mem b))
      (fun A a => h0 A (mem_insert_of_mem a))
    rw [biUnion_insert]
    by_cases hs : ∃ B ∈ S, A ⊆ B
    · obtain ⟨B, hB, hAB⟩ := hs
      rw [id, union_eq_right.2 (hAB.trans (subset_biUnion_of_mem id hB))]; exact ih
    · rw [sum_union, ih, add_zero]
      · exact h0 A (mem_insert_self _ _)
      · rw [disjoint_biUnion_right]
        intro B hB
        rcases hl A (mem_insert_self _ _) B (mem_insert_of_mem hB) with h | h | h
        · exact (hs ⟨B, hB, h⟩).elim
        · exact (hs ⟨B, hB, (eq_of_subset_of_card_le h (hm B hB)).ge⟩).elim
        · exact h

section
variable {n : ℕ} {H : Type} [Group H] [Fintype H] (y : Fin n → H)

def ed (g : H) (i : Fin n) : Fin n × H → ℤ := fun k => if k.1 = i ∧ k.2 = g then 1 else 0
def pt (g : H) : H → ℤ := fun v => if v = g then 1 else 0

def D (i : Fin n) : (H → ℤ) →ₗ[ℤ] (Fin n × H → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun f q => ∑ v, q (i, v) * (f (v * y i) - f v))
    (fun f g q => by rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by simp; ring)
    (fun c f q => by rw [smul_sum]; exact sum_congr rfl fun v _ => by simp; ring)
    (fun f g q => by rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by simp; ring)
    (fun c f q => by rw [smul_sum]; exact sum_congr rfl fun v _ => by simp; ring)

theorem D_ed_eq_ite (i k : Fin n) (f : H → ℤ) (g : H) :
    D y i f (ed g k) = if i = k then f (g * y k) - f g else 0 := by
  by_cases h : i = k <;> simp [D, ed, h]

def Q (i : Fin n) : (Fin n × H → ℤ) →ₗ[ℤ] (H → ℤ) :=
  (∑ j ∈ Iio i, (LinearMap.funLeft ℤ ℤ (fun v => (j, v)) -
    LinearMap.funLeft ℤ ℤ (fun v => (j, v * (y j)⁻¹)))) + LinearMap.funLeft ℤ ℤ (fun v => (i, v))

omit [Fintype H] in
theorem Q_ed_eq_ite (i k : Fin n) (g : H) :
    Q y i (ed g k) = (if k < i then pt g - pt (g * y k) else 0) + if i = k then pt g else 0 := by
  rw [Q, LinearMap.add_apply, LinearMap.sum_apply]
  congr 1
  · rw [sum_congr rfl (g := fun j => if j = k then pt g - pt (g * y k) else 0)]
    · simp
    · intro j _
      funext v
      by_cases h : j = k <;> simp [ed, pt, h, LinearMap.funLeft_apply, mul_inv_eq_iff_eq_mul]
  · funext v
    by_cases h : i = k <;> simp [ed, pt, h, LinearMap.funLeft_apply]

def ff (N : ℕ) (c h : H) : H → ℤ := ∑ j ∈ range N, pt (h * c ^ j)

theorem sum_ff_smul_eq_of_invariant {M : Type} [AddCommGroup M] (N : ℕ) (c v : H) (γ : H → M)
    (hγ : ∀ g (j : ℕ), γ (g * c ^ j) = γ g) : ∑ h, ff N c h v • γ h = (N : ℤ) • γ v := by
  simp only [ff, Finset.sum_apply, sum_smul]
  rw [sum_comm, sum_congr rfl (g := fun _ => γ v)]
  · simp
  · intro j _
    simp only [pt, ← mul_inv_eq_iff_eq_mul]
    rw [← inv_mul_cancel_right v (c ^ j), hγ]
    simp
end

section
variable {n : ℕ} {H : Type} [Group H] [Fintype H] {π : FreeGroup (Fin n) →* H}
  {x : ℕ → FreeGroup (Fin n)} {C : H → FreeGroup (Fin n) → Fin n × H → ℤ}

theorem Q_seg (hx : ∀ i : Fin n, x i = .of i) (h : Coc π C) (he : ∀ g i, C g (.of i) = ed g i)
    (i : Fin n) (g : H) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    Q (fun i => π (.of i)) i (C g (seg x a b)) =
      if i < a then 0 else if i < b then pt g else pt g - pt (g * π (seg x a b)) := by
  induction b, hab using Nat.le_induction with
  | base => by_cases hi : i < a <;> simp [seg, h.one, hi]
  | succ b hab ih =>
    have e : seg x a (b + 1) = seg x a b * .of ⟨b, hb⟩ := by
      rw [← hx, seg, seg, Nat.succ_sub hab, List.range'_concat]
      simp [Nat.add_sub_cancel' hab]
    rw [e, h, map_add, ih (by omega), he, Q_ed_eq_ite, map_mul, ← mul_assoc]
    simp only [Fin.lt_def, Fin.ext_iff]
    split_ifs <;> first | omega | abel

theorem Q_pow (hx : ∀ i : Fin n, x i = .of i) (h : Coc π C) (he : ∀ g i, C g (.of i) = ed g i)
    (i : Fin n) (g : H) (A : ℕ × ℕ) (hb : A.2 ≤ n) (N : ℕ) (hN : ∀ h : H, h ^ N = 1) :
    Q (fun i => π (.of i)) i (C g (seg x A.1 A.2 ^ N)) =
      if InIndexRange A i then ff N (π (seg x A.1 A.2)) g else 0 := by
  by_cases hab : A.1 ≤ A.2
  · rw [h.pow, map_sum]
    simp only [Q_seg hx h he i _ _ _ hab hb]
    split_ifs <;> try (unfold InIndexRange at *; omega)
    · simp
    · rfl
    · simp only [mul_assoc, ← pow_succ]
      rw [sum_range_sub' (fun j => pt (g * π (seg x A.1 A.2) ^ j)), hN]; simp
  · rw [if_neg (by unfold InIndexRange; omega), seg, show A.2 - A.1 = 0 by omega]
    simp [h.one]
end
end WreathProductSegments

open Classical Finset WreathProductSegments in
theorem fixed_discrete_core_of_pos (hp : VariationPositivity) : FixedDiscreteCore := by
  intro n N H _ _ π x L φ V hx hN0 hN hle hlam hφ hV
  have := Fintype.ofFinite H
  obtain ⟨C, h, he⟩ := exi π (fun g i => (ed g i : Fin n × H → ℤ))
  set y : Fin n → H := fun i => π (.of i) with hy
  let s : ℕ × ℕ → FreeGroup (Fin n) := fun A => seg x A.1 A.2
  let γ : Fin L.length × H → Fin n × H → ℤ := fun e => C e.2 (s L[e.1.1] ^ N)
  let c : Fin L.length × H → (Fin n × H → ℤ) →ₗ[ℤ] ℤ := fun e =>
    ∑ i : Fin n, D y i (if InIndexRange L[e.1.1] i then ff N (π (s L[e.1.1])) e.2 else 0)
  let χ : H → ℤ := fun v => if v ∈ V then 1 else 0
  have hχ : ∀ g, ∀ u ∈ V, χ (g * u) = χ g := fun g u hu => by
    simp only [χ, mul_mem_cancel_right hu]
  have hs : ∀ A, π (s A ^ N) = 1 := fun A => by rw [map_pow, hN]
  have hφ' := fun i : Fin n => hφ i i.2
  simp only [hx] at hφ'
  have hl := fun (i : Fin n) g => h.cocycle_list_prod_filter (fun A => s A ^ N) hs (InIndexRange · i) L g
  have hπ : ∀ p, π (φ p) = π p := fun p => by
    have : π.comp φ = π := FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, hφ', map_mul, map_mul, map_inv, (hl i 1).1]; simp
    exact DFunLike.congr_fun this p
  have hvar : ∀ g p, ∑ e, c e (C g p) • γ e = (N : ℤ) • (C g (φ p) - C g p) := by
    refine Coc.uniq (π := π) (fun g p q => ?_) (fun g p q => ?_) fun g i => ?_
    · simp only [h g p q, map_add, add_smul, sum_add_distrib]
    · simp only [map_mul, h g _ _, hπ, ← smul_add]; congr 1; abel
    · rw [hφ', h.conj _ _ _ (hl i 1).1, (hl i _).2, (hl i _).2, ← sum_sub_distrib, smul_sum,
        Fintype.sum_prod_type, he]
      refine sum_congr rfl fun m _ => ?_
      simp only [c, γ, LinearMap.sum_apply, D_ed_eq_ite, sum_ite_eq', mem_univ, if_true]
      split_ifs
      · have := fun v => sum_ff_smul_eq_of_invariant N (π (s L[m.1])) v (fun g => C g (s L[m.1] ^ N))
          fun g j => h.shift g _ N j (hN _)
        simp only [sub_smul, sum_sub_distrib, this, smul_sub, hy]
      · simp
  have hψ : ∀ g p, (∑ i, D y i χ) (C g p) = χ (g * π p) - χ g := by
    refine Coc.uniq (π := π) (fun g p q => ?_) (fun g p q => ?_) fun g i => ?_
    · simp only [h g p q, map_add]
    · simp only [map_mul, mul_assoc]; ring
    · simp only [he, LinearMap.sum_apply, D_ed_eq_ite, sum_ite_eq', mem_univ, if_true, hy]
  obtain ⟨d, hd, hK⟩ := hp (Fin n × H) (Fin L.length × H) γ c (fun _ => 1)
    (∑ i, D y i ∘ₗ WreathProductSegments.Q y i).flip (∑ i, D y i χ) (fun _ => one_pos) (fun p e => by
      simp only [LinearMap.flip_apply, LinearMap.sum_apply, LinearMap.comp_apply, c, γ]
      refine sum_congr rfl fun i _ => ?_
      rw [Q_pow hx h he i e.2 _ (hle _ (List.getElem_mem _)) N hN]) (fun p h0 => by
      let I : ℕ × ℕ → Finset (Fin n) := fun A => univ.filter fun i => InIndexRange A i
      have := lam (fun i => D y i χ p) ((L.toFinset.filter fun A => π (s A) ∈ V).image I) ?_ ?_
      · rw [LinearMap.sum_apply, ← this]
        refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
        rcases hV i i.2 with h1 | ⟨A, hA, h1, h2⟩
        · rw [hx] at h1
          simp [D, hy, hχ _ _ h1]
        · refine (hi ?_).elim
          simp only [mem_biUnion, mem_image, mem_filter, List.mem_toFinset]
          exact ⟨_, ⟨A, ⟨hA, h2⟩, rfl⟩, by simpa [I] using h1⟩
      · simp only [mem_image, mem_filter, List.mem_toFinset]
        rintro _ ⟨A, ⟨hA, -⟩, rfl⟩ _ ⟨B, ⟨hB, -⟩, rfl⟩
        simp only [I, subset_iff, disjoint_left, mem_filter, mem_univ, true_and]
        exact (hlam A hA B hB).imp (fun h i => h i) (Or.imp (fun h i => h i) fun h i => h i)
      · simp only [mem_image, mem_filter, List.mem_toFinset]
        rintro _ ⟨A, ⟨hA, hAV⟩, rfl⟩
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hA
        have e1 : ∑ g, χ g • ff N (π (s L[m])) g = (N : ℤ) • χ := by
          funext v
          have := sum_ff_smul_eq_of_invariant N (π (s L[m])) v χ fun g j => hχ g _ (pow_mem hAV j)
          simpa [mul_comm] using this
        have e2 : ∑ g, χ g • c (⟨m, hm⟩, g) p = 0 := by simp [h0]
        refine (mul_eq_zero.1 (Eq.trans ?_ e2)).resolve_left
          (show (N : ℤ) ≠ 0 by exact_mod_cast hN0.ne')
        simp only [c, LinearMap.sum_apply, smul_sum]
        rw [sum_comm, sum_filter, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        split_ifs
        · have := congrArg (fun f => D y i f p) e1
          simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            using this.symm
        · simp)
  lift d to ℕ using hd.le
  have : NeZero d := ⟨by omega⟩
  have h' : Coc π (fun g p k => (C g p k : ZMod d)) := fun g p q => by
    funext k; simp [h g p q]
  refine ⟨h'.hom.ker, inferInstance, inferInstance, fun p hk => ?_⟩
  have h2 := hK (C 1 p) fun k => by
    have e1 := congrFun (hvar 1 p) k
    have e2 := h 1 p (p⁻¹ * φ p)
    rw [mul_inv_cancel_left] at e2
    have e3 : (C (1 * π p) (p⁻¹ * φ p) k : ZMod d) = 0 :=
      congrArg (fun w : W H (Fin n × H → ZMod d) => w.s (1 * π p) k) (MonoidHom.mem_ker.1 hk)
    rw [e2, add_sub_cancel_left] at e1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
    simp only [one_mul (c _ _), e1]
    exact ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e3).mul_left _
  rw [hψ] at h2
  by_contra hn
  simp [χ, hn] at h2
end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
end
