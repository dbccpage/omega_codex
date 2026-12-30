import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {P D R V : Type} [Group P] [Group D] [CommRing R] [AddCommGroup V] [Module R V] {ρ : P →* Module.End R V} {π : D →* P} {o : D → V}

theorem crossedHom_map_one₂ (h : ∀ x y, o (x * y) = o x + ρ (π x) (o y)) : o 1 = 0 := by
  simpa using h 1 1

theorem crossedHom_map_inv₂ (h : ∀ x y, o (x * y) = o x + ρ (π x) (o y)) (x : D) : o x⁻¹ = - ρ (π x)⁻¹ (o x) := by
  have := h x⁻¹ x
  rw [inv_mul_cancel, crossedHom_map_one₂ h, map_inv] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem rep_apply_rep_apply (x y : P) (z : V) : ρ x (ρ y z) = ρ (x * y) z := by rw [map_mul]; rfl

theorem crossedHom_prod_ofFn (h : ∀ x y, o (x * y) = o x + ρ (π x) (o y)) : ∀ (m : ℕ) (f : Fin m → D),
    o (List.ofFn f).prod = ∑ i : Fin m, ρ (Fin.partialProd (fun i => π (f i)) i.castSucc) (o (f i)) := by
  intro m
  induction m with
  | zero => intro f; simp [crossedHom_map_one₂ h]
  | succ m ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, h, ih, Fin.sum_univ_succ, map_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fin.succ_castSucc, Fin.partialProd_succ', rep_apply_rep_apply]
      rfl

theorem crossedHom_commutator (h : ∀ x y, o (x * y) = o x + ρ (π x) (o y)) (a b : D) :
    o (a * b * a⁻¹ * b⁻¹) = o a - ρ (π a * π b * (π a)⁻¹) (o a) + (ρ (π a) (o b) - ρ (π a * π b * (π a)⁻¹ * (π b)⁻¹) (o b)) := by
  rw [h, h, h, crossedHom_map_inv₂ h, crossedHom_map_inv₂ h, map_neg, map_neg, rep_apply_rep_apply, rep_apply_rep_apply]
  simp only [map_mul π, map_inv π]
  abel

theorem relator_snoc {g n : ℕ} (a b : Fin g → D) (c : Fin (n + 1) → D) : rel a b c = rel a b (fun i => c i.castSucc) * c (Fin.last n) := by
  rw [rel, rel, List.ofFn_succ', List.prod_concat, mul_assoc]

theorem map_prod_ofFn₂ {m : ℕ} (f : Fin m → D) : π (List.ofFn f).prod = (List.ofFn fun i => π (f i)).prod := by
  rw [map_list_prod, List.map_ofFn]; rfl
end

theorem SCa_main (hZ : SurfaceGroupCoefficientLemma) {p : ℕ} [Fact p.Prime] {g n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : ProPSurfaceGroup p g (n + 1) P) (k : ℕ)
    (V : Type) [AddCommGroup V] [Module (ZMod (p ^ k)) V] (ρ : P →* Module.End (ZMod (p ^ k)) V) (hρ : ∀ z, IsOpen {x | ρ x z = z}) :
    ∃ (M : AddSubgroup V) (G : Subgroup P), (∀ z ∈ M, ∃ o : P → V, IsLocallyConstant o ∧ (∀ x y, o (x * y) = o x + ρ x (o y)) ∧
      o (S.c (Fin.last n) (ofAdd 1)) = - ρ (S.c (Fin.last n) (ofAdd 1)) z) ∧ (∀ h ∈ G, ∀ z, ρ h z - z ∈ M) ∧
      (∀ i, S.a i ∈ G) ∧ (∀ i, S.b i ∈ G) ∧ ∀ i : Fin n, S.c i.castSucc (ofAdd 1) ∈ G := by
  classical
  let M : AddSubgroup V :=
    { carrier := {z | ∃ o : P → V, IsLocallyConstant o ∧ (∀ x y, o (x * y) = o x + ρ x (o y)) ∧
        o (S.c (Fin.last n) (ofAdd 1)) = - ρ (S.c (Fin.last n) (ofAdd 1)) z}
      add_mem' := by
        rintro a b ⟨o, h1, h2, h3⟩ ⟨o', h1', h2', h3'⟩
        refine ⟨o + o', h1.add h1', fun x y => ?_, ?_⟩
        · simp only [Pi.add_apply, h2, h2', map_add]; abel
        · simp only [Pi.add_apply, h3, h3', map_add]; abel
      zero_mem' := ⟨0, IsLocallyConstant.zero, by simp, by simp⟩
      neg_mem' := by
        rintro a ⟨o, h1, h2, h3⟩
        refine ⟨-o, h1.neg, fun x y => ?_, ?_⟩
        · simp only [Pi.neg_apply, h2, map_neg]; abel
        · simp only [Pi.neg_apply, h3, map_neg] }
  let G : Subgroup P :=
    { carrier := {h | ∀ z, ρ h z - z ∈ M}
      mul_mem' := fun {a b} ha hb z => by
        have := add_mem (ha (ρ b z)) (hb z)
        rwa [sub_add_sub_cancel, rep_apply_rep_apply] at this
      one_mem' := fun z => by simp
      inv_mem' := fun {a} ha z => by
        have := neg_mem (ha (ρ a⁻¹ z))
        rwa [rep_apply_rep_apply, mul_inv_cancel, map_one, neg_sub] at this }
  have key : ∀ (u v : Fin g → V) (w : Fin n → V),
      ∑ i : Fin g, ρ (Fin.partialProd (fun i => S.a i * S.b i * (S.a i)⁻¹ * (S.b i)⁻¹) i.castSucc)
        (u i - ρ (S.a i * S.b i * (S.a i)⁻¹) (u i) + (ρ (S.a i) (v i) - ρ (S.a i * S.b i * (S.a i)⁻¹ * (S.b i)⁻¹) (v i))) +
      ρ (List.ofFn fun i => S.a i * S.b i * (S.a i)⁻¹ * (S.b i)⁻¹).prod
        (∑ i : Fin n, ρ (Fin.partialProd (fun i : Fin n => S.c i.castSucc (ofAdd 1)) i.castSucc) (w i)) ∈ M := by
    intro u v w
    refine (fun (L : V) (H : ∀ L', L' = L → L' ∈ M) => H L rfl) _ fun L hL => ?_
    obtain ⟨o, h1, h2, -, -, h3⟩ := hZ p g (n + 1) P S k V ρ u v (Fin.snoc (α := fun _ => V) w (- ρ (S.c (Fin.last n) (ofAdd 1)) L)) hρ (by
      intro D _ π o a b c h ha hb hc
      have e1 : π (rel a b fun i => c i.castSucc) * S.c (Fin.last n) (ofAdd 1) = 1 := by
        rw [← S.one, relator_snoc S.a, rel, rel, map_mul, map_prod_ofFn₂, map_prod_ofFn₂]
        simp only [map_mul, map_inv, (ha _).1, (hb _).1, (hc _).1]
      have e2 : o (rel a b fun i => c i.castSucc) = L := by
        rw [hL, rel, h, crossedHom_prod_ofFn h, crossedHom_prod_ofFn h, map_prod_ofFn₂]
        simp only [crossedHom_commutator h, map_mul π, map_inv π, (ha _).1, (hb _).1, (hc _).1, (ha _).2, (hb _).2, (hc _).2, Fin.snoc_castSucc]
      rw [relator_snoc, h, e2, (hc _).2, Fin.snoc_last, map_neg, rep_apply_rep_apply, e1]
      simp)
    exact ⟨o, h1, h2, by rw [h3, Fin.snoc_last]⟩
  have back : ∀ w ∈ G, ∀ y, ρ w y ∈ M → y ∈ M := fun w hw y hy => by simpa using sub_mem hy (hw y)
  have step : ∀ i : Fin g, Fin.partialProd (fun i => S.a i * S.b i * (S.a i)⁻¹ * (S.b i)⁻¹) i.castSucc ∈ G → S.a i ∈ G ∧ S.b i ∈ G := by
    intro i hi
    have h1 : S.a i * S.b i * (S.a i)⁻¹ ∈ G := fun z => by
      have := key (Pi.single i z) 0 0
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at this
      simp only [Pi.single_eq_same, Pi.zero_apply, map_zero, sub_zero, add_zero, Finset.sum_const_zero] at this
      simpa using neg_mem (back _ hi _ this)
    have h2 : S.a i * S.b i * (S.a i)⁻¹ * (S.b i)⁻¹ * (S.a i)⁻¹ ∈ G := fun z => by
      have := key 0 (Pi.single i (ρ (S.a i)⁻¹ z)) 0
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at this
      simp only [Pi.single_eq_same, Pi.zero_apply, map_zero, sub_zero, add_zero, zero_add, Finset.sum_const_zero] at this
      have := neg_mem (back _ hi _ this)
      rwa [rep_apply_rep_apply, rep_apply_rep_apply, mul_inv_cancel, map_one, neg_sub] at this
    have h3 : S.a i ∈ G := by
      convert mul_mem (mul_mem (inv_mem h1) (inv_mem h2)) h1 using 1
      group
    refine ⟨h3, ?_⟩
    convert mul_mem (mul_mem (inv_mem h3) h1) h3 using 1
    group
  have all : ∀ j : Fin (g + 1), Fin.partialProd (fun i => S.a i * S.b i * (S.a i)⁻¹ * (S.b i)⁻¹) j ∈ G := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      rw [Fin.partialProd_succ]
      obtain ⟨h1, h2⟩ := step j ih
      exact mul_mem ih (mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2))
  refine ⟨M, G, fun z hz => hz, fun h hh => hh, fun i => (step i (all _)).1, fun i => (step i (all _)).2, fun i z => ?_⟩
  have top : ∀ y, y ∈ M := fun y => by
    have := key 0 0 (Pi.single i (ρ ((List.ofFn fun i => S.a i * S.b i * (S.a i)⁻¹ * (S.b i)⁻¹).prod *
      Fin.partialProd (fun i : Fin n => S.c i.castSucc (ofAdd 1)) i.castSucc)⁻¹ y))
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at this
    simp only [Pi.single_eq_same, Pi.zero_apply, map_zero, sub_zero, add_zero, zero_add, Finset.sum_const_zero] at this
    rwa [rep_apply_rep_apply, rep_apply_rep_apply, mul_inv_cancel, map_one] at this
  exact top _

theorem infinite_of_hyperbolic_proPSurfaceGroup (hC : HyperbolicSurfaceCuspLemma) {p : ℕ} [Fact p.Prime] {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) :
    Infinite F := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : Infinite (Multiplicative ℤ_[p]) := inferInstanceAs (Infinite ℤ_[p])
    exact Infinite.of_injective _ ((hC p 0 n F S h).2.2 ⟨0, by omega⟩).1
  · by_contra hF
    have : Finite F := not_infinite_iff_finite.1 hF
    have hp : p.Prime := Fact.out
    have : NeZero (p ^ Nat.card F) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨t, ⟨-, ht, -⟩, -⟩ := S.univ (Multiplicative (ZMod (p ^ Nat.card F))) (IsPGroup.of_card (n := Nat.card F) (by simp))
      (fun _ => ofAdd 1) (fun _ => 1) (fun _ => 1) (by simp [rel])
    have h1 := congrArg t (pow_card_eq_one' (x := S.a ⟨0, hg⟩))
    rw [map_pow, ht, t.map_one, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_one, ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd Nat.card_pos h1) (not_le.2 (Nat.lt_pow_self hp.one_lt))

theorem isLocallyConstant_curry_of_compactSpace {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] (f : X → Y → R)
    (hf : IsLocallyConstant fun z : X × Y => f z.1 z.2) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x) (P := fun x' y => f x' y = f x y) fun y _ => by
    have h2 : IsLocallyConstant fun z : X × Y => f x z.2 := hf.comp_continuous (f := fun z : X × Y => (x, z.2)) (by fun_prop)
    filter_upwards [hf.eventually_eq (x, y), h2.eventually_eq (x, y)] with z h h'
    exact h.trans h'.symm
  filter_upwards [this] with x' h
  exact funext fun y => h y trivial
end ProPGrothendieck.CuspidalExtension
