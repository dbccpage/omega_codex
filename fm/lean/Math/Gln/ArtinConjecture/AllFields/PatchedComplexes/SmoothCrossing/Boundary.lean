import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Boundary
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Coordinates
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing.CrossingBoundary
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m N k : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

section
variable {R : Type} [CommRing R] [IsLocalRing R] {x : Pt O (S.Tor N) R} {P : Ideal R} {I : S.Fam N}

theorem part_eq (T) (u : S.H) (w) : S.part T u w = if w ∈ T then u w else 1 := by
  exact proj_part (S := S) T w u

theorem torusElementOfFamily_eq (u : S.H) (t w) : S.torusElementOfFamily I u t w = if t ∈ I w then u w else 1 := (part_eq _ u w).trans (by simp)

variable (x P I) in
def Tr : Prop := ∀ u ∈ S.U, (x.chr (S.torusElementOfFamily I u) : R) - 1 ∈ P

theorem tr_iff : S.famIdeal O I ≤ P.comap x ↔ Tr x P I := by
  rw [← Ideal.map_le_iff_le_comap, famIdeal, Pt.map_augIdeal, Ideal.span_le, Set.image_image, Set.image_subset_iff]; rfl

theorem head_eq (u : S.Tor m) (t w) : head S m N u t w = if h : t.1 < m then u ⟨t, h⟩ w else 1 := by
  rw [Sh.head_apply]; split_ifs <;> rfl

theorem tr_head (le : m ≤ N) {I : S.Fam m} : Tr (x.pull (head S m N)) P I ↔ Tr x P fun w => (I w).map (Fin.castLEEmb le) := by
  have e u : head S m N (S.torusElementOfFamily I u) = S.torusElementOfFamily (fun w => (I w).map (Fin.castLEEmb le)) u := funext₂ fun t w => by
    simp only [head_eq, torusElementOfFamily_eq]
    by_cases h : t.1 < m
    · rw [dif_pos h]; exact if_congr (Finset.mem_map' (Fin.castLEEmb le)).symm rfl rfl
    · rw [dif_neg h, if_neg]; rw [Finset.mem_map]; rintro ⟨s, -, rfl⟩; exact h s.2
  simp only [Tr, Pt.chr_pull, e]

variable (x P m k I) in
structure Bd : Prop where
  pos : 0 < k
  lt : k < m
  card : ∀ w, (I w).card = k
  sub : ∀ w, ∀ t ∈ I w, t.1 < m
  tr : Tr x P I

theorem exists_map (le : m ≤ N) {J : Finset (Fin N)} (h : ∀ t ∈ J, t.1 < m) : ∃ J' ⊆ .univ, J = Finset.map (Fin.castLEEmb le) J' :=
  Finset.subset_map_iff.1 fun t m => Finset.mem_map.2 ⟨⟨t, h t m⟩, Finset.mem_univ _, rfl⟩

theorem bd_iff [P.IsPrime] (le : m ≤ N) : (bdryAll S O m).map (x.pull (head S m N)) ≤ P ↔ ∃ k I, Bd m k x P I := by
  rw [Ideal.map_le_iff_le_comap, bdryAll_le_iff inferInstance]
  simp only [tr_iff, tr_head le]
  refine ⟨fun ⟨I, ⟨k, a, b, c⟩, t⟩ => ⟨k, fun w => (I w).map (Fin.castLEEmb le), a, b, by simp [c], by simp, t⟩, fun ⟨k, I, h⟩ => ?_⟩
  choose J _ e using fun w => exists_map le (h.sub w)
  obtain rfl := funext e
  exact ⟨J, ⟨k, h.pos, h.lt, fun w => (Finset.card_map _).symm.trans (h.card w)⟩, h.tr⟩

theorem Bd.const {J} (h : Bd m k x P fun _ => J) (le : m ≤ N) (v : S.primes) : (S.bdry O m).map (x.pull (head S m N)) ≤ P := by
  obtain ⟨J, -, rfl⟩ := exists_map le (h.sub v)
  obtain rfl := h.card v
  refine Ideal.map_le_of_le_comap (le_trans ?_ (tr_iff.2 ((tr_head le).2 h.tr)))
  refine Ideal.prod_le_inf.trans (Finset.inf_le (b := J) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)) <;> rintro rfl
  exacts [by simpa using h.pos, by simpa using h.lt]

theorem Bd.trunc [P.IsPrime] {l : Fin N} (h : Bd (l + 1) k x P I) (cen : ∀ u ∈ S.U, (x.chr (head S (l + 1) _ fun _ => u) : R) - 1 ∈ P) {q : Prop} (e : ∀ w, l ∈ I w ↔ q) :
    (S.GlobalCharacterIdeal O l).map x ≤ P ∨ (bdryAll S O l).map (x.pull (head S l N)) ≤ P := by
  have co {k I} (h : Bd (l + 1) k x P I) : Bd (l + 1) (l + 1 - k) x P fun w => .Iic l \ I w := by
    have := h.pos; have := h.lt
    refine ⟨by omega, by omega, fun w => ?_, by simp +contextual, fun u hu => ?_⟩
    · rw [Finset.card_sdiff_of_subset (s := I w) (t := .Iic l) fun t m => Finset.mem_Iic.2 (Nat.le_of_lt_succ (h.sub w t m)), h.card, Fin.card_Iic]
    have e : (head S (l + 1) N fun _ => u) = S.torusElementOfFamily (fun w => .Iic l \ I w) u * S.torusElementOfFamily I u := funext₂ fun t w => by
      change _ = S.torusElementOfFamily _ u t w * S.torusElementOfFamily I u t w
      simp only [head_eq, torusElementOfFamily_eq]
      by_cases m : t ∈ I w
      exacts [by simp [m, h.sub w t m], by simp [m]]
    convert sub_mem (cen u hu) (P.mul_mem_left (x.chr (S.torusElementOfFamily (fun w => .Iic l \ I w) u)) (h.tr u hu)) using 1
    rw [e, map_mul, Units.val_mul]; ring
  obtain ⟨k, I, h, e⟩ : ∃ k I, Bd (l + 1) k x P I ∧ ∀ w, l ∉ I w := by
    by_cases hq : q
    exacts [⟨_, _, co h, by simp [e, hq]⟩, ⟨_, _, h, by simp [e, hq]⟩]
  have lt w t (m : t ∈ I w) : t < l := lt_of_le_of_ne (Nat.le_of_lt_succ (h.sub w t m)) fun k => e w (k ▸ m)
  refine (Nat.le_of_lt_succ h.lt).eq_or_lt.imp (fun eq => Sheet.map_globalCharacterIdeal_le_iff.2 fun u hu => ?_) fun lt' => (bd_iff l.2.le).2 ⟨k, I, h.pos, lt', h.card, lt, h.tr⟩
  have e w : I w = .Iio l := Finset.eq_of_subset_of_card_le (fun t m => Finset.mem_Iio.2 (lt w t m)) (by simp [h.card, eq])
  have : S.emb l u = S.torusElementOfFamily (fun w => .Iic l \ I w) u := funext₂ fun t w => by
    simp only [torusElementOfFamily_eq, Sheet.emb_apply, e, Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Iio, ← eq_iff_le_not_lt]
    split_ifs <;> rfl
  rw [this]; exact (co h).tr u hu

end

variable {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {a : At Pa σ 𝔤 c} {r : a.R →+* a.R} {P : Ideal a.R} {I : S.Fam (n + 2)} (h : Refl a v i ρ r)

theorem chr_eq (t) : ((σ.δ.map a.f).chr t : a.R) = a.f (σ.δ.chr t) := rfl

include h

theorem shape [pr : P.IsPrime] (b : Bd m k (σ.δ.map a.f) P I) (le : m ≤ n + 2) :
    ∃ J, (I = fun _ => J) ∨ I = fun w => if w = v then J.map (Equiv.swap i j.succ).toEmbedding else J := by
  obtain ⟨J, e⟩ := h.sp.families I ⟨k, b.pos, b.lt.trans_le le, b.card⟩ (tr_iff.2 fun u hu => le_maximalIdeal (pr.comap a.f).ne_top (by
    rw [Ideal.mem_comap, map_sub, map_one]; exact b.tr u hu))
  refine ⟨J, (e v).imp (fun k => funext fun w => (e w).elim id fun l => l.1 ▸ k) fun k => funext fun w => ?_⟩
  split_ifs with l
  exacts [by rw [l, k.2, Finset.map_eq_image]; rfl, (e w).resolve_right (l ·.1)]

theorem bdry_low : a.bdry (j + 1) = ⊤ := by
  by_contra ne
  have le : j.1 + 1 ≤ n + 2 := by omega
  obtain ⟨k, I, b⟩ := (bd_iff le).1 (le_maximalIdeal ne)
  have e : I = fun _ => I v := funext fun w => by
    have o w : j.succ ∉ I w := fun m => lt_irrefl _ (b.sub w _ m)
    obtain ⟨J, rfl | rfl⟩ := shape h b le
    · rfl
    by_cases l : w = v
    · rw [l]
    have o1 : j.succ ∉ J := by simpa [l] using o w
    have o2 : i ∉ J := by simpa using o v
    ext t
    simp only [l, if_false, if_true, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs with x y
    exacts [by simp [x, o1, o2], by simp [y, o1, o2], .rfl]
  rw [e] at b
  refine h.off ?_
  rw [← a.centre, Ideal.map_le_iff_le_comap]
  have := Ideal.map_le_iff_le_comap.1 (b.const le v)
  exact this

theorem bdry_first (pr : P.IsPrime) (fix : ∀ x ∈ P, r x ∈ P)
    (central : ∀ u ∈ S.U, a.f (σ.δ.chr (head S (j + 2) _ fun _ => u)) - 1 ∈ P) (le : a.bdry (j + 2) ≤ P) : σ.I.map a.f ≤ P := by
  obtain ⟨k, I, b⟩ := (bd_iff (by omega)).1 le
  obtain ⟨J, b⟩ : ∃ J, Bd (j.succ.1 + 1) k (σ.δ.map a.f) P fun _ => J := by
    obtain ⟨J, rfl | rfl⟩ := shape h b (by omega)
    · exact ⟨J, b⟩
    refine ⟨J, b.pos, b.lt, fun _ => by simpa using b.card v, fun _ t m => ?_, fun u hu => ?_⟩
    · have := b.sub v (Equiv.swap i j.succ t) (by simpa)
      rw [Equiv.swap_apply_def] at this
      split_ifs at this with x y
      exacts [x ▸ Nat.lt_succ_of_lt h.sp.lt, y ▸ Nat.lt_succ_self _, this]
    have e t : ρ (σ.δ.chr t) = σ.δ.chr (S.perm v (.swap i j.succ) t) := by rw [← Pt.chr_pull, ← h.sp.map]; rfl
    have := fix _ (b.tr u hu)
    rwa [map_sub, map_one, chr_eq, h.comm, e, show S.perm v _ (S.torusElementOfFamily _ u) = S.torusElementOfFamily (fun _ => J) u from funext₂ fun t w => ?_] at this
    change S.part {v}ᶜ (S.torusElementOfFamily _ u t) w * S.part {v} (S.torusElementOfFamily _ u _) w = _
    by_cases l : w = v <;> simp [part_eq, torusElementOfFamily_eq, l]
  rw [Spot.I, Ideal.map_map]
  exact (b.trunc central fun _ => .rfl).resolve_right fun k => pr.ne_top (top_unique ((bdry_low h).ge.trans k))

theorem map_parameterIdeal_le_or_boundary_le {l : Fin (n + 1)} (lt : j < l) (pr : P.IsPrime)
    (central : ∀ u ∈ S.U, a.f (σ.δ.chr (head S (l + 2) _ fun _ => u)) - 1 ∈ P) (le : a.bdry (l + 2) ≤ P) :
    (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ≤ P ∨ a.bdry (l + 1) ≤ P := by
  obtain ⟨k, I, b⟩ := (bd_iff (by omega)).1 le
  obtain ⟨J, e⟩ := shape h b (by omega)
  refine Bd.trunc (l := l.succ) b central (q := l.succ ∈ J) fun w => ?_
  have lt := Fin.succ_lt_succ_iff.2 lt
  obtain rfl | rfl := e
  · rfl
  by_cases k : w = v <;> simp [k, Equiv.swap_apply_of_ne_of_ne (h.sp.lt.trans lt).ne' lt.ne']

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing.CrossingBoundary
