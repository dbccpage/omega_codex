import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.CoefficientStatement
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels
set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.AssociatedDescent
open IsLocalRing

variable {W W' : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
  [CommRing W'] [IsDomain W'] (j : W →+* W')

theorem exists_retraction (hj : Function.Injective j) (hl : IsLocalHom j) :
    ∃ r : W' →+ W, r 1 = 1 ∧ ∀ a x, r (j a * x) = a * r x := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hm : maximalIdeal W = Ideal.span {π} := hπ.maximalIdeal_eq
  let J : Ideal W' := Ideal.span {j π}
  have hJ : J ≠ ⊤ := fun h => hπ.not_isUnit (hl.map_nonunit π (Ideal.span_singleton_eq_top.mp h))
  have hle : maximalIdeal W ≤ J.comap j := by
    rw [hm, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span rfl
  have : Nontrivial (W' ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let _ : Algebra (ResidueField W) (W' ⧸ J) := (Ideal.quotientMap J j hle).toAlgebra
  have hs : LinearIndepOn (ResidueField W) id ({1} : Set (W' ⧸ J)) := LinearIndepOn.singleton one_ne_zero
  let b := Module.Basis.extend hs
  let i₀ : hs.extend (Set.subset_univ _) := ⟨1, Module.Basis.subset_extend hs rfl⟩
  let e : hs.extend (Set.subset_univ _) → W' := fun i =>
    if i = i₀ then 1 else (Ideal.Quotient.mk_surjective (i : W' ⧸ J)).choose
  have he : ∀ i, Ideal.Quotient.mk J (e i) = b i := fun i => by
    rw [Module.Basis.extend_apply_self]
    by_cases h : i = i₀
    · simp [e, h, i₀]
    · simp only [e, h, if_false]
      exact (Ideal.Quotient.mk_surjective (i : W' ⧸ J)).choose_spec
  let _ : Algebra W W' := j.toAlgebra
  have sm : ∀ (a : W) (x : W'), a • x = j a * x := fun _ _ => rfl
  let L := Finsupp.linearCombination W e
  let red : ((hs.extend (Set.subset_univ _)) →₀ W) → ((hs.extend (Set.subset_univ _)) →₀ ResidueField W) :=
    fun c => c.mapRange (residue W) (map_zero _)
  have hL : ∀ c, Ideal.Quotient.mk J (L c) = Finsupp.linearCombination (ResidueField W) b (red c) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp [red]
    | add f g hf hg =>
      rw [map_add, map_add, hf, hg, ← map_add]
      exact congrArg _ (Finsupp.mapRange_add (map_add _) f g).symm
    | single i a =>
      simp only [L, red, Finsupp.mapRange_single, Finsupp.linearCombination_single, sm, map_mul, he]
      rw [Algebra.smul_def]
      rfl
  have surj : ∀ (n : ℕ) (x : W'), ∃ c y, x = L c + π ^ n • y := by
    intro n
    induction n with
    | zero => exact fun x => ⟨0, x, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨c, y, rfl⟩ := ih x
      obtain ⟨d, hd⟩ := Finsupp.mapRange_surjective (α := hs.extend (Set.subset_univ _)) (residue W) (map_zero _)
        residue_surjective (b.repr (Ideal.Quotient.mk J y))
      have h1 : y - L d ∈ J := by
        rw [← Ideal.Quotient.eq, hL]
        simp only [red, hd, b.linearCombination_repr]
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h1
      refine ⟨c + π ^ n • d, z, ?_⟩
      have : y = L d + π • z := by rw [sm]; linear_combination -hz
      rw [this, map_add, map_smul, smul_add, smul_smul, pow_succ]
      abel
  have inj : ∀ (n : ℕ) (c : (hs.extend (Set.subset_univ _)) →₀ W) (y : W'), L c = π ^ n • y →
      ∀ i, c i ∈ maximalIdeal W ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro c y h
      have h0 : red c = 0 := by
        apply b.linearIndependent
        rw [← hL, h, map_zero, Ideal.Quotient.eq_zero_iff_mem, sm, map_pow, pow_succ', mul_assoc]
        exact J.mul_mem_right _ (Ideal.subset_span rfl)
      have hdvd : ∀ i, π ∣ c i := fun i => by
        have := DFunLike.congr_fun h0 i
        simp only [red, Finsupp.mapRange_apply, Finsupp.zero_apply, residue_eq_zero_iff, hm,
          Ideal.mem_span_singleton] at this
        exact this
      choose d hd using hdvd
      let c' : (hs.extend (Set.subset_univ _)) →₀ W := Finsupp.onFinset c.support d fun i hi => by
        simp only [Finsupp.mem_support_iff, hd i]
        exact mul_ne_zero hπ.ne_zero hi
      have hc : c = π • c' := Finsupp.ext fun i => by simp [c', hd i]
      have h' : L c' = π ^ n • y := by
        rw [hc, map_smul, pow_succ', mul_smul, sm π, sm π] at h
        exact mul_left_cancel₀ (fun h0 => hπ.ne_zero (hj (h0.trans (map_zero j).symm))) h
      intro i
      rw [hd i, pow_succ']
      exact Ideal.mul_mem_mul (hm ▸ Ideal.subset_span rfl) (ih c' y h' i)
  choose c y hc using surj
  have cauchy : ∀ {m n}, m ≤ n → ∀ x, c m x i₀ - c n x i₀ ∈ maximalIdeal W ^ m := fun {m n} h x => by
    have := inj m (c m x - c n x) (π ^ (n - m) • y n x - y m x) (by
      rw [map_sub, smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' h]
      linear_combination hc n x - hc m x) i₀
    simpa using this
  have hP : IsPrecomplete (maximalIdeal W) W := inferInstance
  have hH : IsHausdorff (maximalIdeal W) W := inferInstance
  have hl : ∀ x, ∃ l, ∀ n, c n x i₀ - l ∈ maximalIdeal W ^ n := fun x => by
    obtain ⟨l, h⟩ := hP.prec (f := fun n => c n x i₀) fun {m n} h => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact cauchy h x
    exact ⟨l, fun n => by simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using h n⟩
  choose l hl using hl
  have char : ∀ (n : ℕ) (d : (hs.extend (Set.subset_univ _)) →₀ W) (x z : W'), x = L d + π ^ n • z →
      d i₀ - l x ∈ maximalIdeal W ^ n := fun n d x z h => by
    have := inj n (d - c n x) (y n x - z) (by
      rw [map_sub, smul_sub]; linear_combination hc n x - h) i₀
    rw [← sub_add_sub_cancel _ (c n x i₀)]
    exact add_mem (by simpa using this) (hl x n)
  have eq0 : ∀ u : W, (∀ n, u ∈ maximalIdeal W ^ n) → u = 0 := fun u h => hH.haus u fun n => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact h n
  refine ⟨AddMonoidHom.mk' l fun u v => sub_eq_zero.mp (eq0 _ fun n => ?_), ?_, fun a u => sub_eq_zero.mp (eq0 _ fun n => ?_)⟩
  · have := char n (c n u + c n v) (u + v) (y n u + y n v) (by
      rw [map_add, smul_add]; linear_combination hc n u + hc n v)
    rw [Finsupp.add_apply] at this
    convert sub_mem (add_mem (hl u n) (hl v n)) this using 1
    ring
  · refine (sub_eq_zero.mp (eq0 _ fun n => ?_)).symm
    simpa using char n (Finsupp.single i₀ 1) 1 0 (by simp [L, e])
  · have := char n (a • c n u) (j a * u) (a • y n u) (by
      rw [map_smul, smul_comm, ← smul_add, ← hc n u, sm])
    rw [Finsupp.smul_apply, smul_eq_mul] at this
    convert sub_mem ((maximalIdeal W ^ n).mul_mem_left a (hl u n)) this using 1
    simp only [AddMonoidHom.mk'_apply]
    ring

theorem associated_of_mutual {A : Type} [CommRing A] [IsLocalRing A] {a b v w : A} (hv : a * v = b) (hw : b * w = a) :
    Associated a b := by
  rcases isUnit_or_isUnit_one_sub_self (v * w) with h | h
  · exact ⟨(isUnit_of_mul_isUnit_left h).unit, by simpa using hv⟩
  · have : a = 0 := h.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, ← mul_assoc, hv, hw, sub_self])
    subst this
    exact (show (0 : A) = b by simpa using hv) ▸ Associated.refl _

end ArtinAllFieldsLemmas.AssociatedDescent

namespace ArtinAllFieldsProofs.C.Fixed
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System MatRep IsLocalRing ArtinAllFieldsLemmas.AssociatedDescent

theorem descent_holds : ArtinAllFieldsProofs.C.Fixed.Descent := by
  intro p _ K S W W' _ _ _ _ _ _ _ _ _ j hj hl hS a b h
  have := System.zpFinite hS
  obtain ⟨r, r1, rlin⟩ := exists_retraction j hj hl
  obtain ⟨u, hu⟩ := h
  have key : ∀ (x y : Iwasawa W (Cl K.toSubgroup S)) (z : Iwasawa W' (Cl K.toSubgroup S)),
      mapCoeff _ j x * z = mapCoeff _ j y → x * mapAdd _ r z = y := fun x y z e => by
    have one : mapAdd (Cl K.toSubgroup S) r 1 = 1 := by
      rw [← map_one (algebraMap W' (Iwasawa W' (Cl K.toSubgroup S))), mapAdd_algebraMap, r1, map_one]
    calc x * mapAdd _ r z = mapAdd _ r (mapCoeff _ j x * z) := (mapAdd_mapCoeff_mul j r rlin x z).symm
      _ = mapAdd _ r (mapCoeff _ j y * 1) := by rw [e, mul_one]
      _ = y := by rw [mapAdd_mapCoeff_mul j r rlin, one, mul_one]
  exact associated_of_mutual (key a b ↑u hu) (key b a ↑u⁻¹ (by rw [← hu, mul_assoc, Units.mul_inv, mul_one]))

end ArtinAllFieldsProofs.C.Fixed
