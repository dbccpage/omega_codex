import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.LocalProjectiveNormality
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.HomogeneousTangentSpace

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Sections
open MvPolynomial Module IsLocalRing Family Reduction.Fock Tropical Homogeneous
open Family.Charts (integers residue_eq_zero residue_ne_zero)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {k n : ℕ} {κ J : Type}

theorem exists_primitive [Finite J] (ι : ℂ ≃+* ℂ_[2]) {a : J → ℂ} (ha : a ≠ 0) :
    ∃ (j : J) (b : J → integers ι), a j ≠ 0 ∧ b j = 1 ∧ ∀ i, a i = a j * b i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have : Nonempty J := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖ι (a j)‖
  have ne : a j ≠ 0 := fun h => hi (by simpa [h] using hj i)
  exact ⟨j, fun i => ⟨a i / a j, show ‖ι _‖ ≤ 1 by simpa using div_le_one_of_le₀ (hj i) (norm_nonneg _)⟩, ne,
    Subtype.ext (div_self ne), fun i => (mul_div_cancel₀ _ ne).symm⟩

theorem norm_le_of_linearIndependent [Fintype J] {v : J → κ → integers ι}
    (hv : LinearIndependent (ResidueField (integers ι)) fun j i => residue _ (v j i)) (a : J → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (H : ∀ i, ‖ι (∑ j, a j * v j i)‖ ≤ C) (l : J) : ‖ι (a l)‖ ≤ C := by
  obtain rfl | ha := eq_or_ne a 0
  · simpa
  obtain ⟨j, b, -, one, hb⟩ := exists_primitive ι ha
  obtain ⟨i, hi⟩ : ∃ i, residue _ (∑ j, b j * v j i) ≠ 0 := by
    by_contra! zero
    simpa [one] using Fintype.linearIndependent_iff.1 hv (fun j => residue _ (b j))
      (funext fun i => by simpa using zero i) j
  have := H i
  rw [show ∑ l, a l * v l i = a j * (∑ j, b j * v j i : integers ι) by
    simp [Finset.mul_sum, ← mul_assoc, ← hb], map_mul, norm_mul, (residue_ne_zero ι).1 hi, mul_one] at this
  rw [hb, map_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (b l).2).trans this

theorem mem_span_range_pow_iff_exists_isHomogeneous {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {w : κ → A} {f : A} :
    f ∈ Submodule.span R (Set.range w) ^ n ↔ ∃ P : MvPolynomial κ R, P.IsHomogeneous n ∧ aeval w P = f := by
  rw [show Submodule.span R (Set.range w) = (homogeneousSubmodule κ R 1).map (aeval w).toLinearMap by
    simp [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp'],
    ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl

theorem exists_lift {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} (hφ : Function.Surjective φ)
    {f : MvPolynomial κ S} (hf : f.IsHomogeneous n) : ∃ P : MvPolynomial κ R, P.IsHomogeneous n ∧ map φ P = f := by
  obtain ⟨P, rfl⟩ := map_surjective φ hφ f
  refine ⟨_, homogeneousComponent_isHomogeneous n P, MvPolynomial.ext _ _ fun d => ?_⟩
  rw [coeff_map, coeff_homogeneousComponent]
  split_ifs with h
  · rw [coeff_map]
  · rw [map_zero, hf.coeff_eq_zero h]

theorem lattice_pow_le (n : ℕ) : lattice ι Ω k 0 ^ n ≤ lattice ι Ω (n * k) 0 := by
  induction n with
  | zero => exact Submodule.one_le.2 (by simpa using pow_mem_lattice (lattice ι Ω k 0).zero_mem 0)
  | succ n ih =>
    exact Submodule.mul_le.2 fun _ hf _ hh => mem_lattice_of_eq (mul_mem_lattice (ih hf) hh) (by ring) (add_zero 0)

variable (ι Ω) in
structure GeneratesIntegralThetaFunctions (w : κ → RealCharacteristicFunction g) : Prop where
  isPeriodMatrix : IsPeriodMatrix Ω
  good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω
  span_eq : Submodule.span (integers ι) (Set.range w) = lattice ι Ω 16 0

theorem exists_max {f : RealCharacteristicFunction g} {b} (hΩ : IsPeriodMatrix Ω) (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω)
    (hf : IsTheta Ω (2 * k) b f) : ∃ y, ∀ x, ‖ι (f (toReal x))‖ ≤ ‖ι (f (toReal y))‖ := by
  have per : IsPeriodic fun x => ‖ι (f (toReal x))‖ := by
    simpa using IsThetaAbs.isPeriodic (ι := (ι : ℂ →+* ℂ_[2])) ⟨f, hf, fun _ _ => rfl⟩ 0
  obtain ⟨t, ht⟩ := per.exists_eq_divisionMax ((2 * k + 3) ^ 2) 0
  refine ⟨_, fun x => le_of_le_of_eq ?_ ht.symm⟩
  obtain ⟨s, hs⟩ := exists_norm_le hΩ good hf (m := 2 * k + 3) ⟨k + 1, by ring⟩ (Nat.le_self_pow two_ne_zero _) x
  rw [← Nat.cast_pow, ← zero_add (Int.cast ∘ s)] at hs
  exact hs.trans (per.apply_division_le_divisionMax _ 0 s)

namespace GeneratesIntegralThetaFunctions
variable {w : κ → RealCharacteristicFunction g} (h : GeneratesIntegralThetaFunctions ι Ω w) {P : MvPolynomial κ (integers ι)}
include h

theorem mem (i : κ) : w i ∈ lattice ι Ω 16 0 := h.span_eq ▸ Submodule.subset_span ⟨i, rfl⟩

theorem mem_pow_iff {f} : f ∈ lattice ι Ω 16 0 ^ n ↔
    ∃ P : MvPolynomial κ (integers ι), P.IsHomogeneous n ∧ aeval w P = f := h.span_eq ▸ mem_span_range_pow_iff_exists_isHomogeneous

theorem aeval_mem (hP : P.IsHomogeneous n) : aeval w P ∈ lattice ι Ω (n * 16) 0 :=
  lattice_pow_le n (h.mem_pow_iff.2 ⟨P, hP, rfl⟩)

def value (x : Fin (g + g) → ℚ) (i : κ) : integers ι := ⟨w i (toReal x), (h.mem i).2 x⟩

def reduce (x : Fin (g + g) → ℚ) (i : κ) : ResidueField (integers ι) := residue _ (h.value x i)

theorem coe_eval (x) : (eval (h.value x) P : ℂ) = aeval w P (toReal x) := by
  induction P using MvPolynomial.induction_on <;> simp_all [value]

theorem eval_reduce (x) : eval (h.reduce x) (map (residue _) P) = residue _ (eval (h.value x) P) :=
  (map_eval ..).symm

theorem exists_forms [Finite J] {f : J → RealCharacteristicFunction g} (hf : ∀ j, f j ∈ lattice ι Ω (k * 16) 0) (x) :
    ∃ (n : ℕ) (Q : MvPolynomial κ (integers ι)) (P : J → MvPolynomial κ (integers ι)), Q.IsHomogeneous n ∧
      aeval w Q ∈ unitsAt ι x ∧ ∀ j, (P j).IsHomogeneous (n + k) ∧ aeval w (P j) = aeval w Q * f j := by
  classical
  have := Fintype.ofFinite J
  choose n Q hQ uQ H using fun j => exists_mul_mem_pow h.isPeriodMatrix h.good (hf j) x
  have prod (s : Finset J) : ∏ j ∈ s, Q j ∈ lattice ι Ω 16 0 ^ ∑ j ∈ s, n j :=
    SetLike.prod_mem_graded (lattice ι Ω 16 0 ^ · : ℕ → _) n Q fun j _ => hQ j
  obtain ⟨R, hR, eq⟩ := h.mem_pow_iff.1 (prod .univ)
  choose P hP using fun j => (h.mem_pow_iff (f := aeval w R * f j) (n := ∑ j, n j + k)).1 <| by
    rw [eq, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      add_assoc, pow_add, mul_assoc]
    exact Submodule.mul_mem_mul (prod _) (H j)
  exact ⟨_, R, P, hR, eq ▸ prod_mem fun j _ => uQ j, hP⟩

theorem exists_linear (x) : ∃ P : MvPolynomial κ (integers ι), P.IsHomogeneous 1 ∧ eval (h.value x) P = 1 := by
  obtain ⟨u, hu, uu : ‖_‖ = 1⟩ := exists_unit_sixteen x h.isPeriodMatrix h.good 0
  obtain ⟨P, hP, eq⟩ := (h.mem_pow_iff (n := 1) (f := (u (toReal x))⁻¹ • u)).1 (by
    rwa [pow_one, smul_mem_iff_of_norm_eq (by simp [uu])])
  exact ⟨P, hP, Subtype.ext <| by
    rw [coe_eval, eq]
    exact inv_mul_cancel₀ fun zero => by simp [zero] at uu⟩

theorem reduce_ne_zero (x) : h.reduce x ≠ 0 := fun zero => by
  obtain ⟨P, hP, one⟩ := h.exists_linear x
  have := eval_smul (hP.map (residue _)) 0 (h.reduce x)
  rw [zero_smul, ← zero, eval_reduce, one] at this
  simp at this

theorem hilbertLE (j : ℕ) : Tangent.HilbertLE (Set.range h.reduce) (2 ^ j) ((2 ^ j * 32) ^ g) := by
  intro J _ f hf card
  have := Charts.isAlgClosed_residueField (integers ι)
  have := Charts.charP_residueField ι
  choose P hP lift using fun i => exists_lift residue_surjective (hf i)
  obtain ⟨t, s, ht, hs⟩ : ∃ t s, t ≤ 1 ∧ j + t = s * 2 := ⟨j % 2, (j + 1) / 2, by omega⟩
  have sq : 2 ^ j * 2 ^ t * 16 = (4 * 2 ^ s) ^ 2 := by rw [← pow_add, hs]; ring
  choose c hc using fun i => exists_eq_sum h.isPeriodMatrix
    (mem_lattice_of_eq (h.aeval_mem ((hP i).pow (2 ^ t))) sq rfl).1
  obtain ⟨a, rel, ha⟩ := (Fintype.not_linearIndependent_iff (R := ℂ) (v := c)).1 fun li =>
    card.not_ge (li.fintype_card_le_finrank.trans <| by
      rw [finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← two_mul, pow_mul, ← sq,
        mul_assoc]
      gcongr
      interval_cases t <;> norm_num)
  obtain ⟨i, b, ne, one, hb⟩ := exists_primitive ι (Function.ne_iff.2 ha)
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (residue _ (b i)) (Nat.two_pow_pos t)
  refine ⟨r, fun zero => by simpa [zero, one] using hr i, Set.forall_mem_range.2 fun x => ?_⟩
  have := congrArg (fun c => dilate (4 * 2 ^ s : ℕ)
    (Fintype.linearCombination ℂ (fun l => weylTheta Ω (characteristic l)) c) (toReal x)) rel
  simp only [map_sum, map_smul, map_zero] at this
  simp only [Fintype.linearCombination_apply, hc, dilate_dilate_inv (NeZero.ne ((4 * 2 ^ s : ℕ) : ℚ))] at this
  have zero : ∑ i, b i * eval (h.value x) (P i) ^ 2 ^ t = 0 := Subtype.ext <| mul_left_cancel₀ ne <| by
    simpa [Finset.mul_sum, ← mul_assoc, ← hb, coe_eval] using this
  refine eq_zero_of_pow_eq_zero (n := 2 ^ t) ?_
  simpa only [sum_pow_char_pow, mul_pow, hr, ← lift, eval_reduce, map_sum, map_mul, map_pow, map_zero]
    using congrArg (residue _) zero

variable [Fintype κ]

theorem isRegularAt (x y) : IsRegularAt h.reduce x y := by
  obtain ⟨u, hu, uu⟩ := exists_unit_sixteen y h.isPeriodMatrix h.good (-((16 : ℚ) • x))
  obtain ⟨n, Q, P, hQ, uQ, hP⟩ := h.exists_forms (k := 2)
    (fun i => mem_lattice_of_eq (mul_mem_lattice hu (weyl_mem_lattice (h.mem i) x)) rfl (by simp)) y
  let F := aeval w Q * u * weyl (16 • riemannForm ℚ g) (toReal x) 1
  have iF : F ∈ integralFunctions ι g :=
    mul_mem (mul_mem (h.aeval_mem hQ).2 hu.2) (weyl_mem_integralFunctions (one_mem _) _ _)
  let c (z) := residue (integers ι) ⟨_, iF z⟩
  have ne : c y ≠ 0 := (residue_ne_zero ι).2 (mul_mem (mul_mem uQ uu) (weyl_mem_unitsAt.2 (one_mem _)))
  refine ⟨_, fun i => C (c y)⁻¹ * map (residue _) (P i), fun z => (c y)⁻¹ * c z,
    fun i => ((hP i).1.map _).C_mul _, inv_mul_cancel₀ ne, fun z => funext fun i => ?_⟩
  rw [map_mul, eval_C, eval_reduce, show eval (h.value z) (P i) = ⟨_, iF z⟩ * h.value (z + x) i from
    Subtype.ext <| by rw [coe_eval, (hP i).2]; simp [F, value, weyl_apply, mul_assoc], map_mul, ← mul_assoc]
  rfl

def equationGradients : Submodule (integers ι) (κ → integers ι) where
  carrier := {c | ∃ (n : ℕ) (P : MvPolynomial κ (integers ι)), P.IsHomogeneous n ∧ aeval w P = 0 ∧
    ∀ i, eval (h.value 0) (pderiv i P) = c i}
  zero_mem' := ⟨0, 0, isHomogeneous_zero .., by simp⟩
  smul_mem' := fun a _ ⟨n, P, hP, zero, H⟩ => ⟨n, C a * P, hP.C_mul a, by simp [zero, H]⟩
  add_mem' := fun ⟨n, P, hP, zero, H⟩ ⟨n', P', hP', zero', H'⟩ => by
    obtain ⟨L, hL, one⟩ := h.exists_linear 0
    have at₀ {P} (zero : aeval w P = 0) : eval (h.value 0) P = 0 := Subtype.ext (by simp [coe_eval, zero])
    exact ⟨n + n', P * L ^ n' + L ^ n * P', .add (by simpa using hP.mul (hL.pow n'))
      (by simpa using (hL.pow n).mul hP'), by simp [zero, zero', H, H', one, at₀]⟩

theorem mem_tangentSpace {v} (hv : ∀ c ∈ h.equationGradients, ∑ i, residue _ (c i) * v i = 0) :
    v ∈ tangentSpace h.reduce (h.reduce 0) := fun f m hf zero => by
  obtain ⟨F, hF, rfl⟩ := exists_lift residue_surjective hf
  have mem := h.aeval_mem hF
  obtain ⟨y, hy⟩ := exists_max (k := 8 * m) h.isPeriodMatrix h.good (mem_lattice_of_eq mem (by ring) rfl).1
  obtain ⟨π, hπ, s, hs, eq⟩ : ∃ π : integers ι, residue _ π = 0 ∧ ∃ s ∈ lattice ι Ω (m * 16) 0,
      aeval w F = (π : ℂ) • s := by
    obtain ⟨π, hπ, ne, le⟩ : ∃ π : ℂ, ‖ι π‖ < 1 ∧ π ≠ 0 ∧ ‖ι (aeval w F (toReal y))‖ ≤ ‖ι π‖ := by
      obtain h₀ | h₀ := eq_or_ne (aeval w F (toReal y)) 0
      · obtain ⟨z, pos, lt⟩ := NormedField.exists_norm_lt_one ℂ_[2]
        exact ⟨ι.symm z, by simpa [h₀, lt] using pos⟩
      · exact ⟨_, by rw [← h.coe_eval, ← residue_eq_zero, ← eval_reduce, zero], h₀, le_rfl⟩
    exact ⟨⟨π, hπ.le⟩, (residue_eq_zero ι).2 hπ, π⁻¹ • aeval w F, ⟨(thetaSpace Ω _ 0).smul_mem _ mem.1,
      mem_integralFunctions.2 fun x => by simpa using inv_mul_le_one_of_le₀ ((hy x).trans le) (norm_nonneg _)⟩,
      (smul_inv_smul₀ ne _).symm⟩
  obtain ⟨n, Q, P, hQ, uQ, hP⟩ := h.exists_forms (fun _ : Unit => hs) 0
  have := hv _ ⟨_, _, (hQ.mul hF).add ((hP ()).1.C_mul (-π)), by
    ext; simp [(hP ()).2, eq], fun _ => rfl⟩
  have ne : residue _ (eval (h.value 0) Q) ≠ 0 := by rwa [residue_ne_zero, coe_eval]
  simp only [eval_reduce] at zero
  simp only [gradient_apply, Tangent.differential, pderiv_map, eval_reduce]
  simpa [hπ, zero, mul_assoc, ← Finset.mul_sum, ne, -residue_eq_zero_iff] using this

theorem mem_equationGradients_jacobian_criterion (V : Submodule ℂ (κ → ℂ)) (dim : finrank ℂ V + (g + 1) ≤ Fintype.card κ)
    (le : ∀ c ∈ h.equationGradients, (fun i => (c i : ℂ)) ∈ V) {c : κ → integers ι} (hc : (fun i => (c i : ℂ)) ∈ V) :
    c ∈ h.equationGradients := by
  have := Charts.isAlgClosed_residueField (integers ι)
  obtain ⟨J, v, -, span, li⟩ := exists_linearIndependent' (ResidueField (integers ι))
    fun (c : h.equationGradients) i => residue _ (c.1 i)
  have := li.finite
  have := Fintype.ofFinite J
  let A : Matrix J κ (ResidueField (integers ι)) := .of fun j i => residue _ ((v j).1 i)
  have ker : LinearMap.ker A.mulVecLin ≤ tangentSpace h.reduce (h.reduce 0) := fun u hu =>
    h.mem_tangentSpace fun c hc =>
      have : Submodule.span _ (Set.range A) ≤ LinearMap.ker (Fintype.linearCombination (ResidueField (integers ι)) u) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun j => congrFun (LinearMap.mem_ker.1 hu) j)
      this (span.ge (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩))
  have small := (Submodule.finrank_mono ker).trans (finrank_le h.reduce_ne_zero h.isRegularAt h.hilbertLE)
  have rank := A.mulVecLin.finrank_range_add_finrank_ker
  have range := (LinearMap.range A.mulVecLin).finrank_le
  rw [finrank_fintype_fun_eq_card] at rank range
  have bound := @norm_le_of_linearIndependent ι κ J _ (fun j => v j) li
  have li' : LinearIndependent ℂ fun j i => ((v j).1 i : ℂ) := Fintype.linearIndependent_iff.2 fun a ha j => by
    simpa using bound a le_rfl (fun i => by simpa [-map_sum] using congrFun ha i) j
  rw [← Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => le _ (v j).2))
    (by rw [finrank_span_eq_card li']; omega), Submodule.mem_span_range_iff_exists_fun] at hc
  obtain ⟨a, ha⟩ := hc
  replace ha (i) : ∑ j, a j * (v j).1 i = c i := by simpa using congrFun ha i
  convert h.equationGradients.sum_mem (t := .univ) fun j _ =>
    h.equationGradients.smul_mem ⟨a j, bound a zero_le_one (fun i => ha i ▸ (c i).2) j⟩ (v j).2
  ext i
  simp [← ha]

end GeneratesIntegralThetaFunctions
end MainClauses.AnabelianReciprocity.ProP.Two.Model.Sections
