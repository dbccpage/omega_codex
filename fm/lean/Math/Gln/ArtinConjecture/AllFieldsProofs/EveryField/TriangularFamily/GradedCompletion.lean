import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularFamily.WeightedGrading
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularFamily.Evaluation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularFamily.Annihilation
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeightedGradedCompletion
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {E : PField p}

instance isCNL_powerSeries_dom (L : Dom E) : ArtinSoluble.CA.IsCNL (PowerSeries L.R) := {}
instance isCNL_mvPowerSeries_powerSeries (L : Dom E) (κ : Type) [Finite κ] : ArtinSoluble.CA.IsCNL (MvPowerSeries κ (PowerSeries L.R)) := {}

theorem isLocalHom_algebraMap_self (Q : Type) [CommRing Q] : IsLocalHom (algebraMap Q Q) :=
  ⟨fun x hx => by simpa using hx⟩

theorem mem_max_of_const {σ R : Type} [CommRing R] [IsLocalRing R] (y : MvPowerSeries σ R) (h : constantCoeff y ∈ maximalIdeal R) :
    y ∈ maximalIdeal (MvPowerSeries σ R) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  exact h

section Build
variable (L : Dom E) {κ : Type} [Fintype κ] (w : κ → ℕ) (x : κ → PowerSeries L.R)
  (hx : ∀ j, x j ∈ maximalIdeal (PowerSeries L.R))

def evA : MvPowerSeries κ (PowerSeries L.R) →ₐ[PowerSeries L.R] PowerSeries L.R :=
  haveI := isLocalHom_algebraMap_self (PowerSeries L.R)
  (exists_ev (Q := PowerSeries L.R) (B := PowerSeries L.R) x hx).choose

theorem evA_X (j : κ) : evA L x hx (X j) = x j :=
  haveI := isLocalHom_algebraMap_self (PowerSeries L.R)
  (exists_ev (Q := PowerSeries L.R) (B := PowerSeries L.R) x hx).choose_spec.2 j

def Phi : MvPowerSeries κ (PowerSeries L.R) →+* PowerSeries (PowerSeries L.R) :=
  (PowerSeries.map (evA L x hx).toRingHom).comp (theta w)

theorem evA_C (q : PowerSeries L.R) : evA L x hx (C q) = q := by
  have := (evA L x hx).commutes q
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this

theorem Phi_C (q : PowerSeries L.R) : Phi L w x hx (C q) = PowerSeries.C q := by
  classical
  ext m : 1
  simp only [Phi, RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map, coeff_theta, PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    have : weightedHomogeneousComponent w 0 (C q : MvPowerSeries κ (PowerSeries L.R)) = C q := by
      ext β; rw [coeff_weightedHomogeneousComponent, coeff_C]; split_ifs with h1 h2 <;> simp_all
    rw [this]; exact evA_C L x hx q
  · have : weightedHomogeneousComponent w m (C q : MvPowerSeries κ (PowerSeries L.R)) = 0 := by
      ext β; rw [coeff_weightedHomogeneousComponent, coeff_C]; split_ifs with h1 h2 <;> simp_all
    rw [this, map_zero]

theorem weightedHomogeneousComponent_X (m : ℕ) (j : κ) :
    weightedHomogeneousComponent w m (X j : MvPowerSeries κ (PowerSeries L.R)) = if w j = m then X j else 0 := by
  classical
  ext β
  rw [coeff_weightedHomogeneousComponent, coeff_X]
  by_cases hβ : β = Finsupp.single j 1
  · subst hβ; split_ifs with h1 h2 h2 <;> simp_all [Finsupp.weight_apply, coeff_X]
  · split_ifs with h1 h2 <;> simp_all [coeff_X]

theorem Phi_X (j : κ) : Phi L w x hx (X j) = PowerSeries.monomial (w j) (x j) := by
  classical
  ext m : 1
  simp only [Phi, RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map, coeff_theta, weightedHomogeneousComponent_X,
    PowerSeries.coeff_monomial]
  split_ifs with h1 h2 h2
  · exact evA_X L x hx j
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

instance kerPrime : (RingHom.ker (Phi L w x hx)).IsPrime := RingHom.ker_isPrime _

theorem isLocalHom_mk {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    IsLocalHom (Ideal.Quotient.mk I) := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  obtain ⟨c, hc⟩ := ha.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
  have h1 : a * b - 1 ∈ I := Ideal.Quotient.eq.1 (by rw [map_mul, hc, map_one])
  have h2 : a * b - 1 ∈ maximalIdeal R := le_maximalIdeal hI h1
  have h3 : a * b ∈ maximalIdeal R := Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 h)
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using Ideal.sub_mem _ h3 h2))

abbrev GradedCompletionRing := MvPowerSeries κ (PowerSeries L.R) ⧸ RingHom.ker (Phi L w x hx)

theorem ker_ne_top : RingHom.ker (Phi L w x hx) ≠ ⊤ := RingHom.ker_ne_top _

theorem isLocalHom_quotient_ker_phi : IsLocalHom (Ideal.Quotient.mk (RingHom.ker (Phi L w x hx))) := isLocalHom_mk _ (ker_ne_top L w x hx)

instance : ArtinSoluble.CA.IsCNL (GradedCompletionRing L w x hx) := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective

theorem charZeroB : CharZero (GradedCompletionRing L w x hx) := by
  have : CharZero (PowerSeries (PowerSeries L.R)) :=
    RingHom.charZero ((PowerSeries.constantCoeff (R := L.R)).comp (PowerSeries.constantCoeff (R := PowerSeries L.R)))
  exact RingHom.charZero (RingHom.kerLift (Phi L w x hx))

def toB : L.R →+* GradedCompletionRing L w x hx :=
  (Ideal.Quotient.mk _).comp ((C (σ := κ)).comp (PowerSeries.C (R := L.R)))

theorem isUnit_of_toB {a : L.R} (h : IsUnit (toB L w x hx a)) : IsUnit a := by
  have := isLocalHom_quotient_ker_phi L w x hx
  have h1 := IsLocalHom.map_nonunit (f := Ideal.Quotient.mk (RingHom.ker (Phi L w x hx))) _ h
  simp only [RingHom.comp_apply] at h1
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_C, PowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.constantCoeff_C] at h1
  exact h1

theorem toB_sub_mem (b : GradedCompletionRing L w x hx) : ∃ a : L.R, b - toB L w x hx a ∈ maximalIdeal (GradedCompletionRing L w x hx) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨PowerSeries.constantCoeff (constantCoeff y), ?_⟩
  have hy : y - C (PowerSeries.C (PowerSeries.constantCoeff (constantCoeff y))) ∈ maximalIdeal (MvPowerSeries κ (PowerSeries L.R)) := by
    refine mem_max_of_const _ ?_
    rw [map_sub, constantCoeff_C, mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, map_sub,
      PowerSeries.constantCoeff_C, sub_self]
    exact not_isUnit_zero
  have := isLocalHom_quotient_ker_phi L w x hx
  rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
  intro hu
  exact hy (IsLocalHom.map_nonunit (f := Ideal.Quotient.mk (RingHom.ker (Phi L w x hx))) _ (by rw [map_sub]; simpa [toB] using hu))

instance isLocalHom_toB : IsLocalHom (toB L w x hx) := ⟨fun _ h => isUnit_of_toB L w x hx h⟩

theorem algebraMap_B (a : IntegerSubring₂ E) : algebraMap (IntegerSubring₂ E) (GradedCompletionRing L w x hx) a = toB L w x hx (algebraMap (IntegerSubring₂ E) L.R a) := by
  rw [← Ideal.Quotient.mk_algebraMap, MvPowerSeries.algebraMap_apply]
  simp only [toB, RingHom.comp_apply]
  congr 2
  exact MvPowerSeries.algebraMap_apply

theorem finiteRes : Finite (ResidueField (GradedCompletionRing L w x hx)) := by
  refine Finite.of_surjective (ResidueField.map (toB L w x hx)) fun z => ?_
  obtain ⟨b, rfl⟩ := residue_surjective z
  obtain ⟨a, ha⟩ := toB_sub_mem L w x hx b
  refine ⟨residue _ a, ?_⟩
  rw [ResidueField.map_residue, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact ha

abbrev GradedCompletionDom : Dom E where
  R := GradedCompletionRing L w x hx
  char := charZeroB L w x hx
  loc := ⟨fun a h => by
    rw [algebraMap_B] at h
    exact IsLocalHom.map_nonunit (f := algebraMap (IntegerSubring₂ E) L.R) _ (isUnit_of_toB L w x hx h)⟩
  fin := finiteRes L w x hx
  fd := L.fd

def iB : L →ₐ[IntegerSubring₂ E] GradedCompletionDom L w x hx where
  toRingHom := toB L w x hx
  commutes' a := (algebraMap_B L w x hx a).symm

instance : IsLocalHom (iB L w x hx) := ⟨fun a h => isUnit_of_toB L w x hx (by change IsUnit (toB L w x hx a) at h; exact h)⟩

end Build

section Family
variable [FiniteDimensional ℚ_[p] E] (L : Dom E) {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ} {ι : Type}
  (v : ι → ArtinAllFields.EF.RankInduction₂.WildPrime F) (h : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E)))

abbrev ιL : PowerSeries (IntegerSubring₂ E) →+* PowerSeries L.R := PowerSeries.map (algebraMap (IntegerSubring₂ E) L.R)

instance isLocalHom_ιL : IsLocalHom (ιL L) := ⟨fun y hy => by
  rw [PowerSeries.isUnit_iff_constantCoeff] at hy ⊢
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy
  exact IsLocalHom.map_nonunit (f := algebraMap (IntegerSubring₂ E) L.R) _ hy⟩

def DistanceEntryIdeal (d : ℕ) : Ideal (PowerSeries (IntegerSubring₂ E)) :=
  Ideal.span {y | ∃ (a : ι) (g : Dec (v a).1) (i k : Fin (n + 1)), Nat.dist i k = d ∧ h a g i k = y}

open Classical in
def gens (d : Fin (n + 1)) : Finset (PowerSeries (IntegerSubring₂ E)) :=
  if d.1 = 0 then ∅ else (IsNoetherian.noetherian (DistanceEntryIdeal v h d.1)).choose

theorem span_gens (d : Fin (n + 1)) (hd : d.1 ≠ 0) : Ideal.span (gens v h d : Set (PowerSeries (IntegerSubring₂ E))) = DistanceEntryIdeal v h d.1 := by
  classical
  simp only [gens, if_neg hd]
  exact (IsNoetherian.noetherian (DistanceEntryIdeal v h d.1)).choose_spec

theorem gens_sub (d : Fin (n + 1)) {y : PowerSeries (IntegerSubring₂ E)} (hy : y ∈ gens v h d) : y ∈ DistanceEntryIdeal v h d.1 := by
  by_cases hd : d.1 = 0
  · classical
    simp [gens, hd] at hy
  · rw [← span_gens v h d hd]; exact Ideal.subset_span hy

abbrev Kap := Σ d : Fin (n + 1), (gens v h d)

def wt : Kap v h → ℕ := fun j => j.1.1
def xg : Kap v h → PowerSeries (IntegerSubring₂ E) := fun j => j.2.1

theorem Jd_le_maximalIdeal (hh : ∀ a, IsLift (h a)) (d : ℕ) (hd : d ≠ 0) : DistanceEntryIdeal v h d ≤ maximalIdeal (PowerSeries (IntegerSubring₂ E)) := by
  refine Ideal.span_le.2 fun y ⟨a, g, i, k, hik, hy⟩ => ?_
  have hne : i ≠ k := fun e => hd (by rw [← hik, e, Nat.dist_self])
  have := (hh a).res g i k
  rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, hy] at this
  exact (mem_maximalIdeal _).2 this

theorem xg_mem_maximalIdeal (hh : ∀ a, IsLift (h a)) (j : Kap v h) : ιL L (xg v h j) ∈ maximalIdeal (PowerSeries L.R) := by
  have hd : j.1.1 ≠ 0 := by
    intro e; classical
    have := j.2.2; simp [gens, e] at this
  have hm : xg v h j ∈ maximalIdeal _ := Jd_le_maximalIdeal v h hh _ hd (gens_sub v h j.1 j.2.2)
  rw [mem_maximalIdeal, mem_nonunits_iff] at hm ⊢
  exact fun hu => hm (IsLocalHom.map_nonunit (f := ιL L) _ hu)

end Family

section Rho
variable [FiniteDimensional ℚ_[p] E] (L : Dom E) {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ} {ι : Type}
  (v : ι → ArtinAllFields.EF.RankInduction₂.WildPrime F) (h : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E))) (hh : ∀ a, IsLift (h a))

abbrev xQ : Kap v h → PowerSeries L.R := fun j => ιL L (xg v h j)

def elt (d : Fin (n + 1)) (f : PowerSeries (IntegerSubring₂ E) → PowerSeries (IntegerSubring₂ E)) : GradedCompletionRing L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh) :=
  Ideal.Quotient.mk _ (∑ y ∈ (gens v h d).attach, C (ιL L (f y)) * X (⟨d, y⟩ : Kap v h))

abbrev PhiKerLift := RingHom.kerLift (Phi L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh))

theorem phiKerLift_mk (y : MvPowerSeries (Kap v h) (PowerSeries L.R)) :
    PhiKerLift L v h hh (Ideal.Quotient.mk _ y) = Phi L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh) y := RingHom.kerLift_mk _ _

theorem phiKerLift_elt_eq_monomial (d : Fin (n + 1)) (f : PowerSeries (IntegerSubring₂ E) → PowerSeries (IntegerSubring₂ E)) :
    PhiKerLift L v h hh (elt L v h hh d f) = PowerSeries.monomial d.1 (ιL L (∑ y ∈ gens v h d, f y * y)) := by
  rw [elt, phiKerLift_mk, map_sum, map_sum, map_sum, ← Finset.sum_attach (gens v h d)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Phi_C, Phi_X, map_mul]
  ext m : 1
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]
  by_cases hm : m = d.1 <;> simp [hm, wt, xQ, xg]

theorem dist_lt (i k : Fin (n + 1)) : Nat.dist i k < n + 1 := by
  have := i.isLt; have := k.isLt; simp only [Nat.dist]; omega

theorem mem_span_entry (a : ι) (g : Dec (v a).1) (i k : Fin (n + 1)) (hik : i ≠ k) :
    h a g i k ∈ Submodule.span (PowerSeries (IntegerSubring₂ E)) (gens v h ⟨Nat.dist i k, dist_lt i k⟩ : Set (PowerSeries (IntegerSubring₂ E))) := by
  have hd : Nat.dist i k ≠ 0 := by
    intro e; apply hik; have := i.isLt; have := k.isLt; simp only [Nat.dist] at e; omega
  have := span_gens v h ⟨Nat.dist i k, dist_lt i k⟩ hd
  rw [Ideal.span] at this
  rw [this]
  exact Ideal.subset_span ⟨a, g, i, k, rfl, rfl⟩

open Classical in
def rho (a : ι) (g : Dec (v a).1) : Mat n (GradedCompletionRing L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)) := Matrix.of fun i k =>
  if hik : i = k then Ideal.Quotient.mk _ (C (ιL L (h a g i k)))
  else elt L v h hh ⟨Nat.dist i k, dist_lt i k⟩ (Submodule.mem_span_finset.1 (mem_span_entry v h a g i k hik)).choose

theorem phiKerLift_rho (a : ι) (g : Dec (v a).1) (i k : Fin (n + 1)) :
    PhiKerLift L v h hh (rho L v h hh a g i k) = PowerSeries.monomial (Nat.dist i k) (ιL L (h a g i k)) := by
  by_cases hik : i = k
  · subst hik
    rw [rho, Matrix.of_apply, dif_pos rfl, phiKerLift_mk, Phi_C, Nat.dist_self, PowerSeries.monomial_zero_eq_C_apply]
  · simp only [rho, Matrix.of_apply, dif_neg hik, phiKerLift_elt_eq_monomial]
    obtain ⟨-, e⟩ := (Submodule.mem_span_finset.1 (mem_span_entry v h a g i k hik)).choose_spec
    simp only [smul_eq_mul] at e
    rw [e]

theorem phiKerLift_inj : Function.Injective (PhiKerLift L v h hh) := RingHom.kerLift_injective _

end Rho

section Props
variable [FiniteDimensional ℚ_[p] E] (L : Dom E) {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ} {ι : Type}
  (v : ι → ArtinAllFields.EF.RankInduction₂.WildPrime F) (h : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E))) (hh : ∀ a, IsLift (h a))

def powerSeriesToGradedCompletion : PowerSeries (IntegerSubring₂ E) →+* GradedCompletionRing L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh) :=
  (Ideal.Quotient.mk _).comp ((C (σ := Kap v h)).comp (ιL L))

theorem isUnit_of_powerSeriesToGradedCompletion {y : PowerSeries (IntegerSubring₂ E)} (hu : IsUnit (powerSeriesToGradedCompletion L v h hh y)) : IsUnit y := by
  have := isLocalHom_quotient_ker_phi L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)
  have h1 := IsLocalHom.map_nonunit (f := Ideal.Quotient.mk (RingHom.ker (Phi L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)))) _ hu
  simp only [RingHom.comp_apply] at h1
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_C] at h1
  exact IsLocalHom.map_nonunit (f := ιL L) _ h1

theorem rho_diag (a : ι) (g : Dec (v a).1) (i : Fin (n + 1)) : rho L v h hh a g i i = powerSeriesToGradedCompletion L v h hh (h a g i i) := by
  rw [rho, Matrix.of_apply, dif_pos rfl]; rfl

theorem phiKerLift_powerSeriesToGradedCompletion (y : PowerSeries (IntegerSubring₂ E)) : PhiKerLift L v h hh (powerSeriesToGradedCompletion L v h hh y) = PowerSeries.C (ιL L y) := by
  simp only [powerSeriesToGradedCompletion, RingHom.comp_apply, phiKerLift_mk, Phi_C]

theorem tri_dist (ht : ∀ a, IsTri (h a)) (a : ι) (g g' : Dec (v a).1) (i j k : Fin (n + 1))
    (hne : h a g i j * h a g' j k ≠ 0) : Nat.dist i j + Nat.dist j k = Nat.dist i k := by
  have h1 : ¬ Out (up (v a).1) i j := fun o => hne (by rw [(ht a).tri g i j o, zero_mul])
  have h2 : ¬ Out (up (v a).1) j k := fun o => hne (by rw [(ht a).tri g' j k o, mul_zero])
  have := i.isLt; have := j.isLt; have := k.isLt
  rcases Bool.eq_false_or_eq_true (up (v a).1) with hu | hu <;>
    simp only [Out, hu, if_true, if_false, Bool.false_eq_true, not_lt, reduceIte] at h1 h2 <;>
    rw [Fin.le_iff_val_le_val] at h1 h2 <;> simp only [Nat.dist] <;> omega

theorem rho_mul (ht : ∀ a, IsTri (h a)) (a : ι) (g g' : Dec (v a).1) :
    rho L v h hh a (g * g') = rho L v h hh a g * rho L v h hh a g' := by
  ext i k
  apply phiKerLift_inj L v h hh
  rw [phiKerLift_rho, Matrix.mul_apply, map_sum, (hh a).mul, Matrix.mul_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul (PhiKerLift L v h hh), phiKerLift_rho, phiKerLift_rho, PowerSeries.monomial_mul_monomial]
  simp only [map_mul]
  by_cases hz : h a g i j * h a g' j k = 0
  · have : ιL L (h a g i j) * ιL L (h a g' j k) = 0 := by rw [← map_mul, hz, map_zero]
    rw [this, map_zero, map_zero]
  · rw [tri_dist v h ht a g g' i j k hz]

theorem rho_res (a : ι) (g : Dec (v a).1) : IsResiduallyTrivial (rho L v h hh a g) := by
  intro i k
  by_cases hik : i = k
  · subst hik
    rw [Matrix.sub_apply, Matrix.one_apply_eq, rho_diag, ← map_one (powerSeriesToGradedCompletion L v h hh), ← map_sub]
    intro hu
    have := (hh a).res g i i
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    exact this (isUnit_of_powerSeriesToGradedCompletion L v h hh hu)
  · rw [Matrix.sub_apply, Matrix.one_apply_ne hik, sub_zero]
    simp only [rho, Matrix.of_apply, dif_neg hik, elt]
    intro hu
    have := isLocalHom_quotient_ker_phi L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)
    have h1 := IsLocalHom.map_nonunit (f := Ideal.Quotient.mk (RingHom.ker (Phi L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)))) _ hu
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sum] at h1
    simp only [map_mul, constantCoeff_C, constantCoeff_X, mul_zero, Finset.sum_const_zero] at h1
    exact not_isUnit_zero h1

theorem rho_tri (ht : ∀ a, IsTri (h a)) (a : ι) : IsTri (rho L v h hh a) where
  tri g i k o := by
    apply phiKerLift_inj L v h hh
    rw [phiKerLift_rho, (ht a).tri g i k o, map_zero, map_zero, map_zero]
  tors g hg i := by
    rw [rho_diag, (ht a).tors g hg i, map_one]

end Props

section Cont
variable [FiniteDimensional ℚ_[p] E] (L : Dom E) {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ} {ι : Type}
  (v : ι → ArtinAllFields.EF.RankInduction₂.WildPrime F) (h : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E))) (hh : ∀ a, IsLift (h a))

theorem map_pow_mem {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    {m : ℕ} {y : R} (hy : y ∈ maximalIdeal R ^ m) : f y ∈ maximalIdeal S ^ m := by
  have h1 : Ideal.map f (maximalIdeal R ^ m) ≤ maximalIdeal S ^ m := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le f) m
  exact h1 (Ideal.mem_map_of_mem f hy)

theorem entry_mem {R : Type} [CommRing R] {I : Ideal R} {N : Submodule R (Mat n R)} {M : Mat n R} (hM : M ∈ I • N)
    (i k : Fin (n + 1)) : M i k ∈ I := by
  refine Submodule.smul_induction_on hM (fun r hr y _ => ?_) (fun x y hx hy => ?_)
  · rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
  · rw [Matrix.add_apply]; exact Ideal.add_mem _ hx hy

theorem mem_smul_top {R : Type} [CommRing R] {J : Ideal R} {M : Mat n R} (hM : ∀ i k, M i k ∈ J) :
    M ∈ J • (⊤ : Submodule R (Mat n R)) := by
  classical
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
  have : Matrix.single i k (M i k) = M i k • Matrix.single i k (1 : R) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]; exact Submodule.smul_mem_smul (hM i k) Submodule.mem_top

instance isLocalHom_powerSeriesToGradedCompletion : IsLocalHom (powerSeriesToGradedCompletion L v h hh) := ⟨fun _ hu => isUnit_of_powerSeriesToGradedCompletion L v h hh hu⟩

theorem elt_mem_maximalIdeal_pow (d : Fin (n + 1)) (f : PowerSeries (IntegerSubring₂ E) → PowerSeries (IntegerSubring₂ E)) {m : ℕ}
    (hf : ∀ y, f y ∈ maximalIdeal (PowerSeries (IntegerSubring₂ E)) ^ m) : elt L v h hh d f ∈ maximalIdeal _ ^ m := by
  rw [elt, map_sum]
  refine Ideal.sum_mem _ fun y _ => ?_
  rw [map_mul]
  refine Ideal.mul_mem_right _ _ ?_
  exact map_pow_mem (powerSeriesToGradedCompletion L v h hh) (hf y)

theorem rho_cont (a : ι) : IsCont (GradedCompletionRing L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)) (rho L v h hh a) := by
  classical
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun m t => ?_⟩
  obtain ⟨N, -, -, c⟩ := (hh a).cont
  choose K hK using fun d : Fin (n + 1) => Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal (PowerSeries (IntegerSubring₂ E))) (DistanceEntryIdeal v h d.1)
  let K' := Finset.univ.sup K
  filter_upwards [c (m + K') t] with t' ht'
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at ht' ⊢
  refine mem_smul_top fun i k => ?_
  have hd := entry_mem ht' i k
  rw [Matrix.sub_apply] at hd ⊢
  by_cases hik : i = k
  · subst hik
    rw [rho_diag, rho_diag, ← map_sub]
    exact map_pow_mem (powerSeriesToGradedCompletion L v h hh) (Ideal.pow_le_pow_right (Nat.le_add_right m K') hd)
  · set d : Fin (n + 1) := ⟨Nat.dist i k, dist_lt i k⟩ with hdd
    have hJ : h a t' i k - h a t i k ∈ DistanceEntryIdeal v h d.1 := Ideal.sub_mem _ (Ideal.subset_span ⟨a, t', i, k, rfl, rfl⟩)
      (Ideal.subset_span ⟨a, t, i, k, rfl, rfl⟩)
    have hKd : K d ≤ K' := Finset.le_sup (Finset.mem_univ d)
    have hAR : h a t' i k - h a t i k ∈ maximalIdeal (PowerSeries (IntegerSubring₂ E)) ^ m • DistanceEntryIdeal v h d.1 := by
      have h1 : h a t' i k - h a t i k ∈ maximalIdeal (PowerSeries (IntegerSubring₂ E)) ^ (m + K') • (⊤ : Submodule _ _) ⊓ DistanceEntryIdeal v h d.1 :=
        ⟨by rw [Ideal.smul_top_eq_map]; simpa using hd, hJ⟩
      rw [hK d (m + K') (by omega)] at h1
      refine Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) inf_le_right h1
    have hd0 : d.1 ≠ 0 := by
      intro e; apply hik; have := i.isLt; have := k.isLt; simp only [hdd, Nat.dist] at e; omega
    rw [← span_gens v h d hd0, Ideal.span, ← Subtype.range_coe (s := (gens v h d : Set (PowerSeries (IntegerSubring₂ E)))),
      Submodule.mem_ideal_smul_span_iff_exists_sum] at hAR
    obtain ⟨co, hco, hsum⟩ := hAR
    let f : PowerSeries (IntegerSubring₂ E) → PowerSeries (IntegerSubring₂ E) := fun y => if hy : y ∈ gens v h d then co ⟨y, hy⟩ else 0
    have hf : ∀ y, f y ∈ maximalIdeal (PowerSeries (IntegerSubring₂ E)) ^ m := fun y => by
      by_cases hy : y ∈ gens v h d
      · simp only [f, dif_pos hy]; exact hco _
      · simp only [f, dif_neg hy]; exact zero_mem _
    have e : rho L v h hh a t' i k - rho L v h hh a t i k = elt L v h hh d f := by
      apply phiKerLift_inj L v h hh
      rw [map_sub, phiKerLift_rho, phiKerLift_rho, phiKerLift_elt_eq_monomial, ← map_sub, ← map_sub, ← hsum,
        Finsupp.sum_fintype co (fun i c => c • (i : PowerSeries (IntegerSubring₂ E))) (fun _ => zero_smul _ _)]
      congr 2
      rw [← Finset.sum_coe_sort (gens v h d)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [f, smul_eq_mul]
      rw [dif_pos (show (y : PowerSeries (IntegerSubring₂ E)) ∈ gens v h d from y.2)]
    rw [e]
    exact elt_mem_maximalIdeal_pow L v h hh d f hf

end Cont

section Point
variable [FiniteDimensional ℚ_[p] E] (L : Dom E) {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ} {ι : Type}
  (v : ι → ArtinAllFields.EF.RankInduction₂.WildPrime F) (h : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E))) (hh : ∀ a, IsLift (h a))

theorem mem_integers_iff_norm_le_one₂₉ {E' : PField p} {x : PadicAlgCl p} : x ∈ IntegerSubring₂ E' ↔ x ∈ E' ∧ ‖x‖ ≤ 1 := Iff.rfl

theorem eval_dvd_pow_of_mem_entryIdeal (r : ∀ a, Dec (v a).1 → Mat n (IntegerSubring₂ E)) (hr : ∀ a, IsLift (r a))
    (e : PowerSeries (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] IntegerSubring₂ E) (lam : IntegerSubring₂ E)
    (hend : ∀ a g i k, e (h a g i k) = lam ^ Nat.dist i k * r a g i k) (d : ℕ) (hd : d ≠ 0)
    {y : PowerSeries (IntegerSubring₂ E)} (hy : y ∈ DistanceEntryIdeal v h d) : ∃ z ∈ maximalIdeal (IntegerSubring₂ E), e y = lam ^ d * z := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, g, i, k, hik, rfl⟩ := hy
    have hne : i ≠ k := fun e' => hd (by rw [← hik, e', Nat.dist_self])
    refine ⟨r a g i k, ?_, by rw [hend, hik]⟩
    have := (hr a).res g i k
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at this
    exact (mem_maximalIdeal _).2 this
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨z₁, m₁, e₁⟩ := h₁; obtain ⟨z₂, m₂, e₂⟩ := h₂
    exact ⟨z₁ + z₂, add_mem m₁ m₂, by rw [map_add, e₁, e₂, mul_add]⟩
  | smul c y _ h₁ =>
    obtain ⟨z, m, e'⟩ := h₁
    exact ⟨e c * z, Ideal.mul_mem_left _ _ m, by rw [smul_eq_mul, map_mul, e', mul_left_comm]⟩

end Point

section Point2
variable [FiniteDimensional ℚ_[p] E] (L : Dom E) {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ} {ι : Type}
  (v : ι → ArtinAllFields.EF.RankInduction₂.WildPrime F) (h : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E))) (hh : ∀ a, IsLift (h a))

theorem kap_ne_zero (j : Kap v h) : wt v h j ≠ 0 := by
  intro e; classical
  have := j.2.2; simp [gens, show j.1.1 = 0 from e] at this

theorem isLocalHom_evA {κ : Type} [Fintype κ] (w : κ → ℕ) (x : κ → PowerSeries L.R) (hx : ∀ j, x j ∈ maximalIdeal (PowerSeries L.R)) :
    IsLocalHom (evA L x hx) :=
  haveI := isLocalHom_algebraMap_self (PowerSeries L.R)
  (exists_ev (Q := PowerSeries L.R) (B := PowerSeries L.R) x hx).choose_spec.1

theorem coeff_Phi {κ : Type} [Fintype κ] (w : κ → ℕ) (x : κ → PowerSeries L.R) (hx : ∀ j, x j ∈ maximalIdeal (PowerSeries L.R))
    (m : ℕ) (G : MvPowerSeries κ (PowerSeries L.R)) :
    PowerSeries.coeff m (Phi L w x hx G) = evA L x hx (weightedHomogeneousComponent w m G) := by
  simp only [Phi, RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map, coeff_theta]; rfl

theorem exists_point (ht : ∀ a, IsTri (h a)) (r : ∀ a, Dec (v a).1 → Mat n (IntegerSubring₂ E)) (hr : ∀ a, IsLift (r a))
    (e : PowerSeries (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] IntegerSubring₂ E) [he : IsLocalHom e] (lam : IntegerSubring₂ E) (hlam : lam ≠ 0)
    (hend : ∀ a g i k, e (h a g i k) = lam ^ Nat.dist i k * r a g i k) (l : L.Pt) :
    ∃ b : (GradedCompletionDom L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)).Pt, (∀ y, b.f (iB L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh) y) = l.f y) ∧
      ∀ a g, (rho L v h hh a g).map b.f = (r a g).map Subtype.val := by
  classical
  obtain ⟨E', hle, hfd, hE'⟩ := Dom.Pt.finite l
  have := hfd
  let incl : IntegerSubring₂ E →+* IntegerSubring₂ E' :=
    (IntegerSubring₂ E).subtype.codRestrict (IntegerSubring₂ E') fun a => (mem_integers_iff_norm_le_one₂₉ (E' := E')).2 ⟨hle ((mem_integers_iff_norm_le_one₂₉ (E' := E)).1 a.2).1, ((mem_integers_iff_norm_le_one₂₉ (E' := E)).1 a.2).2⟩
  have incl_val (a : IntegerSubring₂ E) : ((incl a : IntegerSubring₂ E') : PadicAlgCl p) = a := rfl
  have incl_inj : Function.Injective incl := fun a b hab => Subtype.ext (by simpa [incl_val] using congrArg Subtype.val hab)
  have incl_loc : IsLocalHom incl := ⟨fun a ha => by
    by_contra hna
    exact (IntegerSubring₂.not_isUnit (E := E')).2 (by rw [incl_val]; exact (IntegerSubring₂.not_isUnit (E := E)).1 hna) ha⟩
  let lf : L.R →+* IntegerSubring₂ E' := l.f.codRestrict (IntegerSubring₂ E') fun a => (mem_integers_iff_norm_le_one₂₉ (E' := E')).2 ⟨hE' a, l.le a⟩
  have lf_val (a : L.R) : ((lf a : IntegerSubring₂ E') : PadicAlgCl p) = l.f a := rfl
  letI : Algebra L.R (IntegerSubring₂ E') := lf.toAlgebra
  have lf_loc : IsLocalHom (algebraMap L.R (IntegerSubring₂ E')) := ⟨fun a ha => by
    by_contra hna
    exact (IntegerSubring₂.not_isUnit (E := E')).2 (by rw [RingHom.algebraMap_toAlgebra, lf_val]; exact l.lt a hna) ha⟩
  have hX : ¬ IsUnit (PowerSeries.X : PowerSeries (IntegerSubring₂ E)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]; exact not_isUnit_zero
  have hτ : incl (e PowerSeries.X) ∈ maximalIdeal (IntegerSubring₂ E') := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hX (IsLocalHom.map_nonunit (f := e) _ (IsLocalHom.map_nonunit (f := incl) _ hu))
  obtain ⟨φ, hφl, hφX⟩ := exists_ev (Q := L.R) (B := IntegerSubring₂ E') (κ := Unit) (fun _ => incl (e PowerSeries.X)) (fun _ => hτ)
  have φC (b : L.R) : φ (PowerSeries.C b) = lf b := by
    have := φ.commutes b
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  letI : Algebra (IntegerSubring₂ E) (IntegerSubring₂ E') := incl.toAlgebra
  have keyφ : ∀ y, φ (ιL L y) = incl (e y) := by
    let f1 : PowerSeries (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] IntegerSubring₂ E' :=
      { (φ.toRingHom.comp (ιL L)) with
        commutes' := fun a => by
          show φ (ιL L (algebraMap (IntegerSubring₂ E) (PowerSeries (IntegerSubring₂ E)) a)) = incl a
          rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
          have e1 : ιL L (PowerSeries.C a) = PowerSeries.C (algebraMap (IntegerSubring₂ E) L.R a) := PowerSeries.map_C _ _
          erw [e1, φC]
          exact Subtype.ext (by rw [lf_val, incl_val]; exact l.lin a) }
    let f2 : PowerSeries (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] IntegerSubring₂ E' :=
      { (incl.comp e.toRingHom) with
        commutes' := fun a => by
          show incl (e (algebraMap (IntegerSubring₂ E) (PowerSeries (IntegerSubring₂ E)) a)) = incl a
          rw [e.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
    have : IsLocalHom f2 := ⟨fun y hy => IsLocalHom.map_nonunit (f := e) _ (IsLocalHom.map_nonunit (f := incl) _ hy)⟩
    have := ev_ext (Q := IntegerSubring₂ E) (B := IntegerSubring₂ E') (κ := Unit) f2 f1 fun _ => by
      show incl (e PowerSeries.X) = φ (ιL L PowerSeries.X)
      rw [PowerSeries.map_X]; exact (hφX ()).symm
    intro y
    exact (congrArg (fun f => f y) this).symm
  have hz : ∀ j : Kap v h, ∃ z ∈ maximalIdeal (IntegerSubring₂ E), e (xg v h j) = lam ^ wt v h j * z := fun j =>
    eval_dvd_pow_of_mem_entryIdeal v h r hr e lam hend (wt v h j) (kap_ne_zero v h j) (gens_sub v h j.1 j.2.2)
  choose z hzm hze using hz
  let ζ : Kap v h → IntegerSubring₂ E' := fun j => incl (z j)
  have hζ : ∀ j, ζ j ∈ maximalIdeal (IntegerSubring₂ E') := fun j => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => (mem_maximalIdeal _).1 (hzm j) (IsLocalHom.map_nonunit (f := incl) _ hu)
  letI : Algebra (PowerSeries L.R) (IntegerSubring₂ E') := φ.toRingHom.toAlgebra
  have alg_eq (q : PowerSeries L.R) : algebraMap (PowerSeries L.R) (IntegerSubring₂ E') q = φ q := rfl
  have : IsLocalHom (algebraMap (PowerSeries L.R) (IntegerSubring₂ E')) := ⟨fun y hy => hφl.map_nonunit y hy⟩
  obtain ⟨EV, -, hEVX⟩ := exists_ev (Q := PowerSeries L.R) (B := IntegerSubring₂ E') (κ := Kap v h) ζ hζ
  have EV_C (q : PowerSeries L.R) : EV (C q) = φ q := by
    have := EV.commutes q
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  have φlam : φ (ιL L (PowerSeries.C lam)) = incl lam := by
    rw [keyφ]; congr 1
    have := e.commutes lam
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  have hc : algebraMap (PowerSeries L.R) (IntegerSubring₂ E') (ιL L (PowerSeries.C lam)) ≠ 0 := by
    rw [alg_eq, φlam, ← map_zero incl]; exact fun e' => hlam (incl_inj e')
  have hxζ : ∀ j, algebraMap (PowerSeries L.R) (IntegerSubring₂ E') (ιL L (PowerSeries.C lam) ^ wt v h j) * ζ j =
      algebraMap (PowerSeries L.R) (IntegerSubring₂ E') (xQ L v h j) := fun j => by
    rw [alg_eq, alg_eq, map_pow, φlam, keyφ, hze, map_mul, map_pow]
  have := isLocalHom_evA L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)
  have kill : ∀ G ∈ RingHom.ker (Phi L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)), EV.toRingHom G = 0 := fun G hG =>
    ev_kill (wt v h) n (fun j => Nat.lt_succ_iff.1 j.1.2) (xQ L v h) (evA L (xQ L v h) (xg_mem_maximalIdeal L v h hh))
      (evA_X L _ _) EV ζ hζ hEVX (ιL L (PowerSeries.C lam)) hc hxζ G
      (fun m => by rw [← coeff_Phi L (wt v h), RingHom.mem_ker.1 hG, map_zero])
  let fB : GradedCompletionRing L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh) →+* PadicAlgCl p :=
    (IntegerSubring₂ E').subtype.comp (Ideal.Quotient.lift _ EV.toRingHom kill)
  have fB_mk (G : MvPowerSeries (Kap v h) (PowerSeries L.R)) : fB (Ideal.Quotient.mk _ G) = ((EV G : IntegerSubring₂ E') : PadicAlgCl p) := rfl
  have fB_toB (y : L.R) : fB (toB L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh) y) = l.f y := by
    show fB (Ideal.Quotient.mk _ (C (PowerSeries.C y))) = l.f y
    rw [fB_mk, EV_C]
    erw [φC]; exact lf_val y
  have lin : ∀ a : IntegerSubring₂ E, fB (algebraMap (IntegerSubring₂ E) (GradedCompletionDom L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)).R a) = a := fun a => by
    erw [algebraMap_B L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh) a, fB_toB]; exact l.lin a
  obtain ⟨b, hb⟩ := Dom.exists_pt (GradedCompletionDom L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh)) fB lin
  refine ⟨b, fun y => by rw [hb]; exact fB_toB y, fun a g => ?_⟩
  ext i k
  change b.f (rho L v h hh a g i k) = ((r a g i k : IntegerSubring₂ E) : PadicAlgCl p)
  rw [hb]
  by_cases hik : i = k
  · subst hik
    rw [rho_diag]
    show fB (Ideal.Quotient.mk _ (C (ιL L (h a g i i)))) = _
    rw [fB_mk, EV_C, keyφ, hend, Nat.dist_self, pow_zero, one_mul, incl_val]
  · simp only [rho, Matrix.of_apply, dif_neg hik, elt]
    obtain ⟨-, e0⟩ := (Submodule.mem_span_finset.1 (mem_span_entry v h a g i k hik)).choose_spec
    set f := (Submodule.mem_span_finset.1 (mem_span_entry v h a g i k hik)).choose
    set d : Fin (n + 1) := ⟨Nat.dist i k, dist_lt i k⟩
    have key : (∑ y ∈ (gens v h d).attach, e (f y) * z ⟨d, y⟩) = r a g i k := by
      apply mul_left_cancel₀ (pow_ne_zero d.1 hlam)
      rw [Finset.mul_sum]
      have e2 : ∀ y ∈ (gens v h d).attach, lam ^ d.1 * (e (f y) * z ⟨d, y⟩) = e (f y * y) := fun y _ => by
        have h5 := hze ⟨d, y⟩
        simp only [wt, xg] at h5
        rw [map_mul, mul_left_comm, ← h5]
      rw [Finset.sum_congr rfl e2, ← map_sum, Finset.sum_attach (gens v h d) (fun y => f y * y)]
      simp only [smul_eq_mul] at e0
      rw [e0, hend]
    have e3 : EV (∑ y ∈ (gens v h d).attach, C (ιL L (f y)) * X (⟨d, y⟩ : Kap v h)) =
        incl (∑ y ∈ (gens v h d).attach, e (f y) * z ⟨d, y⟩) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, map_mul, EV_C, hEVX, keyφ]
    rw [fB_mk, e3, incl_val, key]

end Point2

section Grade
variable {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ}

theorem grade (L : Dom E) {ι : Type} [Finite ι] (v : ι → ArtinAllFields.EF.RankInduction₂.WildPrime F)
    (r : Bool → ∀ a, Dec (v a).1 → Mat n (IntegerSubring₂ E)) (hr : ∀ t a, IsLift (r t a) ∧ IsTri (r t a))
    (e : Bool → (PowerSeries (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] IntegerSubring₂ E)) (he : ∀ t, IsLocalHom (e t))
    (h : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E))) (hh : ∀ a, IsLift (h a) ∧ IsTri (h a))
    (lam : Bool → IntegerSubring₂ E) (hlam : ∀ t, lam t ≠ 0)
    (hend : ∀ t a g i k, e t (h a g i k) = lam t ^ Nat.dist i k * r t a g i k) :
    ∃ (B : Dom E) (i : L →ₐ[IntegerSubring₂ E] B) (ρ : ∀ a, Dec (v a).1 → Mat n B), IsLocalHom i ∧ (∀ a, IsLift (ρ a) ∧ IsTri (ρ a)) ∧
      ∀ t (l : L.Pt), ∃ b : B.Pt, (∀ x, b.f (i x) = l.f x) ∧ ∀ a g, (ρ a g).map b.f = (r t a g).map Subtype.val := by
  have := L.fd
  have hh1 : ∀ a, IsLift (h a) := fun a => (hh a).1
  have ht : ∀ a, IsTri (h a) := fun a => (hh a).2
  refine ⟨GradedCompletionDom L (wt v h) (xQ L v h) (xg_mem_maximalIdeal L v h hh1), iB L _ _ _, rho L v h hh1, inferInstance,
    fun a => ⟨⟨rho_mul L v h hh1 ht a, rho_cont L v h hh1 a, rho_res L v h hh1 a⟩, rho_tri L v h hh1 ht a⟩, fun t l => ?_⟩
  have := he t
  exact exists_point L v h hh1 ht (r t) (fun a => (hr t a).1) (e t) (lam t) (hlam t) (hend t) l

end Grade

end ArtinAllFieldsProofs.WeightedGradedCompletion
