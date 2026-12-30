import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterPowerFamily.QuadraticFieldLogarithm

open Filter Topology
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal
open ArtinSoluble.L.Blk (weil mono recip deg weilToGalois onUnits_recip)
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
open ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [hp : Fact p.Prime] (C : Const p)

def rC : PadicAlgCl p := C.B.j C.B.root

theorem rC_sq : rC C ^ 2 = -(C.B.d₀ : PadicAlgCl p) := by
  rw [rC, ← map_pow, C.B.root_sq, map_neg, map_natCast]

theorem rt : IsInertSquareRoot (algebraMap (PadicAlgCl p) ℂ_[p] (rC C)) C.B.d₀ :=
  ⟨by rw [← map_pow, rC_sq, map_neg, map_natCast], C.B.inert, C.B.seven_le⟩

theorem algMap_coe (x : ℚ_[p]) :
    algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) x) = algebraMap ℚ_[p] ℂ_[p] x :=
  (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] x).symm

theorem rC_mem {E : PField p} (hE : UnramifiedQuadraticBase C ≤ E) : rC C ∈ E := hE (IntermediateField.mem_adjoin_simple_self _ _)

theorem mem_sub_of_fixed {y : PadicAlgCl p} (hy : ∀ g : PadicAbsoluteGaloisGroup₂ p, g (rC C) = rC C → g y = y) :
    algebraMap (PadicAlgCl p) ℂ_[p] y ∈ (rt C).sub := by
  have h : y ∈ UnramifiedQuadraticBase C := (InfiniteGalois.fixedField_fixingSubgroup (UnramifiedQuadraticBase C)).le
    fun g => hy g.1 (g.2 ⟨rC C, rC_mem C le_rfl⟩)
  have k : (UnramifiedQuadraticBase C).toSubalgebra ≤ (rt C).sub.comap (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]) := by
    rw [UnramifiedQuadraticBase, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _)]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (rt C).r_mem)
  exact k h

variable {C} (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]

open Classical in
variable (C) in
def nm (u : (𝒦 : Type)ˣ) : PadicAlgCl p :=
  mono (K := 𝒦) (fun σ => if ∀ x : 𝒦, ↑x = C.B.j C.B.root → σ x = x then 1 else 0) u

theorem normCharacter_ne_zero (u : (𝒦 : Type)ˣ) : nm C 𝒦 u ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ ((map_ne_zero_iff _ σ.toRingHom.injective).2 u.ne_zero)

theorem normCharacter_mul (u v : (𝒦 : Type)ˣ) : nm C 𝒦 (u * v) = nm C 𝒦 u * nm C 𝒦 v := by
  simp only [nm, mono, Units.val_mul, map_mul, mul_zpow, Finset.prod_mul_distrib]

theorem normCharacter_one : nm C 𝒦 1 = 1 := by simp [nm, mono]

theorem continuous_normCharacter₂ : Continuous (nm C 𝒦) :=
  continuous_finsetProd _ fun σ _ => (σ.toLinearMap.continuous_of_finiteDimensional.comp Units.continuous_val).zpow₀ _
    fun u => .inl ((map_ne_zero_iff _ σ.toRingHom.injective).2 u.ne_zero)

open Classical in
theorem galois_nm_eq_of_fixes_rC (u : (𝒦 : Type)ˣ) (g : PadicAbsoluteGaloisGroup₂ p) (hg : g (rC C) = rC C) : g (nm C 𝒦 u) = nm C 𝒦 u := by
  simp only [nm, mono, map_prod, map_zpow₀]
  refine Fintype.prod_equiv ⟨fun σ => g.toAlgHom.comp σ, fun σ => g.symm.toAlgHom.comp σ,
    fun σ => AlgHom.ext fun x => g.symm_apply_apply _, fun σ => AlgHom.ext fun x => g.apply_symm_apply _⟩ _ _ fun σ => ?_
  congr 1
  refine if_congr (forall₂_congr fun x e => ?_) rfl rfl
  change σ x = (x : PadicAlgCl p) ↔ g (σ x) = (x : PadicAlgCl p)
  have hx : g (x : PadicAlgCl p) = (x : PadicAlgCl p) := by rw [e]; exact hg
  exact ⟨fun h => by rw [h, hx], fun h => g.injective (h.trans hx.symm)⟩

variable (C) in
def nmC (u : (𝒦 : Type)ˣ) : ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p] (nm C 𝒦 u)

theorem nmC_ne (u : (𝒦 : Type)ˣ) : nmC C 𝒦 u ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap _ _).injective).2 (normCharacter_ne_zero 𝒦 u)

theorem exists_logarithm_exp_pow_eq (u : (𝒦 : Type)ˣ) : ∃ z, ∃ j : ℤ,
    NormedSpace.exp (pz (algebraMap _ _ (rC C)) z) ^ (p ^ 2 - 1) = (nmC C 𝒦 u * (p : ℂ_[p]) ^ j) ^ (p ^ 2 - 1) :=
  (rt C).exists_log' (mem_sub_of_fixed C (galois_nm_eq_of_fixes_rC 𝒦 u)) (nmC_ne 𝒦 u)

variable (C) in
def lg (u : (𝒦 : Type)ˣ) : ℤ_[p] × ℤ_[p] := (exists_logarithm_exp_pow_eq (C := C) 𝒦 u).choose

theorem lg_eq (u : (𝒦 : Type)ˣ) {l : ℂ_[p]} (hl : ‖l‖ ≤ (p : ℝ)⁻¹) (i : ℤ)
    (e : NormedSpace.exp l ^ (p ^ 2 - 1) = (nmC C 𝒦 u * (p : ℂ_[p]) ^ i) ^ (p ^ 2 - 1)) :
    l = pz (algebraMap _ _ (rC C)) (lg C 𝒦 u) :=
  (rt C).log_unique hl (nmC_ne 𝒦 u) e (exists_logarithm_exp_pow_eq (C := C) 𝒦 u).choose_spec.choose_spec

theorem scaledQuadraticElement_injective {z w : ℤ_[p] × ℤ_[p]} (h : pz (algebraMap _ _ (rC C)) z = pz (algebraMap _ _ (rC C)) w) : z = w := by
  have := (rt C).norm_scaledQuadraticElement_sub z w
  rw [h, sub_self, norm_zero, eq_comm, mul_eq_zero, dist_eq_zero] at this
  exact this.resolve_left (inv_ne_zero (one_pos.trans p_gt).ne')

theorem logarithmCharacter_mul (u v : (𝒦 : Type)ˣ) : lg C 𝒦 (u * v) = lg C 𝒦 u + lg C 𝒦 v := by
  obtain ⟨i, hi⟩ := (exists_logarithm_exp_pow_eq (C := C) 𝒦 u).choose_spec
  obtain ⟨j, hj⟩ := (exists_logarithm_exp_pow_eq (C := C) 𝒦 v).choose_spec
  refine (scaledQuadraticElement_injective (C := C) (lg_eq 𝒦 (u * v) ((rt C).norm_scaledQuadraticElement_le _) (i + j) ?_)).symm
  rw [scaledQuadraticElement_add, exp_add' C.B.seven_le ((rt C).norm_scaledQuadraticElement_le _) ((rt C).norm_scaledQuadraticElement_le _), mul_pow, lg, lg, hi, hj, ← mul_pow,
    nmC, nmC, nmC, normCharacter_mul, map_mul, zpow_add₀ (NeZero.ne _)]
  ring

theorem logarithmCharacter_tendsto_zero : Tendsto (lg C 𝒦) (𝓝 1) (𝓝 0) := by
  have t : Tendsto (nmC C 𝒦) (𝓝 1) (𝓝 1) :=
    ((continuous_algebraMap _ _).comp (continuous_normCharacter₂ 𝒦)).tendsto' 1 1 (by simp [normCharacter_one])
  rw [tendsto_iff_dist_tendsto_zero]
  have k : Tendsto (fun u => (p : ℝ) * ‖nmC C 𝒦 u ^ (p ^ 2 - 1) - 1‖) (𝓝 1) (𝓝 0) := by
    simpa using (((t.pow (p ^ 2 - 1)).sub_const 1).norm.const_mul (p : ℝ))
  refine k.congr' ?_
  filter_upwards [(t.sub_const 1).norm.eventually_lt_const (u := 1) (by simp)] with u hu
  have n1 : ‖nmC C 𝒦 u‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := nmC C 𝒦 u - 1) (y := 1) (by rw [norm_one]; exact hu.ne)
    rwa [sub_add_cancel, norm_one, max_eq_right hu.le] at this
  obtain ⟨z, e⟩ := (rt C).exists_log (pow_mem (mem_sub_of_fixed C (galois_nm_eq_of_fixes_rC 𝒦 u)) _)
    ((rt C).one_unit (mem_sub_of_fixed C (galois_nm_eq_of_fixes_rC 𝒦 u)) n1)
  obtain rfl : z = lg C 𝒦 u := scaledQuadraticElement_injective (C := C) (lg_eq 𝒦 u ((rt C).norm_scaledQuadraticElement_le _) 0 (by rw [zpow_zero, mul_one]; exact e))
  have d := (rt C).norm_exp_pow_sub (lg C 𝒦 u) 0
  rw [show pz _ (0 : ℤ_[p] × ℤ_[p]) = 0 by simp [pz, rho_apply], NormedSpace.exp_zero, one_pow, e] at d
  change (p : ℝ) * ‖nmC C 𝒦 u ^ (p ^ 2 - 1) - 1‖ = _
  rw [nmC, d, ← mul_assoc, mul_inv_cancel₀ (one_pos.trans p_gt).ne', one_mul]

variable (C) in
theorem exists_hom : ∃ φ : 𝒦.fixingSubgroup →ₜ* Multiplicative (ℤ_[p] × ℤ_[p]), ∀ (s : weil 𝒦) (l : ℂ_[p]),
    ‖l‖ ≤ ‖(p : ℂ_[p])‖ → NormedSpace.exp l ^ (p ^ 2 - 1) = (chi C s : ℂ_[p]) ^ (p ^ 2 - 1) →
      l = pz (algebraMap _ _ (rC C)) (φ (weilToGalois s)).toAdd := by
  have : TotallyDisconnectedSpace (Multiplicative (ℤ_[p] × ℤ_[p])) := inferInstanceAs (TotallyDisconnectedSpace (ℤ_[p] × ℤ_[p]))
  let f₀ : (𝒦 : Type)ˣ →* Multiplicative (ℤ_[p] × ℤ_[p]) :=
    .mk' (fun u => .ofAdd (lg C 𝒦 u)) fun u v => by rw [logarithmCharacter_mul, ofAdd_add]
  let f : (𝒦 : Type)ˣ →ₜ* Multiplicative (ℤ_[p] × ℤ_[p]) := ⟨f₀, continuous_of_continuousAt_one f₀ (by
    rw [ContinuousAt, map_one]; exact (logarithmCharacter_tendsto_zero (C := C) 𝒦))⟩
  obtain ⟨φ, hφ⟩ := ArtinSoluble.L.onUnits_surjective f
  refine ⟨φ, fun s l hl e => ?_⟩
  rw [← onUnits_recip φ s, hφ]
  refine lg_eq 𝒦 (recip s) (norm_p (p := p) ▸ hl) (-(deg s.1 / 2)) (e.trans ?_)
  congr 1
  change algebraMap (PadicAlgCl p) ℂ_[p] (nm C 𝒦 (recip s) * (p : PadicAlgCl p) ^ (-(deg s.1 / 2))) = _
  rw [map_mul, map_zpow₀, map_natCast, nmC]

end ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
