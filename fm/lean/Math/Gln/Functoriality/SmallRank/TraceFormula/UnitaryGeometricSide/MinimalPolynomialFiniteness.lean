import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CharacteristicPolynomial
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.ArchimedeanCharacter
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open Polynomial NumberField
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem fin_coef (hs : UnitaryBaseChange.SoftAt A) (K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hK : IsCompact K) (R : ℝ) :
    {a : E | algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a ∈ K ∧ ∀ i, ‖A.φ i a‖ ≤ R}.Finite := by
  haveI : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (UnitaryBaseChange.FiniteAdelicAlgebra E 𝔅) := ⟨rfl⟩
  let f : AutomorphicRepresentationsGL.FiniteAdeles₄ E → UnitaryBaseChange.FiniteAdelicAlgebra E 𝔅 := fun s => s ⊗ₜ[E] (1 : 𝔅)
  have hf : Continuous f := by
    have : f = fun s => s • (1 : UnitaryBaseChange.FiniteAdelicAlgebra E 𝔅) := funext fun s => by
      simp [f, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
    rw [this]; exact Continuous.smul continuous_id (continuous_const : Continuous fun _ : AutomorphicRepresentationsGL.FiniteAdeles₄ E => (1 : UnitaryBaseChange.FiniteAdelicAlgebra E 𝔅))
  have h := hs.2.2.2.2.2.2.2.2.2 (f '' K) R (hK.image hf)
  have := A.simple
  refine (h.preimage (f := algebraMap E 𝔅) (algebraMap E 𝔅).injective.injOn).subset ?_
  rintro a ⟨ha, hb⟩
  refine ⟨⟨_, ha, ?_⟩, fun i c c' => ?_⟩
  · simp only [f, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · rw [A.scal, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact hb i
    · simpa using (norm_nonneg _).trans (hb i)
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Polynomial NumberField
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem fin_deg_coef {K : Type*} [Field K] (d : ℕ) (F : ℕ → Set K) (hF : ∀ j, (F j).Finite) :
    {c : K[X] | c.natDegree ≤ d ∧ ∀ j ≤ d, c.coeff j ∈ F j}.Finite := by
  refine Set.Finite.of_finite_image (f := fun c : K[X] => fun j : Fin (d + 1) => c.coeff j)
    ((Set.Finite.pi (t := fun j : Fin (d + 1) => F j) fun j => hF j).subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact fun j _ => hc.2 j (Nat.lt_succ_iff.mp j.2)
  · intro c hc c' hc' e
    ext j
    by_cases hj : j ≤ d
    · exact congrFun e ⟨j, Nat.lt_succ_of_le hj⟩
    · push Not at hj
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hc.1 hj),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hc'.1 hj)]
theorem polyFin (hN : 0 < N) (hs : UnitaryBaseChange.SoftAt A) (Qf : Set (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (hQ : IsCompact Qf)
    (C : Set (A.I → Matrix (Fin N) (Fin N) ℂ)) (hC : IsCompact C) :
    {p : E[X] | ∃ γ : 𝔅ˣ, p = minpoly E γ.val ∧ UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N γ ∧ (∃ x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅, x⁻¹ * UnitaryBaseChange.rat γ * x ∈ Qf) ∧
      ∃ z ∈ C, ∀ i, (A.ψ i γ.val).charpoly = (z i).charpoly}.Finite := by
  haveI : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (UnitaryBaseChange.FiniteAdelicAlgebra E 𝔅) := ⟨rfl⟩
  have := hs.1
  let bE := Module.finBasis E 𝔅
  let bA := Algebra.TensorProduct.basis (AutomorphicRepresentationsGL.FiniteAdeles₄ E) bE
  choose bM hbM using fun i => exists_basis_lcp_archimedean_eq_map A hN i bE
  have cA : ∀ j, Continuous fun u : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 => (lcp bA u.val).coeff j := fun j =>
    (continuous_lcp_coeff bA (fun i => IsModuleTopology.continuous_of_linearMap (bA.coord i)) j).comp Units.continuous_val
  have cM : ∀ i j, Continuous fun M : Matrix (Fin N) (Fin N) ℂ => (lcp (bM i) M).coeff j := fun i j =>
    continuous_lcp_coeff (bM i) (fun k => LinearMap.continuous_of_finiteDimensional _) j
  have bnd : ∀ j, ∃ R, ∀ z ∈ C, ∀ i, ‖(lcp (bM i) (z i)).coeff j‖ ≤ R := fun j => by
    obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn
      (f := fun z : A.I → Matrix (Fin N) (Fin N) ℂ => fun i => (lcp (bM i) (z i)).coeff j)
      (continuous_pi fun i => (cM i j).comp (continuous_apply i)).continuousOn
    exact ⟨R, fun z hz i => (norm_le_pi_norm (fun i => (lcp (bM i) (z i)).coeff j) i).trans (hR z hz)⟩
  choose R hR using bnd
  let F : ℕ → Set E := fun j => {a | algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a ∈ (fun u : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 => (lcp bA u.val).coeff j) '' Qf ∧
    ∀ i, ‖A.φ i a‖ ≤ R j}
  have hF : ∀ j, (F j).Finite := fun j => fin_coef A hs _ (hQ.image (cA j)) (R j)
  have hP := fin_deg_coef (Module.finrank E 𝔅) F hF
  obtain ⟨i0, -⟩ := A.bij.2 (Classical.arbitrary (InfinitePlace E))
  have hP' : {c : E[X] | c.Monic ∧ c.natDegree ≤ Module.finrank E 𝔅 ∧ ∀ j ≤ Module.finrank E 𝔅, c.coeff j ∈ F j}.Finite :=
    hP.subset fun c h => h.2
  refine (hP'.biUnion (t := fun c => {q : E[X] | q.Monic ∧ q ∣ c}) fun c hc =>
    fin_monic_dvd (A.φ i0) hc.1.ne_zero).subset ?_
  rintro p ⟨γ, rfl, hreg, ⟨x, hx⟩, z, hz, hcp⟩
  have hsep : ∀ i, (A.ψ i γ.val).charpoly.Separable := fun i => by
    rw [charpoly_psi A hN i _ hreg.2]; exact hreg.1.map
  refine Set.mem_biUnion (x := lcp bE γ.val) ⟨leftMulCharpoly_monic bE _, ?_, fun j _ => ⟨⟨x⁻¹ * UnitaryBaseChange.rat γ * x, hx, ?_⟩, fun i => ?_⟩⟩
    ⟨minpoly.monic (Algebra.IsIntegral.isIntegral _), minpoly_dvd_leftMulCharpoly bE _⟩
  · rw [lcp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · have e1 : (x⁻¹ * UnitaryBaseChange.rat γ * x).val = x⁻¹.val * (1 ⊗ₜ[E] γ.val) * x.val := rfl
    simp only
    rw [e1, leftMulCharpoly_conj bA x, lcp_one_tmul, coeff_map]
  · obtain ⟨Q, hQu, hQ⟩ := conj_of_charpoly (z i) (A.ψ i γ.val) (by rw [← hcp]; exact hsep i) (hcp i).symm
    let u : GL (Fin N) ℂ := Matrix.GeneralLinearGroup.mk'' Q hQu
    have e2 : A.ψ i γ.val = (u⁻¹)⁻¹.val * z i * (u⁻¹).val := by
      rw [inv_inv, Matrix.coe_units_inv]
      show A.ψ i γ.val = Q * z i * Q⁻¹
      rw [← hQ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one]
    have := hR j z hz i
    rwa [← leftMulCharpoly_conj (bM i) u⁻¹, ← e2, hbM, coeff_map] at this
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N}
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
def sc (N : ℕ) : GL (Fin N) ℂ := Matrix.GeneralLinearGroup.scalar _ (Units.mk0 2 two_ne_zero)
theorem sc_val (k : ℤ) : ((sc N) ^ k).val = Matrix.scalar (Fin N) ((2 : ℂ) ^ k) := by
  have : (sc N) ^ k = Matrix.GeneralLinearGroup.scalar (Fin N) ((Units.mk0 (2 : ℂ) two_ne_zero) ^ k) :=
    (map_zpow _ _ _).symm
  rw [this]
  show Matrix.scalar (Fin N) ((Units.mk0 (2 : ℂ) two_ne_zero ^ k : ℂˣ) : ℂ) = _
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
theorem sc_comm (k : ℤ) (y : GL (Fin N) ℂ) : (sc N) ^ k * y = y * (sc N) ^ k :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, sc_val]; exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _))
theorem s0_inv (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_left hS.th.2.2
theorem th_sc (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (m : ℤ) : S.θ (fun _ => (sc N) ^ m) = fun _ => (sc N) ^ (-m) := by
  funext i; apply Units.ext
  rw [hS.θ, ← _root_.zpow_neg, sc_val]; simp [Matrix.scalar_apply, diagonal_conjTranspose]
theorem th_gl (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (c : 𝔅ˣ) :
    s₀ * S.θ (fun i => A.gl i c) * s₀⁻¹ = fun i => (A.gl i (star c))⁻¹ := by
  funext i
  refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
  have hs : (s₀ i).val = A.S i := hS.s i
  have hs' : (s₀⁻¹ i).val = A.S i := by rw [s0_inv hS, hs]
  have e : (A.gl i (star c)).val = A.S i * (A.gl i c).valᴴ * A.S i := A.adj i c.val
  have h1 : (A.gl i c).val * ((A.gl i c)⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [Pi.mul_apply, Pi.mul_apply, Units.val_mul, Units.val_mul, Units.val_mul, hS.θ, hs, hs', e, Units.val_one]
  calc A.S i * ((A.gl i c)⁻¹).valᴴ * A.S i * (A.S i * (A.gl i c).valᴴ * A.S i)
      = A.S i * (((A.gl i c).val * ((A.gl i c)⁻¹).val)ᴴ) * A.S i := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (A.S i) (A.S i), UnitaryBaseChange.Ct.signMatrix_mul_self₃, Matrix.one_mul]
    _ = 1 := by rw [h1, conjTranspose_one, Matrix.mul_one, UnitaryBaseChange.Ct.signMatrix_mul_self₃]
theorem thArch (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (c : 𝔅ˣ) (m : ℤ) :
    s₀ * S.θ (fun i => A.gl i c * (sc N) ^ m) * s₀⁻¹ = fun i => (A.gl i (star c) * (sc N) ^ m)⁻¹ := by
  have e : (fun i => A.gl i c * (sc N) ^ m) = (fun i => A.gl i c) * fun _ => (sc N) ^ m := rfl
  have e2 : s₀ * S.θ (fun _ => (sc N) ^ m) * s₀⁻¹ = fun _ => (sc N) ^ (-m) := by
    rw [th_sc hS]; funext i
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← sc_comm, mul_assoc, mul_inv_cancel, mul_one]
  calc s₀ * S.θ (fun i => A.gl i c * (sc N) ^ m) * s₀⁻¹
      = (s₀ * S.θ (fun i => A.gl i c) * s₀⁻¹) * (s₀ * S.θ (fun _ => (sc N) ^ m) * s₀⁻¹) := by
        rw [e, map_mul]; group
    _ = _ := by
        rw [th_gl hS, e2]; funext i
        simp only [Pi.mul_apply, _root_.zpow_neg]
        rw [← sc_comm, _root_.mul_inv_rev]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N}
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
theorem mul_zpow_central_rearrange {G : Type*} [Group G] (a b c z : G) (k m : ℤ) (hz : ∀ (j : ℤ) y, z ^ j * y = y * z ^ j) :
    a * z ^ m * (b * z ^ k) * (c * z ^ m) = a * b * c * z ^ (k + 2 * m) :=
  calc a * z ^ m * (b * z ^ k) * (c * z ^ m) = a * (z ^ m * b) * z ^ k * c * z ^ m := by group
    _ = a * (b * z ^ m) * z ^ k * c * z ^ m := by rw [hz m b]
    _ = a * b * (z ^ (m + k) * c) * z ^ m := by group
    _ = a * b * (c * z ^ (m + k)) * z ^ m := by rw [hz (m + k) c]
    _ = _ := by group
def gk (A : UnitaryBaseChange.Arc (E := E) 𝔅 N) (b : 𝔅ˣ) (k : ℤ) : A.ArchimedeanGLProduct := fun i => A.gl i b * (sc N) ^ k
theorem theta_mul_self_eq_gl_nrmT (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (b : 𝔅ˣ) (k : ℤ) :
    S.θ (s₀⁻¹ * gk A b k) * (s₀⁻¹ * gk A b k) = fun i => A.gl i (UnitaryBaseChange.twistedNorm₂ b) := by
  have hK : S.θ s₀⁻¹ = s₀⁻¹ := S.θK _ (S.K.inv_mem hS.th.2.1)
  have h := thArch hS b k
  rw [map_mul, hK]
  have e : s₀⁻¹ * S.θ (gk A b k) * s₀⁻¹ = fun i => (A.gl i (star b) * (sc N) ^ k)⁻¹ := by
    conv_lhs => rw [show s₀⁻¹ * S.θ (gk A b k) = s₀ * S.θ (gk A b k) from by rw [s0_inv hS]]
    exact h
  calc s₀⁻¹ * S.θ (gk A b k) * (s₀⁻¹ * gk A b k) = (s₀⁻¹ * S.θ (gk A b k) * s₀⁻¹) * gk A b k := by group
    _ = _ := by
      rw [e]; funext i
      simp only [Pi.mul_apply, gk, _root_.mul_inv_rev, UnitaryBaseChange.twistedNorm₂, map_mul, map_inv]
      rw [← _root_.zpow_neg, sc_comm (-k), ← sc_comm k (A.gl i b)]; group
theorem conjTranspose_inv_mul_eq_nrmT (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (b : 𝔅ˣ) (k : ℤ) (i : A.I) :
    (((s₀⁻¹ * gk A b k) i).valᴴ)⁻¹ * ((s₀⁻¹ * gk A b k) i).val = A.ψ i (UnitaryBaseChange.twistedNorm₂ b).val := by
  have := congrArg (fun y : A.ArchimedeanGLProduct => (y i).val) (theta_mul_self_eq_gl_nrmT hS b k)
  simp only [Pi.mul_apply, Units.val_mul, hS.θ, Matrix.coe_units_inv] at this
  rw [← conjTranspose_nonsing_inv, Pi.mul_apply, Units.val_mul]
  exact this
theorem tensor_twistedConj_eq_mul (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (Φ : A.ArchimedeanGLProduct → Matrix (Finset ι) (Finset ι) ℝ) (φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ)
    (x γ : g.H) : g.tensorTestFunction₂ (fun y => w.φ Φ (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * γ * x) =
      w.φ Φ ((S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * (g.e γ).1) * (g.e x).1) * φ (star (g.e x).2 * (g.e γ).2 * (g.e x).2) := by
  rw [UnitaryBaseChange.Glob.tensorTestFunction₂, map_mul, map_mul, map_inv, hS.th.1 x]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, inv_inv]
  congr 2
  group
theorem tw_gam (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (b c : 𝔅ˣ) (k m : ℤ) :
    g.e ((g.θ (g.e.symm (gk A c m, UnitaryBaseChange.rat c)))⁻¹ * g.e.symm (gk A b k, UnitaryBaseChange.rat b) * g.e.symm (gk A c m, UnitaryBaseChange.rat c)) =
      (gk A (star c * b * c) (k + 2 * m), UnitaryBaseChange.rat (star c * b * c)) := by
  rw [map_mul, map_mul, map_inv, hS.th.1]
  simp only [ContinuousMulEquiv.apply_symm_apply]
  simp only [Prod.mk_mul_mk, Prod.inv_mk, inv_inv]
  have h := thArch hS c m
  rw [show s₀ * S.θ (gk A c m) * s₀⁻¹ = fun i => (A.gl i (star c) * (sc N) ^ m)⁻¹ from h]
  refine Prod.ext ?_ ?_
  · funext i
    simp only [Pi.mul_apply, Pi.inv_apply, inv_inv, gk, map_mul]
    exact mul_zpow_central_rearrange _ _ _ _ k m (fun j y => sc_comm j y)
  · simp only [map_mul, UnitaryBaseChange.Ct.rat_star]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
def stab {H : Type*} [Group H] (Γ : Subgroup H) (θ : H →* H) (δ : H) : Subgroup H where
  carrier := {x | x ∈ Γ ∧ (θ x)⁻¹ * δ * x = δ}
  one_mem' := ⟨Γ.one_mem, by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨Γ.mul_mem ha.1 hb.1, by
    rw [map_mul, _root_.mul_inv_rev]
    calc (θ b)⁻¹ * (θ a)⁻¹ * δ * (a * b) = (θ b)⁻¹ * ((θ a)⁻¹ * δ * a) * b := by group
      _ = δ := by rw [ha.2, hb.2]⟩
  inv_mem' := fun {a} ha => ⟨Γ.inv_mem ha.1, by
    conv_lhs => rw [← ha.2]
    rw [map_inv]; group⟩
theorem sc_pow_eq_one {N : ℕ} (hN : 0 < N) {n : ℤ} (h : (sc N) ^ n = 1) : n = 0 := by
  have := congrArg (fun y : GL (Fin N) ℂ => y.val ⟨0, hN⟩ ⟨0, hN⟩) h
  simp only [sc_val, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq] at this
  have h2 := congrArg (fun z : ℂ => ‖z‖) this
  simp only [norm_zpow, Complex.norm_two, norm_one] at h2
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h2
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N}
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
theorem mem_gam (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (b : 𝔅ˣ) (k : ℤ) : g.e.symm (gk A b k, UnitaryBaseChange.rat b) ∈ g.Γ :=
  (hS.mem _).2 ⟨b, k, by rw [ContinuousMulEquiv.apply_symm_apply]; rfl⟩
theorem gam_form (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) {x : g.H} (hx : x ∈ g.Γ) :
    ∃ c m, x = g.e.symm (gk A c m, UnitaryBaseChange.rat c) := by
  obtain ⟨c, m, h⟩ := (hS.mem x).1 hx
  exact ⟨c, m, by apply g.e.injective; rw [h, ContinuousMulEquiv.apply_symm_apply]; rfl⟩
theorem in_stab (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    (b c : 𝔅ˣ) (j m : ℤ) :
    g.e.symm (gk A c m, UnitaryBaseChange.rat c) ∈ stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b)) ↔
      star c * b * c = b ∧ m = 0 := by
  constructor
  · rintro ⟨-, h⟩
    have h2 : g.e ((g.θ (g.e.symm (gk A c m, UnitaryBaseChange.rat c)))⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) *
        g.e.symm (gk A c m, UnitaryBaseChange.rat c)) = g.e (g.e.symm (gk A b j, UnitaryBaseChange.rat b)) := congrArg g.e h
    rw [tw_gam hS, ContinuousMulEquiv.apply_symm_apply, Prod.mk.injEq] at h2
    have e1 := hinj h2.2
    refine ⟨e1, ?_⟩
    obtain ⟨i0, -⟩ := A.bij.2 (Classical.arbitrary (InfinitePlace E))
    have e2 := congrFun h2.1 i0
    rw [e1] at e2
    simp only [gk] at e2
    have e3 : (sc N) ^ (2 * m) = 1 := by
      have := mul_left_cancel e2
      rw [_root_.zpow_add] at this
      exact mul_eq_left.mp this
    have := sc_pow_eq_one hN e3
    omega
  · rintro ⟨h1, rfl⟩
    refine ⟨mem_gam hS c 0, ?_⟩
    apply g.e.injective
    show g.e ((g.θ (g.e.symm (gk A c 0, UnitaryBaseChange.rat c)))⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) *
        g.e.symm (gk A c 0, UnitaryBaseChange.rat c)) = _
    rw [tw_gam hS, h1, mul_zero, add_zero, ContinuousMulEquiv.apply_symm_apply]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
section sym
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : UnitaryBaseChange.Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ]
theorem cont_W (w : S.CoefficientSystem δ) : Continuous fun x => w.W x := by
  refine continuous_pi fun a => continuous_pi fun b => continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨F, hF, e⟩ := w.sm a b x
  exact ((hF.continuous.comp S.emb.continuous).continuousAt).congr (e.mono fun y hy => hy.symm)
theorem cont_phi (w : S.CoefficientSystem δ) {μ : Measure G} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : UnitaryBaseChange.EulerPoincareKernel S μ Φ) :
    Continuous (w.φ Φ) := by
  have hc : Continuous Φ := continuous_pi fun P => continuous_pi fun Q => hΦ.cont P Q
  have h1 : Continuous (S.sc Φ) := by
    unfold UnitaryBaseChange.Sym.sc
    exact (continuous_const.matrix_mul hc).matrix_trace
  have h2 : Continuous fun x => (w.I * w.W x).trace := (continuous_const.matrix_mul (cont_W w)).matrix_trace
  exact (Complex.continuous_ofReal.comp h1).mul h2
theorem arch_cpt (X y k : G) (hk : (S.θ y)⁻¹ * X * y = k) (hE : S.Ell k) {Q : Set G} (hQ : IsCompact Q) :
    IsCompact {x | (S.θ x)⁻¹ * X * x ∈ Q} := by
  have hX : X = S.θ y * k * y⁻¹ := by rw [← hk]; group
  have : {x | (S.θ x)⁻¹ * X * x ∈ Q} = (fun u => y * u) '' {u | (S.θ u)⁻¹ * k * u ∈ Q} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hx
      refine ⟨y⁻¹ * x, ?_, by group⟩
      rw [hX] at hx
      convert hx using 1
      rw [map_mul, map_inv]; group
    · rintro ⟨u, hu, rfl⟩
      rw [hX, map_mul]
      convert hu using 1
      group
  rw [this]
  exact (hE.prop Q hQ).image (continuous_const.mul continuous_id)
end sym
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanGLProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
theorem stab_arch (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) {d x : g.H} (hx : x ∈ stab g.Γ g.θ.toMonoidHom d) :
    (S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * (g.e d).1) * (g.e x).1 = s₀⁻¹ * (g.e d).1 := by
  have h : g.e ((g.θ x)⁻¹ * d * x) = g.e d := congrArg g.e hx.2
  rw [map_mul, map_mul, map_inv, hS.th.1] at h
  have h1 := congrArg (fun z => s₀⁻¹ * z.1) h
  simp only [Prod.fst_mul, Prod.fst_inv] at h1
  calc (S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * (g.e d).1) * (g.e x).1
      = s₀⁻¹ * ((s₀ * S.θ (g.e x).1 * s₀⁻¹)⁻¹ * (g.e d).1 * (g.e x).1) := by group
    _ = _ := h1
theorem stab_fin (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) {d x : g.H} (hx : x ∈ stab g.Γ g.θ.toMonoidHom d) :
    star (g.e x).2 * (g.e d).2 * (g.e x).2 = (g.e d).2 := by
  have h : g.e ((g.θ x)⁻¹ * d * x) = g.e d := congrArg g.e hx.2
  rw [map_mul, map_mul, map_inv, hS.th.1] at h
  have h1 := congrArg Prod.snd h
  simpa only [Prod.snd_mul, Prod.snd_inv, inv_inv] using h1
theorem twisted_stabilizer_discrete (d : g.H) : UnitaryBaseChange.Ct.MeetsCompactsFinitely (stab g.Γ g.θ.toMonoidHom d) := fun Q hQ =>
  (g.disc Q hQ).subset fun x hx => ⟨hx.1, hx.2.1⟩
theorem proj (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    (b : 𝔅ˣ) (j : ℤ) :
    (∀ x ∈ stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b)), (g.e x).2 ∈ (UnitaryBaseChange.twC b).map UnitaryBaseChange.rat) ∧
    (∀ x ∈ stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b)),
      ∀ x' ∈ stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b)), (g.e x).2 = (g.e x').2 → x = x') ∧
    (∀ s ∈ (UnitaryBaseChange.twC b).map UnitaryBaseChange.rat, ∃ x ∈ stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b)),
      (g.e x).2 = s) := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun s hs => ?_⟩
  · obtain ⟨c, m, rfl⟩ := gam_form hS hx.1
    have := (in_stab hS hN hinj b c j m).1 hx
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact ⟨c, this.1, rfl⟩
  · obtain ⟨c, m, rfl⟩ := gam_form hS hx.1
    obtain ⟨c', m', rfl⟩ := gam_form hS hx'.1
    have h1 := (in_stab hS hN hinj b c j m).1 hx
    have h2 := (in_stab hS hN hinj b c' j m').1 hx'
    rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply] at e
    have := hinj e
    subst this
    rw [h1.2, h2.2]
  · obtain ⟨c, hc, rfl⟩ := hs
    exact ⟨_, (in_stab hS hN hinj b c j 0).2 ⟨hc, rfl⟩, by rw [ContinuousMulEquiv.apply_symm_apply]⟩
theorem dsc_Tf_of_injective (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    (b : 𝔅ˣ) (hX : IsCompact {x | (S.θ x)⁻¹ * (s₀⁻¹ * gk A b 0) * x ∈ ({s₀⁻¹ * gk A b 0} : Set A.ArchimedeanGLProduct)}) :
    UnitaryBaseChange.Ct.MeetsCompactsFinitely ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E))) := fun Q hQ => by
  set T := stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b 0, UnitaryBaseChange.rat b))
  let Q' := g.e.symm '' ({x | (S.θ x)⁻¹ * (s₀⁻¹ * gk A b 0) * x ∈ ({s₀⁻¹ * gk A b 0} : Set A.ArchimedeanGLProduct)} ×ˢ Q)
  have hQ' : IsCompact Q' := (hX.prod hQ).image g.e.symm.continuous
  refine ((twisted_stabilizer_discrete (g := g) (g.e.symm (gk A b 0, UnitaryBaseChange.rat b)) Q' hQ').image fun x => (g.e x).2).subset ?_
  rintro s ⟨hsQ, hsT⟩
  obtain ⟨x, hxT, rfl⟩ := (proj hS hN hinj b 0).2.2 s hsT
  refine ⟨x, ⟨⟨g.e x, ⟨?_, hsQ⟩, by simp⟩, hxT⟩, rfl⟩
  have := stab_arch hS hxT
  rw [ContinuousMulEquiv.apply_symm_apply] at this
  exact this
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanGLProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
theorem orbitalIntegral_class (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    (hst : Continuous (star : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (b : 𝔅ˣ) (j : ℤ)
    (hTf : UnitaryBaseChange.Ct.MeetsCompactsFinitely ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E)))) {Φ : A.ArchimedeanGLProduct → Matrix (Finset ι) (Finset ι) ℝ}
    (hΦ : UnitaryBaseChange.EulerPoincareKernel S g.μG Φ) {φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ} (hφ : Continuous φ) (y k : A.ArchimedeanGLProduct)
    (hk : (S.θ y)⁻¹ * (s₀⁻¹ * gk A b j) * y = k) (h1 : ∫ x, S.sc Φ ((S.θ x)⁻¹ * k * x) ∂g.μG = 1) :
    UnitaryBaseChange.discreteQuotientIntegral (stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b))) g.μ
      (fun x => g.tensorTestFunction₂ (fun y => w.φ Φ (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) * x)) =
      (w.I * w.W k).trace * UnitaryBaseChange.discreteQuotientIntegral ((UnitaryBaseChange.twC b).map UnitaryBaseChange.rat) g.μf (fun z => φ (star z * UnitaryBaseChange.rat b * z)) := by
  haveI := g.hG
  haveI := g.hf
  set X := s₀⁻¹ * gk A b j
  have e : (fun x => g.tensorTestFunction₂ (fun y => w.φ Φ (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) * x)) =
      fun x => w.φ Φ ((S.θ (g.e x).1)⁻¹ * X * (g.e x).1) * φ (star (g.e x).2 * UnitaryBaseChange.rat b * (g.e x).2) := by
    funext x
    rw [tensor_twistedConj_eq_mul hS, ContinuousMulEquiv.apply_symm_apply]
  rw [e]
  have cA : Continuous fun y => w.φ Φ ((S.θ y)⁻¹ * X * y) :=
    (cont_phi w hΦ).comp (((S.θ_cont.inv).mul continuous_const).mul continuous_id)
  have cB : Continuous fun z : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 => φ (star z * UnitaryBaseChange.rat b * z) :=
    hφ.comp ((hst.mul continuous_const).mul continuous_id)
  have pj := proj hS hN hinj b j
  rw [split g.e g.μ g.μG g.μf g.prod (twisted_stabilizer_discrete _) hTf pj.1 pj.2.1 pj.2.2 cA.measurable cB.measurable
    (fun x hx y => ?_) (fun s hs z => ?_), arch_int g.μG w Φ X y k hk h1]
  · have := stab_arch hS hx
    rw [ContinuousMulEquiv.apply_symm_apply] at this
    show w.φ Φ ((S.θ ((g.e x).1 * y))⁻¹ * X * ((g.e x).1 * y)) = _
    rw [map_mul, _root_.mul_inv_rev]
    congr 1
    calc (S.θ y)⁻¹ * (S.θ (g.e x).1)⁻¹ * X * ((g.e x).1 * y)
        = (S.θ y)⁻¹ * ((S.θ (g.e x).1)⁻¹ * X * (g.e x).1) * y := by group
      _ = _ := by rw [this]
  · obtain ⟨c, hc, rfl⟩ := hs
    have hc' : star c * b * c = b := hc
    show φ (star (UnitaryBaseChange.rat c * z) * UnitaryBaseChange.rat b * (UnitaryBaseChange.rat c * z)) = _
    rw [star_mul, ← UnitaryBaseChange.Ct.rat_star]
    congr 1
    calc star z * UnitaryBaseChange.rat (star c) * UnitaryBaseChange.rat b * (UnitaryBaseChange.rat c * z) = star z * UnitaryBaseChange.rat (star c * b * c) * z := by
          simp only [map_mul]; group
      _ = _ := by rw [hc']
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
section sym
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : UnitaryBaseChange.Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ]
theorem cs_phi (w : S.CoefficientSystem δ) {μ : Measure G} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : UnitaryBaseChange.EulerPoincareKernel S μ Φ) :
    HasCompactSupport (w.φ Φ) := by
  let K := ⋃ P, ⋃ Q, tsupport (fun x => Φ x P Q)
  have hK : IsCompact K := isCompact_iUnion fun P => isCompact_iUnion fun Q => hΦ.cs P Q
  refine HasCompactSupport.intro hK fun x hx => ?_
  have h0 : Φ x = 0 := by
    ext P Q; by_contra h
    exact hx (Set.mem_iUnion.2 ⟨P, Set.mem_iUnion.2 ⟨Q, subset_tsupport _ h⟩⟩)
  simp [UnitaryBaseChange.Sym.CoefficientSystem.φ, UnitaryBaseChange.Sym.sc, h0]
theorem int_arch (w : S.CoefficientSystem δ) {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}
    (hΦ : UnitaryBaseChange.EulerPoincareKernel S μ Φ) (X y k : G) (hk : (S.θ y)⁻¹ * X * y = k) (hE : S.Ell k) :
    Integrable (fun x => w.φ Φ ((S.θ x)⁻¹ * X * x)) μ := by
  have hc : Continuous fun x => w.φ Φ ((S.θ x)⁻¹ * X * x) :=
    (cont_phi w hΦ).comp (((S.θ_cont.inv).mul continuous_const).mul continuous_id)
  refine hc.integrable_of_hasCompactSupport ?_
  have hK := arch_cpt X y k hk hE (cs_phi w hΦ)
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun x hx => subset_tsupport _ hx) ?_
  exact (isClosed_tsupport _).preimage (((S.θ_cont.inv).mul continuous_const).mul continuous_id)
end sym
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanGLProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
theorem int_fin {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (μ : Measure H) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
    {T : Subgroup H} (hT : UnitaryBaseChange.Ct.MeetsCompactsFinitely T) {θ : H → H} {d : H} (hP : SimpleTraceFormula.IsTwistedConjProperMod T.subtype θ d) {φ : H → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hθ : Continuous θ)
    (iB : ∀ t ∈ T, ∀ z, φ ((θ (t * z))⁻¹ * d * (t * z)) = φ ((θ z)⁻¹ * d * z)) :
    Integrable (fun z => φ ((θ z)⁻¹ * d * z)) (SimpleTraceFormula.qm T.subtype Measure.count μ) := by
  have := hT.disc
  have hcl : IsClosed (T : Set H) := Subgroup.isClosed_of_discrete
  have := SimpleTraceFormula.LG.sub T hcl
  have := UnitaryBaseChange.Ct.uh_count_of_discreteTopology T
  have cB : Continuous fun z => φ ((θ z)⁻¹ * d * z) := hφ.comp ((hθ.inv.mul continuous_const).mul continuous_id)
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  refine (SimpleTraceFormula.qm' (↥T) H Measure.count μ T.subtype hcl.isClosedEmbedding_subtypeVal).2.2.1 _ cB.measurable
    (fun s z => iB s s.2 z) ⟨C, fun z => hC _⟩ ?_
  obtain ⟨Q, hQ, h⟩ := hP _ hφc
  exact ⟨Q, hQ, fun x hx => h x (subset_tsupport _ hx)⟩
theorem orbitalIntegral_integrable (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    (hst : Continuous (star : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (b : 𝔅ˣ) (j : ℤ)
    (hTf : UnitaryBaseChange.Ct.MeetsCompactsFinitely ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E))))
    (hP : SimpleTraceFormula.IsTwistedConjProperMod ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E))).subtype (fun x => (star x)⁻¹) (UnitaryBaseChange.rat b))
    {Φ : A.ArchimedeanGLProduct → Matrix (Finset ι) (Finset ι) ℝ}
    (hΦ : UnitaryBaseChange.EulerPoincareKernel S g.μG Φ) {φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (y k : A.ArchimedeanGLProduct)
    (hk : (S.θ y)⁻¹ * (s₀⁻¹ * gk A b j) * y = k) (hE : S.Ell k) :
    Integrable (fun x => g.tensorTestFunction₂ (fun y => w.φ Φ (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) * x))
      (SimpleTraceFormula.qm (stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b))).subtype Measure.count g.μ) := by
  haveI := g.hG
  haveI := g.hf
  set X := s₀⁻¹ * gk A b j
  have e : (fun x => g.tensorTestFunction₂ (fun y => w.φ Φ (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) * x)) =
      fun x => w.φ Φ ((S.θ (g.e x).1)⁻¹ * X * (g.e x).1) * φ (star (g.e x).2 * UnitaryBaseChange.rat b * (g.e x).2) := by
    funext x
    rw [tensor_twistedConj_eq_mul hS, ContinuousMulEquiv.apply_symm_apply]
  rw [e]
  have cA : Continuous fun y => w.φ Φ ((S.θ y)⁻¹ * X * y) :=
    (cont_phi w hΦ).comp (((S.θ_cont.inv).mul continuous_const).mul continuous_id)
  have cB : Continuous fun z : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 => φ (star z * UnitaryBaseChange.rat b * z) :=
    hφ.comp ((hst.mul continuous_const).mul continuous_id)
  have iB : ∀ s ∈ (UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E)), ∀ z, φ (star (s * z) * UnitaryBaseChange.rat b * (s * z)) =
      φ (star z * UnitaryBaseChange.rat b * z) := by
    rintro _ ⟨c, hc, rfl⟩ z
    have hc' : star c * b * c = b := hc
    rw [star_mul, ← UnitaryBaseChange.Ct.rat_star]
    congr 1
    calc star z * UnitaryBaseChange.rat (star c) * UnitaryBaseChange.rat b * (UnitaryBaseChange.rat c * z) = star z * UnitaryBaseChange.rat (star c * b * c) * z := by
          simp only [map_mul]; group
      _ = _ := by rw [hc']
  have hB : Integrable (fun z : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 => φ (star z * UnitaryBaseChange.rat b * z))
      (SimpleTraceFormula.qm ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E))).subtype Measure.count g.μf) := by
    have := int_fin g.μf hTf hP hφ hφc hst.inv (fun s hs z => by simpa only [inv_inv] using iB s hs z)
    simpa only [inv_inv] using this
  have pj := proj hS hN hinj b j
  refine split_int (A := fun y => w.φ Φ ((S.θ y)⁻¹ * X * y)) (B := fun z => φ (star z * UnitaryBaseChange.rat b * z))
    (T := stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b))) (Tf := (UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E)))
    g.e g.μ g.μG g.μf g.prod (twisted_stabilizer_discrete _) hTf pj.1 pj.2.1 pj.2.2 cA.measurable cB.measurable
    (fun x hx y => ?_) iB (int_arch w hΦ X y k hk hE) hB
  · have := stab_arch hS hx
    rw [ContinuousMulEquiv.apply_symm_apply] at this
    show w.φ Φ ((S.θ ((g.e x).1 * y))⁻¹ * X * ((g.e x).1 * y)) = _
    rw [map_mul, _root_.mul_inv_rev]
    congr 1
    calc (S.θ y)⁻¹ * (S.θ (g.e x).1)⁻¹ * X * ((g.e x).1 * y)
        = (S.θ y)⁻¹ * ((S.θ (g.e x).1)⁻¹ * X * (g.e x).1) * y := by group
      _ = _ := by rw [this]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem S_sq (i : A.I) : A.S i * A.S i = 1 := by
  rw [UnitaryBaseChange.Arc.S, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext a
  have : ((A.sg i a : ℤ) : ℂ) * ((A.sg i a : ℤ) : ℂ) = (((A.sg i a * A.sg i a : ℤˣ) : ℤ) : ℂ) := by
    push_cast; rfl
  rw [this, Int.units_mul_self]; simp
theorem gl_mem (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (i : A.I) : A.gl i b.1 ∈ UnitaryWhittaker.UC (A.S i) := by
  show (A.ψ i b.1.val) * A.S i * (A.ψ i b.1.val)ᴴ = A.S i
  have h0 : star b.1 * b.1 = 1 := b.2
  have h1 : b.1 * star b.1 = 1 := by
    have := eq_inv_of_mul_eq_one_left h0
    rw [this, mul_inv_cancel]
  have h2 : b.1.val * star b.1.val = 1 := by
    have := congrArg Units.val h1
    simpa using this
  have h3 := congrArg (A.ψ i) h2
  rw [map_mul, A.adj, map_one] at h3
  change (A.ψ i b.1.val) * (A.S i * (A.ψ i b.1.val)ᴴ * A.S i) = 1 at h3
  calc (A.ψ i b.1.val) * A.S i * (A.ψ i b.1.val)ᴴ
      = ((A.ψ i b.1.val) * (A.S i * (A.ψ i b.1.val)ᴴ * A.S i)) * A.S i := by
        simp only [Matrix.mul_assoc, S_sq, Matrix.mul_one]
    _ = A.S i := by rw [h3, Matrix.one_mul]
def ga : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅 →* A.ArchimedeanUnitaryProduct where
  toFun b := fun i => ⟨A.gl i b.1, gl_mem A b i⟩
  map_one' := by ext i : 1; exact Subtype.ext (by simp)
  map_mul' x y := by ext i : 1; exact Subtype.ext (by simp)
theorem archComponent_val₂ (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (i : A.I) : (ga A b i).1.val = A.ψ i b.1.val := rfl
variable {A} {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanUnitaryProduct A' ι κ} {w : S.CoefficientSystem δ} {t : A.I → GL (Fin N) ℂ → ℂ}
variable (g) in
def gm : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅 →* g.H :=
  g.e.symm.toMulEquiv.toMonoidHom.comp ((ga A).prod UnitaryBaseChange.rationalUnitaryInclusion)
theorem e_gm (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) : g.e (gm g b) = (ga A b, UnitaryBaseChange.rationalUnitaryInclusion b) := by
  show g.e (g.e.symm _) = _
  rw [ContinuousMulEquiv.apply_symm_apply]; rfl
theorem gm_mem (hS : UnitaryBaseChange.UnitarySetting A g S w t) (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) : gm g b ∈ g.Γ :=
  (hS.mem _).2 ⟨b, fun i => by rw [e_gm]; rfl, by rw [e_gm]⟩
theorem gm_form (hS : UnitaryBaseChange.UnitarySetting A g S w t) {x : g.H} (hx : x ∈ g.Γ) : ∃ c, x = gm g c := by
  obtain ⟨c, h1, h2⟩ := (hS.mem x).1 hx
  refine ⟨c, g.e.injective ?_⟩
  rw [e_gm]
  refine Prod.ext ?_ h2
  funext i
  exact Subtype.ext (h1 i)
theorem ratU_injective (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅))) :
    Function.Injective (UnitaryBaseChange.rationalUnitaryInclusion (E := E) (𝔅 := 𝔅)) := fun a b h =>
  Subtype.ext (hinj (congrArg Subtype.val h))
theorem gm_inj (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅))) : Function.Injective (gm (A := A) g) := fun a b h => by
  have := congrArg g.e h
  rw [e_gm, e_gm] at this
  exact ratU_injective hinj (Prod.ext_iff.1 this).2
theorem th_id (hS : UnitaryBaseChange.UnitarySetting A g S w t) (x : g.H) : g.θ x = x := by
  apply g.e.injective
  rw [hS.th.1 x, hS.θ]
  simp
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanUnitaryProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanUnitaryProduct A' ι κ} {w : S.CoefficientSystem δ} {t : A.I → GL (Fin N) ℂ → ℂ}
variable (g) in
abbrev RationalStabiliser₂ (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) : Subgroup g.H := stab g.Γ (MonoidHom.id g.H) (gm (A := A) g b)
abbrev RationalTorusImage (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := (Subgroup.centralizer {b}).map (UnitaryBaseChange.rationalUnitaryInclusion (E := E))
theorem in_stabU (hS : UnitaryBaseChange.UnitarySetting A g S w t) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅))) (b c : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) :
    gm g c ∈ RationalStabiliser₂ (A := A) g b ↔ c ∈ Subgroup.centralizer {b} := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    have h' : (gm g c)⁻¹ * gm g b * gm g c = gm (A := A) g b := h
    rw [← map_inv, ← map_mul, ← map_mul] at h'
    have := gm_inj hinj h'
    calc c * b = c * (c⁻¹ * b * c) := by rw [this]
      _ = b * c := by group
  · intro h
    refine ⟨gm_mem hS c, ?_⟩
    show (gm g c)⁻¹ * gm g b * gm g c = gm (A := A) g b
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    calc c⁻¹ * b * c = c⁻¹ * (b * c) := by group
      _ = c⁻¹ * (c * b) := by rw [h]
      _ = b := by group
theorem archimedean_of_mem_Tb {b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅} {x : g.H} (hx : x ∈ RationalStabiliser₂ (A := A) g b) :
    (g.e x).1⁻¹ * ga A b * (g.e x).1 = ga A b := by
  have h : g.e (x⁻¹ * gm g b * x) = g.e (gm (A := A) g b) := congrArg g.e hx.2
  rw [map_mul, map_mul, map_inv, e_gm] at h
  exact congrArg Prod.fst h
theorem dsc_Tb_unitary (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) : UnitaryBaseChange.Ct.MeetsCompactsFinitely (RationalStabiliser₂ (A := A) g b) := fun Q hQ =>
  (g.disc Q hQ).subset fun x hx => ⟨hx.1, hx.2.1⟩
theorem projU (hS : UnitaryBaseChange.UnitarySetting A g S w t) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅))) (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) :
    (∀ x ∈ RationalStabiliser₂ (A := A) g b, (g.e x).2 ∈ RationalTorusImage (E := E) b) ∧
    (∀ x ∈ RationalStabiliser₂ (A := A) g b, ∀ x' ∈ RationalStabiliser₂ (A := A) g b, (g.e x).2 = (g.e x').2 → x = x') ∧
    (∀ s ∈ RationalTorusImage (E := E) b, ∃ x ∈ RationalStabiliser₂ (A := A) g b, (g.e x).2 = s) := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun s hs => ?_⟩
  · obtain ⟨c, rfl⟩ := gm_form hS hx.1
    rw [e_gm]
    exact ⟨c, (in_stabU hS hinj b c).1 hx, rfl⟩
  · obtain ⟨c, rfl⟩ := gm_form hS hx.1
    obtain ⟨c', rfl⟩ := gm_form hS hx'.1
    rw [e_gm, e_gm] at e
    rw [ratU_injective hinj e]
  · obtain ⟨c, hc, rfl⟩ := hs
    exact ⟨_, (in_stabU hS hinj b c).2 hc, by rw [e_gm]⟩
theorem discrete_TfU (hS : UnitaryBaseChange.UnitarySetting A g S w t) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅))) (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅)
    (hX : IsCompact {x | x⁻¹ * ga A b * x ∈ ({ga A b} : Set A.ArchimedeanUnitaryProduct)}) : UnitaryBaseChange.Ct.MeetsCompactsFinitely (RationalTorusImage (E := E) b) := fun Q hQ => by
  let Q' := g.e.symm '' ({x | x⁻¹ * ga A b * x ∈ ({ga A b} : Set A.ArchimedeanUnitaryProduct)} ×ˢ Q)
  have hQ' : IsCompact Q' := (hX.prod hQ).image g.e.symm.continuous
  refine ((dsc_Tb_unitary (A := A) (g := g) b Q' hQ').image fun x => (g.e x).2).subset ?_
  rintro s ⟨hsQ, hsT⟩
  obtain ⟨x, hxT, rfl⟩ := (projU hS hinj b).2.2 s hsT
  exact ⟨x, ⟨⟨g.e x, ⟨archimedean_of_mem_Tb hxT, hsQ⟩, by simp⟩, hxT⟩, rfl⟩
theorem integrable_conj_quotient_measure {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (μ : Measure H) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
    {T : Subgroup H} (hT : UnitaryBaseChange.Ct.MeetsCompactsFinitely T) {d : H} (hP : SimpleTraceFormula.IsTwistedConjProperMod T.subtype id d) {φ : H → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (iB : ∀ t ∈ T, ∀ z, φ ((t * z)⁻¹ * d * (t * z)) = φ (z⁻¹ * d * z)) :
    Integrable (fun z => φ (z⁻¹ * d * z)) (SimpleTraceFormula.qm T.subtype Measure.count μ) := by
  have := hT.disc
  have hcl : IsClosed (T : Set H) := Subgroup.isClosed_of_discrete
  have := SimpleTraceFormula.LG.sub T hcl
  have := UnitaryBaseChange.Ct.uh_count_of_discreteTopology T
  have cB : Continuous fun z => φ (z⁻¹ * d * z) := hφ.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  refine (SimpleTraceFormula.qm' (↥T) H Measure.count μ T.subtype hcl.isClosedEmbedding_subtypeVal).2.2.1 _ cB.measurable
    (fun s z => iB s s.2 z) ⟨C, fun z => hC _⟩ ?_
  obtain ⟨Q, hQ, h⟩ := hP _ hφc
  exact ⟨Q, hQ, fun x hx => h x (subset_tsupport _ hx)⟩
theorem oiU (hS : UnitaryBaseChange.UnitarySetting A g S w t) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅))) (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅)
    (hP : SimpleTraceFormula.IsTwistedConjProperMod (RationalTorusImage (E := E) b).subtype id (UnitaryBaseChange.rationalUnitaryInclusion b)) {Φ : A.ArchimedeanUnitaryProduct → Matrix (Finset ι) (Finset ι) ℝ}
    (hΦ : UnitaryBaseChange.EulerPoincareKernel S g.μG Φ) {f : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) (y k : A.ArchimedeanUnitaryProduct)
    (hk : (S.θ y)⁻¹ * ga A b * y = k) (hE : S.Ell k) (h1 : ∫ x, S.sc Φ ((S.θ x)⁻¹ * k * x) ∂g.μG = 1) :
    Integrable (fun x => g.tensorTestFunction₂ (fun y => w.φ Φ (1⁻¹ * y)) f (x⁻¹ * gm g b * x))
      (SimpleTraceFormula.qm (RationalStabiliser₂ (A := A) g b).subtype Measure.count g.μ) ∧
    UnitaryBaseChange.discreteQuotientIntegral (RationalStabiliser₂ (A := A) g b) g.μ (fun x => g.tensorTestFunction₂ (fun y => w.φ Φ (1⁻¹ * y)) f (x⁻¹ * gm g b * x)) =
      (w.I * w.W k).trace * UnitaryBaseChange.discreteQuotientIntegral (RationalTorusImage (E := E) b) g.μf (fun z => f (z⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * z)) := by
  haveI := g.hG
  haveI := g.hf
  set X := ga A b with hXd
  have hcpt : IsCompact {x | x⁻¹ * X * x ∈ ({X} : Set A.ArchimedeanUnitaryProduct)} := by
    have := arch_cpt X y k hk hE (isCompact_singleton (x := X))
    simpa only [hS.θ] using this
  have hTf := discrete_TfU hS hinj b hcpt
  have e : (fun x => g.tensorTestFunction₂ (fun y => w.φ Φ (1⁻¹ * y)) f (x⁻¹ * gm g b * x)) =
      fun x => w.φ Φ ((S.θ (g.e x).1)⁻¹ * X * (g.e x).1) * f ((g.e x).2⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * (g.e x).2) := by
    funext x
    simp only [UnitaryBaseChange.Glob.tensorTestFunction₂, map_mul, map_inv, e_gm, hS.θ, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
      inv_one, one_mul, hXd]
  rw [e]
  have cA : Continuous fun y => w.φ Φ ((S.θ y)⁻¹ * X * y) :=
    (cont_phi w hΦ).comp (((S.θ_cont.inv).mul continuous_const).mul continuous_id)
  have cB : Continuous fun z : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f (z⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * z) :=
    hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have iA : ∀ x ∈ RationalStabiliser₂ (A := A) g b, ∀ y, w.φ Φ ((S.θ ((g.e x).1 * y))⁻¹ * X * ((g.e x).1 * y)) =
      w.φ Φ ((S.θ y)⁻¹ * X * y) := fun x hx y => by
    have := archimedean_of_mem_Tb hx
    simp only [hS.θ]
    congr 1
    calc ((g.e x).1 * y)⁻¹ * X * ((g.e x).1 * y) = y⁻¹ * ((g.e x).1⁻¹ * X * (g.e x).1) * y := by group
      _ = _ := by rw [this]
  have iB : ∀ s ∈ RationalTorusImage (E := E) b, ∀ z, f ((s * z)⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * (s * z)) = f (z⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * z) := by
    rintro _ ⟨c, hc, rfl⟩ z
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at hc
    congr 1
    have e2 : UnitaryBaseChange.rationalUnitaryInclusion (E := E) c * UnitaryBaseChange.rationalUnitaryInclusion b = UnitaryBaseChange.rationalUnitaryInclusion b * UnitaryBaseChange.rationalUnitaryInclusion c := by rw [← map_mul, hc, map_mul]
    calc (UnitaryBaseChange.rationalUnitaryInclusion c * z)⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * (UnitaryBaseChange.rationalUnitaryInclusion c * z) = z⁻¹ * (UnitaryBaseChange.rationalUnitaryInclusion c)⁻¹ * (UnitaryBaseChange.rationalUnitaryInclusion b * UnitaryBaseChange.rationalUnitaryInclusion c) * z := by group
      _ = z⁻¹ * (UnitaryBaseChange.rationalUnitaryInclusion c)⁻¹ * (UnitaryBaseChange.rationalUnitaryInclusion c * UnitaryBaseChange.rationalUnitaryInclusion b) * z := by rw [e2]
      _ = _ := by group
  have pj := projU hS hinj b
  have hB := integrable_conj_quotient_measure g.μf hTf hP hf hfc iB
  refine ⟨split_int (A := fun y => w.φ Φ ((S.θ y)⁻¹ * X * y)) (B := fun z => f (z⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * z))
    g.e g.μ g.μG g.μf g.prod (dsc_Tb_unitary b) hTf pj.1 pj.2.1 pj.2.2 cA.measurable cB.measurable iA iB
    (int_arch w hΦ X y k hk hE) hB, ?_⟩
  rw [split (A := fun y => w.φ Φ ((S.θ y)⁻¹ * X * y)) (B := fun z => f (z⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * z))
    g.e g.μ g.μG g.μf g.prod (dsc_Tb_unitary b) hTf pj.1 pj.2.1 pj.2.2 cA.measurable cB.measurable iA iB,
    arch_int g.μG w Φ X y k hk h1]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
theorem norm_eq_one_of_isRoot_charpoly_unitary {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : Mᴴ * M = 1) {z : ℂ} (hz : M.charpoly.IsRoot z) :
    ‖z‖ = 1 := by
  have : Module.End.HasEigenvalue (Matrix.toLin' M) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']; exact hz
  obtain ⟨v, hv⟩ := this.exists_hasEigenvector
  have e1 : M *ᵥ v = z • v := by simpa using hv.apply_eq_smul
  have e2 : star v ⬝ᵥ v = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]
  rw [e1, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at e2
  have hv0 : star v ⬝ᵥ v ≠ 0 := by
    rw [Ne, dotProduct_star_self_eq_zero]; exact hv.2
  have h3 : (star z * z - 1) * (star v ⬝ᵥ v) = 0 := by
    rw [sub_mul, one_mul, ← smul_eq_mul, ← e2, sub_self]
  have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hv0)
  have h5 : (Complex.normSq z : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]; simpa [RCLike.star_def] using h4
  have h2 : Complex.normSq z = 1 := by exact_mod_cast h5
  rw [Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg z]
theorem isClosed_charpoly_eq {X : Type*} [TopologicalSpace X] {N : ℕ} {f : X → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f)
    (p : ℂ[X]) : IsClosed {x | (f x).charpoly = p} := by
  have : {x | (f x).charpoly = p} = ⋂ n, {x | (f x).charpoly.coeff n = p.coeff n} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter]; exact ⟨fun h n => by rw [h], fun h => Polynomial.ext h⟩
  rw [this]
  exact isClosed_iInter fun n => isClosed_eq ((continuous_matrix_charpoly_coeff n).comp hf) continuous_const
theorem fd_top {T : Type*} [Group T] [MeasurableSpace T] [MeasurableSingletonClass T] :
    IsFundamentalDomain (⊤ : Subgroup T) ({1} : Set T) Measure.count := by
  refine IsFundamentalDomain.mk' (measurableSet_singleton _).nullMeasurableSet fun x => ⟨⟨x⁻¹, trivial⟩, ?_, ?_⟩
  · show x⁻¹ • x ∈ ({1} : Set T); simp
  · intro y hy
    have : y.1 * x = 1 := hy
    exact Subtype.ext (eq_inv_of_mul_eq_one_left this)
theorem nrmT_star_mul_mul {R : Type} [Ring R] [StarRing R] (c d : Rˣ) : UnitaryBaseChange.twistedNorm₂ (star c * d * c) = c⁻¹ * UnitaryBaseChange.twistedNorm₂ d * c := by
  simp only [UnitaryBaseChange.twistedNorm₂, star_mul, star_star]; group
theorem cont_star_units {R : Type*} [Ring R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (h : Continuous (star : R → R)) : Continuous (star : Rˣ → Rˣ) := by
  rw [Units.continuous_iff]
  refine ⟨h.comp Units.continuous_val, ?_⟩
  have : (fun x : Rˣ => ((star x)⁻¹ : Rˣ).val) = fun x => star (x⁻¹).val := funext fun x => by
    have e : (star x)⁻¹ = star (x⁻¹) := by
      rw [eq_comm, eq_inv_iff_mul_eq_one, ← star_mul, mul_inv_cancel, star_one]
    rw [e]; rfl
  rw [this]; exact h.comp Units.continuous_coe_inv
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N}
theorem cls_out (b : 𝔅ˣ) : ∃ c : 𝔅ˣ, b = star c * (Quotient.mk (UnitaryBaseChange.twS 𝔅) b).out * c :=
  Quotient.mk_out (s := UnitaryBaseChange.twS 𝔅) b
theorem nrmT_twisted_conj (c d : 𝔅ˣ) : UnitaryBaseChange.twistedNorm₂ (star c * d * c) = c⁻¹ * UnitaryBaseChange.twistedNorm₂ d * c := nrmT_star_mul_mul c d
theorem regS_conj (c γ : 𝔅ˣ) : UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (c⁻¹ * γ * c) ↔ UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N γ := by
  unfold UnitaryBaseChange.IsRegularSemisimpleUnit; rw [UnitaryBaseChange.Ct.mp_conj]
theorem charpoly_conj_archimedean (i : A.I) (c γ : 𝔅ˣ) : (A.ψ i (c⁻¹ * γ * c).val).charpoly = (A.ψ i γ.val).charpoly := by
  have : A.ψ i (c⁻¹ * γ * c).val = (A.gl i c).val⁻¹ * A.ψ i γ.val * (A.gl i c).val := by
    rw [← Matrix.coe_units_inv, ← map_inv]
    simp only [Units.val_mul, map_mul]; rfl
  rw [this]; exact charpoly_units_conj' _ _
theorem ellI_conj_iff (c γ : 𝔅ˣ) : A.EllI (c⁻¹ * γ * c) ↔ A.EllI γ := by
  unfold UnitaryBaseChange.Arc.EllI; simp only [charpoly_conj_archimedean]
theorem nrm_rat (x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅) (b : 𝔅ˣ) :
    (star (star x * UnitaryBaseChange.rat b * x))⁻¹ * (star x * UnitaryBaseChange.rat b * x) = x⁻¹ * UnitaryBaseChange.rat (UnitaryBaseChange.twistedNorm₂ b) * x := by
  have := nrmT_star_mul_mul (R := UnitaryBaseChange.FiniteAdelicAlgebra E 𝔅) x (UnitaryBaseChange.rat b)
  simp only [UnitaryBaseChange.twistedNorm₂] at this
  rw [this, UnitaryBaseChange.twistedNorm₂, map_mul, map_inv, UnitaryBaseChange.Ct.rat_star]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanGLProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
theorem exV (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hs : UnitaryBaseChange.SoftAt A) (hlef : UnitaryBaseChange.EulerPoincareLefschetzAt S g.μG)
    {Q : Set (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} (hQ : IsCompact Q) (F1 : Finset A.ArchimedeanGLProduct) (hF1 : ∀ k ∈ F1, S.Ell k) :
    ∃ V, IsOpen V ∧ (S.K : Set A.ArchimedeanGLProduct) ⊆ V ∧
      (∀ (b : 𝔅ˣ) (m : ℤ) (x1 : A.ArchimedeanGLProduct) (x2 : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅), UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (UnitaryBaseChange.twistedNorm₂ b) →
        star x2 * UnitaryBaseChange.rat b * x2 ∈ Q → (S.θ x1)⁻¹ * (s₀⁻¹ * gk A b m) * x1 ∈ V → A.EllI (UnitaryBaseChange.twistedNorm₂ b)) ∧
      ∀ k ∈ F1, ∀ Φ, UnitaryBaseChange.EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → ∫ x, S.sc Φ ((S.θ x)⁻¹ * k * x) ∂g.μG = 1 := by
  obtain ⟨V₀, hV₀c, hKV₀⟩ := exists_compact_superset S.cpt
  have := hs.1
  have hst := cont_star_units (R := UnitaryBaseChange.FiniteAdelicAlgebra E 𝔅) hs.2.1
  let Qn := (fun u : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 => (star u)⁻¹ * u) '' Q
  have hQn : IsCompact Qn := hQ.image (hst.inv.mul continuous_id)
  let nf : A.ArchimedeanGLProduct → A.I → Matrix (Fin N) (Fin N) ℂ := fun z i => ((S.θ z * z) i).val
  have hnf : Continuous nf := continuous_pi fun i =>
    Units.continuous_val.comp ((continuous_apply i).comp (S.θ_cont.mul continuous_id))
  let Cn := nf '' V₀
  have hCn : IsCompact Cn := hV₀c.image hnf
  have hP2 := polyFin A hN hs Qn hQn Cn hCn
  let B := {p ∈ {p : E[X] | ∃ γ : 𝔅ˣ, p = minpoly E γ.val ∧ UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N γ ∧
      (∃ x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅, x⁻¹ * UnitaryBaseChange.rat γ * x ∈ Qn) ∧ ∃ z ∈ Cn, ∀ i, (A.ψ i γ.val).charpoly = (z i).charpoly} |
    ∃ i z, (p.map (A.φ i)).IsRoot z ∧ ‖z‖ ≠ 1}
  have hB : B.Finite := hP2.subset fun p hp => hp.1
  obtain ⟨i0, -⟩ := A.bij.2 (Classical.arbitrary (InfinitePlace E))
  let ip : E[X] → A.I := fun p => if h : ∃ i z, (p.map (A.φ i)).IsRoot z ∧ ‖z‖ ≠ 1 then h.choose else i0
  let Z : E[X] → Set A.ArchimedeanGLProduct := fun p => {z | (nf z (ip p)).charpoly = p.map (A.φ (ip p))}
  have hZ : ∀ p, IsClosed (Z p) := fun p => isClosed_charpoly_eq ((continuous_apply (ip p)).comp hnf) _
  let W : A.ArchimedeanGLProduct → Set A.ArchimedeanGLProduct := fun k => if h : S.Ell k then (hlef k h).choose else Set.univ
  have hW : ∀ k ∈ F1, IsOpen (W k) ∧ (S.K : Set A.ArchimedeanGLProduct) ⊆ W k ∧ ∀ Φ, UnitaryBaseChange.EulerPoincareKernel S g.μG Φ → (∀ x ∉ W k, Φ x = 0) →
      ∫ x, S.sc Φ ((S.θ x)⁻¹ * k * x) ∂g.μG = 1 := fun k hk => by
    simp only [W, dif_pos (hF1 k hk)]; exact (hlef k (hF1 k hk)).choose_spec
  refine ⟨interior V₀ ∩ (⋂ p ∈ B, (Z p)ᶜ) ∩ ⋂ k ∈ F1, W k, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_interior.inter (hB.isOpen_biInter fun p _ => (hZ p).isOpen_compl)).inter
      (F1.finite_toSet.isOpen_biInter fun k hk => (hW k hk).1)
  · intro k hk
    refine ⟨⟨hKV₀ hk, Set.mem_iInter₂.2 fun p hp hkZ => ?_⟩, Set.mem_iInter₂.2 fun k' hk' => (hW k' hk').2.1 hk⟩
    have hex : ∃ i z, (p.map (A.φ i)).IsRoot z ∧ ‖z‖ ≠ 1 := hp.2
    have hip : ip p = hex.choose := dif_pos hex
    obtain ⟨z, hz, hz1⟩ := hex.choose_spec
    have hθ : S.θ k = k := S.θK k hk
    have hU : ((k * k) (ip p)).valᴴ * ((k * k) (ip p)).val = 1 := by
      have h1 := (hS.K k).1 hk (ip p)
      simp only [Pi.mul_apply, Units.val_mul, conjTranspose_mul]
      calc (k (ip p)).valᴴ * (k (ip p)).valᴴ * ((k (ip p)).val * (k (ip p)).val)
          = (k (ip p)).valᴴ * ((k (ip p)).valᴴ * (k (ip p)).val) * (k (ip p)).val := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, h1]
    have hkZ' : ((k * k) (ip p)).val.charpoly = p.map (A.φ (ip p)) := by
      have := hkZ; simp only [Z, nf, Set.mem_setOf_eq, hθ] at this; exact this
    rw [← hip] at hz
    rw [← hkZ'] at hz
    exact hz1 (norm_eq_one_of_isRoot_charpoly_unitary hU hz)
  · intro b m x1 x2 hR hx2 hV
    by_contra hE
    set γ := UnitaryBaseChange.twistedNorm₂ b
    have hcp : ∀ i, (A.ψ i γ.val).charpoly = (minpoly E γ.val).map (A.φ i) := fun i =>
      charpoly_psi A hN i _ hR.2
    have hzN : ∀ i, nf ((S.θ x1)⁻¹ * (s₀⁻¹ * gk A b m) * x1) i = (x1 i).val⁻¹ * A.ψ i γ.val * (x1 i).val := by
      intro i
      have e := theta_mul_self_eq_gl_nrmT hS b m
      have : S.θ ((S.θ x1)⁻¹ * (s₀⁻¹ * gk A b m) * x1) * ((S.θ x1)⁻¹ * (s₀⁻¹ * gk A b m) * x1) =
          x1⁻¹ * (S.θ (s₀⁻¹ * gk A b m) * (s₀⁻¹ * gk A b m)) * x1 := by
        rw [map_mul, map_mul, map_inv, S.θθ]; group
      simp only [nf]
      rw [this, e]
      simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Matrix.coe_units_inv]; rfl
    have hmem : minpoly E γ.val ∈ B := by
      refine ⟨⟨γ, rfl, hR, ⟨x2, ⟨_, hx2, ?_⟩⟩, nf ((S.θ x1)⁻¹ * (s₀⁻¹ * gk A b m) * x1), ⟨_, interior_subset hV.1.1, rfl⟩,
        fun i => by rw [hzN]; exact (charpoly_units_conj' (x1 i) _).symm⟩, ?_⟩
      · exact nrm_rat x2 b
      · unfold UnitaryBaseChange.Arc.EllI at hE
        push Not at hE
        obtain ⟨i, z, hz, hz1⟩ := hE
        exact ⟨i, z, by rw [← hcp]; exact hz, hz1⟩
    have hnot := Set.mem_iInter₂.1 hV.1.2 _ hmem
    apply hnot
    show (nf _ (ip _)).charpoly = _
    rw [hzN, charpoly_units_conj', hcp]
  · intro k hk Φ hΦ hV
    exact (hW k hk).2.2 Φ hΦ fun x hx => hV x fun h => hx (Set.mem_iInter₂.1 h.2 k hk)
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanGLProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
def rep (g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (q : Quotient (UnitaryBaseChange.twS 𝔅)) (j : Fin 2) : g.H :=
  g.e.symm (gk A q.out (j : ℕ), UnitaryBaseChange.rat q.out)
theorem disj (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    (q q' : Quotient (UnitaryBaseChange.twS 𝔅)) (j j' : Fin 2) (β : g.H) (hβ : β ∈ g.Γ)
    (h : (g.θ β)⁻¹ * rep g q j * β = rep g q' j') : q = q' ∧ j = j' := by
  obtain ⟨c, n, rfl⟩ := gam_form hS hβ
  have h2 := congrArg g.e h
  unfold rep at h2
  rw [tw_gam hS, ContinuousMulEquiv.apply_symm_apply, Prod.mk.injEq] at h2
  have e1 := hinj h2.2
  have hq : q = q' := by
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound ⟨c, e1.symm⟩
  refine ⟨hq, ?_⟩
  obtain ⟨i0, -⟩ := A.bij.2 (Classical.arbitrary (InfinitePlace E))
  have e2 := congrFun h2.1 i0
  rw [e1] at e2
  simp only [gk] at e2
  have e3 := mul_left_cancel e2
  have e4 : (sc N) ^ (((j : ℕ) : ℤ) + 2 * n - ((j' : ℕ) : ℤ)) = 1 := by
    rw [_root_.zpow_sub, e3, mul_inv_cancel]
  have := sc_pow_eq_one hN e4
  have hj := j.2
  have hj' := j'.2
  ext; omega
theorem cover (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    {φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ} {Φ : A.ArchimedeanGLProduct → Matrix (Finset ι) (Finset ι) ℝ} {V : Set A.ArchimedeanGLProduct}
    (hV : ∀ (b : 𝔅ˣ) (m : ℤ) (x1 : A.ArchimedeanGLProduct) (x2 : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅), UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (UnitaryBaseChange.twistedNorm₂ b) →
        star x2 * UnitaryBaseChange.rat b * x2 ∈ tsupport φ → (S.θ x1)⁻¹ * (s₀⁻¹ * gk A b m) * x1 ∈ V → A.EllI (UnitaryBaseChange.twistedNorm₂ b))
    (hΦV : ∀ x ∉ V, Φ x = 0) (hreg : ∀ (b : 𝔅ˣ) x, φ (star x * UnitaryBaseChange.rat b * x) ≠ 0 → UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (UnitaryBaseChange.twistedNorm₂ b))
    (CF : Finset (Quotient (UnitaryBaseChange.twS 𝔅)))
    (hCF : ∀ q : Quotient (UnitaryBaseChange.twS 𝔅), UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (UnitaryBaseChange.twistedNorm₂ q.out) → A.EllI (UnitaryBaseChange.twistedNorm₂ q.out) →
      (∃ x, star x * UnitaryBaseChange.rat q.out * x ∈ tsupport φ) → q ∈ CF)
    (γ : g.H) (hγ : γ ∈ g.Γ) (x : g.H)
    (hF : g.tensorTestFunction₂ (fun y => w.φ Φ (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * γ * x) ≠ 0) :
    ∃ p : CF × Fin 2, ∃ β ∈ g.Γ, γ = (g.θ β)⁻¹ * rep g p.1.1 p.2 * β := by
  obtain ⟨b, m, rfl⟩ := gam_form hS hγ
  rw [tensor_twistedConj_eq_mul hS, ContinuousMulEquiv.apply_symm_apply] at hF
  have hA := left_ne_zero_of_mul hF
  have hB := right_ne_zero_of_mul hF
  simp only at hA hB
  have hR := hreg b _ hB
  have hzV : (S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * gk A b m) * (g.e x).1 ∈ V := by
    by_contra hz
    apply hA
    simp [UnitaryBaseChange.Sym.CoefficientSystem.φ, UnitaryBaseChange.Sym.sc, hΦV _ hz]
  have hE := hV b m _ _ hR (subset_tsupport _ hB) hzV
  obtain ⟨c, hc⟩ := cls_out b
  set q := Quotient.mk (UnitaryBaseChange.twS 𝔅) b
  have hn : UnitaryBaseChange.twistedNorm₂ b = c⁻¹ * UnitaryBaseChange.twistedNorm₂ q.out * c := by rw [hc]; exact nrmT_twisted_conj c _
  have hq : q ∈ CF := hCF q (by rw [hn, regS_conj] at hR; exact hR) (by rw [hn, ellI_conj_iff] at hE; exact hE)
    ⟨UnitaryBaseChange.rat c * (g.e x).2, by
      have : star (UnitaryBaseChange.rat c * (g.e x).2) * UnitaryBaseChange.rat q.out * (UnitaryBaseChange.rat c * (g.e x).2) =
          star (g.e x).2 * UnitaryBaseChange.rat (star c * q.out * c) * (g.e x).2 := by
        rw [star_mul, ← UnitaryBaseChange.Ct.rat_star]; simp only [map_mul]; group
      rw [this, ← hc]; exact subset_tsupport _ hB⟩
  have h0 := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2)
  refine ⟨(⟨q, hq⟩, ⟨(m % 2).toNat, by omega⟩), g.e.symm (gk A c (m / 2), UnitaryBaseChange.rat c), mem_gam hS c _, ?_⟩
  apply g.e.injective
  unfold rep
  rw [tw_gam hS, ContinuousMulEquiv.apply_symm_apply, ← hc]
  congr 2
  simp only [Fin.val_mk]
  omega
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
open scoped ComplexOrder in
theorem unit_root {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : Mᴴ * M = 1) {z : ℂ}
    (hz : M.charpoly.IsRoot z) : ‖z‖ = 1 := by
  have h0 : (scalar n z - M).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hz
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : M *ᵥ v = z • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
    rw [← hv0]
    ext a
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have h2 : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
  rw [h1, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h2
  have h3 : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.1 h)
  have h4 : star z * z = 1 := by
    have : star z * z * (star v ⬝ᵥ v) = 1 * (star v ⬝ᵥ v) := by rw [one_mul, mul_assoc]; exact h2
    exact mul_right_cancel₀ h3 this
  have h5 : Complex.normSq z = 1 := by
    have := Complex.normSq_eq_conj_mul_self (z := z)
    apply Complex.ofReal_injective
    rw [this]; simpa using h4
  rw [Complex.normSq_eq_norm_sq] at h5
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanUnitaryProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanUnitaryProduct A' ι κ} {w : S.CoefficientSystem δ} {t : A.I → GL (Fin N) ℂ → ℂ}
def unitConjAlgEquiv (u : 𝔅ˣ) : 𝔅 ≃ₐ[E] 𝔅 where
  toFun a := u⁻¹.val * a * u.val
  invFun a := u.val * a * u⁻¹.val
  left_inv a := by simp [mul_assoc]
  right_inv a := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_add' a b := by simp [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes, mul_assoc]
    simp
theorem minpoly_conj (u γ : 𝔅ˣ) : minpoly E (u⁻¹ * γ * u).val = minpoly E γ.val :=
  minpoly.algEquiv_eq (unitConjAlgEquiv (E := E) u) γ.val
theorem ell_iff (hN : 0 < N) (γ : 𝔅ˣ) (hd : (minpoly E γ.val).natDegree = N) :
    A.EllI γ ↔ ∀ i, ∀ z : ℂ, ((minpoly E γ.val).map (A.φ i)).IsRoot z → ‖z‖ = 1 := by
  unfold UnitaryBaseChange.Arc.EllI
  simp only [charpoly_psi A hN _ _ hd]
theorem reg_conj (u γ : 𝔅ˣ) (h : UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N γ) : UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (u⁻¹ * γ * u) := by
  unfold UnitaryBaseChange.IsRegularSemisimpleUnit; rw [minpoly_conj]; exact h
theorem ell_conj (hN : 0 < N) (u γ : 𝔅ˣ) (h : UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N γ) (hE : A.EllI γ) : A.EllI (u⁻¹ * γ * u) := by
  rw [ell_iff hN _ (reg_conj u γ h).2]
  rw [ell_iff hN _ h.2] at hE
  rw [minpoly_conj]; exact hE
theorem exW (hN : 0 < N) (hs : UnitaryBaseChange.SoftAt A) (hS : UnitaryBaseChange.UnitarySetting A g S w t) {f : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ} (hfc : HasCompactSupport f) :
    ∃ W, IsOpen W ∧ (S.K : Set A.ArchimedeanUnitaryProduct) ⊆ W ∧ ∀ (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (u v : A.ArchimedeanUnitaryProduct) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), v ∈ W →
      v = u⁻¹ * ga A b * u → x⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * x ∈ tsupport f → UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N b.1 → A.EllI b.1 := by
  obtain ⟨V₀, hV₀, hKV⟩ := exists_compact_superset S.cpt
  have hcv : Continuous fun (v : A.ArchimedeanUnitaryProduct) (i : A.I) => (v i).1.val := continuous_pi fun i =>
    Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply i))
  have hP := polyFin A hN hs (Subtype.val '' tsupport f) (hfc.image continuous_subtype_val)
    ((fun (v : A.ArchimedeanUnitaryProduct) (i : A.I) => (v i).1.val) '' V₀) (hV₀.image hcv)
  set P0 := {p : E[X] | ∃ γ : 𝔅ˣ, p = minpoly E γ.val ∧ UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N γ ∧
    (∃ x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅, x⁻¹ * UnitaryBaseChange.rat γ * x ∈ Subtype.val '' tsupport f) ∧
    ∃ z ∈ (fun (v : A.ArchimedeanUnitaryProduct) (i : A.I) => (v i).1.val) '' V₀, ∀ i, (A.ψ i γ.val).charpoly = (z i).charpoly}
  obtain ⟨i0, -⟩ := A.bij.2 (Classical.arbitrary (InfinitePlace E))
  have ex : ∀ p : E[X], ∃ (i : A.I) (z : ℂ), (¬ ∀ i, ∀ z : ℂ, (p.map (A.φ i)).IsRoot z → ‖z‖ = 1) →
      (p.map (A.φ i)).IsRoot z ∧ ‖z‖ ≠ 1 := fun p => by
    by_cases h : ∀ i, ∀ z : ℂ, (p.map (A.φ i)).IsRoot z → ‖z‖ = 1
    · exact ⟨i0, 0, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨i, z, h1, h2⟩ := h
      exact ⟨i, z, fun _ => ⟨h1, h2⟩⟩
  choose ip zp hp using ex
  let P := {p ∈ P0 | ¬ ∀ i, ∀ z : ℂ, (p.map (A.φ i)).IsRoot z → ‖z‖ = 1}
  have hPf : P.Finite := hP.subset fun p h => h.1
  refine ⟨interior V₀ ∩ ⋂ p ∈ P, {v : A.ArchimedeanUnitaryProduct | (scalar (Fin N) (zp p) - (v (ip p)).1.val).det ≠ 0}, ?_, ?_, ?_⟩
  · refine isOpen_interior.inter (hPf.isOpen_biInter fun p _ => ?_)
    have hc : Continuous fun v : A.ArchimedeanUnitaryProduct => (scalar (Fin N) (zp p) - (v (ip p)).1.val).det :=
      (continuous_const.sub (Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply _)))).matrix_det
    exact isOpen_ne_fun hc continuous_const
  · intro k hk
    refine ⟨hKV hk, Set.mem_iInter₂.2 fun p hp' => ?_⟩
    intro h0
    have hroot : (k (ip p)).1.val.charpoly.IsRoot (zp p) := by
      show Polynomial.eval _ _ = 0
      rw [Matrix.eval_charpoly]; exact h0
    exact (hp p hp'.2).2 (unit_root ((hS.K k).1 hk _) hroot)
  · rintro b u v x ⟨hv1, hv2⟩ rfl hx hR
    by_contra hne
    rw [ell_iff hN _ hR.2] at hne
    have hcp : ∀ i, ((u⁻¹ * ga A b * u) i).1.val.charpoly = (minpoly E b.1.val).map (A.φ i) := fun i => by
      have e1 : ((u⁻¹ * ga A b * u) i).1.val = ((u i).1)⁻¹.val * (A.ψ i b.1.val) * (u i).1.val := by
        simp only [Pi.mul_apply, Pi.inv_apply, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, archComponent_val₂]
      rw [e1, Matrix.coe_units_inv, charpoly_units_conj' (u i).1, charpoly_psi A hN i _ hR.2]
    have hmem : minpoly E b.1.val ∈ P := by
      refine ⟨⟨b.1, rfl, hR, ⟨x.1, _, hx, rfl⟩, _, ⟨_, interior_subset hv1, rfl⟩, fun i => ?_⟩, hne⟩
      rw [hcp, charpoly_psi A hN i _ hR.2]
    have h1 := Set.mem_iInter₂.1 hv2 _ hmem
    apply h1
    have h2 := (hp _ hne).1
    rw [← hcp] at h2
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at h2
    exact h2
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
theorem fd_one (T : Type) [Group T] [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] :
    IsFundamentalDomain (⊤ : Subgroup T) ({1} : Set T) Measure.count where
  nullMeasurableSet := (measurableSet_singleton _).nullMeasurableSet
  ae_covers := .of_forall fun x => ⟨⟨x⁻¹, trivial⟩, by
    show x⁻¹ * x ∈ _
    simp⟩
  aedisjoint := fun a b hab => by
    refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
    rintro x ⟨_, rfl, rfl⟩ ⟨_, rfl, h⟩
    refine hab (Subtype.ext ?_)
    have h' : b.1 * 1 = a.1 * 1 := h
    simpa using h'.symm
theorem out_conj {X : Type} [Group X] (b : X) : ∃ c, (ConjClasses.mk b).out = c⁻¹ * b * c := by
  have h : IsConj (ConjClasses.mk b).out b := Quotient.mk_out (s := IsConj.setoid X) b
  generalize (ConjClasses.mk b).out = o at h
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine ⟨c, ?_⟩
  subst hc
  group
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
def EllipticClassesMeetingSupport (f : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ) : Set (ConjClasses (UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅)) :=
  {q | UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N q.out.1 ∧ A.EllI q.out.1 ∧ ∃ x, x⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion q.out * x ∈ tsupport f}
variable {A} [SimpleTraceFormula.LG A.ArchimedeanUnitaryProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
theorem mk_mem_classes_of_regularSemisimple (hN : 0 < N) {f : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ} (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (hR : UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N b.1) (hE : A.EllI b.1)
    (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) (hx : x⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * x ∈ tsupport f) : ConjClasses.mk b ∈ EllipticClassesMeetingSupport A f := by
  obtain ⟨c, hc⟩ := out_conj b
  refine ⟨?_, ?_, (UnitaryBaseChange.rationalUnitaryInclusion c)⁻¹ * x, ?_⟩
  · rw [hc]; exact reg_conj c.1 b.1 hR
  · rw [hc]; exact ell_conj hN c.1 b.1 hR hE
  · rw [hc]
    convert hx using 1
    rw [map_mul, map_mul, map_inv]
    group
theorem sigU_eq (hN : 0 < N) {t : A.I → GL (Fin N) ℂ → ℂ} (hcls : ∀ i x y, t i (x * y) = t i (y * x))
    (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (f : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ) [Fintype (EllipticClassesMeetingSupport A fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1)]
    (hG : ∀ b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅, UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N b.1 → A.EllI b.1 → ¬ A.Good b.1 →
      UnitaryBaseChange.discreteQuotientIntegral ((Subgroup.centralizer {b}).map UnitaryBaseChange.rationalUnitaryInclusion) μ (fun x => f (x⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * x).1) = 0) :
    A.UnitaryGeometricSum μ (A.chi t) f = ∑ q : EllipticClassesMeetingSupport A (fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1), (∏ i, t i (A.gl i q.1.out.1)) *
      UnitaryBaseChange.discreteQuotientIntegral (RationalTorusImage (E := E) q.1.out) μ (fun z => f (z⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion q.1.out * z).1) := by
  unfold UnitaryBaseChange.Arc.UnitaryGeometricSum
  rw [finsum_eq_sum_of_support_subset (s := (EllipticClassesMeetingSupport A fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1).toFinset), ← Finset.sum_set_coe]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hq' := q.2
    by_cases hg : A.Good q.1.out.1
    · rw [if_pos hg, chi_eq A hN t hcls _ hq'.1.1 hq'.1.2]
    · rw [if_neg hg, hG q.1.out hq'.1 hq'.2.1 hg, mul_zero]
  · intro q hq
    rw [Function.mem_support] at hq
    by_cases hg : A.Good q.out.1
    · rw [if_pos hg] at hq
      have hD := right_ne_zero_of_mul hq
      have : ∃ z : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅, f (z⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion q.out * z).1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hD
        simp only [h, UnitaryBaseChange.discreteQuotientIntegral, integral_zero]
      obtain ⟨z, hz⟩ := this
      rw [Set.coe_toFinset]
      exact ⟨⟨hg.1.separable, hg.2.1⟩, hg.2.2, z, subset_tsupport _ hz⟩
    · rw [if_neg hg] at hq
      exact absurd rfl hq
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem geoU (hN : 0 < N) (hlef : UnitaryBaseChange.EulerPoincareLefschetz) (hs : UnitaryBaseChange.SoftAt A) (hP : UnitaryBaseChange.EllipticOrbitsProperAt A) (hF : UnitaryBaseChange.FinAt A)
    [SimpleTraceFormula.LG A.ArchimedeanUnitaryProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)] (A' ι κ δ : Type) [NormedRing A'] [NormedAlgebra ℝ A']
    [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] :
    ∀ g (S : UnitaryBaseChange.Sym A.ArchimedeanUnitaryProduct A' ι κ) (w : S.CoefficientSystem δ) t, UnitaryBaseChange.UnitarySetting A g S w t → ∀ f : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ,
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1) →
    (∀ (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), f (x⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * x).1 ≠ 0 → UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N b.1) →
    (∀ b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅, UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N b.1 → A.EllI b.1 → ¬ A.Good b.1 →
      UnitaryBaseChange.discreteQuotientIntegral ((Subgroup.centralizer {b}).map UnitaryBaseChange.rationalUnitaryInclusion) g.μf (fun x => f (x⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * x).1) = 0) →
    ∃ V, IsOpen V ∧ (S.K : Set A.ArchimedeanUnitaryProduct) ⊆ V ∧ ∀ Φ, UnitaryBaseChange.EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) →
      ∫ x in g.D, SimpleTraceFormula.AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ (1⁻¹ * x)) fun x => f x.1) (g.θ x) x ∂g.μ =
        A.UnitaryGeometricSum g.μf (A.chi t) f := by
  intro g S w t hS f hfl hR hG
  haveI := g.hG
  haveI := g.hf
  have hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)) := hs.2.2.2.2.2.2.1
  set f' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ := fun x => f x.1 with hf'
  have hfc : HasCompactSupport f' := hfl.2
  have hcont : Continuous f' := hfl.1.continuous
  have hI : (EllipticClassesMeetingSupport A f').Finite := hF.2 _ hfc
  letI : Fintype (EllipticClassesMeetingSupport A f') := hI.fintype
  have hq : ∀ q : EllipticClassesMeetingSupport A f', ∃ y k, (S.θ y)⁻¹ * ga A q.1.out * y = k ∧ S.Ell k ∧
      (w.I * w.W k).trace = ∏ i, t i (A.gl i q.1.out.1) := fun q =>
    archU A hS hN _ q.1.out.1 q.2.1 q.2.2.1 fun i => rfl
  choose y k hk hE htr using hq
  have hlq := fun q => hlef A.ArchimedeanUnitaryProduct A' ι κ S g.μG inferInstance inferInstance (k q) (hE q)
  choose Vq hVo hVK hV1 using hlq
  obtain ⟨W, hWo, hWK, hW⟩ := exW (A := A) (g := g) (w := w) (t := t) hN hs hS hfc
  refine ⟨W ∩ ⋂ q, Vq q, hWo.inter (isOpen_iInter_of_finite hVo), fun x hx =>
    ⟨hWK hx, Set.mem_iInter.2 fun q => hVK q hx⟩, fun Φ hΦ hsupp => ?_⟩
  set F := g.tensorTestFunction₂ (fun x => w.φ Φ (1⁻¹ * x)) f' with hF'
  have hFv : ∀ (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (x : g.H), F (x⁻¹ * gm g b * x) = w.φ Φ ((g.e x).1⁻¹ * ga A b * (g.e x).1) *
      f' ((g.e x).2⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * (g.e x).2) := fun b x => by
    simp only [hF', UnitaryBaseChange.Glob.tensorTestFunction₂, map_mul, map_inv, e_gm, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
      inv_one, one_mul]
  have hcls : ∀ (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (x : g.H), F (x⁻¹ * gm g b * x) ≠ 0 → ConjClasses.mk b ∈ EllipticClassesMeetingSupport A f' := fun b x h => by
    rw [hFv] at h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have hreg := hR b _ h2
    have hv : (g.e x).1⁻¹ * ga A b * (g.e x).1 ∈ W ∩ ⋂ q, Vq q := by
      by_contra hn
      apply h1
      simp [UnitaryBaseChange.Sym.CoefficientSystem.φ, UnitaryBaseChange.Sym.sc, hsupp _ hn]
    exact mk_mem_classes_of_regularSemisimple hN b hreg (hW b _ _ _ hv.1 rfl (subset_tsupport _ h2) hreg) _ (subset_tsupport _ h2)
  have hFc : Continuous F := by
    refine Continuous.mul ?_ (hcont.comp (continuous_snd.comp g.e.continuous))
    exact (cont_phi w hΦ).comp (continuous_const.mul (continuous_fst.comp g.e.continuous))
  have hoi := fun q : EllipticClassesMeetingSupport A f' => oiU hS hinj q.1.out (hP.2 q.1.out q.2.1 q.2.2.1) hΦ hcont hfc (y q) (k q) (hk q) (hE q)
    (hV1 q Φ hΦ fun x hx => hsupp x fun h => hx (Set.mem_iInter.1 h.2 q))
  have hd : ∀ q : EllipticClassesMeetingSupport A f', DiscreteTopology (RationalStabiliser₂ (A := A) g q.1.out) := fun q => (dsc_Tb_unitary _).disc
  have hcl : ∀ q : EllipticClassesMeetingSupport A f', IsClosed (RationalStabiliser₂ (A := A) g q.1.out : Set g.H) := fun q => Subgroup.isClosed_of_discrete
  have hlg : ∀ q : EllipticClassesMeetingSupport A f', SimpleTraceFormula.LG (RationalStabiliser₂ (A := A) g q.1.out) := fun q => SimpleTraceFormula.LG.sub _ (hcl q)
  have huh : ∀ q : EllipticClassesMeetingSupport A f', SimpleTraceFormula.IsTwoSidedHaarMeasure (Measure.count : Measure (RationalStabiliser₂ (A := A) g q.1.out)) := fun q => UnitaryBaseChange.Ct.uh_count_of_discreteTopology _
  have hcnt : ∀ q : EllipticClassesMeetingSupport A f', Countable (RationalStabiliser₂ (A := A) g q.1.out) := fun q =>
    Function.Injective.countable (f := fun s : RationalStabiliser₂ (A := A) g q.1.out => (⟨s.1, s.2.1⟩ : g.Γ))
      fun a b h => Subtype.ext (congrArg (fun x : g.Γ => x.1) h)
  have key := SimpleTraceFormula.geo g.H g.μ g.Γ g.D g.hD (MonoidHom.id _) continuous_id (fun γ h => h) F hFc.measurable (EllipticClassesMeetingSupport A f')
    (fun q => RationalStabiliser₂ (A := A) g q.1.out) (fun q => Measure.count) (fun q => (RationalStabiliser₂ (A := A) g q.1.out).subtype)
    (fun q => ⊤) (fun q => {1}) (fun q => gm g q.1.out)
    (fun q => ⟨(hcl q).isClosedEmbedding_subtypeVal, fd_one _, by simp, gm_mem hS _, fun s => s.2.2,
      fun b => by rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]; exact Iff.rfl, (hoi q).1⟩)
    (fun q q' b hb h => by
      obtain ⟨c, rfl⟩ := gm_form hS hb
      have h' : (gm g c)⁻¹ * gm g q.1.out * gm g c = gm (A := A) g q'.1.out := h
      rw [← map_inv, ← map_mul, ← map_mul] at h'
      have h2 := gm_inj hinj h'
      refine Subtype.ext (Quotient.out_equiv_out.1 (?_ : IsConj q.1.out q'.1.out))
      exact isConj_iff.2 ⟨c⁻¹, by rw [← h2]; group⟩)
    (fun γ hγ x h => by
      obtain ⟨b, rfl⟩ := gm_form hS hγ
      have hm := hcls b x h
      obtain ⟨c, hc⟩ := out_conj b
      refine ⟨⟨_, hm⟩, gm g c⁻¹, gm_mem hS _, ?_⟩
      show gm g b = (gm g c⁻¹)⁻¹ * gm g (ConjClasses.mk b).out * gm g c⁻¹
      rw [hc, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group)
  have e : (fun x => SimpleTraceFormula.AutomorphicKernel g.Γ F (g.θ x) x) = fun x => ∑' γ : g.Γ, F (((MonoidHom.id g.H) x)⁻¹ * γ * x) := by
    funext x
    rw [th_id hS]
    rfl
  rw [e, key, sigU_eq hN hS.cls g.μf f hG]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : (Measure.count : Measure (RationalStabiliser₂ (A := A) g q.1.out)).real {1} = 1 := by simp [Measure.real]
  rw [h1, Complex.ofReal_one, one_mul, ← htr q]
  exact (hoi q).2
end UnitaryBaseChange.UnitaryGeometricSide
end
end
