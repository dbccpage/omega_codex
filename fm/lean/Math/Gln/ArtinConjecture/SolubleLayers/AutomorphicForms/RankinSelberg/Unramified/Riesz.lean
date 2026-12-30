import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Local
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertTestFunctions.Unfolding
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SymmetricSpace.InvariantMeasure
noncomputable section
set_option maxHeartbeats 1000000
namespace ArtinSoluble.X.A12.Unr.RieszInertPlace
open MeasureTheory Filter Topology ComplexConjugate

section
open AutomorphicRepresentationsGL
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB AutomorphicRepresentationsGL.Lc LocalHarmonicAnalysis.Jac SymmetricPowerDeduction.Loc WeilDeligneTheory

theorem riesz {x n} (σ : LocalCorrespondence.Irr x n) (B : σ.V →ₗ[ℂ] σ.V →ₗ⋆[ℂ] ℂ) (inv : ∀ g y z, B (σ.π g y) (σ.π g z) = B y z) (zero : ∀ y, B y y = 0 → y = 0)
    (ξ : σ.V →ₗ[ℂ] ℂ) (sm : ∀ᶠ g in 𝓝 (1 : x.G n), ∀ y, ξ (σ.π g y) = ξ y) : ∃ z, ∀ y, B y z = ξ y := by
  have g := ArtinGaloisProofs.DualRepresentationUniqueness.good σ
  have i := sd_irr LocalHarmonicAnalysis.GelfandKazhdan.small_GL (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL _ σ.π g.1 g.2) g.2
  have e (g z) : σ.π.dual g (B.flip z) = B.flip (σ.π g z) := LinearMap.ext fun y => (inv g (σ.π g⁻¹ y) z).symm.trans (by simp)
  let T : σ.V →ₗ⋆[ℂ] sd σ.π := B.flip.codRestrict _ fun z => (smooth_iff.1 g.1 z).mono fun g h => (e g z).trans (congrArg _ h)
  obtain h | h := i.2 (LinearMap.range T) (by rintro g _ ⟨z, rfl⟩; exact ⟨σ.π g z, Subtype.ext (e g z).symm⟩)
  · refine ⟨0, fun y => ?_⟩
    rw [zero y (congrArg (·.1 y) (show T y = 0 from h.le ⟨y, rfl⟩))]; simp
  obtain ⟨z, h⟩ := h.ge (x := ⟨ξ, sm.mono fun g h => LinearMap.ext fun y => (h (σ.π g⁻¹ y)).symm.trans (by simp)⟩) trivial
  exact ⟨z, fun y => congrArg (·.1 y) h⟩
end

theorem near {K : Type} [NormedField K] [CharZero K] {n : ℕ} (c : K ≃+* K) (ct : Continuous c) (cc : ∀ a, c (c a) = a) {s : Matrix (Fin n) (Fin n) K} (hs : s * s.map c = 1)
    {P : GL (Fin n) K → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∀ᶠ t in 𝓝 s, t * t.map c = 1 → ∃ g, P g ∧ g.1⁻¹ * s * g.1.map c = t := by
  let A (t : Matrix (Fin n) (Fin n) K) := (2 : K)⁻¹ • (1 + s * t.map c)
  have l : Tendsto A (𝓝 s) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp only [A, hs]; module)
  have l' := (continuousAt_matrix_inv (1 : Matrix (Fin n) (Fin n) K) (by simpa using continuousAt_inv₀ (one_ne_zero (α := K)))).tendsto.comp l
  rw [inv_one] at l'
  rw [Units.isInducing_embedProduct.nhds_eq_comap, eventually_comap] at h
  filter_upwards [(l.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp l')).eventually h,
    ((continuous_id.matrix_det.tendsto _).comp l).eventually_ne (b₂ := 0) (by simp)] with t p (d : (A t).det ≠ 0) ht
  refine ⟨⟨A t, (A t)⁻¹, Matrix.mul_nonsing_inv _ d.isUnit, Matrix.nonsing_inv_mul _ d.isUnit⟩, p _ rfl, ?_⟩
  have e : (A t).map c = (2 : K)⁻¹ • (1 + s.map c * t) := by
    ext i j; by_cases h : i = j <;> simp [A, Matrix.mul_apply, cc, map_ofNat, h, mul_add]
  have : s * (A t).map c = A t * t := by
    rw [e, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, ← mul_assoc, hs, mul_assoc, mul_eq_one_comm.1 ht, add_comm]
  dsimp only
  rw [mul_assoc, this, Matrix.nonsing_inv_mul_cancel_left _ _ d.isUnit]

open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G) {n m : ℕ}

theorem integrable {μ : Measure (Q.BorelMatrixSpace n)} [IsFiniteMeasureOnCompacts μ] {f : Q.BorelMatrixSpace n → ℂ} (z : ∀ s, ¬ Q.InLocalSymmetricSpace s → f s = 0) (cp : HasCompactSupport f)
    (sm : ∀ᶠ g : Q.x.G n in 𝓝 1, ∀ s, f (Q.act s g.1) = f s) : Integrable f μ := by
  have : BorelSpace (Q.BorelMatrixSpace n) := ⟨rfl⟩
  have : CharZero Q.x.K := charZero_of_injective_algebraMap (algebraMap k _).injective
  have c : ContinuousOn f {s | Q.InLocalSymmetricSpace s} := fun s h => tendsto_const_nhds.congr' <| eventually_nhdsWithin_iff.2 <|
    (near Q.σ Q.cont (ArtinGaloisProofs.NormalisedInvariantMeasureExistence.sig_sig Q) h sm).mono fun t k h => (k h).elim fun g k => (k.1 s).symm.trans (congrArg f k.2)
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 <| (c.mono <| closure_minimal (Function.support_subset_iff'.2 z) <|
    isClosed_eq (continuous_id.matrix_mul (continuous_id.matrix_map Q.cont)) continuous_const).integrableOn_compact cp

theorem act_mul (s : Q.BorelMatrixSpace n) (g h : Q.x.G n) : Q.act (Q.act s g.1) h.1 = Q.act s (g * h).1 := by
  simp only [QL.act, Units.val_mul, Matrix.mul_inv_rev, ArtinGaloisProofs.NormalisedInvariantMeasureExistence.conjMatrix_mul₃, mul_assoc]

open ArtinGaloisProofs.InertUnfolding in
theorem phi_tr {σ : LocalCorrespondence.Irr Q.x (m + 1)} (d : Q.Dist σ) {W} (h : W ∈ σ.Wh Q.Dx.ψ) (g s) : Q.InertTestFunctionOfWhittaker (Q.tr g W) s = Q.InertTestFunctionOfWhittaker W (Q.act s g.1) := by
  have k : Q.tr g W ∈ σ.Wh Q.Dx.ψ := by obtain ⟨Λ, y, h, rfl⟩ := h; exact ⟨Λ, σ.π g y, h, by ext; simp [QL.tr]⟩
  by_cases e : ∃ a : Q.x.G (m + 1), Q.act 1 a.1 = s
  · obtain ⟨a, rfl⟩ := e
    rw [RieszInertPlace.act_mul, whittakerOrbitFunction_act_eq_period Q σ d _ h, whittakerOrbitFunction_act_eq_period Q σ d _ k]
    exact congrArg _ (funext fun _ => congrArg W (mul_assoc ..))
  rw [QL.InertTestFunctionOfWhittaker, QL.InertTestFunctionOfWhittaker, dif_neg e, dif_neg fun ⟨a, h⟩ => e ⟨a * g⁻¹, by rw [← RieszInertPlace.act_mul, h, RieszInertPlace.act_mul, mul_inv_cancel, Units.val_one, act_one_right]⟩]

theorem exists_localValue₂ {μ : Measure (Q.BorelMatrixSpace (m + 1))} (fin : IsFiniteMeasureOnCompacts μ) (hμ : ∀ g : Q.x.G (m + 1), μ.map (fun s : Q.BorelMatrixSpace (m + 1) => (Q.act s g.val : Q.BorelMatrixSpace (m + 1))) = μ)
    {ω Φ} (t : Q.Test ω Φ) {σ : LocalCorrespondence.Irr Q.x (m + 1)} (gen : σ.Generic) (o : X.Kir.Ok (v := Q.x.v) (σ.Wh Q.Dx.ψ)) (d : Q.Dist σ)
    (lin : ∀ X ∈ σ.Wh Q.Dx.ψ, ∀ Y ∈ σ.Wh Q.Dx.ψ, ∀ c : ℂ, Q.per (X + c • Y) = Q.per X + c * Q.per Y) : ∃ b, Q.IsInertWhittakerValue μ Φ σ b := by
  obtain ⟨Λ, B, -, rg, hB, inv, zero⟩ := o.form gen
  obtain ⟨κ, κ0, hκ⟩ := X.Kir.kirillovProduct_eq_mul_innerProduct Q.Dx m
  obtain ⟨off, ⟨V, nb, hV⟩, cp, -⟩ := t
  let W (y) (g : Q.x.G (m + 1)) := Λ (σ.π g y)
  have mem (y) : W y ∈ σ.Wh Q.Dx.ψ := rg.ge ⟨y, rfl⟩
  have tr (g y) : Q.tr g (W y) = W (σ.π g y) := by ext; simp [W, QL.tr]
  have sm : ∀ᶠ g : Q.x.G (m + 1) in 𝓝 1, g.1 ∈ V := (Units.continuous_val.tendsto (1 : Q.x.G (m + 1))).eventually nb
  have int (y) : Integrable (fun s => Φ s * conj (Q.InertTestFunctionOfWhittaker (W y) s)) μ := integrable Q (fun s h => by rw [off s h, zero_mul]) cp.mul_right <| by
    filter_upwards [sm, (σ.smooth y).mem_nhds (x := 1) (by simp)] with g v (e : _ = y) s
    rw [hV s _ v, ← phi_tr Q d (mem y), tr, e]
  let ξ (y) := conj (κ⁻¹ * ∫ s, Φ s * conj (Q.InertTestFunctionOfWhittaker (W y) s) ∂μ)
  have add (y z) (c : ℂ) : ξ (y + c • z) = ξ y + c * ξ z := by
    have e (s) : Q.InertTestFunctionOfWhittaker (W (y + c • z)) s = Q.InertTestFunctionOfWhittaker (W y) s + Q.InertTestFunctionOfWhittaker (W z) s * c := by
      unfold QL.InertTestFunctionOfWhittaker; split_ifs
      · rw [tr, tr, tr, mul_comm, ← lin _ (mem _) _ (mem _)]; exact congrArg _ (by ext; simp [W])
      · simp
    simp only [ξ, e, map_add, map_mul, mul_add, ← mul_assoc]
    rw [integral_add (int y) ((int z).mul_const _), integral_mul_const, map_add, map_mul, Complex.conj_conj]; ring
  have z0 : ξ 0 = 0 := by simpa using add 0 0 1
  obtain ⟨z, h⟩ := riesz σ B inv zero ⟨⟨ξ, fun y z => by simpa using add y z 1⟩, fun c y => by simpa [z0] using add 0 y c⟩ <| sm.mono fun g v y => by
    refine congrArg (fun a => conj (κ⁻¹ * a)) (Eq.trans ?_ (ArtinGaloisProofs.InertUnfolding.integ_act Q μ g (hμ g) _).symm)
    simp only [hV _ _ v, ← phi_tr Q d (mem y), tr]
  refine ⟨_, W z, mem z, fun _ k => ?_, rfl⟩
  obtain ⟨y, rfl⟩ := rg.le k
  refine (hκ _ _).trans ?_
  rw [← X.Kir.conj_whittakerInnerProduct, hB, h]
  exact (congrArg _ (Complex.conj_conj _)).trans (mul_inv_cancel_left₀ κ0 _)

end ArtinSoluble.X.A12.Unr.RieszInertPlace
