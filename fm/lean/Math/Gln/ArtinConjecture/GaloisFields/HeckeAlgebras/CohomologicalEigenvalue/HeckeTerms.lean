import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.Eigenvalue
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.ClosedForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.HeckeTermCochains
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem cob_hom {I A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) (s : List I) :
    ∀ c : List I → A, cob (fun t => g (c t)) s = g (cob c s) := by
  induction s with
  | nil => intro c; simp [cob]
  | cons x s ih =>
    intro c
    simp only [cob, map_sub]
    rw [ih (fun t => c (x :: t))]

theorem cob_sum {I A : Type} [AddCommGroup A] [Module ℂ A] (s : List I) :
    ∀ c : List I → A, cob c s = ∑ k : Fin s.length, ((-1 : ℂ) ^ k.val) • c (s.eraseIdx k.val) := by
  induction s with
  | nil => intro c; simp [cob]
  | cons x s ih =>
    intro c
    simp only [cob, List.length_cons, Fin.sum_univ_succ, ih, Fin.val_zero, Fin.val_succ, List.eraseIdx_cons_zero,
      List.eraseIdx_cons_succ, pow_zero, one_smul, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
      sub_eq_add_neg]

theorem ptγ_mem (γ : GL (Fin N) K) : ptγ X γ ∈ X.cone := fun σ => by
  show (hm (un _)).PosDef
  rw [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (isHermitian_mul_conjTranspose_self _)]
  exact Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_of_isUnit (γ.isUnit.map σ.1.mapMatrix))

theorem ptγ_mul (g γ : GL (Fin N) K) : ptγ X (g * γ) = X.act g (ptγ X γ) := by
  funext σ
  show un _ = un (_ * hm (ptγ X γ σ) * _)
  rw [show hm (ptγ X γ σ) = γ.val.map σ.1 * (γ.val.map σ.1)ᴴ from
    ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (isHermitian_mul_conjTranspose_self _)]
  simp only [Units.val_mul, Matrix.map_mul, conjTranspose_mul, mul_assoc]

theorem realCoords_add (A B : Matrix (Fin N) (Fin N) ℂ) : un (A + B) = un A + un B := by
  funext a b; simp [un]; ring

theorem realCoords_smul (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) : un (r • A) = r • un A := by
  funext a b; simp [un]; ring

def hermitianActionLinearMap (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' x y := by
    funext σ
    show un _ = un _ + un _
    rw [← realCoords_add]
    congr 1
    rw [← add_mul, ← mul_add]
    congr 2
    simpa using ArtinGaloisProofs.DeRhamCocycleStokes.hermitianMatrix_smul_add_smul 1 1 (x σ) (y σ)
  map_smul' r x := by
    funext σ
    show un _ = r • un _
    rw [← realCoords_smul]
    congr 1
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    simpa using ArtinGaloisProofs.DeRhamCocycleStokes.hermitianMatrix_smul_add_smul r 0 (x σ) (x σ)

theorem pt_act (g : GL (Fin N) K) {n : ℕ} (y : Fin (n + 1) → X.H) (t : Fin n → ℝ) :
    X.pt (fun i => X.act g (y i)) t = X.act g (X.pt y t) := by
  show _ = hermitianActionLinearMap X g (y 0 + ∑ i, t i • (y i.succ - y 0))
  simp only [map_add, map_sum, map_smul, map_sub]
  rfl

variable {X}

theorem integ {dual : Bool} {n : ℕ} {η : X.ValuedDifferentialForm n} (hη : X.Closed dual η) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 1) → X.H)
    (hy : ∀ i, y i ∈ X.cone) (w : Fin n → X.H) :
    IntegrableOn (fun t => η (X.pt y t) a w) (Setup.simp n) :=
  ((continuous_eval_const w).comp_continuousOn ((hη.smooth a).continuousOn.comp
    (ArtinGaloisProofs.DeRhamCocycleStokes.pt_cont X y).continuousOn fun _ ht => ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht)).integrableOn_compact
      (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n)

theorem dRv_act {n : ℕ} {η : X.ValuedDifferentialForm n} (hη : X.Closed false η) (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N)
    (y : Fin (n + 1) → X.H) (hy : ∀ i, y i ∈ X.cone) :
    X.straightSimplexDeRhamMap η (iK K N g * a) (fun i => X.act g (y i)) = X.ρ false g *ᵥ X.straightSimplexDeRhamMap η a y := by
  let L : (X.δ → ℂ) →L[ℂ] (X.δ → ℂ) := LinearMap.toContinuousLinearMap (X.ρ false g).mulVecLin
  show _ = L (∫ t in Setup.simp n, η (X.pt y t) a (fun i => y i.succ - y 0))
  rw [← L.integral_comp_comm (integ hη a y hy _)]
  refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun t ht => ?_
  show η (X.pt (fun i => X.act g (y i)) t) (iK K N g * a) (fun i => X.act g (y i.succ) - X.act g (y 0)) = _
  rw [pt_act, show (fun i : Fin n => X.act g (y i.succ) - X.act g (y 0)) = fun i => X.act g (y i.succ - y 0) from
    funext fun i => ((hermitianActionLinearMap X g).map_sub _ _).symm]
  exact hη.eqv g _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht) a _

theorem dRv_lev {n : ℕ} {η : X.ValuedDifferentialForm n} (hη : X.Closed false η) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) (a : FiniteAdelicGeneralLinear₂ K N)
    (y : Fin (n + 1) → X.H) (hy : ∀ i, y i ∈ X.cone) : X.straightSimplexDeRhamMap η (a * u) y = X.straightSimplexDeRhamMap η a y := by
  refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun t ht => ?_
  simp only [hη.lev u hu _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht)]

theorem dRγ_map {n : ℕ} {η : X.ValuedDifferentialForm n} (hη : X.Closed false η) (g : GL (Fin N) K) (s : List (GL (Fin N) K))
    (a : FiniteAdelicGeneralLinear₂ K N) : dRγ X η (s.map (g * ·)) (iK K N g * a) = X.ρ false g *ᵥ dRγ X η s a := by
  unfold dRγ
  by_cases h : s.length = n + 1
  · rw [dif_pos h, dif_pos (by simpa using h), ← dRv_act hη g a _ fun i => ptγ_mem X _]
    congr 1
    funext i
    simp [ptγ_mul]
  · rw [dif_neg h, dif_neg (by simpa using h), mulVec_zero]

theorem dRγ_lev {n : ℕ} {η : X.ValuedDifferentialForm n} (hη : X.Closed false η) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U)
    (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) : dRγ X η s (a * u) = dRγ X η s a := by
  unfold dRγ
  by_cases h : s.length = n + 1
  · rw [dif_pos h, dif_pos h, dRv_lev hη hu a _ fun i => ptγ_mem X _]
  · rw [dif_neg h, dif_neg h]

theorem dRγ_cob {n : ℕ} {η : X.ValuedDifferentialForm n} (hη : X.Closed0 false η) (s : List (GL (Fin N) K)) :
    cob (dRγ X η) s = 0 := by
  funext a
  rw [cob_sum, Finset.sum_apply]
  by_cases h : s.length = n + 2
  · rw [← (finCongr h).symm.sum_comp]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      (ArtinGalois.Z.deRhamCochainIsCocycle_holds K N X false n η hη a (fun i => ptγ X (s.get ⟨i.val, by omega⟩)) fun i => ptγ_mem X _)
    rw [Pi.smul_apply]
    have hk : (s.eraseIdx k.val).length = n + 1 := by
      rw [List.length_eraseIdx]; have := k.isLt; split_ifs <;> omega
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    unfold dRγ
    rw [dif_pos hk]
    congr 2
    funext i
    simp only [List.get_eq_getElem, List.getElem_eraseIdx, Function.comp_apply]
    by_cases hik : i.val < k.val
    · simp [hik, Fin.succAbove_of_castSucc_lt k i hik]
    · simp [hik, Fin.succAbove_of_le_castSucc k i (le_of_not_gt hik)]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hk : (s.eraseIdx k.val).length ≠ n + 1 := by
      rw [List.length_eraseIdx]; have := k.isLt; split_ifs <;> omega
    simp [dRγ, dif_neg hk]

variable (X)
def DoubleCosetHeckeSum₂ {δ : Type} (F : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) : (FiniteAdelicGeneralLinear₂ K N → δ → ℂ) →+ (FiniteAdelicGeneralLinear₂ K N → δ → ℂ) where
  toFun f a := ∑ x ∈ F, f (a * x.out)
  map_zero' := by funext a; simp
  map_add' f g := by funext a; simp [Finset.sum_add_distrib]

theorem smul_coset (u : FiniteAdelicGeneralLinear₂ K N) (x : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∃ w : X.U, u * x.out = (u • x).out * w.1 := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul X.U (u * x.out)
  refine ⟨w⁻¹, ?_⟩
  rw [show u • x = QuotientGroup.mk (u * x.out) by
    conv_lhs => rw [← QuotientGroup.out_eq' x, MulAction.Quotient.smul_mk, smul_eq_mul], hw]
  simp

theorem mk_smul_coset {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) (x : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    DoubleCoset.mk X.U X.U (u • x).out = DoubleCoset.mk X.U X.U x.out := by
  obtain ⟨w, hw⟩ := smul_coset X u x
  refine ((CompatibilityTheory.DoubleCoset.eq X.U X.U _ _).2 ⟨u, hu, (w : FiniteAdelicGeneralLinear₂ K N)⁻¹, X.U.inv_mem w.2, ?_⟩).symm
  simp [hw]

theorem isCx_Td_doubleCoset {δ : Type} [Fintype δ] [DecidableEq δ] (V : GL (Fin N) K →* Matrix δ δ ℂ)
    (d : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) (F : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U))
    (hF : ∀ x, x ∈ F ↔ DoubleCoset.mk X.U X.U x.out = d) {θ : AdelicCochain K N ℂ δ} (h : IsComplexCochain V X.U θ) :
    IsComplexCochain V X.U (fun t => DoubleCosetHeckeSum₂ X F (θ t)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [h.nil]
  · intro γ s a
    show (∑ x ∈ F, θ (s.map (γ * ·)) (iK K N γ * a * x.out)) ᵥ* V γ = ∑ x ∈ F, θ s (a * x.out)
    rw [Matrix.sum_vecMul]
    simp only [mul_assoc, h.left]
  · intro u hu s a
    show ∑ x ∈ F, θ s (a * u * x.out) = ∑ x ∈ F, θ s (a * x.out)
    refine Finset.sum_equiv (MulAction.toPerm u) (fun x => ?_) fun x _ => ?_
    · simp [hF, mk_smul_coset X hu]
    · obtain ⟨w, hw⟩ := smul_coset X u x
      rw [MulAction.toPerm_apply, mul_assoc, hw, ← mul_assoc, h.right w.1 w.2]

end ArtinGaloisProofs.HeckeTermCochains

namespace ArtinGalois.HeckeEigenStandardLevel
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)
open ArtinGaloisProofs.HeckeTermCochains

theorem serJ_holds : ArtinGalois.HeckeEigenStandardLevel.HeckeTermsEqPairingOfComparison := by
  unfold ArtinGalois.HeckeEigenStandardLevel.HeckeTermsEqPairingOfComparison
  intro hLP hDC hS0
  unfold ArtinGalois.HeckeEigenStandardLevel.HeckeTermsEqPairing
  intro K _ _ N X E _ _ e Φ 𝒱 k eq hM hStd L hL φ hφ η ϑ hϑ hex ξ hξ D η' z' hD hη' hPD hval d
  obtain ⟨θ₀, hθ₀, hcob⟩ := hex
  have hfin := hDC K N X.U X.opn X.cptU d
  set F := hfin.toFinset with hFdef
  have hF : ∀ x, x ∈ F ↔ DoubleCoset.mk X.U X.U x.out = d := fun x => hfin.mem_toFinset
  have hT : ∀ f : AdelicCochain K N ℂ (E → 𝒱.d),
      (fun t a => ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (_ : DoubleCoset.mk X.U X.U x.out = d), f t (a * x.out)) =
        fun t => DoubleCosetHeckeSum₂ X F (f t) := fun f => funext fun t => funext fun a => finsum_mem_eq_finite_toFinset_sum _ hfin
  set ω := X.conv φ d ϑ
  have hω : X.Closed false ω := (hS0 K N X).2 φ d X.q ϑ hφ hϑ
  have hω0 : X.Closed0 false ω := ⟨hω.smooth, hω.eqv, hω.lev, hω.scale, hω.basic, hω.closed⟩
  have hn : X.q + 1 ≠ 0 := by omega
  let R : (FiniteAdelicGeneralLinear₂ K N → X.δ → ℂ) →+ (FiniteAdelicGeneralLinear₂ K N → (E → 𝒱.d) → ℂ) :=
    { toFun := fun f a j => f a (eq.symm j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hW : IsComplexCochain (complexTwistedRep e 𝒱 k) X.U (fun s => R (dRγ X ω s)) := by
    refine ⟨?_, ?_, ?_⟩
    · funext a j
      show dRγ X ω [] a (eq.symm j) = 0
      simp [dRγ]
    · intro γ s a
      have hr : (fun j => dRγ X ω (s.map (γ * ·)) (iK K N γ * a) (eq.symm j)) =
          (fun j => dRγ X ω s a (eq.symm j)) ᵥ* complexTwistedRep e 𝒱 k γ⁻¹ := by
        funext j
        rw [dRγ_map hω, Matrix.mulVec, Matrix.vecMul, dotProduct, dotProduct, ← eq.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hM.2.2.2.2, eq.apply_symm_apply, eq.apply_symm_apply, mul_comm]
      show (fun j => dRγ X ω (s.map (γ * ·)) (iK K N γ * a) (eq.symm j)) ᵥ* _ = _
      rw [hr, Matrix.vecMul_vecMul, ← map_mul, inv_mul_cancel, map_one, Matrix.vecMul_one]
      rfl
    · intro u hu s a
      funext j
      exact congrFun (dRγ_lev hω hu s a) _
  have hWc : cob (fun s => R (dRγ X ω s)) = 0 := funext fun s => by
    rw [cob_hom R, dRγ_cob hω0]; exact map_zero R
  have hconv : (fun s => R (dRγ X ω s)) = φ d.out.val • fun t => DoubleCosetHeckeSum₂ X F (fun a j => dRγ X ϑ t a (eq.symm j)) := by
    funext s a j
    show dRγ X ω s a (eq.symm j) = φ d.out.val * (∑ x ∈ F, fun j => dRγ X ϑ s (a * x.out) (eq.symm j)) j
    rw [Finset.sum_apply]
    unfold dRγ
    by_cases h : s.length = X.q + 1
    · simp only [dif_pos h]
      set y : Fin (X.q + 1) → X.H := fun i => ptγ X (s.get ⟨i.val, by omega⟩)
      have e1 : X.straightSimplexDeRhamMap ω a y = φ d.out.val • ∑ x ∈ F, X.straightSimplexDeRhamMap ϑ (a * x.out) y := by
        unfold Setup.straightSimplexDeRhamMap
        rw [← integral_finsetSum F fun x _ => integ hϑ _ y (fun i => ptγ_mem X _) _, ← integral_smul]
        refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) fun t ht => ?_
        have hc : ω (X.pt y t) a = ∑ g ∈ F, φ g.out.val • ϑ (X.pt y t) (a * g.out) :=
          finsum_mem_eq_finite_toFinset_sum _ hfin
        rw [hc, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [ContinuousAlternatingMap.smul_apply]
        congr 1
        obtain ⟨u, hu, v, hv, huv⟩ := (CompatibilityTheory.DoubleCoset.eq X.U X.U _ _).1
          ((CompatibilityTheory.DoubleCoset.out_eq' X.U X.U d).trans ((hF g).1 hg).symm)
        rw [huv, Units.val_mul, (hφ.2.2 v hv _).1, Units.val_mul, (hφ.2.2 u hu _).2]
      rw [e1]
      simp [Finset.sum_apply]
    · simp [dif_neg h]
  have hη : (fun t => DoubleCosetHeckeSum₂ X F (η t)) =
      (fun t => DoubleCosetHeckeSum₂ X F (fun a j => dRγ X ϑ t a (eq.symm j))) + cob (fun t => DoubleCosetHeckeSum₂ X F (θ₀ t)) := by
    funext t
    rw [Pi.add_apply, cob_hom (DoubleCosetHeckeSum₂ X F) t θ₀, ← map_add]
    congr 1
    funext a j
    rw [hcob]
    simp
  rw [hT, hη, map_add, hξ _ (isCx_Td_doubleCoset X _ d F hF hθ₀), add_zero, ← smul_eq_mul, ← map_smul, ← hconv,
    hval _ hW hWc (fun s hs => by funext a j; show dRγ X ω s a (eq.symm j) = 0; simp [dRγ, dif_neg hs]),
    hPD.2 ω hω0, ← hLP K N X L hL X.q z' ω hPD.1 hω0]
  refine Finsupp.sum_congr fun x _ => ?_
  show ∑ j, dRγ X ω x.1 x.2 (eq.symm (eq j)) * _ = _
  simp [dotProduct]

end ArtinGalois.HeckeEigenStandardLevel
