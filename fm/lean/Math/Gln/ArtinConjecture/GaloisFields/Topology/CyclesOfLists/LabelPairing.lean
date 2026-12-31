import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.PoincareDuality
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ListCochains.PrismHomotopy
import Gln.ArtinConjecture.GaloisFields.Topology.CyclesOfLists.ActionOnCone
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ListUniversalCoefficients
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.PoincareDualCycles ArtinSoluble ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def lam (L : X.Z → GL (Fin N) K) (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) : GL (Fin N) K :=
  γ * L (x0 X, (QuotientGroup.mk (iK K N γ⁻¹ * a) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))

theorem label_act_basepoint (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) :
    L (X.act γ (x0 X), (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) = lam X L γ a := by
  have h := hL.1 γ (x0 X, QuotientGroup.mk (iK K N γ⁻¹ * a)) (x0_cone X)
  have e : X.vertexAction₂ γ (x0 X, (QuotientGroup.mk (iK K N γ⁻¹ * a) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) =
      (X.act γ (x0 X), (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) := by
    simp only [Setup.vertexAction₂]
    congr 1
    rw [MulAction.Quotient.smul_mk]
    simp
  rw [← e, h]
  rfl

theorem lam_mul (L : X.Z → GL (Fin N) K) (γ δ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) :
    lam X L (γ * δ) (iK K N γ * a) = γ * lam X L δ a := by
  have e : iK K N (γ * δ)⁻¹ * (iK K N γ * a) = iK K N δ⁻¹ * a := by simp [mul_assoc]
  simp only [lam, e, mul_assoc]

theorem lam_right (L : X.Z → GL (Fin N) K) (γ : GL (Fin N) K) (a u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) :
    lam X L γ (a * u) = lam X L γ a := by
  simp only [lam, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hu]

variable {E : Type} [Fintype E] [DecidableEq E] {𝒱 : ArtinSoluble.L.Loc.Weight N}

def LabelPrismCochain (L : X.Z → GL (Fin N) K) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d) :=
  fun s a => prism (fun γ => lam X L γ a) (fun u => θ u a) s

def vecMulAddMonoidHom (M : Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) : ((E → 𝒱.d) → ℂ) →+ ((E → 𝒱.d) → ℂ) where
  toFun v := v ᵥ* M
  map_zero' := zero_vecMul M
  map_add' x y := add_vecMul M x y

theorem isCx_Hc_of_isCx (L : X.Z → GL (Fin N) K) (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ)
    (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (hθ : ArtinSoluble.L.Op.IsComplexCochain V X.U θ) : ArtinSoluble.L.Op.IsComplexCochain V X.U (LabelPrismCochain X L θ) where
  nil := by funext a; simp [LabelPrismCochain, prism]
  left := by
    intro γ s a
    simp only [LabelPrismCochain]
    rw [prism_natural (fun g => lam X L g (iK K N γ * a)) (fun g => lam X L g a) (γ * ·)
      (fun x => lam_mul X L γ x a) s]
    have := prism_hom (vecMulAddMonoidHom (V γ)) (fun g => lam X L g a) s (fun u => θ (u.map (γ * ·)) (iK K N γ * a))
    simp only [vecMulAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [← this]
    congr 1
    funext u
    exact hθ.left γ u a
  right := by
    intro u hu s a
    simp only [LabelPrismCochain]
    have h1 : (fun γ => lam X L γ (a * u)) = fun γ => lam X L γ a := funext fun γ => lam_right X L γ a u hu
    have h2 : (fun t => θ t (a * u)) = fun t => θ t a := funext fun t => hθ.right u hu t a
    rw [h1, h2]

def zOf (w : VCh X) : X.SimplexChains X.q :=
  w.sum fun x v => if x.1.length = X.q + 1 then
    Finsupp.single (x.2, fun i : Fin (X.q + 1) => X.act (x.1.getD i.val 1) (x0 X)) v else 0

theorem cochainPairing_add_left (eq : X.δ ≃ (E → 𝒱.d)) (θ₁ θ₂ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (w : VCh X) :
    pr X eq (θ₁ + θ₂) w = pr X eq θ₁ w + pr X eq θ₂ w := by
  unfold pr
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro x _
  simp [add_mul, Finset.sum_add_distrib]

theorem ofFn_getD {α β : Type*} (s : List α) (n : ℕ) (hs : s.length = n) (d : α) (f : α → β) :
    List.ofFn (fun i : Fin n => f (s.getD i.val d)) = s.map f := by
  apply List.ext_getElem
  · simp [hs]
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map]
    rw [List.getD_eq_getElem]

theorem labelVectorChain_sum (L : X.Z → GL (Fin N) K) (w : VCh X) (F : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) → X.SimplexChains X.q) :
    chainLabels X L (w.sum F) = w.sum fun x v => chainLabels X L (F x v) := by
  unfold chainLabels
  exact Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp)

theorem pairing_labels_eq_pullback (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) (eq : X.δ ≃ (E → 𝒱.d)) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d))
    (hd : ∀ s, s.length ≠ X.q + 1 → θ s = 0) (w : VCh X) :
    pr X eq θ (chainLabels X L (zOf X w)) = pr X eq (fun s a => θ (s.map fun γ => lam X L γ a) a) w := by
  unfold zOf
  rw [labelVectorChain_sum]
  unfold pr
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])]
  apply Finsupp.sum_congr
  intro x _
  by_cases hx : x.1.length = X.q + 1
  · rw [if_pos hx]
    unfold chainLabels
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have e : List.ofFn (fun i : Fin (X.q + 1) =>
        L (X.act (x.1.getD i.val 1) (x0 X), (QuotientGroup.mk x.2 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) = x.1.map fun γ => lam X L γ x.2 := by
      simp only [label_act_basepoint X L hL]
      exact ofFn_getD x.1 (X.q + 1) hx 1 (fun γ => lam X L γ x.2)
    simp only [e]
  · rw [if_neg hx]
    have h0 : θ (x.1.map fun γ => lam X L γ x.2) = 0 := hd _ (by simpa using hx)
    simp [chainLabels, h0]

omit [Fintype E] [DecidableEq E] in
theorem pull_eq (L : X.Z → GL (Fin N) K) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (hc : cob θ = 0) :
    (fun s a => θ (s.map fun γ => lam X L γ a) a) = θ + cob (LabelPrismCochain X L θ) := by
  funext s a
  have h1 := prism_htpy (fun γ => lam X L γ a) s (fun u => θ u a)
  have h2 : cob (fun u => θ u a) = 0 := by
    funext u
    rw [← cob_eval', hc]
    rfl
  rw [h2, prism_zero, add_zero] at h1
  have h3 : cob (LabelPrismCochain X L θ) s a = cob (prism (fun γ => lam X L γ a) (fun u => θ u a)) s := by
    rw [cob_eval']
    rfl
  simp only [Pi.add_apply]
  rw [h3, h1]
  abel

end ArtinGaloisProofs.ListUniversalCoefficients
