import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.SemidirectProductTransfer.WeightOneHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.GroupIsomorphism

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {G G' : Subgroup (padicAbsGaloisGroup p)} {X X' : BaseAtEveryPrime p}

def weightOneHomsOfOpenSubgroupAtEveryPrime (ρ : G → MulAut X.F) (V : Subgroup X.F) : Set (X.F → ℂ_[p]) :=
  {w | ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : G, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V,
      ρ u v ∈ V ∧ w (ρ u v) = chi p u * (u : padicAbsGaloisGroup p) • w v}

theorem mem_weightOneHoms_of_mulEquiv_atEveryPrime {ρ : G → MulAut X.F} {ρ' : G' → MulAut X'.F} {ψ : X'.F ≃* X.F} (l : intertwinesUpToInnerNearOne ρ' ρ ψ)
    (c : Continuous ψ) {V : Subgroup X.F} {V' : Subgroup X'.F} {w : X.F → ℂ_[p]} {w' : X'.F → ℂ_[p]}
    (hV' : ∀ v : X'.F, v ∈ V' ↔ ψ v ∈ V) (hw' : ∀ v : X'.F, w' v = w (ψ v)) (hVo : IsOpen (V : Set X.F))
    (hw : w ∈ weightOneHomsOfOpenSubgroupAtEveryPrime ρ V) : w' ∈ weightOneHomsOfOpenSubgroupAtEveryPrime ρ' V' := by
  obtain ⟨hc, ha, U, hU, hU1⟩ := hw
  refine ⟨?_, fun v1 h1 v2 h2 => ?_, ?_⟩
  · refine ContinuousOn.congr (f := fun v' => w (ψ v')) ?_ fun v' _ => hw' v'
    exact hc.comp c.continuousOn fun v' hv' => (hV' v').1 hv'
  · rw [hw', hw', hw', map_mul, ha _ ((hV' _).1 h1) _ ((hV' _).1 h2)]
  · obtain ⟨W, hW, hW1⟩ := l V hVo
    refine ⟨W ⊓ U, hW.inter hU, fun u hu v' hv' => ?_⟩
    obtain ⟨τ, k1, j, hj, key⟩ := hW1 u hu.1
    obtain ⟨k3, k4⟩ := hU1 τ (by rw [k1]; exact hu.2) _ ((hV' v').1 hv')
    refine ⟨?_, ?_⟩
    · rw [hV', key]; exact V.mul_mem (V.mul_mem hj k3) (V.inv_mem hj)
    · rw [hw', key, AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM.additive_hom_conj_eq₂_atEveryPrime V w ha _ _ hj k3, k4, hw', k1]

def isFormOfWeightOneHomAtEveryPrime {KK : Type} [Field KK] [Algebra (Qb p) KK] (x : KK) (a : X.F → KK → KK) (D V : Subgroup X.F)
    (w : X.F → ℂ_[p]) (g : KK) : Prop :=
  ∃ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) ∧
    (∀ v ∈ V, w v = form c (P v)) ∧ AbsoluteGrothendieck.CrossedProductTowers.LogFormPullbackAt p x a (D ⊓ V : Subgroup X.F) c P ![1] ![g]

theorem weightOneForm_transfer_of_mulEquiv_atEveryPrime {KK : Type} [Field KK] [Algebra (Qb p) KK] {x : KK} {a : X.F → KK → KK} {a' : X'.F → KK → KK}
    {D V : Subgroup X.F} {D' V' : Subgroup X'.F} {ψ : X'.F ≃* X.F} (c : Continuous ψ)
    (hD : ∀ d : X'.F, d ∈ D' → ψ d ∈ D) (ha : ∀ d ∈ D', ∀ z : KK, a' d z = a (ψ d) z)
    {w : X.F → ℂ_[p]} {w' : X'.F → ℂ_[p]} (hV' : ∀ v : X'.F, v ∈ V' ↔ ψ v ∈ V)
    (hw' : ∀ v : X'.F, w' v = w (ψ v)) {g : KK} (hg : isFormOfWeightOneHomAtEveryPrime x a D V w g) : isFormOfWeightOneHomAtEveryPrime x a' D' V' w' g := by
  obtain ⟨m, c0, P, hP, hw, H⟩ := hg
  refine ⟨m, c0, fun v' => P (ψ v'),
    fun i => AbsoluteGrothendieck.ClosedSurfaceTowers.Tr.isHom_comp_transport_atEveryPrime c (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [hw', hw _ ((hV' v').1 hv')]
  · exact fun n G io q L x0 F hL D hs hx hxL hD0 hEv =>
      H n G io (fun σ => ψ (q σ)) L x0 F hL D hs hx hxL hD0 (AbsoluteGrothendieck.CrossedProductTowers.OM.gaussField_ev_mono hEv fun σ hσ =>
        ⟨⟨hD _ hσ.1.1, (hV' _).1 hσ.1.2⟩, fun z => by rw [hσ.2, ha _ hσ.1.1]⟩)

def semidirectProductCoordinatesAtEveryPrime (A : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X) : tf_Ex (fun τ : A.G1 => A.ρ1 τ) (AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.ArithSemidirectProductAtEveryPrime A) where
  l := SemidirectProduct.left
  r := SemidirectProduct.rightHom
  i := SemidirectProduct.inl
  pr a b := ⟨a, b⟩
  fst_pair₂ _ _ := rfl
  rightCoordPair _ _ := rfl
  eq _ _ h1 h2 := SemidirectProduct.ext h1 h2
  l_i _ := rfl
  r_i _ := rfl
  cj e v := SemidirectProduct.ext (by simp) (by simp)

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
