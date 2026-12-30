import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.WeightOne
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.FieldAction

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity)
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime X} (T : R.Pre0AtEveryPrime A)

theorem geometricRingHom_eq_conj_act_inr_atEveryPrime (hE : T.E = ⊤) (σ : A.G1) (v : X.F) :
    geometricRingHomAtEveryPrime T hE (A.ρ1 σ v) = (((T.act ⟨SemidirectProduct.inr σ, hE ▸ Subgroup.mem_top _⟩ : T.KK ≃+* T.KK) :
      T.KK →+* T.KK).comp (geometricRingHomAtEveryPrime T hE v)).comp
      ((T.act ⟨SemidirectProduct.inr σ, hE ▸ Subgroup.mem_top _⟩ : T.KK ≃+* T.KK).symm : T.KK →+* T.KK) := by
  ext z
  have : (⟨SemidirectProduct.inl (A.ρ1 σ v), hE ▸ Subgroup.mem_top _⟩ : T.E) =
      ⟨SemidirectProduct.inr σ, hE ▸ Subgroup.mem_top _⟩ * ⟨SemidirectProduct.inl v, hE ▸ Subgroup.mem_top _⟩ *
        (⟨SemidirectProduct.inr σ, hE ▸ Subgroup.mem_top _⟩ : T.E)⁻¹ :=
    Subtype.ext (by simp [SemidirectProduct.inl_aut])
  simp only [geometricRingHomAtEveryPrime, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [this, map_mul, map_mul, map_inv]
  rfl

theorem kummer_character_weight_one₂_atEveryPrime (hE : T.E = ⊤) {ι : Type} [Finite ι] (rr : ι → ℕ → T.KK) (h0 : ∀ j, rr j 0 ≠ 0)
    (hr : ∀ j k, rr j (k + 1) ^ p = rr j k) (hfix : ∀ v j, geometricRingHomAtEveryPrime T hE v (rr j 0) = rr j 0)
    (κ : X.F → ι → ℤ_[p])
    (hκ : ∀ v j k, PadicInt.toZModPow k (κ v j) = rootChainKummerExponent (p := p) (towerRootOfUnityAtEveryPrime T) (rr j) (geometricRingHomAtEveryPrime T hE v) k) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v,
      κ (X.ρ σ v) = AbsoluteGrothendieck.SenDataFromTilt.Stmt.inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) • κ v := by
  have hε := towerRootOfUnity_prim_atEveryPrime T
  choose N U hN hU hfx using fun j => T.cont (rr j 0)
  have hU' : IsOpen ((⨅ j, U j : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hU
  refine ⟨(⨅ j, U j).comap (padicInertiaSubgroup p).subtype, continuous_subtype_val.isOpen_preimage _ hU', fun σ hσ v => ?_⟩
  let σ' : A.G1 := ⟨((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem σ).1 σ.2⟩
  have hres : A.ρ1 σ' = X.ρ σ := A.res σ σ' rfl
  let ψ : T.KK ≃+* T.KK := T.act ⟨SemidirectProduct.inr σ', hE ▸ Subgroup.mem_top _⟩
  funext j
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have hψ0 : ψ (rr j 0) = rr j 0 :=
    hfx j _ (by simp [SemidirectProduct.left_inr, (N j).one_mem]) (Subgroup.mem_iInf.1 hσ j)
  have hψε : ψ (towerRootOfUnityAtEveryPrime T k) = towerRootOfUnityAtEveryPrime T k ^ (PadicInt.toZModPow k (padicCyclotomicChar ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) : ℤ_[p])).val := by
    simp only [ψ, towerRootOfUnityAtEveryPrime]
    rw [T.semi, SemidirectProduct.right_inr, ← map_pow]
    congr 1
    exact padicCyclotomicChar_bar k _ (R.LogarithmicForms.isPrimitiveRoot_epsK₂ p k).pow_eq_one _
  have e1 := rootChainKummerExponent_conj (towerRootOfUnityAtEveryPrime T) (rr j) hε (hr j) (h0 j) ψ (geometricRingHomAtEveryPrime T hE v) hψ0 (hfix v j) k _ hψε
    (geometricRingHom_alg_atEveryPrime T hE v _)
  rw [← geometricRingHom_eq_conj_act_inr_atEveryPrime T hE σ' v, hres] at e1
  rw [hκ, e1, Pi.smul_apply, smul_eq_mul, map_mul, hκ]
  rfl

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
