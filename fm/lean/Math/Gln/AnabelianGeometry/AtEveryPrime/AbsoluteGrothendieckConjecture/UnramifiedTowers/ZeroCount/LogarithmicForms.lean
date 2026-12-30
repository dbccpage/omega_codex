import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.ZeroCount.LogarithmicForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.RootChainCharacters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.WeightOne
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.CharacterForms

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FormZeroCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters Topology Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev groupWithActionAtEveryPrime (X : CtxAtEveryPrime p) : CurveHodgeTateWeights.R.CtxAtEveryPrime p :=
  ⟨X.H0, X.F, X.ρ, X.hyp.1.1, X.hyp.1.2.1, X.hyp.1.2.2.1, X.hyp.1.2.2.2.2.1⟩

abbrev extendedActionAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) : CurveHodgeTateWeights.R.ArithAtEveryPrime (groupWithActionAtEveryPrime X) := ⟨A.G1, A.G1_open, A.ρ1, A.cont, A.mem, A.res⟩

abbrev towerFieldAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : CrossedProductTowers.Pre0AtEveryPrime A) : CurveHodgeTateWeights.R.Pre0AtEveryPrime (extendedActionAtEveryPrime A) :=
  ⟨T.KK, T.E, T.act, T.faith, T.semi, T.cont, T.img, T.D_closed, T.fixX, T.fin⟩

theorem kummer_character_weight_one_atEveryPrime {X : CurveHodgeTateWeights.R.CtxAtEveryPrime p} {A : CurveHodgeTateWeights.R.ArithAtEveryPrime X} (T : CurveHodgeTateWeights.R.Pre0AtEveryPrime A) (hE : T.E = ⊤) (rr : ℕ → T.KK)
    (h0 : rr 0 ≠ 0) (hr : ∀ k, rr (k + 1) ^ p = rr k) (hfix : ∀ v, geometricRingHomAtEveryPrime T hE v (rr 0) = rr 0) (κ : X.F → ℤ_[p])
    (hκ : ∀ v k, PadicInt.toZModPow k (κ v) = rootChainKummerExponent (p := p) (towerRootOfUnityAtEveryPrime T) rr (geometricRingHomAtEveryPrime T hE v) k) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ U → ∀ v,
      κ (A.ρ1 σ v) = (padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]) * κ v := by
  have hε := towerRootOfUnity_prim_atEveryPrime T
  obtain ⟨N, U, -, hU, hfx⟩ := T.cont (rr 0)
  refine ⟨U, hU, fun σ hσ v => ?_⟩
  let ψ : T.KK ≃+* T.KK := T.act ⟨SemidirectProduct.inr σ, hE ▸ Subgroup.mem_top _⟩
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have hψ0 : ψ (rr 0) = rr 0 := hfx _ (by simp [SemidirectProduct.left_inr, N.one_mem]) hσ
  have hψε : ψ (towerRootOfUnityAtEveryPrime T k) = towerRootOfUnityAtEveryPrime T k ^ (PadicInt.toZModPow k (padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p])).val := by
    simp only [ψ, towerRootOfUnityAtEveryPrime]
    rw [T.semi, SemidirectProduct.right_inr, ← map_pow]
    congr 1
    exact padicCyclotomicChar_bar k _ (CurveHodgeTateWeights.R.LogarithmicForms.isPrimitiveRoot_epsK₂ p k).pow_eq_one _
  have e1 := rootChainKummerExponent_conj (towerRootOfUnityAtEveryPrime T) rr hε hr h0 ψ (geometricRingHomAtEveryPrime T hE v) hψ0 (hfix v) k _ hψε (geometricRingHom_alg_atEveryPrime T hE v _)
  rw [← geometricRingHom_eq_conj_act_inr_atEveryPrime T hE σ v] at e1
  rw [hκ, e1, map_mul, hκ]

theorem inv_sub_const_mem_frm_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : CrossedProductTowers.Pre0AtEveryPrime A) (hE : T.E = ⊤) (a : Qb p) (r : ℕ → T.KK)
    (hr0 : r 0 = T.x - algebraMap (Qb p) T.KK a) (hr : ∀ k, r (k + 1) ^ p = r k) :
    (T.x - algebraMap (Qb p) T.KK a)⁻¹ ∈ T.Frm ⊤ := by
  have hE' : (towerFieldAtEveryPrime T).E = ⊤ := hE
  have hr0' : r 0 = (towerFieldAtEveryPrime T).x - algebraMap (Qb p) (towerFieldAtEveryPrime T).KK a := hr0
  have h0 : r 0 ≠ 0 := hr0' ▸ tower_x_sub_algebraMap_ne_zero_atEveryPrime (towerFieldAtEveryPrime T) a
  have hfix : ∀ v, geometricRingHomAtEveryPrime (towerFieldAtEveryPrime T) hE' v (r 0) = r 0 := fun v => by
    rw [hr0', map_sub, geometricRingHom_x_atEveryPrime, geometricRingHom_alg_atEveryPrime]
  obtain ⟨κ, hκ, hhom⟩ := exists_kummer_character_toZModPow_eq_kummerExponent_atEveryPrime (towerFieldAtEveryPrime T) hE' (fun _ : Unit => r) (fun _ => h0) (fun _ => hr) fun v _ => hfix v
  obtain ⟨U, hU, hwt⟩ := kummer_character_weight_one_atEveryPrime (towerFieldAtEveryPrime T) hE' r h0 hr hfix (fun v => κ v ()) fun v k => hκ v () k
  have hde := form_of_kummerCharacter_atEveryPrime (towerFieldAtEveryPrime T) hE' ⊤ isOpen_univ a r hr0' hr (fun v => κ v ()) (hhom ()) fun v k => hκ v () k
  have hc : Continuous (GaussFieldAbelConverse.zc p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  refine ⟨fun v => GaussFieldAbelConverse.zc p (κ v ()), ⟨hc.comp_continuousOn (hhom ()).1, fun v hv v' hv' => ?_, U, hU,
    fun u hu v _ => ⟨trivial, ?_⟩⟩, 1, ![1], fun v => ![κ v ()], fun i => ?_, fun v _ => by simp [form], hde⟩
  · rw [← map_add]
    exact congrArg _ ((hhom ()).2 v hv v' hv')
  · rw [CrossedProductTowers.OM.smul_zc_eq_self, chi, ← map_mul]
    exact congrArg _ (hwt u hu v)
  · rw [Subsingleton.elim i 0]
    exact hhom ()

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.FormZeroCount
