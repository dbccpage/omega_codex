import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.SequencesSameLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem action_eq_action_mul_inv_action_atEveryPrime (T : Pre0AtEveryPrime A) {d d0 : X.F} (hd : d ∈ T.D) (hd0 : d0 ∈ T.D) (z : T.KK) :
    T.a d z = T.a (d * d0⁻¹) (T.a d0 z) := by
  have h1 : d * d0⁻¹ ∈ T.D := T.D.mul_mem hd (T.D.inv_mem hd0)
  rw [geometricAction_eq_act_inl_atEveryPrime T hd, geometricAction_eq_act_inl_atEveryPrime T h1, geometricAction_eq_act_inl_atEveryPrime T hd0, ← RingAut.mul_apply, ← map_mul]
  congr 2
  exact Subtype.ext (by simp)

theorem eventually_mem_open_of_same_limit_atEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (hO : ∀ d, T.MapsPlaceTo₃ d O O → d = 1) {CC : Type} [NormedField CC]
    (𝒰 : Ultrafilter ℕ) (io io' : ℕ → (T.KK →+* CC)) (hio : TendsToPlace 𝒰 (fun N a => io N a) O)
    (hio' : TendsToPlace 𝒰 (fun N a => io' N a) O) (d : ℕ → X.F)
    (hd : ∀ᶠ N in (𝒰 : Filter ℕ), d N ∈ T.D ∧ ∀ a, io' N a = io N (T.a (d N) a)) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) : ∀ᶠ N in (𝒰 : Filter ℕ), d N ∈ W := by
  obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds' (𝒰.map d) Filter.univ_mem
  have hc' : Tendsto d 𝒰 (𝓝 c) := hc
  have hcD : c ∈ T.D := T.D_closed.mem_of_tendsto hc' (hd.mono fun N h => h.1)
  have hact : ∀ a, ∀ᶠ N in (𝒰 : Filter ℕ), T.a (d N) a = T.a c a := fun a => by
    obtain ⟨N', U', hN', -, hfix⟩ := T.cont (T.a c a)
    have h1 : Tendsto (fun N => d N * c⁻¹) 𝒰 (𝓝 (c * c⁻¹)) := hc'.mul_const _
    rw [mul_inv_cancel] at h1
    filter_upwards [hd, h1.eventually (hN'.mem_nhds N'.one_mem)] with N h2 h3
    have h4 : d N * c⁻¹ ∈ T.D := T.D.mul_mem h2.1 (T.D.inv_mem hcD)
    rw [action_eq_action_mul_inv_action_atEveryPrime T h2.1 hcD, geometricAction_eq_act_inl_atEveryPrime T h4]
    exact hfix _ h3 (by simp)
  have hmv : T.MapsPlaceTo₃ c O O := by
    refine ⟨hcD, fun a => ?_⟩
    let δ : T.E := ⟨SemidirectProduct.inl c, hcD⟩
    rw [geometricAction_eq_act_inl_atEveryPrime T hcD]
    refine KY.mem_iff_map_mem_of_valuation_inv_lt_one_iff O.1 O.1 (T.act δ : T.KK ≃+* T.KK).toRingHom a ?_
    change _ ↔ O.1.valuation (T.act δ a⁻¹) < 1
    rw [← geometricAction_eq_act_inl_atEveryPrime T hcD, hio', hio]
    refine tendsto_congr' ?_
    filter_upwards [hd, hact a⁻¹] with N h1 h2
    rw [h1.2, h2]
  have h1 := hO c hmv
  subst h1
  exact hc'.eventually (hW.mem_nhds W.one_mem)

end

end AbsoluteGrothendieck.W82.Ls
