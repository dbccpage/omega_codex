import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part59

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped MvPowerSeries.WithPiTopology

theorem eventually_not_pow_dvd_of_ne_zero₃ {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : a ≠ 0) : ∃ N, ∀ m ≥ N, ¬ (p : ℤ_[p]) ^ m ∣ a := by
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.prime_p.not_isUnit ha
  exact ⟨n + 1, fun m hm d => hn ((pow_dvd_pow _ hm).trans d)⟩

section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}

theorem k2_dn (p2 : p ≠ 2) (hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (R : (O →* ℂ_[p]) → Prop) (f : SurfacePowerSeriesRing p h) (bl : ProPGrothendieck.CurveTowers.ContainsCharacterBall p R)
    (H : ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → R (ev.toMonoidHom.comp χ) → ev f = 0) : f = 0 :=
  VirtuallySolubleAction.t_conj_range_of_uv ProPGrothendieck.CurveTowers.dn_holds p2 hQ u (fun ψ' => R (ψ'.comp (Subgroup.topEquiv (G := O)).symm.toMonoidHom)) f
    (ProPGrothendieck.CurveTowers.A.P.Bl_of_continuous_mulEquiv Subgroup.topEquiv continuous_subtype_val (Continuous.subtype_mk continuous_id _) (fun _ r => r) bl) fun ev c r _ => H ev c r

variable [Group E] [TopologicalSpace E] {α : E →* MulAut Q} {k : ℕ} {G : CuspidalGraphOfGroups Q k 0} {D : Subgroup Q}
omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem isBelyiFunction_projectorCommutes (rk : ∃ (l : O →* Multiplicative ℤ_[p]) (y : O), Continuous l ∧ (l y).toAdd ≠ 0) (ba : Ba p G O D α) (S : Finset O)
    (hS : ∀ y ∈ S, y ≠ 1 ∧ ∃ i g, g * y.1 * g⁻¹ ∈ Cyc (G.c i)) {b : ℕ} (b0 : b ≠ 0) : ProPGrothendieck.CurveTowers.ContainsCharacterBall p fun ψ : O →* ℂ_[p] => ψ ≠ 1 ∧ (∀ y ∈ S, ψ y ≠ 1) ∧ ProjectorCommutes G D α ψ b := by
  obtain ⟨l₀, n, cl₀, H⟩ := ba
  obtain ⟨ls, ys, cls, hls⟩ := rk
  obtain ⟨l₁, cl₁, in₁, y₁, h₁⟩ : ∃ l₁ : O →* Multiplicative ℤ_[p], Continuous l₁ ∧ (∀ y, (p : ℤ_[p]) ^ n ∣ (l₁ y).toAdd - (l₀ y).toAdd) ∧ ∃ y₁, (l₁ y₁).toAdd ≠ 0 := by
    by_cases q : (l₀ ys).toAdd = 0
    · refine ⟨l₀ * ls ^ p ^ n, cl₀.mul (cls.pow _), fun y => ⟨(ls y).toAdd, ?_⟩, ys, ?_⟩
      · simp [toAdd_mul, toAdd_pow]
      · have pn : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
        simp [toAdd_mul, toAdd_pow, q, hls, pn]
    · exact ⟨l₀, cl₀, fun y => by simp, ys, q⟩
  obtain ⟨N₁, hN₁⟩ := eventually_not_pow_dvd_of_ne_zero₃ h₁
  refine ⟨l₁, max n N₁, cl₁, fun l cl hl => ?_⟩
  have inl : ∀ y, (p : ℤ_[p]) ^ n ∣ (l y).toAdd - (l₀ y).toAdd := fun y => by
    have := dvd_add ((pow_dvd_pow _ (le_max_left n N₁)).trans (hl y)) (in₁ y)
    simpa using this
  have ly₁ : (l y₁).toAdd ≠ 0 := fun z => hN₁ _ (le_max_right n N₁) (by
    have := hl y₁
    rw [z, zero_sub] at this
    exact (dvd_neg).1 this)
  obtain ⟨ed, mbl⟩ := H l cl inl
  have e2 : ∀ᶠ m in atTop, ¬ (p : ℤ_[p]) ^ m ∣ (l y₁).toAdd := by
    obtain ⟨N, hN⟩ := eventually_not_pow_dvd_of_ne_zero₃ ly₁
    exact eventually_atTop.2 ⟨N, hN⟩
  have e3 : ∀ᶠ m in atTop, ∀ y ∈ S, ¬ (p : ℤ_[p]) ^ m ∣ (l y).toAdd := (eventually_all_finset S).2 fun y hy => by
    obtain ⟨y1, i, g, hg⟩ := hS y hy
    obtain ⟨N, hN⟩ := eventually_not_pow_dvd_of_ne_zero₃ (a := (l y).toAdd) fun z => y1 (ed i g y hg z)
    exact eventually_atTop.2 ⟨N, hN⟩
  filter_upwards [mbl b b0, e2, e3] with m a1 a2 a3
  obtain ⟨θ, hθ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ m)
  let ψ : O →* ℂ_[p] :=
    { toFun := fun y => θ ^ (l y).toAdd.appr m
      map_one' := by rw [map_one]; exact (ProPGrothendieck.CurveTowers.O.primitiveRoot_pow_appr_eq_one_iff hθ _).2 (dvd_zero _)
      map_mul' := fun a c => by rw [map_mul, toAdd_mul]; exact ProPGrothendieck.CurveTowers.F.xa_appr hθ.pow_eq_one _ _ }
  exact ⟨θ, ψ, hθ, fun _ => rfl, fun z => a2 ((ProPGrothendieck.CurveTowers.O.primitiveRoot_pow_appr_eq_one_iff hθ _).1 (DFunLike.congr_fun z y₁)), fun y hy z => a3 y hy ((ProPGrothendieck.CurveTowers.O.primitiveRoot_pow_appr_eq_one_iff hθ _).1 z), a1 θ ψ hθ fun _ => rfl⟩
end

theorem k2_of (mv : CutAlongEdges) (k1 : K1) : K2 := by
  intro p _ Y k G k0 good rig O h x χ u rk D hD E _ _ _ α cα _ ba
  have p2 := Y.odd
  have hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  obtain ⟨S, hS, hd⟩ := mv p Y k G k0 good rig O h x χ u rk D hD
  obtain ⟨mvd, -⟩ := hd _ rfl
  obtain ⟨b, b0, kb⟩ := k1 p (2 * h - 1)
  refine ⟨b, b0, fun s hs => ?_⟩
  have rk' : ∃ (l : O →* Multiplicative ℤ_[p]) (y : O), Continuous l ∧ (l y).toAdd ≠ 0 := by
    obtain ⟨l, m, y, z, cl, -, -, -, ne⟩ := rk D hD
    by_cases q : (l y).toAdd = 0
    · exact ⟨l, z, cl, fun q' => ne (by rw [q, q']; ring)⟩
    · exact ⟨l, y, cl, q⟩
  have bl := isBelyiFunction_projectorCommutes rk' ba S hS b0
  have kz : ∀ (t : k2N p α O u.1), ∀ w ∈ ContinuousTwistedCocycles χ, w ∘ inducedActionHom t ∈ ContinuousTwistedCocycles χ := fun t w hw =>
    mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 hw).1.comp (continuous_inducedActionHom cα _), fun a c => by simp [(mem_Zc_iff_continuous_cocycle.1 hw).2, universal_character_inducedActionHom p2 hQ u]⟩
  have pt : ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → (ev.toMonoidHom.comp χ ≠ 1 ∧ (∀ y ∈ S, ev.toMonoidHom.comp χ y ≠ 1) ∧ ProjectorCommutes G D α (ev.toMonoidHom.comp χ) b) →
      ev (∏ y ∈ S, (χ y - 1)) ≠ 0 ∧ ∃ π A : Module.End ℂ_[p] (IR.TwistedFirstCohomology (ev.toMonoidHom.comp χ)), (∀ c : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (c.1 ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) {D} → π (Submodule.Quotient.mk c) = 0) ∧
        (c.1 ∈ MemberwiseBoundingCocycles (ev.toMonoidHom.comp χ) (OtherVertexGroups G O D) → π (Submodule.Quotient.mk c) = Submodule.Quotient.mk c)) ∧ IsActionOnCohomology (ev.toMonoidHom.comp χ) (inducedActionHom ((⟨s, hs⟩ : k2N p α O u.1) ^ b)) A ∧ Commute π A := by
    intro ev cev r
    have d0 : ev (∏ y ∈ S, (χ y - 1)) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun y hy => by rw [map_sub, map_one]; exact sub_ne_zero.2 (r.2.1 y hy)
    obtain ⟨π, hπ, near, s0, hs0, c0, mx⟩ := r.2.2
    have hψ : ∀ (t : k2N p α O u.1) y, ev.toMonoidHom.comp χ (inducedActionHom t y) = ev.toMonoidHom.comp χ y := fun t y => congrArg ev (universal_character_inducedActionHom p2 hQ u t y)
    have cm := k2_core p2 hQ u cev r.1 d0 mvd hπ cα hψ kb near ⟨s0, hs0⟩ c0 mx (⟨s, hs⟩ : k2N p α O u.1)⁻¹
    rw [inv_pow] at cm
    exact ⟨d0, π, _, hπ, cohomologyOperator_inv_induced_by_action cα hψ _, cm⟩
  constructor
  · refine stable_of_comp_inducedActionHom_mem p2 hQ u ((⟨s, hs⟩ : k2N p α O u.1) ^ b) _ fun w hw => ⟨kz _ w hw.1, fun B hB y z hy hz => sub_eq_zero.1 (k2_dn p2 hQ u _ _ bl fun ev cev r => ?_)⟩
    obtain ⟨a, ha, ha'⟩ := mvd _ (kz ((⟨s, hs⟩ : k2N p α O u.1) ^ b) w hw.1)
    obtain ⟨d0, π, A, hπ, hA, cm⟩ := pt ev cev r
    exact (mul_eq_zero.1 (k2_key cev hπ hA cm hw ha ha' (add_sub_cancel _ _).symm hB hy hz)).resolve_left d0
  · refine stable_of_comp_inducedActionHom_mem p2 hQ u ((⟨s, hs⟩ : k2N p α O u.1) ^ b) _ fun w hw => ⟨kz _ w hw.1, fun B hB y z hy hz => sub_eq_zero.1 (k2_dn p2 hQ u _ _ bl fun ev cev r => ?_)⟩
    obtain ⟨a, ha, ha'⟩ := mvd _ (kz ((⟨s, hs⟩ : k2N p α O u.1) ^ b) w hw.1)
    obtain ⟨d0, π, A, hπ, hA, cm⟩ := pt ev cev r
    exact (mul_eq_zero.1 (k2_key (ρ := 1 - π) cev (fun c => ⟨fun m => by rw [LinearMap.sub_apply, Module.End.one_apply, (hπ c).2 m, sub_self], fun m => by rw [LinearMap.sub_apply, Module.End.one_apply, (hπ c).1 m, sub_zero]⟩) hA ((Commute.one_left A).sub_left cm) hw ha' ha (sub_add_cancel _ _).symm hB hy hz)).resolve_left d0
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
