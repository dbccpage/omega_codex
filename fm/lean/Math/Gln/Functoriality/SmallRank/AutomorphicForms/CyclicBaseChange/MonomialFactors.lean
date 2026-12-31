import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.EpsilonFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonSplitTypes
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Irreducibility
open NumberField Filter Matrix
open scoped Classical Topology SimpleTraceFormula.SpectralComparison
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open TotallyRealFunctoriality (IsExactInductionWithConstants)
namespace E8
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n : ℕ}
theorem nu_per (v : AutomorphicTensorProduct.Pl k) : nu (ptV k v) (2 * Real.pi * Complex.I / (Real.log (SymplecticTransfer.qv v) : ℂ)) = 1 := by
  have := nu_period (ptV k v) (by rw [residueCard_cast_real]; exact SymplecticTransfer.one_lt_residueCard₇ v)
  rwa [residueCard_cast_real] at this
theorem gam_I (hG : Glob) (X : Isob k) (v : AutomorphicTensorProduct.Pl k) {b : Cl (ptV k v)} (h0 : 0 < dm b) (hb : IsGenericClass (ψv v) b) :
    MeromorphicEq (fun s => (X.map fun π => gam (localComponentClass π.f v) b (ψv v) s).prod) (multisetGammaFactor (isobaricSupport X v) {b} (ψv v)) := by
  rw [isobaricSupport_eq_sum, multisetGamma_sum_left]
  refine MeromorphicEq.mprod _ fun π _ => ?_
  obtain ⟨-, -, -, hdm, hgp, -⟩ := hG k π.rk π.f v π.2
  exact gam_supp_left (psi_good v) (by rw [hdm]; exact π.2) h0 hgp hb
theorem c_eq (hG : Glob) (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hov : ov h v = {w}) (hn : 0 < n) {τ τ₀ : Cusp k' (Fin n)}
    {X X₀ : Isob k} {Δ : ℂ} (e1 : localComponentClass τ w = tw (nu _ Δ) (localComponentClass τ₀ w)) (eS : isobaricSupport X v = (isobaricSupport X₀ v).map (tw (nu _ Δ))) (c c₀ : ℂ)
    (hc : MeromorphicEq (fun s => ∏ w' ∈ ov h v, gam (localComponentClass τ w') (ch (cN h w' (1 : Chr (ptV k v)))) (ψv w') s)
      fun s => c * (X.map fun π => gam (localComponentClass π.f v) (ch (1 : Chr (ptV k v))) (ψv v) s).prod)
    (hc₀ : MeromorphicEq (fun s => ∏ w' ∈ ov h v, gam (localComponentClass τ₀ w') (ch (cN h w' (1 : Chr (ptV k v)))) (ψv w') s)
      fun s => c₀ * (X₀.map fun π => gam (localComponentClass π.f v) (ch (1 : Chr (ptV k v))) (ψv v) s).prod) : c = c₀ := by
  simp only [hov, Finset.prod_singleton, characterCompNorm_one] at hc hc₀
  have Gw := psi_good w
  have Gu := psi_good v
  obtain ⟨-, -, -, hdmτ, hgpτ, -⟩ := hG k' n τ₀ w hn
  have pτ : 0 < dm (localComponentClass τ₀ w) := by rw [hdmτ]; exact hn
  have p1 : 0 < dm (ch (1 : Chr (ptV k' w))) := by rw [dim_charClass continuous_const]; exact one_pos
  have g1 : IsGenericClass (ψv w) (ch (1 : Chr (ptV k' w))) := LocalHarmonicAnalysis.LinkedSegments.Cu.gp Gw (cuspidal_charClass continuous_const)
  have eτ : gam (localComponentClass τ w) (ch 1) (ψv w) = fun s => gam (localComponentClass τ₀ w) (ch 1) (ψv w) (s + Δ) := by
    rw [e1]; exact gam_nu Gw Δ pτ p1 hgpτ g1
  have q1 : 0 < dm (ch (1 : Chr (ptV k v))) := by rw [dim_charClass continuous_const]; exact one_pos
  have h1 : IsGenericClass (ψv v) (ch (1 : Chr (ptV k v))) := LocalHarmonicAnalysis.LinkedSegments.Cu.gp Gu (cuspidal_charClass continuous_const)
  have c1 : AllCuspidal ({ch (1 : Chr (ptV k v))} : Multiset (Cl (ptV k v))) := fun a ha => by
    rw [Multiset.mem_singleton.1 ha]; exact cuspidal_charClass continuous_const
  have ps := gam_I hG X v q1 h1
  have ps0 := gam_I hG X₀ v q1 h1
  rw [eS, multisetGamma_twist_absValuePow Gu Δ (allCuspidal_isobaricSupport X₀ v) c1] at ps
  have A1 : MeromorphicEq (fun s => c * multisetGammaFactor (isobaricSupport X₀ v) {ch 1} (ψv v) (s + Δ)) fun s => c₀ * multisetGammaFactor (isobaricSupport X₀ v) {ch 1} (ψv v) (s + Δ) := by
    have B1 : MeromorphicEq (fun s => gam (localComponentClass τ w) (ch 1) (ψv w) s) fun s => c * multisetGammaFactor (isobaricSupport X₀ v) {ch 1} (ψv v) (s + Δ) :=
      hc.trans (MeromorphicEq.rfl.mul ps)
    have B2 := (hc₀.trans (MeromorphicEq.rfl.mul ps0)).shift Δ
    rw [eτ] at B1
    exact B1.symm.trans B2
  have A2 := A1.shift (-Δ)
  simp only [neg_add_cancel_right] at A2
  have mer := meromorphic_gamM_of_cuspidal Gu (allCuspidal_isobaricSupport X₀ v) c1
  have A3 := MeromorphicEq.cancel_right mer (f := fun _ => c) (g := fun _ => c₀) A2
  exact congrFun (A3.eq_of_cont continuous_const continuous_const) 0
end E8
open E8
theorem monoB : BaseChangeMonomialFactors := by
  intro k k' _ _ d s σ η C hd _ A n hn v uA hn2 hrk hsph
  have gl : Glob := BaseChangeAndInduction.Main.glob
  have LN : WeakLiftNonSplitProperties := BaseChangeAndInduction.Main.locN
  have P : AutomorphicTensorProduct.Places := AutomorphicTensorProduct.places
  have hSS : SimpleTraceFormula.SimpleSupercuspidalProperties := SimpleTraceFormula.simpleSupercuspidal_types
  have hT : ∀ w : AutomorphicTensorProduct.Pl k', ∃ t : SimpleTraceFormula.SimpleSupercuspidalType w n, ¬ SplitIn C.le v → IsCentralCharMovedBy σ t := fun w =>
    (type_mv C hd hn w).imp fun t ht _ => ht
  choose t ht using hT
  by_cases hex : ∃ (τ : Cusp k' (Fin n)) (X : Isob k) (c : AutomorphicTensorProduct.Pl k → ℂ) (l : AutomorphicTensorProduct.Pl k' → ℂ), IsExactInductionWithConstants C.le (cf τ hn) X c ∧
      ∀ w ∈ ov C.le v, (t w).In (τ.loc w) (l w)
  swap
  · exact ⟨t, 1, 0, one_ne_zero, fun τ X c l G hin => absurd ⟨τ, X, c, l, G, hin⟩ hex⟩
  obtain ⟨τ₀, X₀, c₀, l₀, ⟨u₀, uX₀, W₀, E₀, c₀0, -, -, loc₀, -⟩, hin₀⟩ := hex
  have hl₀ : ∀ w ∈ ov C.le v, l₀ w ≠ 0 := fun w m => (TotallyRealFunctoriality.SimpleSupercuspidalFactors.unramified_twist_of_same_type hSS hn (t w) τ₀ τ₀ (hin₀ w m) (hin₀ w m)).1
  have cu₀ : ∀ w ∈ ov C.le v, Cu (localComponentClass τ₀ w) := fun w m => (TotallyRealFunctoriality.SimpleSupercuspidalFactors.unramified_twist_of_same_type hSS hn (t w) τ₀ τ₀ (hin₀ w m) (hin₀ w m)).2.1
  have rel : ∀ (τ : Cusp k' (Fin n)) (l : AutomorphicTensorProduct.Pl k' → ℂ), (∀ w ∈ ov C.le v, (t w).In (τ.loc w) (l w)) →
      ∃ Δ : AutomorphicTensorProduct.Pl k' → ℂ, ∀ w ∈ ov C.le v, localComponentClass τ w = tw (nu _ (Δ w)) (localComponentClass τ₀ w) ∧ l w = (SymplecticTransfer.qv w : ℂ) ^ (-Δ w) * l₀ w ∧
        Cu (localComponentClass τ w) := fun τ l hin => by
    have : ∀ w, ∃ Δ : ℂ, w ∈ ov C.le v → localComponentClass τ w = tw (nu _ Δ) (localComponentClass τ₀ w) ∧ l w = (SymplecticTransfer.qv w : ℂ) ^ (-Δ) * l₀ w ∧
        Cu (localComponentClass τ w) := fun w => by
      by_cases m : w ∈ ov C.le v
      · obtain ⟨-, hc, Δ, e1, e2⟩ := TotallyRealFunctoriality.SimpleSupercuspidalFactors.unramified_twist_of_same_type hSS hn (t w) τ τ₀ (hin w m) (hin₀ w m)
        exact ⟨Δ, fun _ => ⟨e1, e2, hc⟩⟩
      · exact ⟨0, fun z => absurd z m⟩
    choose Δ hΔ using this
    exact ⟨Δ, hΔ⟩
  by_cases hs : SplitIn C.le v
  · have hsA := hsph hs
    have hp : ∀ w, ∃ p : Cl (ptV k' w) → Cl (ptV k v), w ∈ ov C.le v → ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧ p = pull e.toRingHom :=
      fun w => by
      by_cases m : w ∈ ov C.le v
      · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn P C hd (BaseChangeAndInduction.mem_placesOver₆.1 m) hs
        exact ⟨pull e.toRingHom, fun _ => ⟨e, he, rfl⟩⟩
      · exact ⟨fun _ => ch 1, fun z => absurd z m⟩
    choose p hp using hp
    have s1 : ∀ (τ : Cusp k' (Fin n)) (w : AutomorphicTensorProduct.Pl k'), Cu (localComponentClass τ w) → isobaricSupport {cf τ hn} w = {localComponentClass τ w} := fun τ w hc => by
      rw [CyclicBaseChange₃.isobaricSupport_singleton₄]; exact hc.supp
    have hb : ∀ w ∈ ov C.le v, ∀ c ∈ (isobaricSupport {cf τ₀ hn} w).map (p w), Cu c ∧ dm c = n := fun w m c hc => by
      obtain ⟨e, he, pe⟩ := hp w m
      have tp := splE_incl he (fd_split P C hd (BaseChangeAndInduction.mem_placesOver₆.1 m) hs)
      rw [s1 τ₀ w (cu₀ w m), Multiset.map_singleton] at hc
      rw [Multiset.mem_singleton.1 hc, pe]
      exact ⟨cuspidal_pull_class tp (cu₀ w m), (rank_pull_class tp _).trans (rank_localComponent τ₀ w)⟩
    have hone : ∀ b ∈ isobaricSupport A v, dm b = 1 := fun b hb' => by
      obtain ⟨a, ha, hb2⟩ := Multiset.mem_bind.1 hb'
      rw [(formUnramifiedExponents_spec gl a v (hsA a ha)).2] at hb2
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hb2
      exact dim_charClass (nu_cont z)
    have hper : ∀ w ∈ ov C.le v, (isobaricSupport {cf τ₀ hn} w).map (p w) = ((isobaricSupport {cf τ₀ hn} w).map (p w)).map (tw (nu (ptV k v)
        (2 * Real.pi * Complex.I / ((fd C.le w : ℂ) * Real.log (SymplecticTransfer.qv (ptV k v).v))))) := fun w m => by
      have f1 := fd_split P C hd (BaseChangeAndInduction.mem_placesOver₆.1 m) hs
      rw [f1, Nat.cast_one, one_mul, show nu (ptV k v) (2 * Real.pi * Complex.I / (Real.log (SymplecticTransfer.qv (ptV k v).v) : ℂ)) = 1 from nu_per v]
      simp [tw_one]
    obtain ⟨C₀, f, C0, H⟩ := fin C.le A (n + 1) v (fun w => (isobaricSupport {cf τ₀ hn} w).map (p w))
      (fun w m c hc => (hb w m c hc).1)
      (fun w m c hc b hb' => by
        rw [(hb w m c hc).2, hone b hb']; omega)
      hper 1 one_ne_zero l₀ hl₀
    refine ⟨t, C₀, f, C0, fun τ X c l G hin Q Qd ε L => ?_⟩
    obtain ⟨Δ, hΔ⟩ := rel τ l hin
    obtain ⟨uτ, uX, W, E, c0, -, csp, -⟩ := G
    have hX := E v p hp
    rw [csp v hs]
    refine H X l Δ (fun w m => (hΔ w m).2.1) (hX.trans (Finset.sum_congr rfl fun w m => ?_)) Q Qd ε L
    obtain ⟨e, he, pe⟩ := hp w m
    have tp := splE_incl he (fd_split P C hd (BaseChangeAndInduction.mem_placesOver₆.1 m) hs)
    rw [s1 τ w (hΔ w m).2.2, s1 τ₀ w (cu₀ w m), (hΔ w m).1, pe]
    simp only [Multiset.map_singleton]
    rw [tw_pull, nu_pull tp]
  · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton P C hd v).1 hs
    have mw : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    have hu := BaseChangeAndInduction.mem_placesOver₆.1 mw
    have pos : 0 < dm (localComponentClass (cf τ₀ hn).f w) := by rw [show dm (localComponentClass (cf τ₀ hn).f w) = n from rank_localComponent τ₀ w]; exact hn
    obtain ⟨a₀, ha₀⟩ := induction_support_singleton_of_moved LN C hd hw (cf τ₀ hn) X₀ u₀ uX₀ W₀ (cu₀ w mw)
      (moved gl C hw hn τ₀ (ht w hs) (hin₀ w mw))
    have da : dm a₀ = n * d := by
      have e1 := CuspFormLocalComponents₂.rank_isobaricSupport X₀ v
      have e2 := ((BaseChangeAndInduction.Main.wOps k k' C.le X₀ X₀ {cf τ₀ hn} {cf τ₀ hn}).1 W₀).2.1
      rw [AutomorphicTensorProduct.relfinrank_cyc C hd] at e2
      rw [ha₀] at e1
      simpa [rk, AutomorphicTensorProduct.rank] using e1.trans e2
    have db : ∀ b ∈ isobaricSupport A v, dm b ≤ n + 1 := fun b hb => by
      have e1 := CuspFormLocalComponents₂.rank_isobaricSupport A v
      rw [hrk] at e1
      have h2 : dm b ≤ rk (isobaricSupport A v) := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hb)
      omega
    have hper : ∀ w' ∈ ov C.le v, isobaricSupport X₀ v = (isobaricSupport X₀ v).map (tw (nu (ptV k v)
        (2 * Real.pi * Complex.I / ((fd C.le w' : ℂ) * Real.log (SymplecticTransfer.qv (ptV k v).v))))) := fun w' m => by
      have ww : w' = w := Finset.mem_singleton.1 (hw ▸ m)
      subst ww
      have hq : nu (ptV k' w') (2 * Real.pi * Complex.I / ((fd C.le w' : ℂ) * Real.log (SymplecticTransfer.qv (ptV k v).v))) = 1 := by
        have e0 := nu_per w'
        have e : (Real.log (SymplecticTransfer.qv w') : ℂ) = (fd C.le w' : ℂ) * Real.log (SymplecticTransfer.qv (ptV k v).v) := by
          rw [qv_eq_qv_placeUnder_pow_residueDegree C.le w', hu, Real.log_pow]; push_cast; rfl
        rw [e] at e0
        exact e0
      have he : localComponentClass (cf τ₀ hn).f w' = tw (nu _ (2 * Real.pi * Complex.I / ((fd C.le w' : ℂ) * Real.log (SymplecticTransfer.qv (ptV k v).v))))
          (localComponentClass (cf τ₀ hn).f w') := by rw [hq, tw_one]
      exact induction_support_unramified_twist LN C hd hw (cf τ₀ hn) (cf τ₀ hn) X₀ X₀ u₀ u₀ uX₀ uX₀ W₀ W₀ _ he pos
    obtain ⟨C₀, f, C0, H⟩ := fin C.le A (n + 1) v (fun _ => isobaricSupport X₀ v) (fun _ _ => allCuspidal_isobaricSupport X₀ v)
      (fun _ _ c hc b hb => by
        have e1 : c = a₀ := by
          rw [ha₀] at hc; exact Multiset.mem_singleton.1 hc
        have e2 := db b hb
        have e3 : 2 ≤ d := hd.two_le
        rw [e1, da]
        nlinarith)
      hper (c₀ v) (c₀0 v) l₀ hl₀
    refine ⟨t, C₀, f, C0, fun τ X c l G hin Q Qd ε L => ?_⟩
    obtain ⟨Δ, hΔ⟩ := rel τ l hin
    obtain ⟨uτ, uX, W, E, c0, -, -, loc, -⟩ := G
    have eS := induction_support_unramified_twist LN C hd hw (cf τ₀ hn) (cf τ hn) X₀ X u₀ uτ uX₀ uX W₀ W (Δ w) (hΔ w mw).1 pos
    have cc : c v = c₀ v := c_eq gl C.le hw hn (hΔ w mw).1 eS (c v) (c₀ v) (loc v 1 continuous_one) (loc₀ v 1 continuous_one)
    rw [cc]
    refine H X l Δ (fun w' m => (hΔ w' m).2.1) ?_ Q Qd ε L
    rw [hw, Finset.sum_singleton]
    exact eS
end UnitaryConverseTheorem.SolubleBaseChangeInduction
