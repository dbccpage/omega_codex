import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonSplitTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.SimpleSupercuspidalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.SupercuspidalTypeTransport
section
open NumberField Filter Matrix
open scoped Classical Topology SimpleTraceFormula.SpectralComparison
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.E8
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n : ℕ}
theorem chi_ne {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} (t : SimpleTraceFormula.SimpleSupercuspidalType v n) {a} (ha : a ∈ t.J) : t.χ a ≠ 0 := by
  intro h
  have e1 := t.mul a ha a⁻¹ (t.J.inv_mem ha)
  rw [mul_inv_cancel, h, zero_mul, t.one.self_of_nhds] at e1
  exact one_ne_zero e1
abbrev sc (n : ℕ) {w : AutomorphicTensorProduct.Pl k'} (u : (ptV k' w).Kˣ) : GLv (Fin n) w := GeneralLinearGroup.scalar (Fin n) u
def IsCentralCharMovedBy (σ : k' ≃+* k') {w : AutomorphicTensorProduct.Pl k'} (t : SimpleTraceFormula.SimpleSupercuspidalType w n) : Prop := ∀ e, IsSplitCompletionIso σ.toRingHom w w e →
  ∃ u : (ptV k' w).Kˣ, ‖(u : (ptV k' w).K)‖ = 1 ∧ t.χ (sc n (Units.map e.toRingHom.toMonoidHom u)) ≠ t.χ (sc n u)
theorem type_mv (C : CycExt k k' d s σ η) (hd : d.Prime) (hn : 0 < n) (w : AutomorphicTensorProduct.Pl k') : ∃ t : SimpleTraceFormula.SimpleSupercuspidalType w n, IsCentralCharMovedBy σ t := by
  obtain ⟨⟨t0⟩, -⟩ := SimpleTraceFormula.simpleSupercuspidal_types k' w n (SimpleTraceFormula.SpectralComparison.mv n w) hn
  by_cases he : ∃ e, IsSplitCompletionIso σ.toRingHom w w e
  swap
  · exact ⟨t0, fun e h => absurd ⟨e, h⟩ he⟩
  obtain ⟨e0, he0⟩ := he
  have key : ∃ t : SimpleTraceFormula.SimpleSupercuspidalType w n, ∃ u : (ptV k' w).Kˣ, ‖(u : (ptV k' w).K)‖ = 1 ∧
      t.χ (sc n (Units.map e0.toRingHom.toMonoidHom u)) ≠ t.χ (sc n u) := by
    by_cases H : ∃ u : (ptV k' w).Kˣ, ‖(u : (ptV k' w).K)‖ = 1 ∧
        t0.χ (sc n (Units.map e0.toRingHom.toMonoidHom u)) ≠ t0.χ (sc n u)
    · exact ⟨t0, H⟩
    · push Not at H
      obtain ⟨χ, hc, u, hu, hne⟩ := E8.chr_unit (ptV k' w) e0 (completionEquiv_ne_refl (sigma_ne C hd) he0) hn
      refine ⟨twS χ (AutomorphicRepresentationsGL.ZelevinskyClassification.chi_nhds (x := ptV k' w) hc) t0, u, hu, fun E => hne ?_⟩
      have E' : t0.χ (sc n (Units.map e0.toRingHom.toMonoidHom u)) *
          (χ (GeneralLinearGroup.det (sc n (Units.map e0.toRingHom.toMonoidHom u))) : ℂ) =
          t0.χ (sc n u) * (χ (GeneralLinearGroup.det (sc n u)) : ℂ) := E
      rw [H u hu] at E'
      have E2 := mul_left_cancel₀ (chi_ne t0 (t0.cen u hu)) E'
      have D1 := BaseChangeAndInduction.det_sc (x := ptV k' w) (ι := Fin n) (Units.map e0.toRingHom.toMonoidHom u)
      have D2 := BaseChangeAndInduction.det_sc (x := ptV k' w) (ι := Fin n) u
      rw [Fintype.card_fin] at D1 D2
      have E3 := Units.ext E2
      have E4 : χ (Units.map e0.toRingHom.toMonoidHom u ^ n) = χ (u ^ n) :=
        (congrArg χ D1).symm.trans (E3.trans (congrArg χ D2))
      simpa only [map_pow] using E4
  obtain ⟨t, u, hu, hne⟩ := key
  refine ⟨t, fun e h => ?_⟩
  have : e = e0 := RingEquiv.toRingHom_injective (WeilDeligneTheory.F.Ex.uniq h he0)
  subst this
  exact ⟨u, hu, hne⟩
theorem cc_in {w : AutomorphicTensorProduct.Pl k'} (t : SimpleTraceFormula.SimpleSupercuspidalType w n) {ρ : Rp (GLv (Fin n) w)} (g : ρ.Good) {l : ℂ} (i : t.In ρ l)
    (u : (ptV k' w).Kˣ) (hu : ‖(u : (ptV k' w).K)‖ = 1) : ((cc (cl (x := ptV k' w) ρ) u : ℂˣ) : ℂ) = t.χ (sc n u) := by
  obtain ⟨y, y0, h1, -⟩ := i
  have kk := BaseChangeAndInduction.cc_spec (x := ptV k' w) g
  have e1 := h1 _ (t.cen u hu)
  have e2 : ρ.π (GeneralLinearGroup.scalar (Fin n) u) y = ((cc (cl (x := ptV k' w) ρ) u : ℂˣ) : ℂ) • y :=
    congrArg (fun f => f y) (kk u)
  exact smul_left_injective ℂ y0 (e2.symm.trans e1)
theorem moved (hG : Glob) (C : CycExt k k' d s σ η) {u₀ : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le u₀ = {w}) (hn : 0 < n)
    (τ : Cusp k' (Fin n)) {t : SimpleTraceFormula.SimpleSupercuspidalType w n} (hm : IsCentralCharMovedBy σ t) {l : ℂ} (i : t.In (τ.loc w) l) :
    supp (localComponentClass (τ.cj σ) w) ≠ {localComponentClass τ w} := by
  obtain ⟨-, -, -, hdm, -, -, -, -, hcj, -⟩ := hG k' n τ w hn
  obtain ⟨⟨e, he⟩, hce⟩ := hcj σ
  have hbw : below σ.toRingHom w = w := by simpa using below_pow C hw 1
  revert e he
  rw [hbw]
  intro e he
  have hT := splE_aut he
  rw [hce w e he]
  intro E
  have p1 : 0 < dm (localComponentClass τ w) := by rw [hdm]; exact hn
  have p2 : 0 < dm (pull e.toRingHom (localComponentClass τ w)) := by rw [rank_pull_class hT]; exact p1
  have c1 := multisetCentralChar_support p2
  rw [E] at c1
  simp only [ccM, Multiset.map_singleton, Multiset.prod_singleton] at c1
  rw [cc_pull hT p1] at c1
  obtain ⟨u, hu, hne⟩ := hm e he
  apply hne
  have g := loc_good τ w
  have nu' : ‖((Units.map e.toRingHom.toMonoidHom u : (ptV k' w).Kˣ) : (ptV k' w).K)‖ = 1 := (hT.nrm _).trans hu
  rw [← cc_in t g i _ nu', ← cc_in t g i u hu]
  exact congrArg Units.val (DFunLike.congr_fun c1 u).symm
theorem FF_eq_zero_of_dm_lt {x : Pt} {S T : Multiset (Cl x)} (h : ∀ c ∈ S, ∀ r ∈ T, dm r < dm c) (s : ℂ) : FF S T s = 0 := by
  rw [FF, ip]
  refine Multiset.sum_eq_zero fun i hi => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
  rw [Multiset.count_eq_zero]
  intro hm
  obtain ⟨r, hr, e⟩ := Multiset.mem_map.1 hm
  have e2 := congrArg dm e
  rw [rank_classDual, rank_class_twist (nu_cont s)] at e2
  have := h c hc r hr
  omega
theorem eps_pair (π₁ π₂ : CF k) {v : AutomorphicTensorProduct.Pl k} (h : ∀ c ∈ supp (localComponentClass π₁.f v), ∀ r ∈ supp (localComponentClass π₂.f v), dm r < dm c)
    {P Pd : Polynomial ℂ} {ε : ℂ → ℂ} (L : HasPairLAndEpsilonFactors (π₁.f.loc v) (π₂.f.loc v) (ψv v) P Pd ε) :
    P = 1 ∧ Pd = 1 ∧ MeromorphicEq ε (multisetGammaFactor (supp (localComponentClass π₁.f v)) (supp (localComponentClass π₂.f v)) (ψv v)) := by
  have hS : RankinSelbergTheory.Sha := RankinSelbergTheory.Main.sha
  have e0 : ∀ s, FF (supp (cl (x := ptV k v) (π₁.f.loc v))) (supp (cl (x := ptV k v) (π₂.f.loc v))) s = 0 :=
    fun s => FF_eq_zero_of_dm_lt h s
  have D := fun s => lDiv (ptV k v) _ _ (π₁.f.loc v) (π₂.f.loc v) (ψv v) P Pd ε π₁.2 π₂.2 (psi_good v) (loc_good π₁.f v)
    (loc_good π₂.f v) (loc_gen hS π₁.f v π₁.2) (loc_gen hS π₂.f v π₂.2) L s
  have g := gamLE (ptV k v) _ _ (π₁.f.loc v) (π₂.f.loc v) (ψv v) π₁.2 π₂.2 (psi_good v) (loc_good π₁.f v) (loc_good π₂.f v)
    (loc_gen hS π₁.f v π₁.2) (loc_gen hS π₂.f v π₂.2)
  have o := LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L
  have p1 : P = 1 := one_of o.1 fun s h =>  (D s).1 h (e0 s)
  have p2 : Pd = 1 := one_of o.2 fun s h => (D (1 - s)).2 (by simpa using h) (e0 _)
  refine ⟨p1, p2, ?_⟩
  have e1 : MeromorphicEq ε (rankinSelbergGammaFactor (π₁.f.loc v) (π₂.f.loc v) (ψv v)) := MeromorphicEq.of_eq fun t => by
    rw [g.1 _ _ _ L t, p1, p2]; simp [evq]
  exact e1.trans g.2.2
theorem isobaricSupport_eq_sum (X : Isob k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport X v = (X.map fun π => supp (localComponentClass π.f v)).sum := rfl
theorem eps_all (X A : Isob k) {v : AutomorphicTensorProduct.Pl k} (h : ∀ c ∈ isobaricSupport X v, ∀ r ∈ isobaricSupport A v, dm r < dm c)
    (Q Qd : CF k → CF k → Polynomial ℂ) (ε : CF k → CF k → ℂ → ℂ)
    (L : ∀ σ ∈ X, ∀ a ∈ A, HasPairLAndEpsilonFactors (σ.f.loc v) (a.f.loc v) (ψv v) (Q σ a) (Qd σ a) (ε σ a)) :
    (∀ σ ∈ X, ∀ a ∈ A, Q σ a = 1 ∧ Qd σ a = 1) ∧ Continuous (fun s => (X.map fun σ => (A.map fun a => ε σ a s).prod).prod) ∧
      MeromorphicEq (fun s => (X.map fun σ => (A.map fun a => ε σ a s).prod).prod) (multisetGammaFactor (isobaricSupport X v) (isobaricSupport A v) (ψv v)) := by
  have H : ∀ σ ∈ X, ∀ a ∈ A, Q σ a = 1 ∧ Qd σ a = 1 ∧ MeromorphicEq (ε σ a) (multisetGammaFactor (supp (localComponentClass σ.f v)) (supp (localComponentClass a.f v)) (ψv v)) :=
    fun σ hσ a ha => eps_pair σ a (fun c hc r hr => h c (Multiset.mem_bind.2 ⟨σ, hσ, hc⟩) r (Multiset.mem_bind.2 ⟨a, ha, hr⟩))
      (L σ hσ a ha)
  have hS : RankinSelbergTheory.Sha := RankinSelbergTheory.Main.sha
  have cont : ∀ σ ∈ X, ∀ a ∈ A, Continuous (ε σ a) := fun σ hσ a ha => by
    obtain ⟨c, f, -, e⟩ := LocalHarmonicAnalysis.Ja.mono_LE (loc_good σ.f v) (loc_good a.f v) (psi_good v).1 (psi_good v).2
      (loc_gen hS σ.f v σ.2) (loc_gen hS a.f v a.2) (L σ hσ a ha)
    have qw : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
    rw [show ε σ a = _ from funext e]
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl qw))
  refine ⟨fun σ hσ a ha => ⟨(H σ hσ a ha).1, (H σ hσ a ha).2.1⟩,
    continuous_multiset_prod _ fun σ hσ => continuous_multiset_prod _ fun a ha => cont σ hσ a ha, ?_⟩
  rw [isobaricSupport_eq_sum X, multisetGamma_sum_left]
  refine MeromorphicEq.mprod _ fun σ hσ => ?_
  rw [isobaricSupport_eq_sum A, multisetGamma_sum_right]
  exact MeromorphicEq.mprod _ fun a ha => (H σ hσ a ha).2.2
end UnitaryConverseTheorem.SolubleBaseChangeInduction.E8
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.E8
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem per_mono {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {S T : Multiset (Cl x)} (hS : AllCuspidal S) (hT : AllCuspidal T)
    (hdm : ∀ c ∈ S, ∀ r ∈ T, dm r < dm c) {m : ℕ} (hm : 0 < m)
    (hper : S = S.map (tw (nu x (2 * Real.pi * Complex.I / (m * Real.log (SymplecticTransfer.qv x.v)))))) :
    ∃ (c : ℂ) (g : ℤ), c ≠ 0 ∧ ∀ Δ : ℂ, MeromorphicEq (multisetGammaFactor (S.map (tw (nu x Δ))) T ψ)
      fun t => c * (((SymplecticTransfer.qv x.v ^ m : ℝ)) : ℂ) ^ (-((g : ℂ) * (t + Δ))) := by
  obtain ⟨f, c, hc, e⟩ := (divLoc x ψ S T G hS hT).2.2.1 (FF_eq_zero_of_dm_lt hdm)
  have hq : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ _
  have hdiv : (m : ℤ) ∣ f := by
    refine dvd_of_period hc f hm hq ?_
    have e1 := e.shift (2 * Real.pi * Complex.I / (m * Real.log (SymplecticTransfer.qv x.v)))
    rw [← multisetGamma_twist_absValuePow G _ hS hT, ← hper] at e1
    exact e.symm.trans e1
  obtain ⟨g, rfl⟩ := hdiv
  refine ⟨c, g, hc, fun Δ => ?_⟩
  rw [multisetGamma_twist_absValuePow G Δ hS hT]
  refine (e.shift Δ).trans (MeromorphicEq.of_eq fun t => ?_)
  rw [Ai.cpow_pow_real _ (SymplecticTransfer.residueCard_pos₃ _)]
  congr 2; push_cast; ring
theorem fd_pos' (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') : 0 < fd h w := by
  rcases Nat.eq_zero_or_pos (fd h w) with e | e
  · have := qv_eq_qv_placeUnder_pow_residueDegree h w
    rw [e, pow_zero] at this
    exact absurd this (SymplecticTransfer.one_lt_residueCard₇ w).ne'
  · exact e
theorem fin (h : k ≤ k') (A : Isob k) (r : ℕ) (v : AutomorphicTensorProduct.Pl k) (S : AutomorphicTensorProduct.Pl k' → Multiset (Cl (ptV k v)))
    (hS : ∀ w ∈ ov h v, AllCuspidal (S w)) (hdm : ∀ w ∈ ov h v, ∀ c ∈ S w, ∀ b ∈ isobaricSupport A v, dm b < dm c)
    (hper : ∀ w ∈ ov h v, S w = (S w).map (tw (nu (ptV k v)
      (2 * Real.pi * Complex.I / ((fd h w : ℂ) * Real.log (SymplecticTransfer.qv (ptV k v).v))))))
    (c₀ : ℂ) (c0 : c₀ ≠ 0) (l₀ : AutomorphicTensorProduct.Pl k' → ℂ) (hl₀ : ∀ w ∈ ov h v, l₀ w ≠ 0) :
    ∃ (C₀ : ℂ) (f : AutomorphicTensorProduct.Pl k' → ℤ), C₀ ≠ 0 ∧ ∀ (X : Isob k) (l : AutomorphicTensorProduct.Pl k' → ℂ) (Δ : AutomorphicTensorProduct.Pl k' → ℂ),
      (∀ w ∈ ov h v, l w = (SymplecticTransfer.qv w : ℂ) ^ (-Δ w) * l₀ w) →
      isobaricSupport X v = ∑ w ∈ ov h v, (S w).map (tw (nu (ptV k v) (Δ w))) →
      ∀ (Q Qd : CF k → CF k → Polynomial ℂ) (ε : CF k → CF k → ℂ → ℂ),
      (∀ σ ∈ X, ∀ a ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc v) (a.f.loc v) (ψv v) (Q σ a) (Qd σ a) (ε σ a)) →
      (∀ σ ∈ X, ∀ a ∈ A, Q σ a = 1 ∧ Qd σ a = 1) ∧ ∀ s, c₀ ^ r * (X.map fun σ => (A.map fun a => ε σ a s).prod).prod =
        C₀ * ∏ w ∈ ov h v, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f w := by
  have G := psi_good v
  have hT := allCuspidal_isobaricSupport A v
  have hw : ∀ w, ∃ (c : ℂ) (g : ℤ), w ∈ ov h v → c ≠ 0 ∧ ∀ Δ : ℂ, MeromorphicEq (multisetGammaFactor ((S w).map (tw (nu (ptV k v) Δ))) (isobaricSupport A v) (ψv v))
      fun t => c * (SymplecticTransfer.qv w : ℂ) ^ (-((g : ℂ) * (t + Δ))) := fun w => by
    by_cases m : w ∈ ov h v
    · obtain ⟨c, g, hc, e⟩ := per_mono G (hS w m) hT (hdm w m) (fd_pos' h w) (hper w m)
      have q : SymplecticTransfer.qv (ptV k v).v ^ fd h w = SymplecticTransfer.qv w := by
        rw [qv_eq_qv_placeUnder_pow_residueDegree h w, BaseChangeAndInduction.mem_placesOver₆.1 m]; rfl
      rw [q] at e
      exact ⟨c, g, fun _ => ⟨hc, e⟩⟩
    · exact ⟨0, 0, fun z => absurd z m⟩
  choose c g hcg using hw
  refine ⟨c₀ ^ r * ∏ w ∈ ov h v, (c w * (l₀ w ^ g w)⁻¹), g,
    mul_ne_zero (pow_ne_zero _ c0) (Finset.prod_ne_zero_iff.2 fun w m =>
      mul_ne_zero (hcg w m).1 (inv_ne_zero (zpow_ne_zero _ (hl₀ w m)))), fun X l Δ hl hX Q Qd ε L => ?_⟩
  have hd : ∀ p ∈ isobaricSupport X v, ∀ b ∈ isobaricSupport A v, dm b < dm p := fun p hp b hb => by
    rw [hX] at hp
    obtain ⟨w, m, hp'⟩ := Multiset.mem_sum.1 hp
    obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hp'
    rw [rank_class_twist (nu_cont _)]
    exact hdm w m c' hc' b hb
  obtain ⟨e1, ct, e2⟩ := eps_all X A hd Q Qd ε L
  refine ⟨e1, fun s => ?_⟩
  have e3 : MeromorphicEq (fun s => (X.map fun σ => (A.map fun a => ε σ a s).prod).prod)
      fun s => ∏ w ∈ ov h v, c w * (SymplecticTransfer.qv w : ℂ) ^ (-((g w : ℂ) * (s + Δ w))) := by
    refine e2.trans ?_
    rw [hX]
    have := multisetGamma_sum_left (T := isobaricSupport A v) (ψ := ψv v) (ov h v).val fun w => (S w).map (tw (nu (ptV k v) (Δ w)))
    refine (MeromorphicEq.of_eq fun s => congrFun this s).trans ?_
    exact MeromorphicEq.prod (ov h v) fun w m => (hcg w m).2 (Δ w)
  have cr : Continuous fun s : ℂ => ∏ w ∈ ov h v, c w * (SymplecticTransfer.qv w : ℂ) ^ (-((g w : ℂ) * (s + Δ w))) := by
    refine continuous_finsetProd _ fun w _ => ?_
    have qw : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl qw))
  rw [congrFun (e3.eq_of_cont ct cr) s, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w m => ?_
  have qw : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  have z1 : (SymplecticTransfer.qv w : ℂ) ^ (-Δ w) * l₀ w * (SymplecticTransfer.qv w : ℂ) ^ (-s) = l₀ w * (SymplecticTransfer.qv w : ℂ) ^ (-(s + Δ w)) := by
    rw [neg_add, Complex.cpow_add _ _ qw]; ring
  have z : ((SymplecticTransfer.qv w : ℂ) ^ (-Δ w) * l₀ w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ g w =
      l₀ w ^ g w * (SymplecticTransfer.qv w : ℂ) ^ (-((g w : ℂ) * (s + Δ w))) := by
    rw [z1, mul_zpow, ← Complex.cpow_int_mul, mul_neg]
  rw [hl w m, z]
  have l1 : l₀ w ^ g w ≠ 0 := zpow_ne_zero _ (hl₀ w m)
  field_simp
end UnitaryConverseTheorem.SolubleBaseChangeInduction.E8
end
end
