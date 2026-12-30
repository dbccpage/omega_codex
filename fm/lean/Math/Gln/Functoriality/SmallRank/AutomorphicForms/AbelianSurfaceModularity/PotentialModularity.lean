import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Main
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ SplC IsComplexConjugation₄ tf Tate du md)
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.PotentialModularityFields₂ TotallyRealModularity.SolubleFieldChebotarev TotallyRealModularity.Pg
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary

theorem residualPotentialModularityAtP_of_solubleTower (hC : CurveP) (hT : SolubleTowerTwoPrimes) : ResidualPotentialModularityAtP := by
  obtain ⟨C, hC⟩ := hC
  have mf := modFld
  have iw := iwahoriLevelBaseChange_holds CyclicBaseChange.tb0
  refine ⟨max C 5, fun l _ p F N₀ ι r B₀ pp lp' tF hl uF res ppe ur lB pB fN₀ => ?_⟩
  have lp : l.Prime := Fact.out
  have l5 : 5 ≤ l := (le_max_right _ _).trans hl.le
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨k, A, gk, tk, uk, rk, oA, iA, gl, gp⟩ := hC l p F r ((le_max_left _ _).trans_lt hl) pp lp' tF uF res.fz res.det
    ppe ur
  have : NumberField k := { to_finiteDimensional := tk.1 }
  have := tk.2
  obtain ⟨π₀, w₀, h₀⟩ := form (l := l) mf gm oA
  obtain ⟨N₁, fN₁, bc⟩ := iw k π₀ w₀
  obtain ⟨hr, Nr, fNr, kr⟩ := res.fz
  obtain ⟨B₁, hB₁⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  obtain ⟨B₂, hB₂⟩ := (EllipticTateModule.L.goodReductionBasics₂ k A oA).1
  let ok : Ideal Zb → Prop := fun P => Off B₀ P ∧ Unram F P r ∧ ∃ a, GoodAt k A P a
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∉ P ∧ ¬ ∀ x ∈ Gal F, ok (x • P)}
  have fU : ∀ P ∈ U, ¬ Off (B₀ ∪ (B₁ ∪ B₂)) P := fun P hP o => hP.2.2 fun x _ => by
    obtain ⟨o0, o1⟩ := ModularityQuadraticParameters.off_union ((off_smul x).2 o)
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o1
    have m := max_smul hP.1 x
    exact ⟨o0, fun g hg => kr g ⟨hg.2, hB₁ _ m o1 hg.1⟩, hB₂ _ m o2⟩
  have iU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U := fun P hP g hg =>
    ⟨max_smul hP.1 g, fun h => hP.2.1 ((nat_smul_mem _ _).1 h), fun h => hP.2.2 fun x hx => by
      simpa [← mul_smul] using h (x * g⁻¹) (mul_mem hx (inv_mem hg))⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → ok P := fun P m h h' => by
    simpa using not_not.1 (fun c => h ⟨m, h', c⟩) 1 (one_mem _)
  have nP : ∀ P ∈ U, (p : Zb) ∉ P := fun P hP h => hP.2.2 fun x _ => by
    have m := max_smul hP.1 x
    have h' : (p : Zb) ∈ x • P := (nat_smul_mem _ _).2 h
    exact ⟨by_contra fun o => not_both (l := p) m pB o h', ur _ m h', gp _ m h'⟩
  obtain ⟨K, E₀, gK, kK, bs, uK, sp, sP, dP, lU⟩ := hT l p F k ((N₀ ⊔ N₁) ⊔ (cyc (l ^ 2) ⊔ Nr)) U (B₀ ∪ (B₁ ∪ B₂)) lp pp
    (by omega) tk gk uk (fd_sup (fd_sup fN₀ fN₁) (fd_sup (fd_cyc (pow_pos lp.pos 2)) fNr))
    (fun P h => ⟨h.1, h.2.1, nP P h, fU P h⟩) iU
  have nK : NumberField K := { to_finiteDimensional := bs.1.1 }
  have := bs.1.2
  obtain ⟨π, w, wb, hπ⟩ := bc K kK
  have lN : ∀ P ∈ U, ∀ M : Fld, M ≤ (N₀ ⊔ N₁) ⊔ (cyc (l ^ 2) ⊔ Nr) → loc K P ≤ Gal M := fun P h M le =>
    ((lU P h).trans inf_le_left).trans (Gal_anti le)
  refine ⟨K, E₀, nK, U, π, ⟨gK, bs, uK, sp, ⟨fun P h => h.1, fun P h => h.2.1, ⟨_, fU⟩,
    fun P h g hg => iU P h g (Gal_anti gK.1 hg), fun P h => (lU P h).trans inf_le_right,
    fun P h => lN P h _ (le_sup_left.trans le_sup_right)⟩, ⟨w, fun P m h => (hπ P m).1 (h₀ P m ?_).1,
    fun P h => (hπ P h.1).2 ((inf_le_inf_right _ (Ine_le_Dec P)).trans (lN P h _ (le_sup_right.trans le_sup_left)))⟩,
    fun R hR => ?_, fun P h g hg => kr g ⟨Gal_anti gK.1 hg.2, lN P h _ (le_sup_right.trans le_sup_right) hg⟩,
    fun P m h h' g hg => (out P m h h').2.1 g ⟨hg.1, Gal_anti gK.1 hg.2⟩⟩,
    fun P m o => ⟨m, not_both m lB o, fun h => o (by simpa using (h 1 (one_mem _)).1)⟩,
    fun P h => lN P h _ (le_sup_left.trans le_sup_left),
    fun P m h g hg => dP P m h ⟨Ine_le_Dec P hg.1, rk P m h hg⟩, sP, fun P _ h hU => nP P hU h⟩
  · by_cases h' : (l : Zb) ∈ P
    · exact gl P m h'
    · exact (out P m h h').2.2
  · obtain ⟨e, ρ, hT'⟩ := ((EllipticTateModule.L.existenceProperty k A oA).2.2.2.2 l).1
    obtain ⟨Z, hZ⟩ := iA e ρ hT'
    obtain ⟨B₄, hB₄⟩ := up kK wb ι (((EllipticTateModule.L.existenceProperty k A oA).2.2.2.2 l).2 e ρ hT').2.1
    refine ⟨insert l (B₂ ∪ B₄), fun P m o => ?_⟩
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o
    obtain ⟨o2, o3⟩ := ModularityQuadraticParameters.off_union o2
    obtain ⟨a, b⟩ := h₀ P m (hB₂ P m o2)
    refine ⟨(hπ P m).1 a, fun φ hφ => ⟨(du ρ φ⁻¹).val.charpoly, ?_,
      charpoly_dual_map_residue ⟨Z, fun g hg => hZ g (Gal_anti kK hg)⟩ hR (inv_mem hφ.1)⟩⟩
    rw [← hB₄ P m o3 (b e ρ ι hT' o1) φ hφ, ← Matrix.charpoly_map]
    rfl

theorem dual_one {l : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (h : DualRed H R r) {g : G}
    (hg : g ∈ H) (h1 : R g = 1) : r g = 1 := by
  obtain ⟨i, X, e⟩ := h
  have e1 := e g hg
  have h2 : (red R g).val = 1 := by simp [red, h1]
  rw [h2] at e1
  have e2 : (((r g)⁻¹.val)ᵀ).map i = 1 := by
    have : X⁻¹.val * (X.val * (((r g)⁻¹.val)ᵀ).map i * X⁻¹.val) * X.val = X⁻¹.val * 1 * X.val := by rw [← e1]
    simpa [mul_assoc] using this
  have e3 : ((r g)⁻¹.val)ᵀ = 1 := by
    ext a b
    apply i.injective
    have := congrFun (congrFun e2 a) b
    simpa [Matrix.one_apply, apply_ite i] using this
  have e4 : (r g)⁻¹ = 1 := Units.ext (by simpa using e3)
  simpa using e4

theorem potentialModularityLiftAtP_of_residual (h : ResidualPotentialModularityAtP) : PotentialModularityLiftAtP := by
  obtain ⟨C₁, hR⟩ := h
  obtain ⟨C₂, hL⟩ := unramifiedLiftingStep_holds
  obtain ⟨C₃, hBig⟩ := adequate_conj_SL2_holds
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  intro l _ p F ι R r pp lp' tF hC uF t ppe ur
  obtain ⟨B, hB⟩ := t.fin
  have hB' : ∀ P : Ideal Zb, P.IsMaximal → Off (B.erase p) P → Unram F P R := fun P hP o => by
    by_cases h : (p : Zb) ∈ P
    · exact ur P hP h
    · refine hB P hP fun q hq qp => ?_
      rcases eq_or_ne q p with rfl | ne
      · exact h
      · exact o q (Finset.mem_erase.2 ⟨ne, hq⟩) qp
  have ur' : HoldsAtPlacesOver p fun P => Unram F P r := fun P m h g hg => dual_one t.dual hg.2 (ur P m h g hg)
  obtain ⟨N, fN, near⟩ := near_of t.rep
  obtain ⟨K, E₀, _, U, π', hM, hU1, hU2, rK, sP, nU⟩ := hR l p F N ι r ((B.erase p).erase l) pp lp' tF (by omega) uF t.res
    ppe ur' (by simp) (by simp) fN
  have hFK := hM.gal.1
  have bs := hM.bs
  have imaginaryQuadratic₂ := imagQuadratic_of_base bs
  have fE := imaginaryQuadratic₂.fd
  have gL : GalOver F (K ⊔ E₀) := go_sup hM.gal fun g _ h hh => conj_mem_galois_imaginaryQuadratic imaginaryQuadratic₂ g hh
  have uL := unramIn_sup hM.unr (unramIn_of_SplC hM.spl)
  obtain ⟨rL, -, c, hc, e1, e2⟩ := inertia_preserves_SL2_holds l F (K ⊔ E₀) r (by omega) inferInstance gL uL t.res
  have dL := dual_mono t.dual (Gal_anti gL.1)
  obtain ⟨bg, ir⟩ := hBig l (K ⊔ E₀) R r (by omega) rL dL
  have tg : ModularityLiftingTarget K E₀ U R := tgK RankTwoModularityLifting.uni (by omega) hFK t hB' hU1 near hU2 hM.lv hM.triv bg
    ⟨c, hc, eps_neg e1, red_tr dL hc e2⟩
  obtain ⟨π, lev, fr⟩ := hL l K E₀ ι U π' R bs (by omega) hM.unr hM.spl hM.lv tg hM.lev
    (hM.cg R (dual_mono t.dual (Gal_anti hFK)))
  obtain ⟨B₁, hB₁⟩ := hM.lv.fin
  refine ⟨K, E₀, inferInstance, π, hM.gal, bs.1, imaginaryQuadratic₂, rK, sP, ir, lev.1.1, ⟨insert l B₁, fun P hP off hd => ?_⟩,
    fun P m h => lev.2.1 P m (nU P m h)⟩
  have nU' : P ∉ U := fun h => hB₁ P h fun q hq => off q (Finset.mem_insert_of_mem hq)
  have nl : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) Fact.out
  exact ⟨lev.2.1 P hP nU', fr P hP nU' nl hd⟩

end TotallyRealModularity.AbelianSurfaceAuxiliary
