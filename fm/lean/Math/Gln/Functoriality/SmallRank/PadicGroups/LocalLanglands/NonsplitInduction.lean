import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SplitInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace bct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem good_out {x : Pt} {b : Cl x} (hb : Cu b) : b.out.2.Good := by
  obtain ⟨n, σ, c, e'⟩ := id hb
  exact LocalHarmonicAnalysis.LinkedSegments.good_cl (e'.trans (LocalHarmonicAnalysis.LinkedSegments.cl_out b).symm) c.2.1
theorem wc_cl_eq_chP_rec (h : SupercuspidalCorrespondenceExists) {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : (cl ρ).out.2.Good) : wc x (cl ρ) = chP x (rec' x _ ρ) := by
  obtain ⟨e, i⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 (LocalHarmonicAnalysis.LinkedSegments.cl_out (cl ρ))
  have := ((LocalCoefficients.recs h).1 x).iso _ _ e _ ρ g i
  rw [wc, this]
theorem wc_eq_resC_wc_pull (h : SupercuspidalCorrespondenceExists) {y : Pt} {τ : G} {c : y.k ≃+* y.k} {e : y.K ≃+* y.K} (T : WeilDeligneTheory.A.Tp y y τ c e) (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e)
    (hτ : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr τ y.k y.k) {b : Cl y} (hb : Cu b) : wc y b = restrictConjCharacter y.W τ (wc y (pull e.toRingHom b)) := by
  have R := (LocalCoefficients.recs h).2 y y τ e T.pl T.ex.1 (fun a => ⟨c a, T.res a, T.ex.2 a⟩)
    (fun b => ⟨c.symm b, by rw [← T.res]; simp⟩) _ b.out.2 (good_out hb)
  have cu := BaseChangeAndInduction.cuspidal_pull_class te hb
  have w := wc_cl_eq_chP_rec h (ρ := ⟨b.out.2.Y, b.out.2.π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)⟩) (good_out cu)
  show chP y (rec' y _ b.out.2) = _
  rw [R, paramChar_restrict_smul_prime T.pl hτ]
  exact congrArg _ w.symm
theorem exists_supI_cjI_eq_map_pull (g : BaseChangeAndInduction.Glob) {K : Fld} [NumberField K] (τ : K ≃+* K) {u v : AutomorphicTensorProduct.Pl K} (h : AutomorphicTensorProduct.below τ.toRingHom v = u) :
    ∃ e, IsSplitCompletionIso τ.toRingHom u v e ∧ AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧ ∀ X : Isob K, isobaricSupport (cjI τ X) u = (isobaricSupport X v).map (pull e.toRingHom) := by
  subst h
  have G := fun π : AutomorphicTensorProduct.CF K => (g K _ π.f v π.2).2.2.2.2.2.2.2.2.1 τ
  obtain ⟨e, he⟩ := ((g K _ (Hecke.one K).cusp v one_pos).2.2.2.2.2.2.2.2.1 τ).1
  have t := BaseChangeAndInduction.splE_aut he
  refine ⟨e, he, t, fun X => ?_⟩
  rw [isobaricSupport, BaseChangeAndInduction.cjI, isobaricSupport, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π _ => by
    rw [← BaseChangeAndInduction.supp_pull t (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos π v)]; exact congrArg supp ((G π).2 _ e he)
theorem sum_app {α : Type*} (M : Multiset α) (f : α → G → ℂ) (g : G) : (M.map f).sum g = (M.map fun a => f a g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]
theorem sum_pull {y : Pt} (M : Multiset (Cl y)) (p : Cl y → Cl y) {y₀ z : G} (key : ∀ b ∈ M, wc y (p b) y₀ = wc y b z) :
    ((M.map p).map (wc y)).sum y₀ = (M.map (wc y)).sum z := by
  rw [Multiset.map_map, sum_app, sum_app]
  exact congrArg Multiset.sum (Multiset.map_congr rfl key)
theorem sum_wc_map_pull_eq_conj (h : SupercuspidalCorrespondenceExists) {y : Pt} (M : Multiset (Cl y)) (hM : ∀ b ∈ M, Cu b) {τ : G} {c : y.k ≃+* y.k} {e : y.K ≃+* y.K}
    (T : WeilDeligneTheory.A.Tp y y τ c e) (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) (hτ : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr τ y.k y.k) {y₀ : G} (m : τ * y₀ * τ⁻¹ ∈ y.W) :
    ((M.map (pull e.toRingHom)).map (wc y)).sum y₀ = (M.map (wc y)).sum (τ * y₀ * τ⁻¹) := by
  refine sum_pull M _ fun b hb => ?_
  have := congrFun (wc_eq_resC_wc_pull h T te hτ (hM b hb)) (τ * y₀ * τ⁻¹)
  rw [restrictConjCharacter_of_mem m] at this
  simpa [mul_assoc] using this.symm
theorem exists_sP_cjI_eq_map_pull (g : BaseChangeAndInduction.Glob) (N : PolarisedDeformation.da.Nor k k') {P : Ideal Zb} {τ : G} (hτ : τ ∈ AutomorphyLiftingStatement.loc k P) (hP : P.IsMaximal) :
    ∃ e : (PolarisedDeformation.pt k' P hP).K ≃+* (PolarisedDeformation.pt k' P hP).K, WeilDeligneTheory.A.Tp (PolarisedDeformation.pt k' P hP) (PolarisedDeformation.pt k' P hP) τ (PolarisedDeformation.da.rs k' τ) e ∧ AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧
      ∀ X : Isob k', sP (cjI (PolarisedDeformation.da.rs k' τ) X) P hP = (sP X P hP).map (pull e.toRingHom) := by
  have e0 : τ • P = P := hτ.1
  have g2 := hτ.2
  have kb := PolarisedDeformation.da.below_rs' (K' := k') N g2 hP hP e0.symm
  obtain ⟨e, he, te, f⟩ := exists_supI_cjI_eq_map_pull g _ kb
  refine ⟨e, ⟨PolarisedDeformation.da.coe_rs_apply N g2, e0.symm, he⟩, te, fun X => ?_⟩
  rw [tg.localSupport_eq_isobaricSupport, tg.localSupport_eq_isobaricSupport]; exact f X
theorem wI_cjI_apply (h : SupercuspidalCorrespondenceExists) (g : BaseChangeAndInduction.Glob) (RS : RecS) (N : PolarisedDeformation.da.Nor k k') {P : Ideal Zb} {τ : G} (hτ : τ ∈ AutomorphyLiftingStatement.loc k P)
    (hP : P.IsMaximal) (B : Isob k') {y₀ : G} (hy : y₀ ∈ (PolarisedDeformation.pt k' P hP).W) :
    wI (PolarisedDeformation.pt k' P hP) (cjI (PolarisedDeformation.da.rs k' τ) B) y₀ = wI (PolarisedDeformation.pt k' P hP) B (τ * y₀ * τ⁻¹) := by
  obtain ⟨e, T, te, f⟩ := exists_sP_cjI_eq_map_pull g N hτ hP
  have tr := N.tr hτ.2
  have m : τ * y₀ * τ⁻¹ ∈ (PolarisedDeformation.pt k' P hP).W := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.trW T.pl tr).2 (by simpa [mul_assoc] using hy)
  have hc : ∀ b ∈ sP B P hP, Cu b := fun b hb => supercuspidal_supI g B _ b hb
  have p := sum_wc_map_pull_eq_conj h (sP B P hP) hc T te tr m
  rw [← f B] at p
  have a := wI_eq_sum_wc_sP h g RS hP (cjI (PolarisedDeformation.da.rs k' τ) B)
  have b := wI_eq_sum_wc_sP h g RS hP B
  exact (congrFun a y₀).trans (p.trans (congrFun b _).symm)
theorem reps {d : ℕ} (hd : d.Prime) (l : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) {ξ : Gal k →* Multiplicative (ZMod d)} {T : Gal k}
    (hξ : ∀ g, ξ g = 1 ↔ (g : G) ∈ Gal k') (tW : (T : G) ∈ (PolarisedDeformation.pt k P hP).W) (t1 : ξ T = Multiplicative.ofAdd 1) :
    Reps (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt k' P hP).W fun j : Fin d => (((T ^ (j : ℕ))⁻¹ : Gal k) : G) := by
  have : NeZero d := ⟨hd.ne_zero⟩
  have ll : (PolarisedDeformation.pt k P hP).IsLocalExtension (PolarisedDeformation.pt k' P hP) := ⟨l, rfl⟩
  have inY : ∀ g : Gal k, (g : G) ∈ (PolarisedDeformation.pt k P hP).W → ξ g = 1 → (g : G) ∈ (PolarisedDeformation.pt k' P hP).W := fun g m e =>
    (WeilDeligneTheory.E.memW ll).2 ⟨m, ((weil.le (PolarisedDeformation.pt k P hP)).2 m).1, (hξ g).1 e⟩
  have pw : ∀ j : ℕ, ((T ^ j : Gal k) : G) ∈ (PolarisedDeformation.pt k P hP).W := fun j => by
    rw [SubgroupClass.coe_pow]; exact pow_mem tW j
  refine ⟨fun j => ?_, fun a ha => ?_, fun i j e => ?_⟩
  · rw [InvMemClass.coe_inv]; exact inv_mem (pw j)
  · have ga : a ∈ Gal k := (WeilDeligneTheory.weilGroup_le_loc ha).2
    refine ⟨⟨(-Multiplicative.toAdd (ξ ⟨a, ga⟩)).val, ZMod.val_lt _⟩, ?_⟩
    set j := (-Multiplicative.toAdd (ξ ⟨a, ga⟩)).val with hj
    have := inY (T ^ j * ⟨a, ga⟩) (mul_mem (pw j) ha) (by
      apply Multiplicative.toAdd.injective
      rw [map_mul, map_pow, t1, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one, hj, ZMod.natCast_zmod_val]
      simp)
    simpa using this
  · have m : (((T ^ (i : ℕ)) * (T ^ (j : ℕ))⁻¹ : Gal k) : G) ∈ Gal k' := by
      have := ((WeilDeligneTheory.E.memW ll).1 e).2.2
      have m₀ : (T : G) ^ (i : ℕ) * ((T : G) ^ (j : ℕ))⁻¹ ∈ Gal (PolarisedDeformation.pt k' P hP).k := by simpa using this
      have m₁ : (T : G) ^ (i : ℕ) * ((T : G) ^ (j : ℕ))⁻¹ ∈ Gal k' := m₀
      simpa using m₁
    have e1 := (hξ _).2 m
    rw [map_mul, map_inv, map_pow, map_pow, t1] at e1
    have e2 := congrArg Multiplicative.toAdd e1
    rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, ← sub_eq_add_neg,
      sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at e2
    exact Fin.ext e2
theorem wI_eq_indC_of_nonsplit (h : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (O : TowerStepSurjectivity) (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal) (hR : MackeyRestriction) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) (RS : RecS)
    (E : ExT) (hF : ∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → PolarisedDeformation.Fd K)
    [IsCMField k] [IsCMField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (u : IsUnramifiedCMField k) (u' : IsUnramifiedCMField k')
    (bk : Base k) {P : Ideal Zb} (hP : P.IsMaximal) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : IsWeakAutomorphicInduction C.le A' A) (H : ¬ AutomorphyLiftingStatement.loc k P ≤ Gal k') :
    wI (PolarisedDeformation.pt k P hP) A = induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt k' P hP).W (wI (PolarisedDeformation.pt k' P hP) A') := by
  obtain ⟨hb, hη⟩ := ((I.p1 k k' d s σ η C hd A A A' A' uA uA uA' uA').2.1).1 W
  have R := wI_weakBaseChange_eq_resC h I O hPr hS hT hR RI RS E hF C hd u u' bk hP uA (BaseChangeAndInduction.TwistActionPoleCount.unit_orb σ d uA') hb
  have Tw : wI (PolarisedDeformation.pt k P hP) A = wI (PolarisedDeformation.pt k P hP) A * chQ (PolarisedDeformation.pt k P hP) (lch η (PolarisedDeformation.pt k P hP).v) :=
    (congrArg (wI (PolarisedDeformation.pt k P hP)) hη).symm.trans (wI_twI h I.glob RI RF' RS η A hP)
  obtain ⟨ξ, T, hξ, tW, t1, ts⟩ := ex_t C hd hP H
  obtain ⟨χ, hc, hχ, ar⟩ := SimpleTraceFormula.LocalDegreesAndTwists.chi_ex C
  have N := normal_of_cyclicExtension C
  have Rp := reps hd C.le hP hξ tW t1
  obtain ⟨n, hn⟩ := exists_ic_wI h RS (PolarisedDeformation.pt k' P hP) A'
  have ll : (PolarisedDeformation.pt k P hP).IsLocalExtension (PolarisedDeformation.pt k' P hP) := ⟨C.le, rfl⟩
  have hTl : (T : G) ∈ AutomorphyLiftingStatement.loc k P := (weil.le (PolarisedDeformation.pt k P hP)).2 tW
  funext g
  by_cases gx : g ∈ (PolarisedDeformation.pt k P hP).W
  · rw [WeilDeligneTheory.induceCharacter_eq_sum Rp _ (fun u _ hu g => ClassFieldsTheory.X.cls hn hu g) gx]
    by_cases gy : g ∈ (PolarisedDeformation.pt k' P hP).W
    · have e1 := congrFun R g
      rw [restrictConjCharacter_of_mem gy] at e1
      have e2 := wI_finset_sum h RS (PolarisedDeformation.pt k' P hP) (Finset.range d) fun j => cjI (σ ^ j) A'
      have e3 : wI (PolarisedDeformation.pt k' P hP) (orb σ d A') g = ∑ j ∈ Finset.range d, wI (PolarisedDeformation.pt k' P hP) (cjI (σ ^ j) A') g := by
        have := congrFun e2 g
        rwa [Finset.sum_apply] at this
      have e4 : ∀ j : ℕ, wI (PolarisedDeformation.pt k' P hP) (cjI (σ ^ j) A') g =
          wI (PolarisedDeformation.pt k' P hP) A' (((T : G) ^ j) * g * ((T : G) ^ j)⁻¹) := fun j => by
        have : σ ^ j = PolarisedDeformation.da.rs k' ((T : G) ^ j) := by rw [restriction_pow C T.2, ← ts]
        rw [this]
        exact wI_cjI_apply h I.glob RS N (pow_mem hTl j) hP A' gy
      have e0 : (1 : G)⁻¹ * g * 1 = g := by simp
      rw [e0] at e1
      refine e1.symm.trans (e3.trans ?_)
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => (e4 _).trans (congrArg _ ?_)
      simp
    · have g2 : g ∈ Gal k := (WeilDeligneTheory.weilGroup_le_loc gx).2
      have ne : (χ ⟨g, g2⟩ : ℂ) ≠ 1 := fun e => gy ((WeilDeligneTheory.E.memW ll).2 ⟨gx, ((weil.le (PolarisedDeformation.pt k P hP)).2 gx).1, (hχ _).1 (Units.ext e)⟩)
      have cv : chQ (PolarisedDeformation.pt k P hP) (lch η (PolarisedDeformation.pt k P hP).v) g = (χ ⟨g, g2⟩ : ℂ) :=
        (subgroupExtendByZero_of_mem₂ _ gx).trans (congrArg Units.val (eta_val hc ar hP ⟨g, gx⟩))
      have e1 := congrFun Tw g
      rw [Pi.mul_apply, cv] at e1
      have z : wI (PolarisedDeformation.pt k P hP) A g = 0 := by
        by_contra c
        exact ne (mul_left_cancel₀ c (by rw [mul_one]; exact e1.symm))
      rw [z]
      refine (Finset.sum_eq_zero fun j _ => wI_eq_zero_of_notMem h RS _ _ fun m => gy ?_).symm
      have hr := Rp.mem j
      have m2 := ((WeilDeligneTheory.E.memW ll).1 m).2.2
      have m3 : g ∈ Gal k' := by
        have := N _ (WeilDeligneTheory.weilGroup_le_loc hr).2 _ m2
        simpa [mul_assoc] using this
      exact (WeilDeligneTheory.E.memW ll).2 ⟨gx, ((weil.le (PolarisedDeformation.pt k P hP)).2 gx).1, m3⟩
  · exact (wI_eq_zero_of_notMem h RS _ _ gx).trans (subgroupExtendByZero_of_not_mem _ gx).symm
end bct
open bct in
theorem bcT (h : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (_A : GaloisWeilCharacterProperties) (_Is : Iso) (O : TowerStepSurjectivity) (hP : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal) (hR : MackeyRestriction) (RI : SpanMemReciprocityFamily)
    (RF' : ReciprocityFamilyProperties) (RS : RecS) (_RT : ReciprocityTransport) (E : ExT) (hFl : PolarisedDeformation.K.Fl) : CyclicBaseChangeOnSupports := by
  have hF : ∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → PolarisedDeformation.Fd K := hFl.2.2.2.2.2.2.1
  intro k k' _ _ d s σ η C hd _ _ u u' bk P hp A A' uA uA'
  refine ⟨fun W => wI_weakBaseChange_eq_resC h I O hP hS hT hR RI RS E hF C hd u u' bk hp uA uA' W, fun W => ?_⟩
  split_ifs with H
  · exact wI_induction_of_split h I O hP hS hT hR RI RS E hF C hd u u' bk hp uA uA' W H
  · exact wI_eq_indC_of_nonsplit h I O hP hS hT hR RI RF' RS E hF C hd u u' bk hp uA uA' W H
end LocalLanglandsCorrespondence
