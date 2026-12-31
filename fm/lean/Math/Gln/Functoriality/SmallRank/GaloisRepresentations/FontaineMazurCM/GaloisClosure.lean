import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.IrreducibilityFromTraces
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingSteps
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly kp)
open AutomorphicTensorProduct (Isob cf satI WBC)
open TotallyRealModularity (hp2 pl hs sI)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CMGaloisClosure
variable {l : ℕ} [Fact l.Prime]

theorem exists_cm_galois_closure {F K₀ : Fld} [NumberField F] [NumberField K₀] [IsCMField K₀] (hF : F ≤ K₀) :
    ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K), GalOver F K ∧ K₀ ≤ K ∧ Gal K = TotallyRealModularity.PotentialModularityFields₂.nc F K₀ := by
  obtain ⟨L, fL, hKL, nL⟩ := exists_normal K₀
  have sub : Gal L ≤ TotallyRealModularity.PotentialModularityFields₂.nc F K₀ := fun g hg => TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x _ => by
    have := nL x⁻¹ g hg
    rw [inv_inv] at this
    exact Gal_anti hKL this
  obtain ⟨K₁, f₁, e₁⟩ := fld_of_sub (TotallyRealModularity.PotentialModularityFields₂.nc F K₀) fL sub
  have h01 : K₀ ≤ K₁ := TotallyRealModularity.PotentialModularityFields₂.le_of_gal (e₁ ▸ fun g hg => by simpa using TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 hg 1 (one_mem _))
  have nK : NumberField ↥K₁ := { to_finiteDimensional := f₁ }
  have : IsTotallyComplex ↥K₁ := CMBaseChange.isTotallyComplex_of_isCMField_le h01
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have cm : IsCMField ↥K₁ := CMBaseChange.isCMField_of_complexConjAgreeOn hc fun c' h' x hx => by
    have t : c⁻¹ * c' ∈ Gal K₁ := by
      rw [e₁]
      refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun y _ => mem_Gal.2 fun z hz => ?_
      have e := CMBaseChange.complexConjAgreeOn_of_isCMField (K := K₀) (CMBaseChange.isComplexConj_conj hc y) _ (CMBaseChange.isComplexConj_conj h' y) z hz
      have d : y⁻¹ * (c⁻¹ * c') * y = (y⁻¹ * c * y)⁻¹ * (y⁻¹ * c' * y) := by group
      rw [d]
      show (y⁻¹ * c * y).symm ((y⁻¹ * c' * y) z) = z
      rw [e]
      exact (y⁻¹ * c * y).symm_apply_apply z
    have a : c.symm (c' x) = x := mem_Gal.1 t x hx
    exact (c.apply_symm_apply _).symm.trans (congrArg c a)
  refine ⟨K₁, nK, cm, ⟨hF.trans h01, fun g hg h hh => ?_⟩, h01, e₁⟩
  rw [e₁] at hh ⊢
  refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x hx => ?_
  have := TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 hh (g⁻¹ * x) (mul_mem (inv_mem hg) hx)
  simpa [mul_assoc] using this

theorem dec_core {k F K : Fld} (e : Gal K = TotallyRealModularity.PotentialModularityFields₂.nc k F) {P : Ideal Zb} (h : ∀ x ∈ Gal k, Dec (x • P) ≤ Gal F) :
    Dec P ≤ Gal K := fun g hg => e ▸ TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x hx =>
  h _ (inv_mem hx) (mem_Dec_smul.2 (by simpa [mul_assoc] using hg))

theorem nat_smul (n : ℕ) (x : G) {P : Ideal Zb} (h : (n : Zb) ∈ P) : (n : Zb) ∈ x • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rwa [show x⁻¹ • (n : Zb) = n from map_natCast (MulSemiringAction.toRingHom G Zb x⁻¹) n]

theorem unr_core {k F K : Fld} (e : Gal K = TotallyRealModularity.PotentialModularityFields₂.nc k F) (u : UnramIn l F) : UnramIn l K :=
  fun P hP hl g hg => e ▸ TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x _ => u (x⁻¹ • P) (WeilDeligneTheory.max_smul _ hP) (nat_smul _ _ hl)
    (mem_Ine_smul.2 (by simpa [mul_assoc] using hg))

theorem largeImage_of_specialLinear_le {K : Fld} {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (d : TotallyRealModularity.DualRed (Gal K) R r)
    (sl : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal K ⊓ Gal (cyc l), r g = s) : ImA K (red R) := by
  obtain ⟨i, X, h⟩ := d
  have hi : ∀ a, i a = zk l a := fun a => by
    show i a = ((a.val : ℕ) : kl l)
    rw [← map_natCast i, ZMod.natCast_zmod_val]
  have cj : ∀ g ∈ Gal K, (X⁻¹ * red R g * X⁻¹⁻¹).val = (((r g)⁻¹.val)ᵀ).map (zk l) := fun g hg => by
    have e : (((r g)⁻¹.val)ᵀ).map i = (((r g)⁻¹.val)ᵀ).map (zk l) := by
      ext a b
      simp only [Matrix.map_apply, hi]
    rw [inv_inv, Units.val_mul, Units.val_mul, h g hg, e]
    simp [mul_assoc]
  refine ⟨X⁻¹, fun g hg => ⟨_, cj g hg.1⟩, fun s hs => ?_⟩
  let u : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.mkOfDetNeZero sᵀ (by simp [hs])
  have du : u.val.det = 1 := by simpa [u, Matrix.GeneralLinearGroup.mkOfDetNeZero] using hs
  have di : (u⁻¹).val.det = 1 := by
    have := congrArg Matrix.det (Units.mul_inv u)
    rwa [Matrix.det_mul, du, one_mul, Matrix.det_one] at this
  obtain ⟨g, hg, e⟩ := sl u⁻¹ di
  refine ⟨g, hg, ?_⟩
  rw [cj g hg.1, e, inv_inv]
  have : u.val = sᵀ := rfl
  rw [this, Matrix.transpose_transpose]

theorem bcD (H : RamanujanSelberg.TemperedSatakeParameter.H) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (h0 : WeightZeroOrTowerImplication) (hW : WtC) (hE : SphericalBaseChangeExactCM)
    {k K : Fld} [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (h : k ≤ K) {π : Cusp k (Fin 2)}
    (w : W0 π) : ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ (∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) ∧
      (∀ᶠ v in cofinite, (satI A v).prod = 1) ∧ (∀ P hP, Sph π P → AutomorphicTensorProduct.SphI A (pt K P hP).v) ∧
      ∀ P hP, Sph π P → loc k P ≤ Gal K → sI A P hP = AutomorphicTensorProduct.sat (π.loc (pt k P hP).v) := by
  have u₀ : AutomorphicTensorProduct.Unit {cf π two_pos} := fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact w.1
  obtain ⟨A, uA, wb⟩ := hB k K h (.inr ‹_›) (.inr ‹_›) _ u₀
  have r₀ : AutomorphicTensorProduct.rank {cf π two_pos} = 2 := by
    rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]
  have sU : ∀ᶠ v in cofinite, (π.loc (AutomorphicTensorProduct.und h v)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have : Infinite (AutomorphicTensorProduct.Pl K) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, e, s, s₀⟩ := (wb.and ((PolarisedDeformation.mm2.sph_ae' A).and sU)).exists
  have rA : AutomorphicTensorProduct.rank A = 2 := by
    have a := AutomorphicTensorProduct.card_isobaricSatake_of_spherical H.1 s
    have b := AutomorphicTensorProduct.card_isobaricSatake_of_spherical H.1 (A := {cf π two_pos}) (v := AutomorphicTensorProduct.und h v) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s₀)
    rw [e, Multiset.card_map, b, r₀] at a
    exact a.symm
  have pr : ∀ᶠ v in cofinite, (satI A v).prod = 1 := (wb.and sU).mono fun v ⟨e, s⟩ => by
    have p : (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und h v))).prod = 1 := TotallyRealModularity.IwahoriLevelLocal.sat_prod π w.2.2 _ s
    rw [e, TotallyRealModularity.Bx.satI_singleton₂, Multiset.prod_map_pow, Multiset.map_id', p, one_pow]
  have c₀ : ∀ w', TotallyRealFunctoriality.coI {cf π two_pos} w' = {(1, 0), (-1, 0)} := fun w' => by simpa [TotallyRealFunctoriality.coI] using w.2.1 w'
  have cA := h0 K A uA rA pr ((hW k K h _ A u₀ uA).1 wb fun w' x hx => by
    rw [c₀] at hx
    simpa using hx)
  refine ⟨A, uA, rA, cA, pr, fun P hP a => ?_, fun P hP a d => ?_⟩
  · obtain ⟨hP', s⟩ := a
    exact (hE k K h _ A u₀ uA r₀ wb P hP).1 (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s)
  · obtain ⟨hP', s⟩ := a
    have sp : AutomorphicTensorProduct.SphI {cf π two_pos} (pt k P hP).v := AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s
    have x := hE k K h _ A u₀ uA r₀ wb P hP
    exact ((x.2 d).2 sp).trans (TotallyRealModularity.Bx.satI_singleton₂ _ _ _)
end ModularityOverCMFields.CMGaloisClosure
namespace ModularityOverCMFields.U
open ModularityOverCMFields.CMGaloisClosure

theorem potentialModularityImplication_of_hyp (H : RamanujanSelberg.TemperedSatakeParameter.H) : PotentialModularityImplication := by
  rintro b ⟨c, hP⟩ hC - hB h0 hW hE hK hI
  refine ⟨max c 5, fun l _ k X _ _ ι R r q₀ hl hS hQ hR fX gX => ?_⟩
  have hc : c < l := lt_of_le_of_lt (le_max_left _ _) hl
  have h5 : 5 < l := lt_of_le_of_lt (le_max_right _ _) hl
  obtain ⟨F, nF, cF, π, Z, q, hkF, uF, far, gq, sq, w, sl, B, m⟩ := hP l k X ι R r q₀ hc hS hQ hR fX gX
  obtain ⟨K, nK, cK, gK, hFK, eK⟩ := exists_cm_galois_closure hkF
  have uK : UnramIn l K := unr_core eK uF
  have hkK := hkF.trans hFK
  have gk := Gal_anti hkK
  have rep : IsRep (Gal K) R := ⟨fun a ha b hb => hQ.rep.1 a (gk ha) b (gk hb), hQ.rep.2.mono gk⟩
  obtain ⟨-, sl2, -⟩ := hK l k K r h5.le (inferInstance : FiniteDimensional ℚ K) gK uK hR.res
  have dK : TotallyRealModularity.DualRed (Gal K) R r := by
    obtain ⟨i, Y, hd⟩ := hR.dual
    exact ⟨i, Y, fun g hg => hd g (gk hg)⟩
  have hi : Irr (Gal K) (red R) := TotallyRealModularity.ModularityQuadraticParameters.irr_mono inf_le_left (hI l K (red R) h5 (AutomorphyLiftingStatement.IsHom.red rep.1)
    (fun g hg => LiftingChainCMField.det_one hg.2 (hQ.det g (gk hg.1))) (.inl (largeImage_of_specialLinear_le dK sl2)))
  obtain ⟨A, uA, rA, cA, pr, sA, eA⟩ := bcD H hB h0 hW hE hFK w
  have fr : ∀ P hP, Off B P → Dec P ≤ Gal K → UnramifiedWithFrobeniusCharpoly ι K P R (hs (GaloisComparison.qq K P) (sI A P hP)) ∧ AutomorphicTensorProduct.SphI A (pt K P hP).v :=
    fun P hP o d => by
      obtain ⟨s, f⟩ := m P hP o (d.trans (Gal_anti hFK))
      have dl : loc F P ≤ Gal K := inf_le_left.trans d
      have f' := IrreducibilityFromTraces.fr_up hFK hP dl f
      have q' : GaloisComparison.qq K P = GaloisComparison.qq F P := PolarisedDeformation.mh1.residueCard_eq_of_split₂ hFK hP dl
      refine ⟨?_, sA P hP s⟩
      rw [eA P hP s dl, q']
      exact f'
  obtain ⟨π', rfl⟩ := hC l K ι A R uA rA cA rep hi ⟨B, fun P hP o d => (fr P hP o d).1⟩
  have uπ : π'.Unitary := uA _ (Multiset.mem_singleton_self _)
  have parC : ∀ w, π'.parC w = {(1, 0), (-1, 0)} := fun w => by simpa [TotallyRealFunctoriality.coI] using cA w
  have prπ : ∀ᶠ v in cofinite, (RamanujanSelberg.satR π' v).prod = 1 := pr.mono fun v h => by rwa [TotallyRealModularity.Bx.satI_singleton₂] at h
  have gp : Gal k ≤ Gal (kp k) := Gal_anti inf_le_left
  have spl : ∀ P ∈ Z, Dec P ≤ Gal K := fun P hP => dec_core eK fun x hx => (far.spl P hP).2 x (gp hx)
  refine ⟨K, nK, cK, π', q, gK, uK, fun g hg => ?_, gq, fun P hP hq => dec_core eK fun x _ =>
    sq _ (WeilDeligneTheory.max_smul _ hP) (nat_smul _ _ hq), ⟨uπ, parC, TotallyRealModularity.cc K 2 π' two_pos uπ prπ⟩,
    fun P hP hl' => ⟨hP, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 (sA P hP (sl P hP hl'))⟩, B, fun P hP o d => ?_⟩
  · obtain ⟨P, hP, P', hP', a, ha, b', hb, e⟩ := far.gen g hg
    exact ⟨a * b', mul_mem (spl P hP ha) (spl P' hP' hb), e⟩
  · obtain ⟨f, s⟩ := fr P hP o d
    refine ⟨⟨hP, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 s⟩, ?_⟩
    have e : sI {cf π' two_pos} P hP = AutomorphicTensorProduct.sat (π'.loc (pt K P hP).v) := TotallyRealModularity.Bx.satI_singleton₂ _ _ _
    rw [e] at f
    exact f
end ModularityOverCMFields.U
