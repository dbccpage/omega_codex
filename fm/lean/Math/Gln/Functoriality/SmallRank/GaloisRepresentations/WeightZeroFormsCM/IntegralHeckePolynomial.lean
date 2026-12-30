import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.TransportStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.HeckePolynomialLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.DualImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CrystallineInertia
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatReductionShapes
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualFunctionLifts
variable {l : ℕ} [Fact l.Prime]

theorem lift_gl (x : GL (Fin 2) (kl l)) :
    ∃ y : GL (Fin 2) (Ol l), Matrix.GeneralLinearGroup.map (residue (Ol l)) y = x := by
  have e : ∀ i j, ∃ y : Ol l, residue (Ol l) y = x.val i j := fun i j => residue_surjective _
  choose f hf using e
  have hm : (Matrix.of f).map (residue (Ol l)) = x.val := by ext i j; exact hf i j
  have hu : IsUnit (Matrix.of f).det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, hm]
    exact (Matrix.isUnits_det_units x).ne_zero
  refine ⟨Matrix.nonsingInvUnit _ hu, Units.ext ?_⟩
  exact hm

theorem lift_rep (ρb : Rep 2 (kl l)) : ∃ R : Rep 2 (Ol l), red R = ρb :=
  ⟨fun g => (lift_gl (ρb g)).choose, funext fun g => (lift_gl (ρb g)).choose_spec⟩

theorem cong_H' (ι : Ql l ≃+* ℂ) (A : Matrix (Fin 2) (Fin 2) (Ol l)) (c : ℂ) (q : ℕ)
    (hc : ‖ι.symm c‖ ≤ 1) (ht : ‖ι.symm c - ((A.trace : Ol l) : Ql l)‖ < 1) (hd : residue (Ol l) A.det = (q : kl l)) :
    ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = X ^ 2 - C c * X + C (q : ℂ) ∧
      H.map (residue (Ol l)) = (A.map (residue (Ol l))).charpoly := by
  refine ⟨X ^ 2 - C (⟨ι.symm c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hc⟩ : Ol l) * X + C (q : Ol l), ?_, ?_⟩
  · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    have e2 : algebraMap (Ol l) (Ql l) (⟨ι.symm c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hc⟩ : Ol l) = ι.symm c := rfl
    rw [e2, map_natCast]
    simp
  · rw [Matrix.charpoly_map, Matrix.charpoly_fin_two]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rw [ModularityOverCMFields.ComplexParameterHeckeResidue.res_eq (x := ⟨ι.symm c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hc⟩) (y := A.trace) ht, hd, map_natCast]

theorem eb_eq_map_eb (i : ZMod l →+* kl l) (g : G) : ModularityOverCMFields.eb l g = i (TotallyRealModularity.eb l g) := by
  rw [ModularityOverCMFields.eb]
  exact TotallyRealModularity.CrystallineReductionInertia.residue_zO_eq_toZMod i _

theorem residualCyclotomic_frobenius {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ) :
    ModularityOverCMFields.eb l φ = ((GaloisComparison.qq k P : ℕ) : kl l) := by
  have e : EllipticTateModule.zO l (EllipticTateModule.ez l φ) = ((GaloisComparison.qq k P : ℕ) : Ol l) := Subtype.ext
    ((LocalLiftingRing.B.eps_frob hP hl hφ).trans (map_natCast (algebraMap (Ol l) (Ql l)) _).symm)
  rw [ModularityOverCMFields.eb, e, map_natCast]

theorem dualRep_val₂ (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)) (g : G) :
    (TotallyRealModularity.KhareWintenbergerLifts.dl i r g).val = (((r g)⁻¹.val)ᵀ).map i := rfl

theorem isHom_dualRep₂ (i : ZMod l →+* kl l) {H : Subgroup G} {r : Rep 2 (ZMod l)} (h : IsHom H r) : IsHom H (TotallyRealModularity.KhareWintenbergerLifts.dl i r) :=
  fun a ha b hb => Units.ext (by
    have e : (TotallyRealModularity.KhareWintenbergerLifts.dl i r a * TotallyRealModularity.KhareWintenbergerLifts.dl i r b).val = (TotallyRealModularity.KhareWintenbergerLifts.dl i r a).val * (TotallyRealModularity.KhareWintenbergerLifts.dl i r b).val := rfl
    rw [e, dualRep_val₂, dualRep_val₂, dualRep_val₂, h a ha b hb, ← Matrix.map_mul, ← Matrix.transpose_mul, ← Units.val_mul, _root_.mul_inv_rev])

theorem det_mul_det_dualRep (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)) (g : G) :
    i (r g).val.det * (TotallyRealModularity.KhareWintenbergerLifts.dl i r g).val.det = 1 := by
  rw [dualRep_val₂, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose, ← map_mul, ← Matrix.det_mul,
    ← Units.val_mul, mul_inv_cancel]
  simp

theorem dualReduction_of_eq_dualRep (i : ZMod l →+* kl l) {H : Subgroup G} {r : Rep 2 (ZMod l)} {R : Rep 2 (Ol l)} (h : red R = TotallyRealModularity.KhareWintenbergerLifts.dl i r) :
    TotallyRealModularity.DualRed H R r :=
  ⟨i, 1, fun g _ => by rw [h, dualRep_val₂]; simp⟩

end ModularityOverCMFields.ResidualFunctionLifts
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsLocalRing Filter
open AutomorphicRepresentationsGL (Cusp)
open ModularityOverCMFields.ComplexParameterHeckeResidue
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualFunctionLifts
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {k : Fld} [NumberField k] [IsCMField k] {σ : k ≃+* K}
  {τ : Qb ≃+* AlgebraicClosure K} {e : G → TotallyRealModularity.Γ K} {p : ℕ} [Fact p.Prime]

theorem pre (dn : RamanujanSelberg.Dn) (tr : RamanujanSelberg.Tr) (ez : RamanujanSelberg.HalfIntegralExponentsVanish) (cc : TotallyRealModularity.CentralCharacterFromSatake) (σ : k ≃+* K) (f' : RamanujanSelberg.Form K) (w0 : IsWeightZeroGL2 f')
    (ev : ∀ᶠ v in cofinite, ∃ c : ℂ, HasEig f' v c) : ∃ π₀ : Cusp k (Fin 2), W0 π₀ ∧
      ∀ u c, HasEig f' (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u) c → ∃ α β : ℂ, (π₀.loc u).Sph ∧
        AutomorphicTensorProduct.sat (π₀.loc u) = {α, β} ∧ α * β = 1 ∧
        (√(TotallyRealModularity.q (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u)) : ℝ) * (α + β) = c := by
  obtain ⟨π, hn, hsat, hinf, -, -⟩ := dn K f'
  obtain ⟨pl, hpl, hT⟩ := tr k K σ
  obtain ⟨⟨⟨m, π₀⟩, hm, hU⟩, hn', hinf', hv⟩ := hT π
  have m2 : m = 2 := hn'.trans (hn.trans w0.1)
  subst m2
  have pp : ∀ u, pl (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u) = u := place_map_ringEquiv_cancel hpl
  have eig : ∀ u c, HasEig f' (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u) c → ∃ α β : ℂ, (π₀.loc u).Sph ∧
      AutomorphicTensorProduct.sat (π₀.loc u) = {α, β} ∧ α * β = 1 ∧
      (√(TotallyRealModularity.q (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u)) : ℝ) * (α + β) = c := fun u c ⟨α, β, hS, ab, hc⟩ => by
    obtain ⟨s1, s2⟩ := hsat _ _ hS
    have h1 := (hv (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u)).1.2 s1
    have h2 := (hv (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u)).2.1 s1
    rw [pp] at h1 h2
    exact ⟨α, β, h1, h2.trans s2, ab, hc⟩
  have inf0 : ∀ t : k →+* ℂ, π₀.inf t = {1 / 2, -1 / 2} := fun t => by
    have h1 := hinf' (t.comp (σ.symm : K →+* k))
    have h2 : (t.comp (σ.symm : K →+* k)).comp (σ : k →+* K) = t := by ext; simp
    rw [h2] at h1
    exact h1.trans (hinf _ _ (w0.2 _))
  have ez' := ez k ⟨⟨2, π₀⟩, hm, hU⟩ fun t z hz => by
    have hz' : z ∈ ({1 / 2, -1 / 2} : Multiset ℂ) := inf0 t ▸ hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  have par : ∀ w, π₀.parC w = {(1, 0), (-1, 0)} := fun w =>
    par_of (by rw [← inf_embedding_eq_complexParameter]; exact inf0 _) (ez'.2 w)
  have evk := (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ)).injective.tendsto_cofinite.eventually ev
  refine ⟨π₀, ⟨hU, par, cc k 2 π₀ two_pos hU (evk.mono fun u ⟨c, hE⟩ => ?_)⟩, eig⟩
  obtain ⟨α, β, -, hs, ab, -⟩ := eig u c hE
  show (AutomorphicTensorProduct.sat (π₀.loc u)).prod = 1
  rw [hs]; simpa using ab

theorem det_dl_inv_eq_map_det (i : ZMod p →+* kl p) {H : Subgroup G} {r : Rep 2 (ZMod p)} (hr : IsHom H r) {φ : G} (hφ : φ ∈ H) :
    (TotallyRealModularity.KhareWintenbergerLifts.dl i r φ⁻¹).val.det = i (r φ).val.det := by
  rw [dualRep_val₂, EllipticTateModule.BigImagePersistence.hom_inv hr hφ, inv_inv, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]

theorem formHypothesis_over_model (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) (ι : Ql p ≃+* ℂ) (i : ZMod p →+* kl p) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p))
    (R₀ : Rep 2 (Ol p)) (hR : red R₀ = TotallyRealModularity.KhareWintenbergerLifts.dl i (fun g => r (e g))) (res : TotallyRealModularity.IsBigResidualCyclotomicDet k (fun g => r (e g)))
    (f' : RamanujanSelberg.Form K) (π₀ : Cusp k (Fin 2)) (W : W0 π₀)
    (eig : ∀ u c, HasEig f' (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u) c → ∃ α β : ℂ, (π₀.loc u).Sph ∧
        AutomorphicTensorProduct.sat (π₀.loc u) = {α, β} ∧ α * β = 1 ∧
        (√(TotallyRealModularity.q (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u)) : ℝ) * (α + β) = c)
    (hp : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → ∃ c, HasEig f' v c)
    (ev : ∀ᶠ v in cofinite, ∃ c : ℂ, HasEig f' v c ∧ ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
      ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1) : Q.IsWeightZeroSphericalCongruent ι (red R₀) π₀ := by
  have dual : TotallyRealModularity.DualRed (Gal k) R₀ (fun g => r (e g)) := dualReduction_of_eq_dualRep i hR
  have evk := (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ)).injective.tendsto_cofinite.eventually ev
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev evk
  refine ⟨W, fun P hP hpP => ?_, insert p B, fun P hP o => ?_⟩
  · have hu : (p : 𝓞 K) ∈ (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) (PolarisedDeformation.pt k P hP).v).asIdeal := by
      show (RingOfIntegers.mapRingEquiv σ).symm (p : 𝓞 K) ∈ (PolarisedDeformation.pt k P hP).v.asIdeal
      rw [map_natCast]
      change (p : 𝓞 k) ∈ P.under (𝓞 k)
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact hpP
    obtain ⟨c, hE⟩ := hp _ hu
    obtain ⟨α, β, s, -⟩ := eig _ c hE
    exact ⟨hP, s⟩
  · have o' : Off B P := fun q hq => o q (Finset.mem_insert_of_mem hq)
    have hl : (p : Zb) ∉ P := o p (Finset.mem_insert_self _ _) Fact.out
    obtain ⟨c, hE, hc⟩ := hB P hP o'
    obtain ⟨α, β, s, hs, ab, hcv⟩ := eig _ c hE
    refine ⟨⟨hP, s⟩, fun φ hφ => ?_⟩
    obtain ⟨Φ, hΦ⟩ := TotallyRealModularity.OpenLevelForms.frob_ex M hP hφ (u := (PolarisedDeformation.pt k P hP).v) rfl
    have h1 := hc Φ
    rw [hΦ] at h1
    obtain ⟨n1, t1⟩ := tr_frob M dual hφ.1 ι h1
    have hq : TotallyRealModularity.q (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) (PolarisedDeformation.pt k P hP).v) = GaloisComparison.qq k P :=
      ((HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ P rfl).trans (ArtinSatoTate.Tr.absNorm_comap (RingOfIntegers.mapRingEquiv σ) _).symm).symm
    rw [hq] at hcv
    have hd : residue (Ol p) (R₀ φ⁻¹).val.det = ((GaloisComparison.qq k P : ℕ) : kl p) := by
      rw [RingHom.map_det]
      have e1 : ((residue (Ol p)).mapMatrix (R₀ φ⁻¹).val) = (red R₀ φ⁻¹).val := rfl
      rw [e1, hR, det_dl_inv_eq_map_det i res.fz.1 hφ.1, res.det φ hφ.1, ← eb_eq_map_eb, residualCyclotomic_frobenius hP hl hφ]
    obtain ⟨H, h3, h4⟩ := cong_H' ι (R₀ φ⁻¹).val c (GaloisComparison.qq k P) n1 t1 hd
    exact ⟨H, h3.trans (hp2_of π₀ P hP hs ab hcv).symm, h4⟩

end ModularityOverCMFields.ResidualFunctionLifts
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsLocalRing Filter
open TotallyRealModularity.Se TotallyRealModularity.FontaineLaffaille.w
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualFunctionLifts
variable {K : Type} [Field K] [NumberField K] {k : Fld} [NumberField k] {σ : k ≃+* K}
  {τ : Qb ≃+* AlgebraicClosure K} {e : G → TotallyRealModularity.Γ K} {p : ℕ} [Fact p.Prime]

theorem gen_hom {H : Subgroup G} {R : Rep 2 (Ol p)} (h : IsHom H R) : IsHom H (gen R) := fun a ha b hb => by
  show Matrix.GeneralLinearGroup.map _ (R (a * b)) = _
  rw [h a ha b hb, map_mul]; rfl

def rho (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) (R : Rep 2 (Ol p)) (h : IsHom (Gal k) R) : TotallyRealModularity.Γ K →* GL (Fin 2) (Ql p) :=
  MonoidHom.mk' (fun γ => ContragredientGLTwo (gen R (Tm M γ))) fun a b => by
    rw [map_mul, gen_hom h _ (galoisTransport_mem M a) _ (galoisTransport_mem M b), map_mul]

theorem rho_val (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {R : Rep 2 (Ol p)} (h : IsHom (Gal k) R) (γ : TotallyRealModularity.Γ K) :
    (rho M R h γ).val = ((gen R (Tm M γ)⁻¹).val)ᵀ := by
  rw [EllipticTateModule.BigImagePersistence.hom_inv (gen_hom h) (galoisTransport_mem M γ)]; rfl

theorem rho_inv_val (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {R : Rep 2 (Ol p)} (h : IsHom (Gal k) R) (γ : TotallyRealModularity.Γ K) :
    (rho M R h γ)⁻¹.val = ((gen R (Tm M γ)).val)ᵀ := rfl

theorem rho_tr (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {R : Rep 2 (Ol p)} (h : IsHom (Gal k) R) (γ : TotallyRealModularity.Γ K) :
    (rho M R h γ).val.trace = (gen R (Tm M γ)⁻¹).val.trace := by
  rw [rho_val, Matrix.trace_transpose]

theorem rho_cont (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {R : Rep 2 (Ol p)} (h : IsRep (Gal k) R) : Continuous (rho M R h.1) := by
  have c : Continuous (Tm M) := HilbertGaloisRepresentation.ContragredientRepresentation.T_cont _ _ _
  have c0 : Continuous fun γ : TotallyRealModularity.Γ K => (gen R (Tm M γ)).val := h.2.comp_continuous c (galoisTransport_mem M)
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have c1 : Continuous fun γ : TotallyRealModularity.Γ K => (gen R (Tm M γ⁻¹)).val := c0.comp continuous_inv
    have := c1.matrix_transpose
    refine this.congr fun γ => ?_
    rw [Function.comp, rho_val, map_inv]
  · exact c0.matrix_transpose

theorem rho_det (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {R : Rep 2 (Ol p)} (h : IsHom (Gal k) R)
    (hd : ∀ g ∈ Gal k, eps p g * (gen R g).val.det = 1) (γ : TotallyRealModularity.Γ K) :
    (rho M R h γ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (AlgebraicClosure K) p γ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := by
  have e1 := hd _ (galoisTransport_mem M γ)
  have e2 : (rho M R h γ).val.det * (gen R (Tm M γ)).val.det = 1 := by
    have e0 : (rho M R h γ).val = (((gen R (Tm M γ))⁻¹).val)ᵀ := rfl
    rw [e0, Matrix.det_transpose, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]
    simp
  have e3 : eps p (Tm M γ) = algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (AlgebraicClosure K) p γ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [eps, ← cyc_e M p (galoisTransport_mem M γ), e_T M]
  rw [← e3]
  have n : (gen R (Tm M γ)).val.det ≠ 0 := right_ne_zero_of_mul_eq_one e1
  exact mul_right_cancel₀ n (e2.trans e1.symm)

theorem rho_res (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) {R R₀ : Rep 2 (Ol p)} (h : IsHom (Gal k) R)
    (dual : TotallyRealModularity.DualRed (Gal k) R₀ (fun g => r (e g)))
    (ht : ∀ g ∈ Gal k, (red R g).val.trace = (red R₀ g).val.trace) (γ : TotallyRealModularity.Γ K) :
    ‖(rho M R h γ).val.trace - ((r γ).val.trace.val : PadicAlgCl p)‖ < 1 := by
  have h1 := res_tr dual (hom_of M r) (galoisTransport_mem M γ)
  rw [e_T M] at h1
  set φ := (Tm M γ)⁻¹ with hφ
  have hm : φ ∈ Gal k := inv_mem (galoisTransport_mem M γ)
  have gt : ∀ S : Rep 2 (Ol p), (gen S φ).val.trace = (((S φ).val.trace : Ol p) : Ql p) := fun S => by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]; rfl
  have rt : ∀ S : Rep 2 (Ol p), (red S φ).val.trace = residue (Ol p) (S φ).val.trace := fun S => by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl
  have h2 : ‖(((R φ).val.trace - (R₀ φ).val.trace : Ol p) : Ql p)‖ < 1 := TotallyRealModularity.Pg.norm_lt (by
    rw [map_sub, ← rt, ← rt, ht φ hm, sub_self])
  rw [rho_tr, ← hφ]
  have e : (gen R φ).val.trace - ((r γ).val.trace.val : PadicAlgCl p) =
      (((R φ).val.trace - (R₀ φ).val.trace : Ol p) : Ql p) +
        ((gen R₀ φ).val.trace - ((r γ).val.trace.val : PadicAlgCl p)) := by
    rw [gt, gt, AddSubgroupClass.coe_sub]; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 h1)

theorem mem_inertia_transport (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {Q : Ideal (𝓞 (AlgebraicClosure K))} {γ : TotallyRealModularity.Γ K}
    (h : ∀ x : 𝓞 (AlgebraicClosure K), γ • x - x ∈ Q) : Tm M γ ∈ Ine (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Q) := fun y => by
  obtain ⟨x, rfl⟩ := (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm).surjective y
  rw [← integerMap_smul_eq_galoisTransport_smul M]
  show (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm).symm (_ - _) ∈ Q
  rw [map_sub, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  exact h x

end ModularityOverCMFields.ResidualFunctionLifts
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualFunctionLifts
open TotallyRealModularity.Se

theorem residualHypotheses_over_model {k : Fld} {p : ℕ} [Fact p.Prime] (i : ZMod p →+* kl p) (r : Rep 2 (ZMod p)) (R₀ : Rep 2 (Ol p))
    (hR : red R₀ = TotallyRealModularity.KhareWintenbergerLifts.dl i r) (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r) (img : ImA k (red R₀))
    (lc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ s ∈ Lifts (loc k P) (TotallyRealModularity.KhareWintenbergerLifts.dl i r),
      PadicHodge.D.cris 2 p k P s ∧ PadicHodge.D.dR 2 p k P s (PolarisedDeformation.eta p 2)) : Q.Rb k (red R₀) := by
  refine ⟨?_, ?_, fun g hg => ?_, fun P hP hp => ?_, img⟩
  · rw [hR]; exact isHom_dualRep₂ i res.fz.1
  · obtain ⟨N, n1, n2⟩ := res.fz.2
    refine ⟨N, n1, fun g hg => ?_⟩
    rw [hR]
    refine Units.ext ?_
    rw [dualRep_val₂, n2 g hg]
    simp
  · rw [hR, eb_eq_map_eb i, ← res.det g hg]; exact det_mul_det_dualRep i r g
  · obtain ⟨s, hs, c, d⟩ := lc P hP hp
    have ee : PolarisedDeformation.eta p 2 = fun _ => ({0, 1} : Multiset ℤ) := by
      funext _
      rfl
    refine ⟨s, hR ▸ hs, ⟨c, _, d, fun j _ a ha => ?_⟩, ee ▸ d⟩
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
    have := b.2
    constructor <;> push_cast <;> omega

end ModularityOverCMFields.ResidualFunctionLifts
namespace ModularityOverCMFields.Q
open ModularityOverCMFields.ResidualFunctionLifts TotallyRealModularity.Se

theorem trQ (dn : RamanujanSelberg.Dn) (tr : RamanujanSelberg.Tr) (ez : RamanujanSelberg.HalfIntegralExponentsVanish) (cc : TotallyRealModularity.CentralCharacterFromSatake) : TrQ := by
  intro ⟨C1, hL⟩ mx ⟨C2, hG⟩
  refine ⟨max (max C1 C2) 5, fun K _ _ _ p _ r ι f hC sp lg gn cy fl w0 hp ev => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx K
  have : NumberField k := NumberField.of_ringEquiv K k σ.symm
  have : IsCMField k := GT.Tr.cm_of σ
  have fd : FiniteDimensional ℚ k := inferInstance
  have c1 : C1 < p := by omega
  have c2 : C2 < p := by omega
  have p5 : 5 ≤ p := by omega
  have spC := splitsCompletely_of_splits M sp
  have res : TotallyRealModularity.IsBigResidualCyclotomicDet k (fun g => r (e g)) := ⟨fz_of M r lg.1, fun g hg => det_eq_modCyclotomic_galoisModel M cy hg, full_of M lg.2⟩
  have un := TotallyRealModularity.Pg.unramIn_of_SplC spC
  obtain ⟨i⟩ : Nonempty (ZMod p →+* kl p) := by
    let _ : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
    exact ⟨ZMod.castHom (dvd_refl p) (kl p)⟩
  obtain ⟨R₀, hR⟩ := lift_rep (TotallyRealModularity.KhareWintenbergerLifts.dl i (fun g => r (e g)))
  have dual : TotallyRealModularity.DualRed (Gal k) R₀ (fun g => r (e g)) := dualReduction_of_eq_dualRep i hR
  have rb : Rb k (red R₀) := residualHypotheses_over_model i _ R₀ hR res (ModularityOverCMFields.ModelFieldAutomorphy.imG p k _ R₀ res dual) fun P hP hl => by
    obtain ⟨N, n1, n2⟩ := res.fz.2
    have fz : EllipticTateModule.IsOpenKernelHom (loc k P) (fun g => r (e g)) :=
      ⟨fun a ha b hb => res.fz.1 a ha.2 b hb.2, N, n1, fun g hg => n2 g ⟨hg.1.2, hg.2⟩⟩
    have fi : TotallyRealModularity.IsFlatOnInertia P (fun g => r (e g)) := TotallyRealModularity.SerreFontaineMazurTraces.isFlatOnInertia_galoisModel M res.det (un P hP hl)
      (fl _ (Ideal.comap_isMaximal_of_equiv _) (by rw [Ideal.mem_comap, map_natCast]; exact hl))
    obtain ⟨⟨s, hs, c, d⟩, -⟩ := hL p k P i _ c1 fd hP hl (spC P hP hl) fz (fun g hg => res.det g hg.2) fi
    exact ⟨s, hs, c, d⟩
  obtain ⟨q, gq⟩ := ModularityOverCMFields.ModelFieldAutomorphy.genericPrimeOverModel_holds K k σ τ e M p r R₀ p5 sp res dual gn
  obtain ⟨π, W, eig⟩ := pre dn tr ez cc σ f w0 (ev.mono fun v ⟨c, h, _⟩ => ⟨c, h⟩)
  have hb := formHypothesis_over_model M ι i r R₀ hR res f π W eig hp ev
  obtain ⟨R, ⟨rep, dd, tt⟩, B, hB⟩ := hG p k ι (red R₀) q π c2 spC rb gq hb
  refine ⟨rho M R rep.1, rho_cont M rep, rho_det M rep.1 dd, rho_res M r rep.1 dual tt, ?_⟩
  have ev2 : ∀ᶠ u : TotallyRealModularity.Pl k in cofinite, ∀ p ∈ B, p.Prime → (p : 𝓞 k) ∉ u.asIdeal :=
    LocalLanglandsCorrespondence.pg.ev_of_off fun P hP o p hp pr m => o p hp pr (by
      have m' : (p : 𝓞 k) ∈ P.under (𝓞 k) := m
      rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at m')
  let f0 : 𝓞 K ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv σ.symm
  filter_upwards [ev, (ArtinSatoTate.Tr.plE f0).injective.tendsto_cofinite.eventually ev2] with v hc0 hv0 Φ
  obtain ⟨c, hE, -⟩ := hc0
  set u : TotallyRealModularity.Pl k := ArtinSatoTate.Tr.plE f0 v with hu0
  have hEu : ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) u = v := by
    refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
    show f0.symm ((RingOfIntegers.mapRingEquiv σ).symm x) ∈ v.asIdeal ↔ x ∈ v.asIdeal
    have : f0.symm ((RingOfIntegers.mapRingEquiv σ).symm x) = x := by ext; simp [f0]
    rw [this]
  have off : ∀ P : Ideal Zb, P.under (𝓞 k) = u.asIdeal → Off B P := fun P hu p hp pr m => hv0 p hp pr (by
    rw [← hu, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact m)
  have := Φ.prime
  have hu := HilbertGaloisRepresentation.ContragredientRepresentation.under_Pm_eq σ.symm τ.symm (h_of M) (v' := u) rfl Φ.P Φ.lies
  have hm := HilbertGaloisRepresentation.ContragredientRepresentation.isMaximal_of_under_eq _ hu
  have hpv := HilbertGaloisRepresentation.ContragredientRepresentation.pt_v _ hm hu
  have hqq := HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ _ hu
  obtain ⟨-, un1, fr⟩ := hB _ hm (off _ hu)
  refine ⟨fun γ hγ => ?_, ?_⟩
  · have h1 : R (Tm M γ) = 1 := un1 _ ⟨mem_inertia_transport M hγ, galoisTransport_mem M γ⟩
    have h2 : gen R (Tm M γ) = 1 := by
      show Matrix.GeneralLinearGroup.map _ (R (Tm M γ)) = 1
      rw [h1, map_one]
    show TotallyRealModularity.FontaineLaffaille.w.ContragredientGLTwo (gen R (Tm M γ)) = 1
    rw [h2, map_one]
  · obtain ⟨α, β, -, hs, -, hcv⟩ := eig u c (by rw [hEu]; exact hE)
    have h0 := tr_hp (fr _ (HilbertGaloisRepresentation.ContragredientRepresentation.T_frob σ.symm τ.symm (h_of M) rfl Φ))
    rw [hpv, hqq, hs] at h0
    rw [hEu] at hcv
    have hq : Ideal.absNorm u.asIdeal = TotallyRealModularity.q v := ArtinSatoTate.Tr.absNorm_comap f0 v.asIdeal
    have e2 : ι (rho M R rep.1 Φ.σ).val.trace = c := by
      rw [rho_tr]
      refine h0.symm.trans ?_
      rw [← hcv, hq]
      simp
    rw [e2]
    exact hE
end ModularityOverCMFields.Q
end
end
