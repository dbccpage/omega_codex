import Gln.ArtinConjecture.AllFields.RankOne.TateLocalFactors
import Gln.ArtinConjecture.AllFields.RankOne.IdeleTransport
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.InvarianceOfFactors
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTate
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.FourierTransform
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.GL1ZetaIntegral
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.StandardCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.GammaOffZero
noncomputable section
open scoped Classical Topology
namespace ArtinAllFields.RankOneForms.Tate
open NumberField Filter ArtinSoluble.C.Zeta ArtinSoluble.C.Zeta.TateFactors ArtinAllFieldsLemmas.DeligneTateGammaFactor
open ArtinAllFieldsProofs.Z (far gamma)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
open ArtinAllFieldsProofs.Z.B (IsLocalQuasiCharacter)
open LocalCoefficients.BaseChangeRankOne (nmP nmP_coe_eq_norm continuous_nmP)
variable {K K₁ : Type} [Field K] [NumberField K] [Field K₁] [NumberField K₁] {w : Pl K} {Q : Pl K₁} {x y : WeilDeligneTheory.Pt} {χ : x.Kˣ →* ℂˣ}

theorem continuous_of_eventually (h : ∀ᶠ u in 𝓝 1, χ u = 1) : Continuous χ :=
  continuous_of_continuousAt_one χ (continuousAt_const.congr (EventuallyEq.symm h))

theorem exists_class (h : x.Ab y) : ∃ B, Class x y (nmP x y h.1.1).range B := by
  have e : x.LocalNormGroup y = (nmP x y h.1.1).range := Set.ext fun _ => exists_congr fun _ => by rw [Units.ext_iff, nmP_coe_eq_norm h.1, eq_comm]
  generalize (nmP x y h.1.1).range = H at e
  have k (g : x.W) : g.1 ∈ y.W ↔ WeilDeligneTheory.weilReciprocityMap x g ∈ H := by
    have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
    have d := (W.le x).2 g.2
    have := ((WeilDeligneTheory.F.phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).2 y h).1 _ ⟨g, d⟩⁻¹ (CyclicExtensions.rc.spec x g ⟨g, d⟩ rfl)
    rw [e] at this
    exact .trans ⟨fun m => inv_mem ((W.le y).2 m), fun m => (W.sub x y h.1).1.ge ⟨g.2, (y.D.inv_mem_iff.1 m).2⟩⟩ this
  have : H.FiniteIndex := ⟨by
    rw [← H.index_comap_of_surjective (CyclicExtensions.rc.surj x), ← show y.W.subgroupOf x.W = H.comap (WeilDeligneTheory.weilReciprocityMap x) from Subgroup.ext k]
    exact (ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex h.1).1⟩
  obtain ⟨B, m, s⟩ := exists_dual H
  exact ⟨B, h.1, k, fun β b => continuous_of_eventually (mem_of_superset ((e ▸ ClassFieldsTheory.Loc.isOpen_localNorms h.1).mem_nhds H.one_mem) ((m β).1 b)), m, s⟩

theorem line {z : LocalCorrespondence.LF} {σ : LocalCorrespondence.Irr z 1} {c} (h : σ.IsCentralCharacter c) :
    (∀ g a, σ.π g a = (c (Matrix.GeneralLinearGroup.det g) : ℂ) • a) ∧ Nonempty (ℂ ≃ₗ[ℂ] σ.V) := by
  have e (g a) : σ.π g a = (c (Matrix.GeneralLinearGroup.det g) : ℂ) • a := by rw [← h, dia_det_eq_self]
  let i : Submodule ℂ σ.V ≃o Subrepresentation σ.π :=
    ⟨⟨fun V => ⟨V, fun g a m => e g a ▸ V.smul_mem _ m⟩, (·.1), fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  exact ⟨e, Module.nonempty_linearEquiv_of_finrank_eq_one (isSimpleModule_iff_finrank_eq_one.1 ((isSimpleModule_iff ..).2 (i.isSimpleOrder_iff.2 σ.irr)))⟩

variable (w x) in
structure Model where
  e : K ≃+* x.k
  ov : AutomorphicRepresentationsGL.Over e w x.v
  c : w.adicCompletion K ≃+* x.K
  iso : Isometry c
  comm : ∀ a, c (algebraMap K _ a) = algebraMap x.k _ (e a)

namespace Model
variable (M : Model w x) {f : w.adicCompletion K → ℂ}

def AgreesWithCharacter (f : w.adicCompletion K → ℂ) (χ : x.Kˣ →* ℂˣ) : Prop := ∀ u : x.Kˣ, f (M.c.symm u) = χ u

theorem all {P : w.adicCompletion K → Prop} : (∀ t ≠ 0, P t) ↔ ∀ u : x.Kˣ, P (M.c.symm u) :=
  ⟨fun h u => h _ (by simp), fun h t ne => by rw [← M.c.symm_apply_apply t]; exact h (.mk0 (M.c t) (by simpa))⟩

theorem gamma_eq (hχ : Continuous χ) (h : M.AgreesWithCharacter f χ) : ∀ᶠ s in far, gamma w f s = gam x χ s := by
  let c := χ.comp (Units.map M.c.toRingHom.toMonoidHom)
  have hc : Continuous c := hχ.comp (Continuous.units_map _ M.iso.continuous)
  rw [ArtinAllFieldsProofs.Z.B.headGammaOff0_holds K w f (quasiCharacterFun c) (M.all.2 fun u => by
    rw [h, quasiCharacterFun, dif_neg (by simp)]; exact congrArg (fun u => (χ u).1) (Units.ext (M.c.apply_symm_apply _).symm))]
  obtain ⟨a, ε, r, L⟩ := ArtinSoluble.Z.Form.FC.llc.2.2.1
  obtain ⟨σ, hσ⟩ := exists_irr (x := LocalCorrespondence.lf w) c hc
  obtain ⟨τ, hτ⟩ := exists_irr (x := LocalCorrespondence.lf x.v) χ hχ
  obtain ⟨_, ⟨V, V', Φ, ψ, i, du, d, st, rfl⟩, U, U', Φ', ψ', i', du', d', st', e⟩ :=
    ArtinSoluble.X.D10.FactorInvariance.fac_equiv L M.ov M.c M.iso.continuous M.comm ((isStdPsi_iff (x := x)).2 rfl) σ τ ((line hσ).2.some.symm.trans (line hτ).2.some)
      fun g b => by rw [(line hσ).1, (line hτ).1, map_smul, Matrix.GeneralLinearGroup.map_det]; rfl
  obtain rfl := (isStdPsi_iff (x := x)).1 st'
  have det {z σ c U} (h : LocalCorrespondence.Irr.IsCentralCharacter σ c) (i : (r z 1 σ).Iso U) (g) : (U.ρ g).det = c (a z g) := by
    obtain ⟨X, -, e⟩ := i
    rw [X.eq_mul_inv_iff_mul_eq.2 (e g), Matrix.det_units_conj, L.2.2.cc _ _ _ _ h]
  have of : IsNormTwistOfCharacter (x := x) a U 0 χ := ⟨n_eq_zero U, fun g => Matrix.ext (Fin.forall_fin_one.2 (Fin.forall_fin_one.2 (by
    simpa [LocalCorrespondence.LF.nrm] using det hτ i' g)))⟩
  filter_upwards [ArtinAllFieldsProofs.Z.G.hGammaTate_holds ArtinAllFieldsProofs.Z.G.tateHat_holds ArtinAllFieldsProofs.Z.G.tateZeta_holds ArtinAllFieldsProofs.Z.G.psiStd_holds ArtinAllFieldsProofs.Z.X.headTateFE_holds
    K w a ε r L c hc 1 rfl V V' Φ ψ (det hσ i) du d st] with s hs
  injection e with _ e₁ e₂ e₃
  rw [hs, e₁, e₂, e₃, ← of.gam rfl hχ L du' d', add_zero]

theorem exists_char (h : IsLocalQuasiCharacter w f) : ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ M.AgreesWithCharacter f χ :=
  ⟨.mk' (fun u => .mk0 _ (M.all.1 h.2.1 u)) fun a b => Units.ext (by simp [h.1]), continuous_of_eventually <|
    ((((M.iso.right_inv M.c.apply_symm_apply).continuous.comp Units.continuous_val).tendsto' 1 1 (map_one M.c.symm)).eventually h.2.2).mono
      fun _ e => Units.ext e, fun _ => rfl⟩

theorem exists_fun (hχ : Continuous χ) : ∃ f, IsLocalQuasiCharacter w f ∧ f 0 = 0 ∧ M.AgreesWithCharacter f χ := by
  refine ⟨fun t => quasiCharacterFun (w := x.v) χ (M.c t), ⟨fun a b ha hb => by simp [quasiCharacterFun, ha, hb], fun a ha => by simp [quasiCharacterFun, ha], ?_⟩,
    by simp [quasiCharacterFun], fun u => by simp [quasiCharacterFun]⟩
  refine (M.iso.continuous.tendsto' 1 (1 : x.Kˣ) (map_one _)).eventually (p := fun t => quasiCharacterFun (w := x.v) χ t = 1) ?_
  rw [← Units.isOpenEmbedding_val.map_nhds_eq, eventually_map]
  exact ((char_lc (x := LocalCorrespondence.lf x.v) hχ).eventually_eq 1).mono fun (u : x.Kˣ) (e : χ u = χ 1) => by simp [quasiCharacterFun, e]

theorem main (M' : Model Q y) (ab : x.Ab y) {N : Q.adicCompletion K₁ → w.adicCompletion K} (hN : ∀ t ≠ 0, M.c (N t) = x.nm y (M'.c t)) :
    ∃ lam : ℂ, lam ^ 4 = 1 ∧ ∀ c, IsLocalQuasiCharacter w c → ∀ᶠ s in far,
      ∏ᶠ β : {β : w.adicCompletion K → ℂ // IsLocalQuasiCharacter w β ∧ β 0 = 0 ∧ ∀ x, x ≠ 0 → β (N x) = 1},
        gamma w (fun x => c x * β.1 x) s = lam * gamma Q (fun x => c (N x)) s := by
  obtain ⟨B, C⟩ := exists_class ab
  have up {f χ} (h : M.AgreesWithCharacter f χ) (u : y.Kˣ) : f (N (M'.c.symm u)) = χ (nmP x y ab.1.1 u) := by
    rw [← h, nmP_coe_eq_norm ab.1, M.c.eq_symm_apply.2 (M'.all.1 hN u), M'.c.apply_symm_apply]
  have mem {f χ} (h : M.AgreesWithCharacter f χ) : (∀ t ≠ 0, f (N t) = 1) ↔ χ ∈ B := by rw [M'.all, C.mem]; simp [up h]
  choose F qc z is using fun β : B => M.exists_fun (C.cont _ β.2)
  refine ⟨_, C.lam_pow, fun c hc => ?_⟩
  obtain ⟨χ, hχ, h⟩ := M.exists_char hc
  have r : CyclicExtensions.Res x y χ (χ.comp (nmP x y ab.1.1)) := ⟨hχ, hχ.comp (continuous_nmP ab.1), fun g m =>
    congrArg χ (Units.ext ((nmP_coe_eq_norm ab.1 _).trans (CyclicExtensions.rc.norm x y ab.1 g ⟨g, m⟩ rfl).symm))⟩
  filter_upwards [M'.gamma_eq (f := fun t => c (N t)) r.2 (up h), eventually_all.2 fun β : B =>
    M.gamma_eq (χ := χ * β.1) (f := fun t => c t * F β t) (hχ.mul (C.cont _ β.2)) fun u => congrArg₂ (· * ·) (h u) (is β u)] with s a b
  rw [a, ← C.gam_eq r, ← Finset.prod_coe_sort, ← finprod_eq_prod_of_fintype]
  symm
  refine finprod_eq_of_bijective (fun β => ⟨F β, qc β, z β, (mem (is β)).2 β.2⟩) ⟨fun β γ e => ?_, fun f => ?_⟩ fun β => (b β).symm
  · ext u; rw [← is, ← is, Subtype.mk.inj e]
  obtain ⟨β, -, h⟩ := M.exists_char f.2.1
  lift β to B using (mem h).1 f.2.2.2
  refine ⟨β, Subtype.ext (funext fun t => ?_)⟩
  obtain rfl | ne := eq_or_ne t 0
  exacts [(z β).trans f.2.2.1.symm, (M.all (P := fun t => F β t = f.1 t)).2 (fun u => (is β u).trans (h u).symm) t ne]

end Model

open IsDedekindDomain.HeightOneSpectrum in
theorem exists_model (x : WeilDeligneTheory.Pt) (e : K ≃+* x.k) : ∃ M : Model (ArtinReciprocity₂.dn e x.v) x, ⇑M.c = ArtinAllFields.Cx.locMap e.toRingHom x.v := by
  have o : AutomorphicRepresentationsGL.Over e (ArtinReciprocity₂.dn e x.v) x.v := fun _ => Iff.rfl
  obtain ⟨c, i, h⟩ := o.equiv
  refine ⟨⟨e, o, c, i, h⟩, (denseRange_algebraMap K _).equalizer i.continuous ?_ (funext fun a => (h a).trans ?_)⟩
  · let _ := e.toRingHom.toAlgebra
    exact Extension.adicCompletionSemialgHom_continuous K x.k (⟨x.v, rfl⟩ : (ArtinReciprocity₂.dn e x.v).Extension (𝓞 x.k))
  · exact (congrArg (· x.v) (ArtinAllFields.Cx.finiteAdeleEmbeddingMap_algebraMap e.toRingHom a)).symm

theorem ab_of [Algebra K K₁] [IsAbelianGalois K K₁] (le : x.IsLocalExtension y) (e : K ≃+* x.k) (e₁ : K₁ ≃+* y.k)
    (hc : ∀ a, (e₁ (algebraMap K K₁ a)).1 = (e a).1) : x.Ab y := by
  obtain ⟨ρ, -, hρ⟩ := ArtinReciprocity₂.exists_res hc
  have k (g) (h : ρ g = 1) : g.1 ∈ CharactersWithLocalConditions.Gal y.k :=
    CharactersWithLocalConditions.mem_Gal.2 (Subtype.forall'.2 (e₁.surjective.forall.2 fun z => by rw [← hρ, h, AlgEquiv.one_apply]))
  refine ⟨le, fun a ha b hb => Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
  · rw [← le.2]; exact (Subgroup.mem_inf.1 (mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb))).1
  lift a to CharactersWithLocalConditions.Gal x.k using ha.2
  lift b to CharactersWithLocalConditions.Gal x.k using hb.2
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using k (a * b * a⁻¹ * b⁻¹) (by simp [mul_comm' (ρ a) (ρ b)])

theorem _root_.ArtinAllFields.RankOneForms.inputTate : ArtinAllFieldsProofs.Z.B.InputTate := by
  intro K _ _ K₁ _ _ _ ab Q w o
  have im {K : Type} [Field K] [NumberField K] (ι : K →+* CharactersWithLocalConditions.Qb) : ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (e : K ≃+* k), ∀ a, (e a).1 = ι a :=
    let e : K ≃+* ι.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toRingEquiv
    ⟨_, .of_ringEquiv _ _ e, e, fun _ => rfl⟩
  have ι : K₁ →+* CharactersWithLocalConditions.Qb := Classical.arbitrary _
  obtain ⟨L, _, e₁, h₁⟩ := im ι
  obtain ⟨k, _, e, h⟩ := im (ι.comp (algebraMap K K₁))
  have hc (a) : (e₁ (algebraMap K K₁ a)).1 = (e a).1 := (h₁ _).trans (h a).symm
  obtain ⟨v, rfl⟩ := (ArtinReciprocity₂.dn_bij e).2 w
  obtain ⟨u, rfl⟩ := (ArtinReciprocity₂.dn_bij e₁).2 Q
  have ov : u ∈ WeilDeligneTheory.placesOver₅ (ArtinReciprocity₂.le_of hc) v := by
    have key (a) : a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom (WeilDeligneTheory.A.ic (ArtinReciprocity₂.le_of hc)) a ∈ u.asIdeal := by
      obtain ⟨a, rfl⟩ := (RingOfIntegers.mapRingEquiv e).surjective a
      exact (SetLike.ext_iff.1 o a).symm.trans (iff_of_eq (congrArg (· ∈ u.asIdeal) (RingOfIntegers.ext (Subtype.ext (hc a)))))
    exact WeilDeligneTheory.F.mem_placesOverHom.2 (Ideal.ext fun a => (key a).symm)
  obtain ⟨M, eM⟩ := exists_model (ClassFieldsTheory.D.mid _ ov) e
  obtain ⟨M', eM'⟩ := exists_model (WeilDeligneTheory.ptV L u) e₁
  refine M.main M' (ab_of (ClassFieldsTheory.D.mid_le _ ov) e e₁ hc) fun t ne => ?_
  rw [eM, eM']; exact (ArtinReciprocity₂.lm_norm hc ov o (.mk0 t ne)).trans (ClassFieldsTheory.B.coe_localUnitNorm ov _)

end ArtinAllFields.RankOneForms.Tate
