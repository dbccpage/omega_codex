import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open AutomorphicRepresentationsGL.Loc (cp)
def ScOf : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  ∀ (ν : Measure (ArchimedeanGL₃ K n)), ν.IsHaarMeasure → ∀ φ ∈ π.1, ∀ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) → Fix U φ →
  ∀ a, (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a → IsSmoothBoundedCuspidal fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure]
theorem rho_oT_eq_oT_translate (E : URep (G K n)) (a : ArchimedeanGL₃ K n → ℂ) (g h x) :
    E.ρ (g, h) (archimedeanConvolutionOperator ν E a x) = archimedeanConvolutionOperator ν E (fun y => a (g⁻¹ * y)) (E.ρ (1, h) x) := by
  rw [archimedeanConvolutionOperator, archimedeanConvolutionOperator, ← integral_mul_left_eq_self (fun y => a (g⁻¹ * y) • E.ρ (y, 1) (E.ρ (1, h) x)) g]
  refine ((E.ρ (g, h)).toLinearIsometry.integral_comp_comm _).symm.trans (integral_congr_ae (.of_forall fun y => ?_))
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, map_smul, inv_mul_cancel_left, ← (ur E).mul, Prod.mk_mul_mk,
    mul_one, one_mul]
theorem oT_intertwiner_eq_integral {E : URep (G K n)} {E1} (κ : JS' E1 E) {a} (ha : Cc a) (x) :
    archimedeanConvolutionOperator ν E a (κ.1 x) = κ.1 (∫ g, a g • E1.ρ g x ∂ν) := by
  refine .trans (integral_congr_ae (.of_forall fun y => ?_)) (κ.1.integral_comp_comm
    ((ha.1.smul (E1.cont x)).integrable_of_hasCompactSupport ha.2.smul_right))
  exact (congrArg _ (κ.2.1 y x).symm).trans (map_smul _ _ _).symm
abbrev IntertwinerRepresentation (E1 : URep (ArchimedeanGL₃ K n)) (E : URep (G K n)) := UnitaryMultiplicityRepresentation StrongMultiplicityOne₂.flI.toGen2 E1 (ur E)
theorem JR_apply₃ {E1 : URep (ArchimedeanGL₃ K n)} {E : URep (G K n)} (k) (κ : JS' E1 E) (x) : (IntertwinerRepresentation E1 E k κ).1 x = E.ρ (1, k) (κ.1 x) := rfl
def IntertwinerEvaluation (E1 : URep (ArchimedeanGL₃ K n)) (E : URep (G K n)) (y : E1.E) : JS' E1 E →ₗ[ℂ] E.E :=
  (ContinuousLinearMap.apply ℂ (ur E).E y).toLinearMap ∘ₗ (JS' E1 E).subtype
theorem Vx_apply {E1 : URep (ArchimedeanGL₃ K n)} (E : URep (G K n)) (y : E1.E) (κ : JS' E1 E) : IntertwinerEvaluation E1 E y κ = κ.1 y := rfl
variable {b : Bool} {E : URep (G K n)} {i : π.1 →ₗ[ℂ] E.E} {W : E.E →ₗ[ℂ] ℂ} (M : Md b ν E i W) {E1 : URep (ArchimedeanGL₃ K n)}
theorem tc {a} (t : (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a) : Cc fun g => a (rI g) := test_c t
theorem tl {a} (t : (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a) (g : ArchimedeanGL₃ K n) : ∃ a', (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a' ∧
    (fun y => a (rI (g * y))) = fun y => a' (rI y) := ⟨_, test_l t g, funext fun y => by rw [map_mul]; rfl⟩
theorem ex_t {x : E1.E} (x0 : x ≠ 0) : ∃ a, (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a ∧ ∫ g, a (rI g) • E1.ρ g x ∂ν ≠ 0 := by
  have := isMulRightInvariant_archimedeanGL ν
  by_contra! c; exact x0 (IntertwinerWhittakerLemmas.sep ν (IntertwinerWhittakerLemmas.isoE E1) c)
include M
theorem Md.tr {a x} {κ : JS' E1 E} {φ : π.1} (e : i φ = archimedeanConvolutionOperator ν E a (κ.1 x)) (g k) :
    PartialWhittakerCoefficient (χb K b) 1 φ.1 (g, k) = W (archimedeanConvolutionOperator ν E (fun y => a (g⁻¹ * y)) ((IntertwinerRepresentation E1 E k κ).1 x)) := by
  have e1 : PartialWhittakerCoefficient (χb K b) 1 φ.1 (g, k) = PartialWhittakerCoefficient (χb K b) 1 (rt (g, k) φ.1) 1 := by rw [partialWhittakerCoefficient_rightTranslate₂, one_mul]
  refine e1.trans ((M.hW ⟨_, π.rinv (g, k) _ φ.2⟩).symm.trans (congrArg W ?_))
  exact (M.eqv _ φ).trans ((congrArg (E.ρ (g, k)) e).trans (rho_oT_eq_oT_translate E a g k _))
theorem Md.nz (hn : 0 < n) (h0 : JS' E1 E ≠ ⊥) {x : E1.E} (x0 : x ≠ 0) : ∃ (κ : JS' E1 E) (a : _),
    (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a ∧ W (archimedeanConvolutionOperator ν E (fun y => a (rI y)) (κ.1 x)) ≠ 0 := by
  obtain ⟨κ, k1, k0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨a, t, a0⟩ := ex_t (ν := ν) x0
  obtain ⟨φ, e⟩ := M.mem _ (tc t) (κ x) (k1.2.mono fun k h => h x)
  by_contra! c
  have := eq_zero_of_WK_eq_zero hn (additiveCharacter_property b) φ.2 fun g => by
    obtain ⟨a', t', e'⟩ := tl t g.1⁻¹
    have := M.tr (κ := ⟨κ, k1⟩) e g.1 g.2
    exact this.trans ((congrArg (fun a => W (archimedeanConvolutionOperator ν E a _)) e').trans (c _ _ t'))
  exact k0 (hom_zero k1.1 a0 ((oT_intertwiner_eq_integral ⟨κ, k1⟩ (tc t) x).symm.trans (e.symm.trans
    ((congrArg i (Subtype.ext this)).trans i.map_zero))))
theorem Md.rp : ∃ rp : E.E →ₗ[ℂ] π.1, ∀ φ, rp (i φ) = φ :=
  let ⟨rp, h⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 M.inj); ⟨rp, LinearMap.congr_fun h⟩
def Gd (ν : Measure (ArchimedeanGL₃ K n)) (E1 : URep (ArchimedeanGL₃ K n)) (x : E1.E) : Prop := ∃ b x1, Cc b ∧ x = ∫ g, b g • E1.ρ g x1 ∂ν
set_option maxHeartbeats 1000000 in
theorem Md.core {rp : E.E →ₗ[ℂ] π.1} (hr : ∀ φ, rp (i φ) = φ) (sc : ScOf) (hn : 0 < n) (hu : π.Unitary) (h0 : JS' E1 E ≠ ⊥) {Λ : (ArchimedeanGL₃ K n → ℂ) → E1.E → ℂ} (hΛ : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E1 Λ) {a0 : ArchimedeanMatrixAlgebra₂ K n → ℂ} {x0 : E1.E}
    (t0 : (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a0) (n0 : Λ (fun y => a0 (rI y)) x0 ≠ 0) : ∃ l : JS' E1 E →ₗ[ℂ] ℂ, l ≠ 0 ∧
      ∀ (a : ArchimedeanMatrixAlgebra₂ K n → ℂ) (x : E1.E), (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a → ∃ Φ : JS' E1 E →ₗ[ℂ] π.1,
      (∀ κ, i (Φ κ) = κ.1 (∫ g, a (rI g) • E1.ρ g x ∂ν)) ∧
      (∀ (k : GF K n) (κ : JS' E1 E), (Φ (IntertwinerRepresentation E1 E k κ)).1 = rt (1, k) (Φ κ).1) ∧ (Gd ν E1 x ∨ GlobalFlathSymplectic.IsKFiniteVector₂ (ur E1) (ArchimedeanMaximalCompactGL K n) x → ∀ κ, IsSmoothBoundedCuspidal (Φ κ).1) ∧
      ∀ (κ : JS' E1 E) (g : ArchimedeanGL₃ K n) (k : GF K n), PartialWhittakerCoefficient (χb K b) 1 (Φ κ).1 (g, k) = Λ (fun y => a (rI (g⁻¹ * y))) x * l (IntertwinerRepresentation E1 E k κ) := by
  let V0 := IntertwinerEvaluation E1 E (∫ g, a0 (rI g) • E1.ρ g x0 ∂ν)
  have hV0 : ∀ κ, V0 κ = archimedeanConvolutionOperator ν E (fun y => a0 (rI y)) (κ.1 x0) := fun κ => (Vx_apply E _ κ).trans (oT_intertwiner_eq_integral κ (tc t0) x0).symm
  clear_value V0
  have key : ∀ (κ : JS' E1 E) a x, (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a → W (archimedeanConvolutionOperator ν E (fun y => a (rI y)) (κ.1 x)) =
      Λ (fun y => a (rI y)) x * ((Λ (fun y => a0 (rI y)) x0)⁻¹ * W (V0 κ)) := fun κ a x t => by
    obtain ⟨c, hc⟩ := duB b E1 hΛ (M.wf E1 κ) t0 n0
    have ar : ∀ c L N z : ℂ, N ≠ 0 → z = c * N → c * L = L * (N⁻¹ * z) := fun c L N z h e => by rw [e]; field_simp
    exact (hc a t x).trans (ar _ _ _ _ n0 ((congrArg W (hV0 κ)).trans (hc a0 t0 x0)))
  refine ⟨(Λ (fun y => a0 (rI y)) x0)⁻¹ • (W ∘ₗ V0), fun z => ?_, fun a x t => ?_⟩
  · obtain ⟨κ, a, t, e⟩ := M.nz hn h0 (x := x0) (by
      rintro rfl
      have := hΛ.smul' _ (tc t0) 0 0
      rw [zero_smul, zero_mul] at this; exact n0 this)
    exact e ((key κ a _ t).trans (mul_eq_zero_of_right _ (LinearMap.congr_fun z κ)))
  let V := IntertwinerEvaluation E1 E (∫ g, a (rI g) • E1.ρ g x ∂ν)
  have hV : ∀ κ, V κ = archimedeanConvolutionOperator ν E (fun y => a (rI y)) (κ.1 x) := fun κ => (Vx_apply E _ κ).trans (oT_intertwiner_eq_integral κ (tc t) x).symm
  clear_value V
  have iV : ∀ κ, i (rp (V κ)) = V κ := fun κ => by
    obtain ⟨φ, e⟩ := M.mem _ (tc t) (κ.1 x) (κ.2.2.mono fun k h => h x)
    have := (hV κ).trans e.symm
    exact (congrArg (fun z => i (rp z)) this).trans ((congrArg i (hr φ)).trans this.symm)
  refine ⟨rp ∘ₗ V, fun κ => (iV κ).trans ((hV κ).trans (oT_intertwiner_eq_integral κ (tc t) x)), fun k κ => ?_, fun gd κ => ?_,
    fun κ g k => ?_⟩
  · refine congrArg Subtype.val (M.inj (a₂ := ⟨_, π.rinv _ _ (rp (V κ)).2⟩) ?_)
    refine (iV _).trans ((hV _).trans (.trans ?_ ((M.eqv _ _).trans ((congrArg (E.ρ (1, k)) ((iV κ).trans (hV κ))).trans
      (rho_oT_eq_oT_translate E _ 1 k _))).symm))
    simp only [inv_one, one_mul]
    exact congrArg _ (JR_apply₃ k κ x)
  · obtain ⟨φ, e⟩ : ∃ φ, i φ = κ.1 x := by
      rcases gd with ⟨b0, x1, c0, hx⟩ | kx
      · obtain ⟨φ, e⟩ := M.mem _ c0 (κ.1 x1) (κ.2.2.mono fun k h => h x1)
        exact ⟨φ, e.trans ((oT_intertwiner_eq_integral κ c0 x1).trans (congrArg κ.1 hx.symm))⟩
      · exact M.kf _ (kf_J StrongMultiplicityOne₂.flI.toGen2 (smooth_JRep _ _ _) Loc.Kf_compact (fun k hk =>
          ⟨k.1, (mem_KA'.1 hk).1, k.2, (mem_KA'.1 hk).2, by simp⟩) kx κ)
    obtain ⟨U, Uo, -, hU⟩ := locallyProfinite_GL_finiteAdeles _ κ.2.2
    obtain ⟨ψ, e1, e2⟩ := M.conv _ (tc t) φ
    rw [show (rp ∘ₗ V) κ = ψ from M.inj ((iV κ).trans ((hV κ).trans ((congrArg _ e.symm).trans e2.symm))), e1]
    refine sc K n π hn hu ν inferInstance φ.1 φ.2 U Uo (fun u hu g => ?_) a t
    exact congrFun (congrArg Subtype.val (M.inj (a₁ := ⟨_, π.rinv (1, u) _ φ.2⟩) (a₂ := φ)
      ((M.eqv _ _).trans ((congrArg (E.ρ (1, u)) e).trans ((show E.ρ (1, u) (κ.1 x) = κ.1 x from hU hu x).trans e.symm))))) g
  · have e' : (fun y => a (rI (g⁻¹ * y))) = fun y => (fun M => a (rI g⁻¹ * M)) (rI y) := funext fun y => by rw [map_mul]
    have h1 := M.tr (φ := rp (V κ)) (a := fun y => a (rI y)) (x := x) (κ := κ) ((iV κ).trans (hV κ)) g k
    exact h1.trans ((congrArg (fun f => W (archimedeanConvolutionOperator ν E f ((IntertwinerRepresentation E1 E k κ).1 x))) e').trans (key _ _ _ (test_l t g⁻¹)))
omit M
theorem unr (b : Bool) : ∀ᶠ v in cofinite, Unram v (ψb (K := K) b v) := psi_unram.mono fun v hv => by
  cases b
  · exact ⟨fun x hx => hv.1 (-x) (by rwa [norm_neg]), hv.2.imp fun x hx => ⟨hx.1, fun e => hx.2 (by
      have : psi v (-x) = 1 := e
      rwa [AddChar.map_neg_eq_inv, inv_eq_one] at this)⟩⟩
  · exact hv
theorem ψb_cont (b : Bool) (v : Pl K) : Continuous (ψb b v) := by
  cases b
  · exact (psi_cont v).comp continuous_neg
  · exact psi_cont v
theorem ψb_ne (b : Bool) (v : Pl K) : ψb b v ≠ 1 := by
  cases b
  · exact fun e => psi_ne v (inv_eq_one.1 e)
  · exact psi_ne v
theorem loc_spec (π : Cusp K (Fin n)) (v) : π.IsLoc v (π.loc v) ∧ Admis (π.loc v).π ∧
    ∀ ρ, π.IsLoc v ρ → AutomorphicRepresentationsGL.IsIsomorphicRep ρ (π.loc v) := by
  obtain ⟨ρ0, a, b, c⟩ := Loc.loc_core flathAll heckeAbs AutomorphicRepresentationsGL.inv π v
  have h : π.IsLoc v (π.loc v) := Classical.epsilon_spec ⟨ρ0, b⟩
  exact ⟨h, Loc.admis_iso (c _ h) h.1.1 a, fun ρ hρ => Loc.RIso.trans (c ρ hρ) (Loc.RIso.symm (c _ h))⟩
theorem fin_fac {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ (GF K n) Y} (ad : Admis τ) (ir : Irred τ)
    (un : IsUnitarizableSmooth τ) {l : Y →ₗ[ℂ] ℂ} {Φ : Y →ₗ[ℂ] π.1} (l0 : l ≠ 0) (e : ∀ k y, (Φ (τ k y)).1 = rt (1, k) (Φ y).1)
    {c : ℂ} (c0 : c ≠ 0) (hw : ∀ y k, PartialWhittakerCoefficient (χb K b) 1 (Φ y).1 (1, k) = c * l (τ k y)) :
    (∀ v, Generic (π.loc v) (ψb b v)) ∧ ∀ W, Adm b π W → ∃ y, ∀ k, l (τ k y) = ∏ᶠ v, W v (cp v k) := by
  have l1 : ∀ y k, l (τ k y) = c⁻¹ * PartialWhittakerCoefficient (χb K b) 1 (Φ y).1 (1, k) := fun y k => by rw [hw, inv_mul_cancel_left₀ c0]
  have wh : (rpK K n).IsWhittakerAtEveryPlace (fun v => {u | UniT u}) (fun v u => ψb b v (supA u.val)) τ l := fun v u hu y => by
    have := l1 y 1
    rw [map_one, Module.End.one_apply] at this
    rw [l1, this, mul_left_comm]; exact congrArg _ (partialWhittakerCoefficient_localUnipotent b (Φ y).2 hu)
  have k : ∀ v, ∃ T : (π.loc v).Y →ₗ[ℂ] Y, (∀ g y, T ((π.loc v).π g y) = τ ((rpK K n).emb v g) (T y)) ∧ l ∘ₗ T ≠ 0 := fun v => by
    obtain ⟨ρ, T, g, t1, t2⟩ := restrictedProduct_exists_local_component (rpK K n) ad ir un l0 v
    obtain ⟨i, hi⟩ := (loc_spec π v).2.2 ρ ⟨g, π.1.subtype ∘ₗ Φ ∘ₗ T, fun z => t2 (LinearMap.ext fun y => by
      have := l1 (T y) 1
      rw [map_one, Module.End.one_apply, show (Φ (T y)).1 = 0 from LinearMap.congr_fun z y] at this
      simpa [PartialWhittakerCoefficient] using this), fun y => (Φ _).2, fun g y => (congrArg (fun z => (Φ z).1) (t1 g y)).trans (e _ _)⟩
    refine ⟨T ∘ₗ i.symm.toLinearMap, fun g y => ?_, fun z => t2 (LinearMap.ext fun y => ?_)⟩
    · obtain ⟨y, rfl⟩ := i.surjective y
      simp [← hi, t1]
    · simpa using LinearMap.congr_fun z (i y)
  have wl : ∀ v (T : (π.loc v).Y →ₗ[ℂ] Y), (∀ g y, T ((π.loc v).π g y) = τ ((rpK K n).emb v g) (T y)) →
      MirabolicRankinSelberg.IsWhittakerFunctionalGL (π.loc v).π (ψb b v) (l ∘ₗ T) := fun v T t u hu y => (congrArg l (t u y)).trans (wh v u hu _)
  refine ⟨fun v => ?_, fun W hW => ?_⟩
  · obtain ⟨T, t1, t2⟩ := k v
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 t2
    exact ⟨_, ⟨_, wl v T t1, y, rfl⟩, fun z => hy (by simpa using congrFun z 1)⟩
  exact restrictedProduct_exists_factorizable (rpK K n) (fun v => GelfandKazhdan.whittakerUniqueGL_holds v _ _ (ψb_cont b v) (ψb_ne b v))
    ((unr b).mono fun v hv 𝒲 h W a b c =>
      GelfandKazhdan.sphOneGL v n _ hv 𝒲 h.1 h.2 W a b fun k hk => c k (by rw [← principalCongruenceSubgroupGL_zero] at hk; exact hk)) ad ir un wh l0 W
    (fun v => by
      obtain ⟨T, t1, t2⟩ := k v
      obtain ⟨L, hL, y, e⟩ := hW.1 v
      obtain ⟨c, rfl⟩ := MirabolicRankinSelberg.whittaker_functional_unique (ψb_cont b v) (ψb_ne b v) (loc_spec π v).1.1.1 (loc_spec π v).1.1.2 (wl v T t1) hL t2
      exact ⟨c • T y, fun g => by simp [e, t1]⟩)
    (hW.2.mono fun v hv => ⟨hv.1, fun k hk => funext (hv.2 k (principalCongruenceSubgroupGL_le₄ _ hk))⟩)
theorem Md.fac (M : Md b ν E i W) (sc : ScOf) (hn : 0 < n) (hu : π.Unitary) (h0 : BoundedIntertwiners E1 (ur E) (MonoidHom.inl _ _) ≠ ⊥) {Λ}
    (hΛ : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E1 Λ) {a0 x0} (t0 : (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a0) (n0 : Λ (fun y => a0 (rI y)) x0 ≠ 0) :
    (∀ v, Generic (π.loc v) (ψb b v)) ∧ ∀ a x, (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a →
      Continuous (fun g => Λ (fun y => a (rI (g⁻¹ * y))) x) ∧ (Gd ν E1 x ∨ GlobalFlathSymplectic.IsKFiniteVector₂ (ur E1) (ArchimedeanMaximalCompactGL K n) x → Fac b π fun g => Λ (fun y => a (rI (g⁻¹ * y))) x) := by
  obtain ⟨μ, _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI E μ ca).2 E1 h0
  obtain ⟨rp, hr⟩ := M.rp
  obtain ⟨l, l0, hl⟩ := M.core hr sc hn hu (Submodule.nontrivial_iff_ne_bot.1 P.irr.1) hΛ t0 n0
  obtain ⟨Φ0, -, e0, -, w0⟩ := hl a0 x0 t0
  obtain ⟨g1, g2⟩ := fin_fac (b := b) P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ l0 e0 n0 fun y k => by
    simpa only [inv_one, one_mul] using w0 y 1 k
  refine ⟨g1, fun a x t => ?_⟩
  obtain ⟨Φ, -, -, s, w⟩ := hl a x t
  refine ⟨?_, fun gd W hW => ?_⟩
  · obtain ⟨κ, hκ⟩ := DFunLike.ne_iff.1 l0
    refine (((continuous_WK (additiveCharacter_property b) (π.cont (Φ κ).2) 1).comp (Continuous.prodMk_left 1)).div_const (l κ)).congr fun g => ?_
    rw [Function.comp_apply, w, map_one, Module.End.one_apply, mul_div_cancel_right₀ _ hκ]
  · obtain ⟨y, hy⟩ := g2 W hW
    exact ⟨_, (Φ y).2, s gd y, funext fun g => (w y g.1 g.2).trans (congrArg _ (hy g.2))⟩
theorem facAll (sc : ScOf) (hn : 0 < n) (hu : π.Unitary) (b : Bool) (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] :
    ∃ (D : Dat π) (h : _) (W : _) (E1 : URep (ArchimedeanGL₃ K n)) (Λ : _) (a0 : _) (x0 : _), Md b ν (tE D h) D.i W ∧ JS' E1 (tE D h) ≠ ⊥ ∧
    IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E1 Λ ∧ (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a0 ∧ Gd ν E1 x0 ∧ Λ (fun y => a0 (rI y)) x0 ≠ 0 ∧
    (∀ v, Generic (π.loc v) (ψb b v)) ∧ ∀ a x, (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a →
      Continuous (fun g => Λ (fun y => a (rI (g⁻¹ * y))) x) ∧ (Gd ν E1 x ∨ GlobalFlathSymplectic.IsKFiniteVector₂ (ur E1) (ArchimedeanMaximalCompactGL K n) x → ∀ π₁ : Cusp K (Fin n), π₁.Unitary →
        SameInf π π₁ → Fac b π₁ fun g => Λ (fun y => a (rI (g⁻¹ * y))) x) := by
  obtain ⟨D, h, W, M⟩ := exists_archimedeanWhittakerModel hn hu b ν
  obtain ⟨μ, _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨⟨E1, hE⟩, -⟩ := unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ ca
  have := E1.nontriv
  obtain ⟨x1, hx⟩ := exists_ne (0 : E1.E)
  obtain ⟨b0, tb, x0⟩ := ex_t (ν := ν) hx
  obtain ⟨κ, a0, t0, n0⟩ := M.nz hn hE x0
  have hΛ := M.wf E1 κ
  have F := M.fac sc hn hu (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE) hΛ t0 n0
  refine ⟨D, h, W, E1, _, a0, _, M, hE, hΛ, t0, ⟨_, x1, tc tb, rfl⟩, n0, F.1, fun a x t => ⟨(F.2 a x t).1,
    fun gd π₁ u₁ S => ?_⟩⟩
  obtain ⟨D', h', W', M'⟩ := exists_archimedeanWhittakerModel hn u₁ b ν
  obtain ⟨μ', _, ca'⟩ := M'.compactApproximateIdentity₂
  obtain ⟨⟨E1', hE'⟩, -⟩ := unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D' h') μ' ca'
  exact ((M'.fac sc hn u₁ (same_hom D h D' h' S hE hE') hΛ t0 n0).2 a x t).2 gd
theorem test_smul {a} (t : (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a) (c : ℂ) : (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test (c • a) :=
  ⟨t.1.const_smul c, t.2.smul_left (f := fun _ => c)⟩
theorem wf_left {Λ} (hΛ : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E1 Λ) {a} (t : (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a) (x) {u} (hu : IsArchimedeanUnitriangular u) (g) :
    Λ (fun y => a (rI ((u * g)⁻¹ * y))) x = cb b u * Λ (fun y => a (rI (g⁻¹ * y))) x := by
  simpa only [_root_.mul_inv_rev, mul_assoc] using hΛ.left _ (cc_l (tc t) g⁻¹) u hu x
theorem facEx (sc : ScOf) : FacEx := fun K _ _ n π b hn hu => by
  obtain ⟨D, h, W, E1, Λ, a0, x0, -, -, hΛ, t0, gd, n0, g1, F⟩ := facAll sc hn hu b Measure.haar
  have t := test_smul t0 (Λ (fun y => a0 (rI y)) x0)⁻¹
  refine ⟨fun v => ⟨(loc_spec π v).1.1, (loc_spec π v).2.1, g1 v⟩, same_self π, _, (F _ x0 t).1, ?_,
    fun u hu => wf_left hΛ t x0 hu, (F _ x0 t).2 (.inl gd)⟩
  simp only [inv_one, one_mul]
  exact (hΛ.smul _ _ (tc t0) x0).trans (inv_mul_cancel₀ n0)
end RankinSelbergTheory.WhittakerModels
