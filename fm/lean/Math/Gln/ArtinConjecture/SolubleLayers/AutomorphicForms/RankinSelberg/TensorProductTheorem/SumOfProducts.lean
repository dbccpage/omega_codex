import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArchimedeanWhittaker.SameComponents
open NumberField MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator Pointwise
noncomputable section
namespace RankinSelbergTheory.WhittakerModels.XArch
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open AutomorphicRepresentationsGL.Loc (cp)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure]

theorem almostEverywhereSpherical_translate {W : ∀ v : RamanujanSelberg.Pl K, AutomorphicComparison.GLv (Fin n) v → ℂ} (h : AeS W) (a b : GF K n) : AeS fun v g => W v (cp v a * g * cp v b) := by
  filter_upwards [h, AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ a, AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ b] with v h ha hb
  simp only [h.2 _ hb]
  exact ⟨by rw [mul_one, ← one_mul (cp v a), h.2 _ ha, h.1], fun k m g => by rw [← mul_assoc, h.2 k m]⟩

theorem exists_level {φ : G K n → ℂ} (c : Continuous φ) (S : Finset (RamanujanSelberg.Pl K)) (sm : ∀ v ∈ S, ∀ᶠ k in 𝓝 1, ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g)
    (sp : ∀ v ∉ S, ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g) :
    ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ ∀ u ∈ U, ∀ g, φ (g * (1, u)) = φ g := by
  obtain ⟨U, hU⟩ : ∃ U : Subgroup (GF K n), ∀ u, u ∈ U ↔ ∀ g, φ (g * (1, u)) = φ g := ⟨.comap (MonoidHom.inr (ArchimedeanGL₃ K n) _)
    { carrier := {x | ∀ g, φ (g * x) = φ g}, one_mem' g := by rw [mul_one], mul_mem' a b g := by rw [← mul_assoc, b, a],
      inv_mem' a g := by rw [← a, inv_mul_cancel_right] }, fun _ => .rfl⟩
  refine ⟨U, U.isOpen_of_mem_nhds (g := 1) ?_, fun u => (hU u).1⟩
  have cl : IsClosed {u | u ∈ U} := by
    simp only [hU, setOf_forall]
    exact isClosed_iInter fun g => isClosed_eq (c.comp ((continuous_const_mul g).comp (.prodMk_right 1))) continuous_const
  filter_upwards [LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (AutomorphicRepresentationsGL.Loc.Kf K (Fin n)).one_mem, S.eventually_all.2 fun v m =>
    ((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).tendsto' (1 : GF K n) 1 (map_one _)).eventually (sm v m)] with k m h
  have loc (v : RamanujanSelberg.Pl K) : (finitePlaceEmbeddingGL v (cp v k)).2 ∈ U := (hU _).2 ((_root_.em (v ∈ S)).elim (h v) fun o => sp v o _ (AutomorphicRepresentationsGL.Loc.mem_Kf.1 m v))
  have tr (s : Finset (RamanujanSelberg.Pl K)) : ∃ x ∈ U, ∀ v, cp v x = if v ∈ s then cp v k else 1 := by
    induction s using Finset.induction with
    | empty => exact ⟨1, U.one_mem, fun v => by simp⟩
    | insert w s o ih =>
      obtain ⟨x, m, e⟩ := ih
      refine ⟨_, U.mul_mem m (loc w), fun v => ?_⟩
      rw [map_mul, e]
      obtain rfl | ne := eq_or_ne v w
      · rw [AutomorphicRepresentationsGL.Loc.cp_jF_snd]; simp [o]
      · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ ne]; simp [ne]
  obtain ⟨x, ⟨-, hx⟩, e⟩ := (AutomorphicRepresentationsGL.Loc.Kf_compact.inter_right cl).inter_iInter_nonempty (fun v : RamanujanSelberg.Pl K => {x : GF K n | cp v x = cp v k})
    (fun v => isClosed_eq (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v) continuous_const) fun s => (tr s).imp fun x h =>
      ⟨⟨AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => by rw [h.2]; split_ifs; exacts [AutomorphicRepresentationsGL.Loc.mem_Kf.1 m v, one_mem _], h.1⟩, mem_iInter₂.2 fun v m => (h.2 v).trans (if_pos m)⟩
  obtain rfl : x = k := AutomorphicRepresentationsGL.Loc.gl_ext (mem_iInter.1 e)
  exact hx

variable (π) in
def prods : Submodule ℂ (GF K n → ℂ) := .span ℂ {F | ∃ W, RankinSelbergTheory.Adm true π W ∧ F = fun k => ∏ᶠ v, W v (cp v k)}

theorem mem_of_irred {H Y : Type} [Group H] [TopologicalSpace H] [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y} (ir : Irred τ) (l : Y →ₗ[ℂ] ℂ)
    (P : Submodule ℂ (H → ℂ)) (inv : ∀ h, P ≤ P.comap (.funLeft ℂ ℂ (· * h))) {x k} (ne : l (τ k x) ≠ 0) (m : (fun k => l (τ k x)) ∈ P) (y) :
    (fun k => l (τ k y)) ∈ P := by
  refine ((ir.2 (P.comap (.pi fun k => l ∘ₗ τ k)) fun h y m => ?_).resolve_left fun e => ne ?_).ge (Submodule.mem_top (x := y))
  · have : (fun k => l (τ (k * h) y)) ∈ P := inv h m
    simp only [map_mul] at this; exact this
  · simp [show x = 0 from e.le m]

theorem prods_le_comap_rightTranslate (h : GF K n) : prods π ≤ (prods π).comap (.funLeft ℂ ℂ (· * h)) := Submodule.span_le.2 <| by
  rintro _ ⟨W, a, rfl⟩
  exact Submodule.subset_span ⟨fun v g => W v (g * cp v h), ⟨fun v => rightTranslate_mem_whittakerModel (a.1 v) _, by simpa only [map_one, one_mul] using almostEverywhereSpherical_translate a.2 1 h⟩,
    funext fun k => finprod_congr fun v => congrArg (W v) (map_mul ..)⟩

variable [IsTotallyComplex K] (bdd : RamanujanSelberg.Bdd) (hn : 0 < n) (hu : π.Unitary)
include bdd hn hu

omit bdd in
theorem fin_fac' {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ (GF K n) Y} (ad : Admis τ) (ir : Irred τ)
    (un : IsUnitarizableSmooth τ) {l : Y →ₗ[ℂ] ℂ} {Φ : Y →ₗ[ℂ] π.1} (l0 : l ≠ 0) (e : ∀ k y, (Φ (τ k y)).1 = rt (1, k) (Φ y).1)
    {c : ℂ} (c0 : c ≠ 0) (hw : ∀ y k, PartialWhittakerCoefficient (χb K true) 1 (Φ y).1 (1, k) = c * l (τ k y)) :
    ∃ F : Y → GF K n → ℂ, (∀ y k, l (τ k y) = F y k) ∧ (∀ y, F y ∈ prods π) ∧ ∀ W, RankinSelbergTheory.Adm true π W → ∃ y, ∀ k, F y k = ∏ᶠ v, W v (cp v k) := by
  have g2 := (fin_fac ad ir un l0 e c0 hw).2
  obtain ⟨V, ad, ⟨k, ne⟩, -⟩ := exists_adm hn hu
  obtain ⟨y, hy⟩ := g2 V ad
  exact ⟨_, fun _ _ => rfl, mem_of_irred ir l _ prods_le_comap_rightTranslate ((hy k).trans_ne ne) (Submodule.subset_span ⟨V, ad, funext hy⟩), g2⟩

set_option maxHeartbeats 1200000 in
theorem slice' {E : URep (G K n)} {i : π.1 →ₗ[ℂ] E.E} {W : E.E →ₗ[ℂ] ℂ} (M : Md true ν E i W) {E1 : URep (ArchimedeanGL₃ K n)}
    (h0 : BoundedIntertwiners E1 (ur E) (MonoidHom.inl _ _) ≠ ⊥) {Λ} (hΛ : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb true) E1 Λ) {a0 x0}
    (t0 : (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a0) (n0 : Λ (fun y => a0 (rI y)) x0 ≠ 0) : ∃ l : JS' E1 E → GF K n → ℂ, (∀ κ, l κ ∈ prods π) ∧
    (∀ W, RankinSelbergTheory.Adm true π W → ∃ κ, ∀ k, l κ k = ∏ᶠ v, W v (cp v k)) ∧ ∀ (κ : JS' E1 E) (x : E1.E), GlobalFlathSymplectic.IsKFiniteVector₂ (ur E1) (ArchimedeanMaximalCompactGL K n) x →
      ∃ φ : π.1, IsRightTranslationFinite (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) φ.1 ∧ i φ = κ.1 x ∧ ∀ a, (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a → ∀ g k,
        ∫ y, a (rI y) * PartialWhittakerCoefficient (χb K true) 1 φ.1 (g * y, k) ∂ν = Λ (fun y => a (rI (g⁻¹ * y))) x * l κ k := by
  obtain ⟨μ, _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI E μ ca).2 E1 h0
  obtain ⟨rp, hr⟩ := M.rp
  obtain ⟨l, l0, hl⟩ := M.core hr S1.scOf hn hu (Submodule.nontrivial_iff_ne_bot.1 P.irr.1) hΛ t0 n0
  obtain ⟨Φ0, -, e0, -, w0⟩ := hl a0 x0 t0
  obtain ⟨F, eF, g1, g2⟩ := fin_fac' hn hu P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ l0 e0 n0 fun y k => by simpa only [inv_one, one_mul] using w0 y 1 k
  refine ⟨F, g1, g2, fun κ x kx => ?_⟩
  have kf : GlobalFlathSymplectic.IsKFiniteVector₂ (ur E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (κ.1 x) := kf_J StrongMultiplicityOne₂.flI.toGen2 (smooth_JRep _ _ _) Loc.Kf_compact (fun k hk =>
    ⟨k.1, (mem_KA'.1 hk).1, k.2, (mem_KA'.1 hk).2, by simp⟩) kx κ
  obtain ⟨φ, e⟩ := M.kf _ kf
  have fin := (kf_iff M (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) φ).1 (by rwa [e])
  refine ⟨φ, fin, e, fun a t g k => ?_⟩
  obtain ⟨Φ, e1, -, -, w⟩ := hl a x t
  obtain ⟨ψ, p1, p2⟩ := M.conv _ (tc t) φ
  refine .trans ?_ ((w κ g k).trans (congrArg _ (eF κ k)))
  rw [e] at p2
  rw [M.inj ((e1 κ).trans (p2.trans (oT_intertwiner_eq_integral κ (tc t) x)).symm), p1, partialWhittakerCoefficient_integral (tc t).1 ((tc t).1.integrable_of_hasCompactSupport (tc t).2) (.prodMk_left 1)]
  · simp only [Prod.mk_mul_mk, mul_one]
  · exact (eq_or_ne φ.1 0).elim (fun e => ⟨0, by simp [e]⟩) fun ne => (bdd K n π hn hu _ ⟨φ.2, fin⟩ ne).bdd

variable (π) in
def Occurs (w : ArchimedeanGL₃ K n → ℂ) : Prop := ∀ V, RankinSelbergTheory.Adm true π V → ∃ φ ∈ π.fin, ∀ g, PartialWhittakerCoefficient (χb K true) 1 φ g = pW w V g

set_option maxHeartbeats 600000 in
theorem whittaker_mem_of_products_mem (φ : π.1) (fin : IsRightTranslationFinite ((·, 1) '' (ArchimedeanMaximalCompactGL K n : Set (ArchimedeanGL₃ K n))) φ.1) {U : Subgroup (GF K n)} (o : IsOpen (U : Set (GF K n)))
    (fix : ∀ u ∈ U, ∀ g, φ.1 (g * (1, u)) = φ.1 g) {Q : Submodule ℂ (G K n → ℂ)} (hQ : ∀ w V, Occurs π w → RankinSelbergTheory.Adm true π V → pW w V ∈ Q) :
    PartialWhittakerCoefficient (χb K true) 1 φ.1 ∈ Q := by
  obtain ⟨D, h, W, E1, Λ, a0, x0, M, hE, hΛ, t0, -, n0, -⟩ := facAll S1.scOf hn hu true Measure.haar
  obtain ⟨μ, _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ ca).2 E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨l, sp, pure, s⟩ := slice' bdd hn hu M (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE) hΛ t0 n0
  obtain ⟨m, κ, -, -, -, sum⟩ := P.basis U o
  obtain ⟨v, sum, kv⟩ : ∃ v : Fin m → E1.E, ∑ a, (κ a).1 (v a) = D.i φ ∧ ∀ a, GlobalFlathSymplectic.IsKFiniteVector₂ (ur E1) (ArchimedeanMaximalCompactGL K n) (v a) :=
    ⟨_, sum _ fun u m => (M.eqv (1, u) φ).symm.trans (congrArg D.i (Subtype.ext (funext (fix u m)))), fun a =>
    ((kf_iff M _ φ).2 fin).map (π' := ur E1) (ContinuousLinearMap.adjoint (κ a).1).toLinearMap fun k m => ⟨_, ⟨k, m, rfl⟩, (adj_tw _ _ _ ((κ a).2.1 k) _).symm⟩⟩
  choose f f1 f2 f3 using fun a κ => s κ _ (kv a)
  obtain rfl : ∑ a, f a (κ a) = φ := M.inj (((map_sum ..).trans (Finset.sum_congr rfl fun a _ => f2 a _)).trans sum)
  rw [show PartialWhittakerCoefficient (χb K true) 1 (∑ a, f a (κ a)).1 = ∑ a, PartialWhittakerCoefficient (χb K true) 1 (f a (κ a)).1 from funext fun g => by
    obtain ⟨L, e⟩ := exists_linear_partialWhittakerCoefficient hn hu true g
    simp only [Finset.sum_apply, e, map_sum]]
  refine Q.sum_mem fun a _ => ?_
  obtain ⟨V, ad, ⟨z, ne⟩, -⟩ := exists_adm hn hu
  obtain ⟨y, hy⟩ := pure V ad
  have ct (φ : π.1) (k) (g : ArchimedeanGL₃ K n) : Continuous fun y => PartialWhittakerCoefficient (χb K true) 1 φ.1 (g * y, k) :=
    (continuous_WK (additiveCharacter_property true) (π.cont φ.2) 1).comp ((continuous_const_mul g).prodMk continuous_const)
  obtain ⟨w, hw⟩ : ∃ w : ArchimedeanGL₃ K n → ℂ, ∀ κ g, PartialWhittakerCoefficient (χb K true) 1 (f a κ).1 g = w g.1 * l κ g.2 :=
    ⟨fun g => PartialWhittakerCoefficient (χb K true) 1 (f a y).1 (g, z) / l y z, fun κ g => by
      have := compare (ct (f a y) z g.1) (ct (f a κ) g.2 g.1) fun α t => ⟨_, f3 a y α t g.1 z, f3 a κ α t g.1 g.2⟩
      rw [mul_one] at this
      rw [div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ ((hy z).trans_ne ne)]⟩
  rw [funext (hw (κ a))]
  refine (Submodule.span_le (p := Q.comap (.pi fun g : G K n => w g.1 • LinearMap.proj (φ := fun _ : GF K n => ℂ) g.2))).2 ?_ (sp (κ a))
  rintro _ ⟨V, ad, rfl⟩
  exact hQ w V (fun V ad => (pure V ad).elim fun κ e => ⟨_, ⟨(f a κ).2, f1 a κ⟩, fun g => by rw [hw, e]; rfl⟩) ad

end RankinSelbergTheory.WhittakerModels.XArch
