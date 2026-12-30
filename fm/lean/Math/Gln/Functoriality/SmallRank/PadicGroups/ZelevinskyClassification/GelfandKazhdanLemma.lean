import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.SmoothDual
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.CuspidalSupport
section
open Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.DescendingProductExponents
open SymplecticTransfer LB LocalHarmonicAnalysis.GelfandKazhdan SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {π : Representation ℂ G V}
  {π' : Representation ℂ G V'} {κ : G → ℂ} {N P : Subgroup G} {τ : G → G} {d : P → G} {S : Finset G}
  {B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ}
structure PD (π : Representation ℂ G V) (π' : Representation ℂ G V') (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) : Prop where
  sm : GelfandKazhdan.Small G
  s : Smooth π
  inv : ∀ g x y, B (π g x) (π' g y) = B x y
  ext : ∀ y y', (∀ x, B x y = B x y') → y = y'
  sur : ∀ L : V →ₗ[ℂ] ℂ, (∀ᶠ g in 𝓝 (1 : G), ∀ x, L (π g x) = L x) → ∃ y, ∀ x, B x y = L x
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem intg (s : Smooth π) (f : SmoothFunctionSpace₂ G) (l : V →ₗ[ℂ] ℂ) (x) : Integrable (fun g => f.1 g * l (π g x)) μ := WhittakerFunctionals.int_cs μ
  (SmoothFunctionSpace₂.sm f.2).isLocallyConstant.continuous (SmoothFunctionSpace₂.cs f.2) ((GelfandKazhdan.orb_lc s x).comp l).continuous
theorem exists_vector_eq_integral_smooth (s : Smooth π) (f : SmoothFunctionSpace₂ G) (x : V) : ∃ y, ∀ l : V →ₗ[ℂ] ℂ, l y = ∫ g, f.1 g * l (π g x) ∂μ := by
  obtain ⟨s, r, c, e⟩ := WhittakerFunctionals.quad' (μ := μ) (GelfandKazhdan.orb_lc s x) (SmoothFunctionSpace₂.sm f.2).isLocallyConstant (SmoothFunctionSpace₂.cs f.2)
  exact ⟨∑ m ∈ s, c m • π (r m) x, fun l => by simp [e l, map_sum]⟩
def compactOpenIndicator {K : Subgroup G} (a : IsOpen (K : Set G)) (b : IsCompact (K : Set G)) : SmoothFunctionSpace₂ G :=
  ⟨(K : Set G).indicator 1, mem_of_superset (a.mem_nhds K.one_mem) fun k hk g => by
      by_cases h : g ∈ K <;> simp [indicator, h, K.mul_mem_cancel_right (show k ∈ K from hk)],
    mem_of_superset (a.mem_nhds K.one_mem) fun k hk g => by
      by_cases h : g ∈ K <;> simp [indicator, h, K.mul_mem_cancel_left (show k ∈ K from hk)], K, b,
    fun g hg => indicator_of_notMem hg _⟩
theorem integral_compactOpenIndicator_mul {K : Subgroup G} (a : IsOpen (K : Set G)) (b : IsCompact (K : Set G)) {φ : G → ℂ} {c} (h : ∀ k ∈ K, φ k = c) :
    ∫ g, (compactOpenIndicator a b).1 g * φ g ∂μ = (μ.real K : ℝ) * c := by
  rw [show (fun g => _) = (K : Set G).indicator fun _ => c from funext fun g => by
    by_cases k : g ∈ K
    · simp [compactOpenIndicator, k, h g k]
    · simp [compactOpenIndicator, k], integral_indicator_const _ a.measurableSet]
  simp
theorem vol_ne {K : Subgroup G} (a : IsOpen (K : Set G)) (b : IsCompact (K : Set G)) : ((μ.real K : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (ENNReal.toReal_ne_zero.2 ⟨a.measure_ne_zero μ ⟨1, K.one_mem⟩, b.measure_lt_top.ne⟩)
theorem PD.adj (U : PD π π' B) (g x y) : B x (π' g y) = B (π g⁻¹ x) y := by
  rw [← U.inv g (π g⁻¹ x), ← Module.End.mul_apply, ← map_mul]; simp
include μ in
theorem PD.w (U : PD π π' B) (l : V →ₗ[ℂ] ℂ) : ∃ w : SmoothFunctionSpace₂ G →ₗ[ℂ] V', (∀ f x, B x (w f) = ∫ g, f.1 g * l (π g x) ∂μ) ∧
    ∀ f h, w (RR G h f) = π' h (w f) := by
  have : ∀ f : SmoothFunctionSpace₂ G, ∃ y, ∀ x, B x y = ∫ g, f.1 g * l (π g x) ∂μ := fun f => U.sur
    ⟨⟨fun x => ∫ g, f.1 g * l (π g x) ∂μ, fun a b => by
      simp [mul_add, integral_add (intg μ U.s f l a) (intg μ U.s f l b)]⟩, fun c a => by
      simp [mul_left_comm, integral_const_mul]⟩ (by
      have t : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by simpa using continuous_inv.tendsto (1 : G)
      filter_upwards [t.eventually f.2.1] with k e x
      show ∫ g, _ ∂μ = ∫ g, _ ∂μ
      rw [← integral_mul_right_eq_self (fun g => f.1 g * l (π g (π k x))) k⁻¹]
      simp [e, ← Module.End.mul_apply, ← map_mul])
  choose w hw using this
  refine ⟨⟨⟨w, fun f f' => U.ext _ _ fun x => ?_⟩, fun c f => U.ext _ _ fun x => ?_⟩, hw, fun f h => U.ext _ _ fun x => ?_⟩
  · simp [hw, add_mul, integral_add (intg μ U.s f l x) (intg μ U.s f' l x)]
  · simp [hw, mul_assoc, integral_const_mul]
  · show B x (w _) = B x (π' h (w f))
    rw [U.adj, hw, hw, ← integral_mul_right_eq_self (fun g => f.1 g * l (π g (π h⁻¹ x))) h]
    simp [← Module.End.mul_apply, ← map_mul]
include μ in
theorem gelfandKazhdan_exists_intertwiner (U : PD π π' B) (U' : PD π' π B.flip) (H : GelfandKazhdanData P N τ κ d S) (hi : Irred π) {l : V →ₗ[ℂ] ℂ} {l' : V' →ₗ[ℂ] ℂ}
    (hl : IsEquivariantFunctional π N κ l) (hl' : ∀ u ∈ N, ∀ y, κ u * l' (π' u y) = l' y) (h0 : l ≠ 0) (h0' : l' ≠ 0) (hi' : Irred π') :
    ∃ A : V' →ₗ[ℂ] V, A ≠ 0 ∧ ∀ g y, A (π' (τ g⁻¹) y) = π g (A y) := by
  have := haar_inv_of_right μ
  obtain ⟨w, w1, w2⟩ := U.w μ l
  obtain ⟨w', w1', w2'⟩ := U'.w μ l'
  have sym : ∀ f, l' (w f) = l (w' (isContinuousAntiInvolution_inv.T f)) := fun f => by
    obtain ⟨K, a, b, c⟩ := U.sm _ f.2.2.1
    replace c : ∀ k ∈ K, ∀ g, f.1 (k * g) = f.1 g := fun k h => c h
    have k : ∀ x, (∀ k ∈ K, π k x = x) → B x (w (compactOpenIndicator a b)) = (μ.real K : ℝ) * l x := fun x h => by
      rw [w1, integral_compactOpenIndicator_mul μ a b fun k hk => by rw [h k hk]]
    obtain ⟨y, hy⟩ := exists_vector_eq_integral_smooth μ U'.s (isContinuousAntiInvolution_inv.T f) (w (compactOpenIndicator a b))
    have e : ((μ.real K : ℝ) : ℂ) • w f = y := U.ext _ _ fun x => by
      obtain ⟨z, hz⟩ := exists_vector_eq_integral_smooth μ U.s f x
      rw [map_smul, w1, ← hz, smul_eq_mul, ← k z fun j hj => GelfandKazhdan.dual_ext fun m => by
        rw [show m (π j z) = _ from hz (m ∘ₗ π j), hz, ← integral_mul_left_eq_self (fun g => f.1 g * m (π g x)) j]
        simp [c j hj], hy, show B z _ = _ from hz (B.flip (w (compactOpenIndicator a b))), ← integral_inv_eq_self]
      simp [U.adj]
    refine mul_left_cancel₀ (vol_ne μ a b) ?_
    rw [← k _ fun j hj => by
      rw [← w2']; exact congrArg w' (Subtype.ext (funext fun g => by simp [c _ (K.inv_mem hj)])), ← smul_eq_mul, ← map_smul, e, hy]
    exact (w1' _ _).symm
  let s : SmoothFunctionSpace₂ G →ₗ[ℂ] SmoothFunctionSpace₂ G := isContinuousAntiInvolution_inv.T ∘ₗ H.ai.T
  have sv : ∀ f g, (s f).1 g = f.1 (τ g⁻¹) := fun _ _ => rfl
  have sr : ∀ f g, s (RR G (τ g⁻¹) f) = RR G g (s f) := fun f g => Subtype.ext (funext fun h => by simp [sv, H.ai.mul])
  have key : ∀ f, w f = 0 → w' (s f) = 0 := fun f hf => irr_zero hi h0 fun h => by
    have := H.inv (l' ∘ₗ w) (fun j hj f => by simp [w2, hl' j hj]) (fun j hj f => congrArg l' (U.ext _ _ fun x => by
      have ⟨a, b⟩ := H.τN j hj
      rw [w1, w1, ← integral_mul_left_eq_self (fun g => (H.ai.T f).1 g * l (π g x)) (τ j)]
      simp [H.ai.mul, H.ai.inv, hl _ a, b, mul_assoc, mul_left_comm])) (RR G (τ h⁻¹) f)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, w2, hf, sym] at this
    rw [← w2', ← sr]; exact this.trans (by simp)
  have sj : ∀ {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {π : Representation ℂ G V}
      {π' : Representation ℂ G V'} {B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ} {l : V →ₗ[ℂ] ℂ} {w : SmoothFunctionSpace₂ G →ₗ[ℂ] V'}, Smooth π → Irred π' → l ≠ 0 →
      (∀ f x, B x (w f) = ∫ g, f.1 g * l (π g x) ∂μ) → (∀ f h, w (RR G h f) = π' h (w f)) → LinearMap.range w = ⊤ :=
    fun {V V' _ _ _ _ π π' B l w} s i l0 w1 w2 => (i.2 _ (by rintro g _ ⟨f, rfl⟩; exact ⟨_, w2 f g⟩)).resolve_left
      fun e => l0 (LinearMap.ext fun x => by
        obtain ⟨K, a, b, c⟩ := U.sm _ ((s x).mem_nhds (by simp))
        have := w1 (compactOpenIndicator a b) x
        rw [show w _ = 0 from e.le ⟨_, rfl⟩, integral_compactOpenIndicator_mul μ a b fun k hk => by rw [show π k x = x from c hk]] at this
        simpa [vol_ne μ a b] using this.symm)
  obtain ⟨σ, hσ⟩ := w.exists_rightInverse_of_surjective (sj U.s hi' h0 w1 w2)
  have hσ : ∀ y, w (σ y) = y := LinearMap.congr_fun hσ
  have hA : ∀ f, w' (s (σ (w f))) = w' (s f) := fun f => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]; exact key _ (by simp [hσ])
  refine ⟨w' ∘ₗ s ∘ₗ σ, fun z => ?_, fun g y => ?_⟩
  · obtain ⟨x, hx⟩ := @exists_ne _ hi.1 0
    obtain ⟨f, rfl⟩ := (sj U'.s hi h0' w1' w2').ge (Submodule.mem_top (x := x))
    have := (hA (H.ai.T (isContinuousAntiInvolution_inv.T f))).symm.trans (LinearMap.congr_fun z _)
    refine hx (Eq.trans (congrArg w' (Subtype.ext (funext fun g => ?_))) this)
    simp [sv, H.ai.inv]
  · simp only [LinearMap.comp_apply]
    rw [← w2', ← sr, ← hA (RR G _ _), w2, hσ]
end LocalHarmonicAnalysis.DescendingProductExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.DescendingProductExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory hiding shift Smooth Irred
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents SymplecticTransfer.LB LocalHarmonicAnalysis.Ja PiTensorProduct
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.LinkedSegments (Cl cl ClassSubquotientOfProduct ClassEmbedsInProduct IsQuotientOfProduct₂ Dat Cu dm cl_eq IsGenericClass)
variable {x : Pt} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {β : Blocks n} {σ σ' : ∀ i, Rp (GLv (β.B i) x.v)}
  {ρ ρ' : Rp (GLv (Fin n) x.v)} {ψ : AddChar x.K Circle}
theorem isSmoothDualPair_of_invariant_pairing (g : ρ.Good) (g' : ρ'.Good) {B : ρ.Y →ₗ[ℂ] ρ'.Y →ₗ[ℂ] ℂ} (h0 : B ≠ 0) (inv : ∀ g y y', B (ρ.π g y) (ρ'.π g y') = B y y') :
    PD ρ.π ρ'.π B := by
  have i := sd_irr LocalHarmonicAnalysis.GelfandKazhdan.small_GL (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL _ ρ.π g.1 g.2) g.2
  have e : ∀ g y', ρ.π.dual g (B.flip y') = B.flip (ρ'.π g y') := fun g y' => LinearMap.ext fun y => by
    simpa [pi_inv', Module.Dual.transpose_apply] using (inv g (ρ.π g⁻¹ y) y').symm
  let T : ρ'.Y →ₗ[ℂ] sd ρ.π := B.flip.codRestrict _ fun y' => (smooth_iff.1 g'.1 y').mono fun g h => by rw [e, h]
  have q : EqOn ρ'.π (sub ρ.π.dual _ (sd_inv ρ.π)) ⊤ T := fun g y _ => Subtype.ext (e g y).symm
  have T0 : T ≠ 0 := fun z => h0 (LinearMap.ext₂ fun y y' => LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun z y')) y)
  refine ⟨LocalHarmonicAnalysis.GelfandKazhdan.small_GL, g.1, inv, fun y y' h => q.inj g'.2 T0 (Subtype.ext (LinearMap.ext h)), fun L h => ?_⟩
  have t : Tendsto (fun g : GLv (Fin n) x.v => g⁻¹) (nhds 1) (nhds 1) := by simpa using continuous_inv.tendsto (1 : GLv (Fin n) x.v)
  obtain ⟨y, -, hy⟩ := (q.surj i T0).ge (Submodule.mem_top (x := ⟨L, (t.eventually h).mono fun g k => LinearMap.ext k⟩))
  exact ⟨y, LinearMap.congr_fun (congrArg Subtype.val hy)⟩
theorem generic_inv₂ (h : BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π) : BernsteinZelevinskyTheory.IsGenericRepresentation ψ⁻¹ ρ.π := Red.gen_iff.1 (Ld.gen_inv' (Red.gen_iff.2 h))
theorem gelfand_kazhdan_of_generic_pair (G : GoodPsi x ψ) (g : ρ.Good) (g' : ρ'.Good) (d : IsDual ρ ρ') (a : BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π) (a' : BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ'.π) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (th ρ) ρ' := by
  obtain ⟨B, b0, inv⟩ := BernsteinZelevinskyTheory.dual_symm d
  obtain ⟨l, l0, hl⟩ := a'
  obtain ⟨l', l0', hl'⟩ := generic_inv₂ a
  obtain ⟨Q, e, S, H⟩ := LocalHarmonicAnalysis.GelfandKazhdan.exists_gelfandKazhdanData_GL (n := n) G.1 G.2
  obtain ⟨A, a0, hA⟩ := gelfandKazhdan_exists_intertwiner MeasureTheory.Measure.haar (isSmoothDualPair_of_invariant_pairing g' g b0 inv)
    (isSmoothDualPair_of_invariant_pairing g g' (B := B.flip) (fun z => b0 (LinearMap.ext₂ fun y y' => LinearMap.congr_fun₂ z y' y)) fun k y y' => inv k y' y)
    H g'.2 (l := l) hl (l' := l') (fun u hu y => by rw [hl' u hu]; simp [AddChar.inv_apply', AddChar.map_neg_eq_inv]) l0 l0' g.2
  exact repIso_of_intertwiner_ne_zero (good_reidx _ (good_dual₂ g)) g' (T := A) (fun k y _ => by have := hA k y; rw [inv_inv] at this; exact this) a0
theorem gelfand_kazhdan_generic_dual (G : GoodPsi x ψ) (g : ρ.Good) (g' : ρ'.Good) (d : IsDual ρ ρ') (a : BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π) (a' : BernsteinZelevinskyTheory.IsGenericRepresentation ψ⁻¹ ρ'.π) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (th ρ) ρ' := gelfand_kazhdan_of_generic_pair G g g' d a (inv_inv ψ ▸ generic_inv₂ a')
theorem comm (G : GoodPsi x ψ) (g : ∀ i, (σ i).Good) (g' : ∀ i, (σ' i).Good) (d : ∀ i, IsDual (σ i) (σ' i))
    (a : ∀ i, BernsteinZelevinskyTheory.IsGenericRepresentation ψ (σ i).π) (a' : ∀ i, BernsteinZelevinskyTheory.IsGenericRepresentation ψ (σ' i).π) (i : IrrFn (ParabolicInducedSpace β σ 0)) :
    Quo (ParabolicInducedSpace (rv β) (fun k => reidx (rf β k) (σ _)) 0) (parabolicProduct β σ) := by
  have i1 := BernsteinZelevinskyTheory.irr_fn.1 i
  have i2 := BernsteinZelevinskyTheory.irr_dual g g' d i1
  obtain ⟨B, inv, nd, -⟩ := BernsteinZelevinskyTheory.ind_pair g g' d
  have gi : (parabolicProduct β σ).Good := ⟨smooth_induced_rep, i1⟩
  have gi' : (parabolicProduct β σ').Good := ⟨smooth_induced_rep, i2⟩
  have e := gelfand_kazhdan_of_generic_pair G gi' gi (BernsteinZelevinskyTheory.dual_symm ⟨B, fun z => by
    obtain ⟨y, hy⟩ := @exists_ne _ i1.1 0
    exact hy (nd y (LinearMap.congr_fun z y)), inv⟩) (BernsteinZelevinskyTheory.exists_whittakerFunctional_blockInduced G.1 G.2 g' a') (BernsteinZelevinskyTheory.exists_whittakerFunctional_blockInduced G.1 G.2 g a)
  have k : ∀ j, AutomorphicRepresentationsGL.IsIsomorphicRep (du (σ' j)) (σ j) := fun j => by
    let o := (monoEquivOfFin (β.B j) rfl).toEquiv
    have n : ∀ {τ : Rp (GLv (β.B j) x.v)}, τ.Good → BernsteinZelevinskyTheory.IsGenericRepresentation ψ τ.π → BernsteinZelevinskyTheory.IsGenericRepresentation ψ (reidx o τ).π := fun g h =>
      (LinkedSegments.generic_iff_isGenericClass (good_reidx o g)).2 (LinkedSegments.class_reindex o g ▸ (LinkedSegments.generic_iff_isGenericClass g).1 h)
    have := gelfand_kazhdan_of_generic_pair G (good_reidx o (g' j)) (good_reidx o (g j)) (ZelevinskyClassification.isDual_reidx o (BernsteinZelevinskyTheory.dual_symm (d j))) (n (g' j) (a' j)) (n (g j) (a j))
    rw [th, du_reidx_comm] at this
    exact ZelevinskyClassification.tr (ZelevinskyClassification.sy (ZelevinskyClassification.reidx_reidx_iso _ o.symm _)) (ZelevinskyClassification.tr (ZelevinskyClassification.iso_reidx_of_iso _ (ZelevinskyClassification.tr (ZelevinskyClassification.sy (ZelevinskyClassification.reidx_perm_iso _ _)) this)) (ZelevinskyClassification.reidx_reidx_iso _ _ _))
  have q : Quo (ParabolicInducedSpace β σ' 0) (parabolicProduct β σ') := BernsteinZelevinskyTheory.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (T := LinearMap.id) (fun _ _ _ => rfl) (by simp)
  exact ZelevinskyClassification.quo_congr (fun j => ZelevinskyClassification.iso_reidx_of_iso _ (k _)) (quo_iso (quo_th q) e)
end LocalHarmonicAnalysis.DescendingProductExponents
end
end
