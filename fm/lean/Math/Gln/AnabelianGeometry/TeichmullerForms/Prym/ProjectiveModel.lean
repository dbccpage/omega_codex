import Gln.AnabelianGeometry.TeichmullerForms.Prym.Immersion
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.LocalModels
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Fields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Transfer

variable {g : ℕ} {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N : OpenNormalSubgroup P}

scoped instance localModelAlgebra (M : 𝒳.LocalModel N) : Algebra M.A 𝒳.K := M.embed.toRingHom.toAlgebra

scoped instance localModelTower (M : 𝒳.LocalModel N) : IsScalarTower Qbar M.A 𝒳.K := .of_algHom M.embed

scoped instance localModelFaithful (M : 𝒳.LocalModel N) : FaithfulSMul M.A 𝒳.K :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 M.injective

theorem Immersion.isTranscendenceBasis_of_etale {R : Type} [CommRing R] [Nontrivial R] [Algebra Qbar R]
    (η : R →ₐ[Qbar] 𝒳.K) (hη : Function.Injective η) {y : Fin (3 * g - 3) → R}
    (hy : (MvPolynomial.aeval (R := Qbar) y).toRingHom.Etale) : IsTranscendenceBasis Qbar (η ∘ y) :=
  ((algebraicIndependent_of_etale hy).map' hη).isTranscendenceBasis_of_trdeg_le_of_finite
    (by rw [𝒳.isGeneric.trdeg, Cardinal.mk_fin])

theorem isAlgebraic_localModel (_hg : 2 ≤ g) (M : 𝒳.LocalModel N) : Algebra.IsAlgebraic M.A 𝒳.K := by
  have h := (Immersion.isTranscendenceBasis_of_etale M.embed M.injective M.etale).isAlgebraic
  exact ⟨fun f => .of_ringHom_of_comp_eq M.embed.rangeRestrict (RingHom.id 𝒳.K)
    ((h.1 f).tower_top_of_subalgebra_le (B := M.embed.range) (Algebra.adjoin_le (Set.range_comp_subset_range _ _)))
    M.embed.rangeRestrict_surjective Function.injective_id rfl⟩

variable (N) in
structure IsImmersive (T t₀ : Set 𝒳.F) : Prop where
  finite : t₀.Finite
  subset : t₀ ⊆ T
  one_mem : 1 ∈ T
  regular : ∀ (M : 𝒳.LocalModel N) w u, M.HasCentre w u → ∃ s ∈ t₀, s ≠ 0 ∧
    (∀ f ∈ T, 𝒳.val (f / s) ∈ henselization M.A w.ring) ∧
    (u = M.centre → ∀ (D : Derivation Qbar 𝒳.K 𝒳.K) (c : Fin (3 * g - 3) → Qbar),
      (∀ i, D (M.embed (M.coordinate i)) = algebraMap Qbar _ (c i)) →
      (∀ f ∈ T, w (D (𝒳.val (f / s))) = 0) → c = 0)

namespace Immersion

variable {T t₀ t : Set 𝒳.F} {w : Point 𝒳.K} {f s s₁ : 𝒳.F} {D : Derivation Qbar 𝒳.K 𝒳.K} {M : 𝒳.LocalModel N}

theorem val_div_eq (h : s₁ ≠ 0) : 𝒳.val (f / s) = 𝒳.val (f / s₁) / 𝒳.val (s / s₁) := by
  rw [← map_div₀, div_div_div_cancel_right₀ h]

theorem IsStationary.rescale (hf : IsStationary w D (𝒳.val (f / s₁))) (hs : IsStationary w D (𝒳.val (s / s₁)))
    (h₀ : s₁ ≠ 0) (h : 𝒳.val (s₁ / s) ∈ w.ring) : IsStationary w D (𝒳.val (f / s)) := by
  rw [val_div_eq h₀]
  exact hf.div hs (by rwa [← map_inv₀, inv_div])

structure GeneratesAt (T t : Set 𝒳.F) (w : Point 𝒳.K) (s : 𝒳.F) : Prop where
  mem : s ∈ T
  ne_zero : s ≠ 0
  regular : ∀ f ∈ T, 𝒳.val (f / s) ∈ w.ring
  stationary : ∀ D, (∀ f ∈ t, IsStationary w D (𝒳.val (f / s))) → ∀ f ∈ T, IsStationary w D (𝒳.val (f / s))

variable (h : IsImmersive N T t₀)
include h

theorem mem_henselization (hA : ∀ a, M.embed a ∈ w.ring) (hs : s ∈ T) (hw : ∀ f ∈ t₀, 𝒳.val (f / s) ∈ w.ring)
    (hf : f ∈ T) : 𝒳.val (f / s) ∈ henselization M.A w.ring := by
  have := isIntegrallyClosed_of_smooth Qbar M.A
  have := Algebra.FiniteType.isNoetherianRing Qbar M.A
  obtain ⟨s₁, hs₁, h₀, hT, -⟩ := h.regular M w ((w.eval _ le_rfl).comp (M.embed.codRestrict w.subalgebra hA))
    fun a => ⟨hA a, rfl⟩
  rw [val_div_eq h₀]
  exact Henselization.div_mem (hT f hf) (hT s hs) (by rw [← map_inv₀, inv_div]; exact hw s₁ hs₁)

theorem exists_neighbourhood (hM : M.HasCentre w M.centre) (hs : GeneratesAt T t w s) (ht : t ⊆ T) {t₁ : Set 𝒳.F}
    (hfin : t₁.Finite) (ht₁ : t₁ ⊆ t) :
    ∃ R : Subalgebra M.A 𝒳.K, Algebra.Etale M.A R ∧ (∀ f ∈ t₁, 𝒳.val (f / s) ∈ R) ∧ (∀ r ∈ R, r ∈ w.ring) ∧
      ∃ y : Fin (3 * g - 3) → R, (∀ i, ∃ f ∈ t, 𝒳.val (f / s) = y i) ∧
        (MvPolynomial.aeval (R := Qbar) y).toRingHom.Etale := by
  obtain ⟨C, hC⟩ := exists_coordinates (isTranscendenceBasis_of_etale M.embed M.injective M.etale)
  obtain ⟨s₁, hs₁, -, hT, hc⟩ := h.regular M w _ hM
  have hA a := (hM a).1
  obtain ⟨R, hR, hsub, H⟩ := exists_etale_coordinates (w := w) M.etale (congrFun hC.symm) hA
    (E := (fun f => 𝒳.val (f / s)) '' t)
    (Set.image_subset_iff.2 fun f hf => mem_henselization h hA hs.mem (fun f hf => hs.regular f (h.subset hf)) (ht hf))
    (hfin.image _) (Set.image_mono ht₁) fun D c hD hE => hc rfl D c hD fun f hf => by
      have H := hs.stationary D (Set.forall_mem_image.1 hE)
      have := ((H f hf).rescale (H s₁ (h.subset hs₁)) hs.ne_zero (mem_of_mem_henselization (hT s hs.mem))).2
      exact (w.value_eq_zero_iff (w.ring.nonunits_subset this)).2 this
  exact ⟨R, hR, fun f hf => hsub ⟨f, hf, rfl⟩, H⟩

theorem exists_generatesAt_near (hg : 2 ≤ g) (w : Point 𝒳.K) : ∃ (u : Set 𝒳.K) (t : Set 𝒳.F) (s : 𝒳.F),
    u.Finite ∧ u ⊆ w.ring ∧ t.Finite ∧ t ⊆ T ∧ s ∈ t ∧ ∀ w' : Point 𝒳.K, u ⊆ w'.ring → GeneratesAt T t w' s := by
  obtain ⟨M, hM⟩ := 𝒳.exists_localModel N w hg
  obtain ⟨s, hs, h₀, hT, -⟩ := h.regular M w _ hM
  obtain ⟨R, _, ht₀, hR, y, hyT, hy⟩ := exists_neighbourhood h hM
    ⟨h.subset hs, h₀, fun f hf => mem_of_mem_henselization (hT f hf), fun _ => id⟩ le_rfl h.finite h.subset
  choose e heT he using hyT
  have : Algebra.FiniteType Qbar R := .trans (S := M.A) inferInstance inferInstance
  obtain ⟨u, hu⟩ := (Subalgebra.fg_iff_finiteType (R.restrictScalars Qbar)).2 this
  refine ⟨u, insert s (Set.range e), s, u.finite_toSet, fun r hr => hR r (hu.le (Algebra.subset_adjoin hr)),
    Set.toFinite _, Set.insert_subset (h.subset hs) (Set.range_subset_iff.2 heT), .inl rfl, fun w' hw' => ?_⟩
  have hR' : ∀ r ∈ R, r ∈ w'.ring := fun r hr => Algebra.adjoin_le (S := w'.subalgebra) hw' (hu.ge hr)
  have hT' (f) (hf : f ∈ T) := mem_henselization (M := M) h (fun a => hR' _ (R.algebraMap_mem a)) (h.subset hs)
    (fun f hf => hR' _ (ht₀ f hf)) hf
  refine ⟨h.subset hs, h₀, fun f hf => mem_of_mem_henselization (hT' f hf), fun D hD f hf => ?_⟩
  exact isStationary_of_mem_henselization M.etale (fun _ =>
    isStationary_of_etale hR' hy (fun i => he i ▸ hD _ (.inr ⟨i, rfl⟩)) (R.algebraMap_mem _)) (hT' f hf)

theorem exists_generatesAt (hg : 2 ≤ g) {S : Set 𝒳.F} (hS : S.Finite) (hST : S ⊆ T) :
    ∃ t ⊆ T, t.Finite ∧ 0 ∉ t ∧ (∀ f ∈ S, f ≠ 0 → f ∈ t) ∧
      ∀ (w : Point 𝒳.K) s, (w.comap 𝒳.val).InChart t s → GeneratesAt T t w s := by
  choose u t s₁ hu huw hfin htT hs₁ H using exists_generatesAt_near h hg
  obtain ⟨I, hI⟩ := Point.exists_finite_cover Set.finite_empty hu fun w _ => ⟨w, huw w⟩
  have hT : (S ∪ ⋃ i ∈ I, t i) \ {0} ⊆ T := fun _ hf =>
    Set.union_subset hST (Set.iUnion₂_subset fun i _ => htT i) hf.1
  refine ⟨_, hT, (hS.union (I.finite_toSet.biUnion fun i _ => hfin i)).subset fun _ hf => hf.1, fun h => h.2 rfl,
    fun f hf h₀ => ⟨.inl hf, h₀⟩, fun w s hs => ?_⟩
  obtain ⟨i, hi, hw⟩ := hI w.ring w.algebraMap_mem (Set.empty_subset _)
  replace H := H i w hw
  have hm {f} (hf : f ∈ t i) (h₀ : f ≠ 0) : f ∈ (S ∪ ⋃ i ∈ I, t i) \ {0} := ⟨.inr (Set.mem_biUnion hi hf), h₀⟩
  have h₁ := hm (hs₁ i) H.ne_zero
  refine ⟨hT hs.1, hs.1.2, fun f hf => ?_, fun D hD f hf => ?_⟩
  · rw [← div_mul_div_cancel₀ H.ne_zero, map_mul]
    exact mul_mem (H.regular f hf) (hs.2 _ h₁)
  · have := H.stationary D fun f hf => by
      obtain rfl | h₀ := eq_or_ne f 0
      · simp [IsStationary]
      · exact (hD f (hm hf h₀)).rescale (hD _ h₁) hs.1.2 (H.regular s (hT hs.1))
    exact (this f hf).rescale (this s (hT hs.1)) H.ne_zero (hs.2 _ h₁)

omit h in
theorem mem_adjoin_div (h₁ : 1 ∈ t) (h₀ : s ≠ 0) (hf : f ∈ t) : f ∈ IntermediateField.adjoin Qbar ((· / s) '' t) := by
  rw [← div_one f, ← div_div_div_cancel_right₀ h₀]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨f, hf, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨1, h₁, rfl⟩)

theorem exists_etale_chart (hM : M.HasCentre w M.centre) (hs : GeneratesAt T t w s) (hst : s ∈ t) (htT : t ⊆ T)
    (h₁ : 1 ∈ t) {X : IntermediateField Qbar 𝒳.F} (hX : X ≤ 𝒳.levelField N ⊔ .adjoin Qbar t) (hfg : X.FG)
    (ht : IsLinearSystem X t) :
    ∃ (R : Subalgebra Qbar 𝒳.K) (ψ : M.A →ₐ[Qbar] R) (φ : chart X t s →ₐ[Qbar] R)
      (y : Fin (3 * g - 3) → {f : chart X t s | f.1 * s ∈ t}),
      (MvPolynomial.aeval (R := Qbar) fun i => φ (y i)).toRingHom.Etale ∧ (∀ r ∈ R, r ∈ w.ring) ∧
      (∀ a, ψ a = M.embed a) ∧ (∀ f, φ f = 𝒳.val f) ∧ ψ.toRingHom.Etale ∧ φ.toRingHom.Etale := by
  obtain ⟨R, _, htR, hR, y, hyt, hy⟩ := exists_neighbourhood h hM hs htT ht.finite le_rfl
  choose e het he using hyt
  have := Algebra.Smooth.comp Qbar M.A R
  let L := IntermediateField.adjoin Qbar (R : Set 𝒳.K)
  have hL : X ≤ L.comap 𝒳.val := hX.trans <| sup_le
    (fun f hf => IntermediateField.adjoin.mono Qbar _ (R : Set 𝒳.K) (Set.range_subset_iff.2 R.algebraMap_mem)
      (𝒳.moduliField_le N M.chart.isStable.pos _ M.embed M.presentation hf))
    (IntermediateField.adjoin_le_iff.2 fun f hf => (IntermediateField.adjoin_le_iff (T := L.comap 𝒳.val)).2
      (Set.image_subset_iff.2 fun f hf => IntermediateField.subset_adjoin Qbar (R : Set 𝒳.K) (htR f hf))
      (mem_adjoin_div h₁ hs.ne_zero hf))
  have hle : Algebra.adjoin Qbar ((· / s) '' t) ≤ (R.restrictScalars Qbar).comap 𝒳.val :=
    Algebra.adjoin_le (Set.image_subset_iff.2 htR)
  have hC (f : chart X t s) : 𝒳.val f ∈ R.restrictScalars Qbar :=
    (isIntegrallyClosed_subalgebra_iff (R.restrictScalars Qbar)).1 (isIntegrallyClosed_of_smooth Qbar R) _
      (hL (mem_chart.1 f.2).1) ((mem_chart.1 f.2).2.map_of_comp_eq
        ((𝒳.val.comp (Subalgebra.val _)).codRestrict (R.restrictScalars Qbar) fun a => hle a.2).toRingHom
        𝒳.val.toRingHom rfl)
  let φ : chart X t s →ₐ[Qbar] R := (𝒳.val.comp (chart X t s).val).codRestrict (R.restrictScalars Qbar) hC
  let x (i) : chart X t s := ⟨_, div_mem_chart ht hst (het i)⟩
  rw [show y = fun i => φ (x i) from funext fun i => Subtype.ext (he i).symm] at hy
  refine ⟨R.restrictScalars Qbar, IsScalarTower.toAlgHom Qbar M.A R, φ,
    fun i => ⟨x i, by simpa [x, hs.ne_zero] using het i⟩, hy, hR, fun _ => rfl, fun _ => rfl,
    (RingHom.etale_algebraMap (R := M.A) (S := R)).2 ‹_›, ?_⟩
  have := isIntegrallyClosed_chart X t s
  have := isNoetherianRing_of_fg (chart_fg ht hst hfg)
  exact etale_of_coordinates φ (fun a b hab => Subtype.ext (𝒳.val.injective (congrArg R.val hab))) hy

end Immersion

theorem IsImmersive.exists_isCompactLevel (hg : 2 ≤ g) {T t₀ : Set 𝒳.F} (h : IsImmersive N T t₀) (S : Set 𝒳.F)
    (hS : S.Finite) (hST : S ⊆ T) : ∃ (X : IntermediateField Qbar 𝒳.F) (t : Set 𝒳.F), t ⊆ T ∧ S ⊆ X ∧
      𝒳.IsCompactLevel N X t ∧ Algebra.IsAlgebraic (IntermediateField.adjoin Qbar t) 𝒳.F ∧
      ∀ s ∈ t, (∀ f ∈ T, f / s ∈ chart ⊤ t s) ∧ Algebra.Smooth Qbar (chart X t s) ∧
        Submodule.span (chart X t s) (KaehlerDifferential.D Qbar (chart X t s) '' {f | f.1 * s ∈ t}) = ⊤ := by
  obtain ⟨t, htT, hfin, h₀, hSt, H⟩ := Immersion.exists_generatesAt h hg (hS.insert 1) (Set.insert_subset h.one_mem hST)
  have h₁ := hSt 1 (.inl rfl) one_ne_zero
  obtain ⟨X, hX⟩ : ∃ X, X = 𝒳.levelField N ⊔ .adjoin Qbar t := ⟨_, rfl⟩
  have hfg : X.FG := hX ▸ IntermediateField.fg_sup (𝒳.fg_levelField N hg) (IntermediateField.fg_adjoin_of_finite hfin)
  have ht : IsLinearSystem X t := ⟨hfin, ⟨1, h₁⟩, h₀, IntermediateField.adjoin_le_iff.1 (le_sup_right.trans hX.ge)⟩
  have key {M : 𝒳.LocalModel N} {w s} (hM : M.HasCentre w M.centre) (hs : (w.comap 𝒳.val).InChart t s) :=
    Immersion.exists_etale_chart h hM (H w s hs) hs.1 htT h₁ hX.le hfg ht
  refine ⟨X, t, htT, fun f hf => ?_, ⟨le_sup_left.trans hX.ge, hfg, ht, h₁, fun M w hM => ?_⟩, ?_,
    fun s hs => ⟨fun f hf => ?_, ?_⟩⟩
  · obtain rfl | h₀ := eq_or_ne f 0
    exacts [X.zero_mem, ht.subset (hSt f (.inr hf) h₀)]
  · obtain ⟨s, hs⟩ := ht.exists_inChart (w.comap 𝒳.val)
    obtain ⟨R, ψ, φ, _, -, hR⟩ := key hM hs
    exact ⟨s, hs.1, R, ψ, φ, hR⟩
  · obtain ⟨w⟩ : Nonempty (Point 𝒳.K) := inferInstance
    obtain ⟨M, hM⟩ := 𝒳.exists_localModel N w hg
    obtain ⟨s, hs⟩ := ht.exists_inChart (w.comap 𝒳.val)
    obtain ⟨R, -, -, -, y, hyt, hy⟩ := Immersion.exists_neighbourhood h hM (H w s hs) htT hfin le_rfl
    choose e het he using hyt
    have hb := Immersion.isTranscendenceBasis_of_etale (R.val.restrictScalars Qbar) Subtype.val_injective hy
    rw [show R.val.restrictScalars Qbar ∘ y = 𝒳.val ∘ fun i => e i / s from (funext he).symm] at hb
    refine ⟨fun f => ((hb.of_comp 𝒳.val 𝒳.val.injective).isAlgebraic.1 f).tower_top_of_subalgebra_le
      (B := (IntermediateField.adjoin Qbar t).toSubalgebra) (Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_))⟩
    exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin Qbar t (het i))
      (IntermediateField.subset_adjoin Qbar t hs.1)
  · refine (mem_chart_iff hfin hs).2 ⟨trivial, fun z hz => ?_⟩
    obtain ⟨w, rfl⟩ := Point.comap_surjective 𝒳.val z
    exact (H w s hz).regular f hf
  · have := (Subalgebra.fg_iff_finiteType _).1 (chart_fg ht hs hfg)
    refine Immersion.smooth_and_span_eq_top (K := 𝒳.K) (d := 3 * g - 3) fun p hp => ?_
    obtain ⟨z, hz, hp⟩ := exists_point_of_ne_top ht hs hp
    obtain ⟨w, rfl⟩ := Point.comap_surjective 𝒳.val z
    obtain ⟨M, hM⟩ := 𝒳.exists_localModel N w hg
    obtain ⟨R, _, φ, y, hy, hR, -, hφ, -, he⟩ := key hM hz
    exact ⟨R, φ, RingHom.ker (w.eval R hR), y, RingHom.ker_isPrime _,
      fun f hf => (congrArg w (hφ f)).trans ((w.value_comap _ _).symm.trans (hp f hf)), he, hy⟩

end MainClauses.AnabelianReciprocity.Forms.Prym
