import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Leaves
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.ConnectedSets
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Equivalence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory Siegel

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ} {s s' : F} {v : F → ℂ} {r : ℝ}
  {z z' : Point F} (A : PeriodMap p F)

def thetaNull {α : Type*} (s : F) (v : F → α) (y : Fin A.genus ⊕ Fin A.genus → ℚ_[p]) : α := v (A.θ y / s)

theorem isLinearSystem_tower : IsLinearSystem A.tower A.t := A.isLinearSystem.mono A.le_tower

theorem isLinearSystem_level (n : ℕ) : IsLinearSystem (A.level n) A.t := A.isLinearSystem.mono (A.le_level n)

theorem theta_mem_chart (hs : s ∈ A.t) (y) : A.θ y / s ∈ chart A.tower A.t s :=
  mem_chart.2 ⟨div_mem (A.θ_mem_tower y) ((isLinearSystem_tower A).subset hs), (A.θ_mem s hs y).2⟩

theorem IsHomOn.isThetaNull (hs : s ∈ A.t) (h : IsHomOn ι (chart A.tower A.t s) v) :
    IsThetaNull (ι ∘ A.ψ) (thetaNull A s v) ∧ thetaNull A s v ≠ 0 := by
  obtain ⟨v', h', e⟩ := h.exists_lift (isLinearSystem_tower A) hs le_top
  constructor
  · convert A.isThetaFamily s hs h'.toRingHom using 1
    exacts [funext fun _ => (h'.1 _).symm, funext fun y => (e _ (theta_mem_chart A hs y)).symm]
  · obtain ⟨y, hy⟩ := A.subset_range hs
    refine Function.ne_iff.2 ⟨y, ?_⟩
    rw [thetaNull, hy, div_self (A.isLinearSystem.ne_zero hs), show v 1 = 1 from h.toRingHom.map_one]
    exact one_ne_zero

theorem exists_isPeriod (ι : Qbar →+* ℂ) (hs : z.InChart A.t s) : ∃ τ u, IsPeriod (ι ∘ thetaNull A s z) τ u :=
  let ⟨⟨τ, u, h⟩, h0⟩ := (isHomOn_point (ι := ι) hs.chart_le).isThetaNull A hs.1
  ⟨τ, u, .of_hasPeriod h h0⟩

theorem thetaNull_congr (hs : z.InChart A.t s) (h : Point.SameCentre A.tower A.t z z') :
    thetaNull A s z = thetaNull A s z' :=
  funext fun y => h.value_eq (isLinearSystem_tower A) (hs.mem_stalk (theta_mem_chart A hs.1 y))

def SameSheet (s : F) (v v' : F → ℂ) : Prop := SameLeaf (thetaNull A s v) (thetaNull A s v') ∧
  ((∀ s' ∈ A.t, v (s' / s) = v' (s' / s)) → ∀ f ∈ chart A.X A.t s, v f = v' f)

def IsSmallRadius (ι : Qbar →+* ℂ) (s : F) (r : ℝ) : Prop :=
  ∀ V ⊆ abovePolydisc ι A.tower A.t s 0 2, IsPreconnected V → ∀ v ∈ V,
    (∀ w ∈ V, ∀ s' ∈ A.t, ‖w (s' / s) - v (s' / s)‖ ≤ r) → ∀ w ∈ V, SameSheet A s v w

theorem eventually_isSmallRadius (H : SiegelInputs p F) (ι : Qbar →+* ℂ) (hs : s ∈ A.t) :
    ∀ᶠ r in 𝓝 0, IsSmallRadius A ι s r := by
  have := A.isLinearSystem.finite.fintype
  have := A.isLinearSystem.nonempty.to_subtype
  have ht := isLinearSystem_tower A
  refine (eventually_of_small_image (isCompact_abovePolydisc (ι := ι) (c := 0) (r := 2) ht hs)
    (π := fun v (s' : A.t) => v (s' / s)) (by fun_prop) (fun y _ V hV hc => ?_)
    (P := fun V => ∀ v ∈ V, ∀ w ∈ V, SameSheet A s v w) fun y hy => ?_).mono fun r h V hV hc v hv hr =>
      h v (hV hv) V hV hc hv (fun w hw => dist_pi_le_iff'.2 fun s' => (dist_eq_norm _ _).trans_le (hr w hw s' s'.2)) v hv
  · exact subsingleton_of_isPreconnected ht hs (fun v hv => (hV hv).1) hc fun v hv w hw s' hs' =>
      congrFun (Eq.trans (hV hv).2 (Eq.symm (hV hw).2)) ⟨s', hs'⟩
  obtain ⟨U, hU, hleaf⟩ := (hy.1.isThetaNull A hs).elim (exists_nhds_sameLeaf (H.uniqueness _) (H.continuity _))
  have := (Subalgebra.fg_iff_finiteType _).1 (chart_fg A.isLinearSystem hs A.fg)
  obtain ⟨S, h1, hS⟩ := exists_diagonal_function (A.unramified s hs)
  have le := chart_mono (t := A.t) (s := s) A.le_tower
  replace h1 := congrArg (hy.1.mono le).toRingHom h1
  simp only [map_sum, map_mul, map_one] at h1
  obtain ⟨O, hO, hyO, hne⟩ := exists_nhds_square (x := y) ((isOpen_ne_fun
    (f := fun v : (F → ℂ) × (F → ℂ) => ∑ x ∈ S, v.1 x.1 * v.2 x.2) (by fun_prop) continuous_const).mem_nhds
      (ne_zero_of_eq_one h1))
  have hθ : Continuous (thetaNull A s (α := ℂ)) := continuous_pi fun _ => continuous_apply _
  refine ⟨_, inter_mem (hθ.continuousAt.preimage_mem_nhds hU) (hO.mem_nhds hyO), fun V hV hVU hc v hv w hw =>
    ⟨hleaf _ (image_subset_iff.2 fun _ h => (hVU h).1) (hc.image _ hθ.continuousOn)
      (forall_mem_image.2 fun _ h => ((hV h).1.isThetaNull A hs).1) _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩, fun e f hf => ?_⟩⟩
  refine RingHom.congr_fun (hS ((hV hv).1.mono le).toRingHom ((hV hw).1.mono le).toRingHom
    (fun c => ((hV hv).1.1 c).trans ((hV hw).1.1 c).symm) (fun g hg => ?_)
    (hne (mk_mem_prod (hVU hv).2 (hVU hw).2))) ⟨f, hf⟩
  have := e _ hg
  rwa [mul_div_cancel_right₀ _ (ht.ne_zero hs)] at this

def translate (z : Point F) (σ : F ≃ₐ[A.X] F) : Point F := z.map σ.symm.toRingEquiv

theorem translate_apply (σ : F ≃ₐ[A.X] F) (f : F) : translate A z σ f = z (σ f) := by
  rw [translate, Point.value_map, constants_algEquiv]
  rfl

theorem sameCentre_translate (z : Point F) (σ : F ≃ₐ[A.X] F) : Point.SameCentre A.X A.t z (translate A z σ) :=
  Point.sameCentre_map A.isLinearSystem _ z

theorem inChart_translate (hs : z.InChart A.t s) (σ : F ≃ₐ[A.X] F) : (translate A z σ).InChart A.t s :=
  (sameCentre_translate A z σ).inChart A.isLinearSystem hs

theorem exists_translate (h : Point.SameCentre A.X A.t z z') : ∃ σ, Point.SameCentre A.tower A.t z' (translate A z σ) :=
  let ⟨σ, h⟩ := h.exists_map A.isLinearSystem
  ⟨σ.symm, h.symm.mono le_top⟩

theorem thetaNull_translate (hs : s ∈ A.t) (σ : F ≃ₐ[A.X] F) :
    thetaNull A s (translate A z σ) = thetaNull A s z ∘ act (A.ρ σ) := funext fun y => by
  rw [thetaNull, translate_apply, map_div₀, A.map_θ, show σ s = s from σ.commutes ⟨s, A.isLinearSystem.subset hs⟩]
  rfl

theorem sameCentre_of_fixes {K : IntermediateField Qbar F} {σ σ' : F ≃ₐ[A.X] F} (h : ∀ f ∈ K, (σ⁻¹ * σ') f = f)
    (z : Point F) : Point.SameCentre K A.t (translate A z σ') (translate A z σ) := by
  obtain ⟨s, hs⟩ := A.isLinearSystem.exists_inChart z
  exact ⟨s, inChart_translate A hs _, inChart_translate A hs _, fun f hf => by
    rw [translate_apply, translate_apply, show σ' f = σ f from σ.symm_apply_eq.1 (h f hf.1)]⟩

variable (T : Tower p F)

theorem apply_section (σ : F ≃ₐ[T.X₀] F) (hs : s ∈ T.t) : σ s = s := σ.commutes ⟨s, T.subset₀ hs⟩

theorem apply_mem_chart {K : IntermediateField Qbar F} (hK : T.IsStable K) (hs : s ∈ T.t) (σ : F ≃ₐ[T.X₀] F) {f : F}
    (hf : f ∈ chart K T.t s) : σ f ∈ chart K T.t s :=
  map_mem_chart (σ := σ.toRingEquiv) T.isLinearSystem.finite (fun _ => apply_section T σ) hs hf ((hK.map_mem σ f).2 hf.1)

theorem SameLeaf.of_comp (hs : s ∈ T.t) (σ : F ≃ₐ[T.X₀] F) {v w : F → ℂ}
    (h : SameLeaf (thetaNull T.1 s (v ∘ σ)) (thetaNull T.1 s (w ∘ σ))) : SameLeaf (thetaNull T.1 s v) (thetaNull T.1 s w) := by
  obtain ⟨ρ, -, hρ⟩ := T.map_θ₀
  convert h.comp_act ((Group.isUnit σ⁻¹).map ρ) using 1 <;> ext y <;> simp [thetaNull, ← hρ, apply_section T σ hs]

theorem IsSmallRadius.of_comp (H : SiegelInputs p F) (hs : s ∈ T.t) (σ : F ≃ₐ[T.X₀] F)
    (h : IsSmallRadius T.1 (ι.comp (constants σ.toRingEquiv)) s r) : IsSmallRadius T.1 ι s r := by
  intro V hV hc v hv hr w hw
  have mem := @apply_mem_chart _ _ _ _ _ _ T _ (T.isStable_tower (H.uniqueness _)) hs
  have fix (v : F → ℂ) s' (hs' : s' ∈ T.t) : (v ∘ σ) (s' / s) = v (s' / s) := by
    simp [apply_section T σ hs, apply_section T σ hs']
  have hB : (· ∘ σ) '' V ⊆ abovePolydisc (ι.comp (constants σ.toRingEquiv)) T.tower T.t s 0 2 := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hV hv
    exact ⟨⟨fun c => (congrArg v (apply_algebraMap σ.toRingEquiv c)).trans (h1.1 _),
      fun f hf g hg => by simpa using h1.2 _ (mem σ hf) _ (mem σ hg),
      fun f hf g hg => by simpa using h1.3 _ (mem σ hf) _ (mem σ hg)⟩,
      fun f hf => h2 _ fun h => hf (by simpa using mem σ.symm h), fun s' hs' => by simpa only [fix v s' hs'] using h3 s' hs'⟩
  obtain ⟨h1, h2⟩ := h _ hB (hc.image _ (Pi.continuous_precomp _).continuousOn) (v ∘ σ) ⟨v, hv, rfl⟩
    (forall_mem_image.2 fun w hw s' hs' => by simpa only [fix _ s' hs'] using hr w hw s' hs') (w ∘ σ) ⟨w, hw, rfl⟩
  refine ⟨h1.of_comp T hs σ, fun e f hf => ?_⟩
  simpa using h2 (fun s' hs' => by simpa only [fix _ s' hs'] using e s' hs') _
    (apply_mem_chart T T.isStable_base hs σ.symm hf)

theorem exists_finite_embeddings : ∃ E : Set (Qbar →+* ℂ), E.Finite ∧
    ∀ ι : Qbar →+* ℂ, ∃ σ : F ≃ₐ[T.X₀] F, ι.comp (constants σ.toRingEquiv) ∈ E := by
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨S, hS⟩ := T.exists_decomposition (Classical.arbitrary _)
  have : (range fun (ι : Qbar →+* ℂ) (c : S) => ι c).Finite :=
    (Finite.pi' fun c : S => (minpoly ℚ c.1).rootSet_finite ℂ).subset <| range_subset_iff.2 fun ι c =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), minpoly.aeval_algHom ℚ ι.toRatAlgHom _⟩
  have := this.to_subtype
  refine ⟨_, finite_range (rangeSplitting fun (ι : Qbar →+* ℂ) (c : S) => ι c), fun ι => ?_⟩
  have e := apply_rangeSplitting (fun (ι : Qbar →+* ℂ) (c : S) => ι c) ⟨_, ι, rfl⟩
  obtain ⟨τ, hτ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) ι
    (rangeSplitting (fun (ι : Qbar →+* ℂ) (c : S) => ι c) ⟨_, ι, rfl⟩) (Subsingleton.elim _ _)
  obtain ⟨σ, hσ, -⟩ := hS τ.symm fun c hc => ι.injective ((RingHom.congr_fun hτ c).trans (congrFun e ⟨c, hc⟩))
  exact ⟨σ, _, hσ ▸ hτ.symm⟩

theorem exists_radius (H : SiegelInputs p F) : ∃ r > 0, ∀ (ι : Qbar →+* ℂ) s (z z' : Point F),
    (∀ n, NearIn ι (T.level n) T.t s r z z') → SameSheet T.1 s (ι ∘ z) (ι ∘ z') := by
  obtain ⟨E, hE, hι⟩ := exists_finite_embeddings T
  obtain ⟨r, hr, h1, h⟩ := ((eventually_le_nhds one_pos).and (hE.eventually_all.2 fun ι _ =>
    T.isLinearSystem.finite.eventually_all.2 fun s => eventually_isSmallRadius T.1 H ι)).exists_gt
  refine ⟨r, hr, fun ι s z z' hn => ?_⟩
  obtain ⟨⟨hs, -⟩, -, hb, V, hV, hc, hz, hz'⟩ :=
    NearIn.of_levels T.level_mono (fun _ => T.mem_tower) (isLinearSystem_level T.1) hn
  obtain ⟨σ, hσ⟩ := hι ι
  have e (v : F → ℂ) s' (hs' : s' ∈ T.t) := onLevel_apply (v := v) (div_mem_chart (isLinearSystem_tower T.1) hs hs')
  have eθ (v : F → ℂ) : thetaNull T.1 s (onLevel T.tower T.t s v) = thetaNull T.1 s v :=
    funext fun y => onLevel_apply (theta_mem_chart T.1 hs y)
  obtain ⟨h2, h3⟩ := (h _ hσ s hs).of_comp T H hs σ V (fun v hv => ⟨(hV hv).1, (hV hv).2.1, fun s' hs' => by
      rw [Pi.zero_apply, sub_zero]
      linarith [(hV hv).2.2 s' hs', hb s' hs', norm_le_norm_sub_add (v (s' / s)) (ι (z (s' / s)))]⟩)
    hc _ hz (fun w hw s' hs' => by rw [e _ s' hs']; exact (hV hw).2.2 s' hs') _ hz'
  rw [eθ, eθ] at h2
  refine ⟨h2, fun he f hf => ?_⟩
  have := h3 (fun s' hs' => by rw [e _ s' hs', e _ s' hs']; exact he s' hs') f hf
  rwa [onLevel_apply (chart_mono T.le_tower hf), onLevel_apply (chart_mono T.le_tower hf)] at this

def complexEmbedding (w : Place) : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom.comp w.2

theorem abs_eq_place {w : Place} (h : w.1 = none) : w.abs = NumberField.place (complexEmbedding w) := by
  rw [Place.abs, h]
  rfl

theorem ae_not_sameLeaf (H : SiegelInputs p F) (h : ¬ Point.Equivalent T.X₀ T.tower T.t z z')
    (hs : z.InChart T.t s) (hs' : z'.InChart T.t s) :
    ∀ᵐ w : Place, ¬ SameLeaf (complexEmbedding w ∘ thetaNull T.1 s z) (complexEmbedding w ∘ thetaNull T.1 s z') := by
  refine T.ae_not (T.isStable_tower (H.uniqueness _)) h
    (fun w z z' => SameLeaf (complexEmbedding w ∘ thetaNull T.1 s z) (complexEmbedding w ∘ thetaNull T.1 s z'))
    finite_empty (empty_subset _) (fun σ _ w h => ?_) fun w => ?_
  · have e (z : Point F) : (complexEmbedding w ∘ z.map σ.toRingEquiv) ∘ σ =
        complexEmbedding (w.comp (constants σ.toRingEquiv)) ∘ z :=
      funext fun f => congrArg (complexEmbedding w) (z.value_map_apply σ.toRingEquiv f)
    exact SameLeaf.of_comp T hs.1 σ (v := complexEmbedding w ∘ z.map σ.toRingEquiv)
      (w := complexEmbedding w ∘ z'.map σ.toRingEquiv) (by rw [e, e]; exact h)
  obtain ⟨_, _, h1⟩ := exists_isPeriod T.1 (complexEmbedding w) hs
  obtain ⟨_, _, h2⟩ := exists_isPeriod T.1 (complexEmbedding w) hs'
  refine ⟨_, (countable_sameLeaf (H.uniqueness _) h1 h2).image fun a => translate T.1 z (Function.invFun T.ρ a),
    fun x x' hx hx' hl => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_translate T.1 hx
  rw [thetaNull_congr T.1 (hx.inChart T.isLinearSystem hs) hσ, thetaNull_translate T.1 hs.1,
    ← thetaNull_congr T.1 hs' (hx'.mono le_top)] at hl
  refine ⟨_, ⟨T.ρ σ, ⟨(Group.isUnit σ).map _, hl⟩, rfl⟩, hσ.trans (isLinearSystem_tower T.1)
    (sameCentre_of_fixes T.1 (fun f hf => T.mem_tower_iff_fixed.1 hf _ ?_) z).symm⟩
  rw [map_mul, Function.invFun_eq (f := T.ρ) ⟨σ, rfl⟩, ← map_mul, inv_mul_cancel, map_one]

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
