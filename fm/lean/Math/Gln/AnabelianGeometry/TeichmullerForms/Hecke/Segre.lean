import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Charts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Product
open Transfer
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X K : IntermediateField Qbar F} {t t' : Set F} {s s' : F}
  {z : Point F}

theorem inChart_left (ht' : IsLinearSystem X t') (hs : s ∈ t) (hs' : s' ∈ t') (h : z.InChart (t * t') (s * s')) :
    z.InChart t s :=
  ⟨hs, fun a ha => mul_div_mul_right a s (ht'.ne_zero hs') ▸ h.2 _ (Set.mul_mem_mul ha hs')⟩

theorem inChart_right (ht : IsLinearSystem X t) (hs : s ∈ t) (hs' : s' ∈ t') (h : z.InChart (t * t') (s * s')) :
    z.InChart t' s' :=
  inChart_left ht hs' hs (by rwa [mul_comm t', mul_comm s'])

section
variable (ht : IsLinearSystem X t) (ht' : IsLinearSystem X t')
include ht ht'

theorem chart_left_le (hs : s ∈ t) (hs' : s' ∈ t') : chart K t s ≤ chart K (t * t') (s * s') := fun _ hf =>
  (mem_chart_iff (ht.mul ht').finite (Set.mul_mem_mul hs hs')).2
    ⟨hf.1, fun _ hz => (inChart_left ht' hs hs' hz).chart_le hf⟩

theorem chart_right_le (hs : s ∈ t) (hs' : s' ∈ t') : chart K t' s' ≤ chart K (t * t') (s * s') := by
  rw [mul_comm t, mul_comm s]
  exact chart_left_le ht' ht hs' hs

theorem stalk_left_subset (z : Point F) : z.stalk K t ⊆ z.stalk K (t * t') := by
  rintro f ⟨s, hs, b, hb, h₀, hf⟩
  obtain ⟨s', hs'⟩ := ht'.exists_inChart z
  exact ⟨_, hs.mul hs', b, chart_left_le ht ht' hs.1 hs'.1 hb, h₀, chart_left_le ht ht' hs.1 hs'.1 hf⟩

theorem stalk_right_subset (z : Point F) : z.stalk K t' ⊆ z.stalk K (t * t') :=
  mul_comm t' t ▸ stalk_left_subset ht' ht z

theorem stalk_mul (h : z.stalk X t ⊆ z.stalk X t') : z.stalk X (t * t') = z.stalk X t' := by
  refine subset_antisymm (fun f hf => ?_) (stalk_right_subset ht ht' z)
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨s', hs'⟩ := ht'.exists_inChart z
  have hle : ∀ f ∈ chart X (t * t') (s * s'), f ∈ z.stalk X t' := fun f hf =>
    (Point.mem_stalk_iff_forall ht').2 ⟨hf.1, fun z' hz => (Point.InChart.mul
      ⟨hs.1, fun _ ha => (Point.sameCentre_iff_stalk_subset ht').1 hz (h (hs.mem_stalk (div_mem_chart ht hs.1 ha)))⟩
      (hz.inChart ht' hs')).chart_le hf⟩
  obtain ⟨b, hb, h₀, hbf⟩ := ((hs.mul hs').mem_stalk_iff (ht.mul ht')).1 hf
  simpa [z.ne_zero_of_value_ne_zero h₀] using
    (z.localRing ht').mul_mem (Point.inv_mem_stalk (hle b hb) h₀) (hle _ hbf)

theorem derivation_mem (h : ∀ z : Point F, z.stalk X t ⊆ z.stalk X t') (hs : s ∈ t) (hs' : s' ∈ t')
    {R M : Type} [CommRing R] [Algebra R (chart X (t * t') (s * s'))] [AddCommGroup M] [Module R M]
    [Module (chart X (t * t') (s * s')) M] (D : Derivation R (chart X (t * t') (s * s')) M)
    {N : Submodule (chart X (t * t') (s * s')) M}
    (hN : ∀ f, D (Subalgebra.inclusion (chart_right_le ht ht' hs hs') f) ∈ N) (f : chart X (t * t') (s * s')) :
    D f ∈ N := by
  by_contra hf
  obtain ⟨z, hz, hI⟩ := exists_point_of_ne_top (ht.mul ht') (Set.mul_mem_mul hs hs')
    (I := N.comap (LinearMap.toSpanSingleton _ _ (D f))) ((Ideal.ne_top_iff_one _).2 (by simpa))
  obtain ⟨b, hb, h₀, hbf⟩ := ((inChart_right ht hs hs' hz).mem_stalk_iff ht').1
    ((stalk_mul ht ht' (h z)).le (hz.mem_stalk f.2))
  have : D (⟨b, chart_right_le ht ht' hs hs' hb⟩ * f) ∈ N := hN ⟨_, hbf⟩
  rw [D.leibniz] at this
  exact h₀ (hI _ ((N.add_mem_iff_left (N.smul_mem f (hN ⟨b, hb⟩))).1 this))

end

theorem derivation_mem_of_span {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) {u : Set A} (hu : Submodule.span A (KaehlerDifferential.D R A '' u) = ⊤)
    {N : Submodule B Ω[B⁄R]} (h : ∀ a ∈ u, KaehlerDifferential.D R B (φ a) ∈ N) (a : A) :
    KaehlerDifferential.D R B (φ a) ∈ N := by
  algebraize [φ.toRingHom]
  have : ⊤ ≤ (N.restrictScalars A).comap (KaehlerDifferential.map R R A B) :=
    hu ▸ Submodule.span_le.2 (Set.forall_mem_image.2 fun a ha =>
      Set.mem_of_eq_of_mem (s := (N : Set Ω[B⁄R])) (KaehlerDifferential.map_D R R A B a) (h a ha))
  exact Set.mem_of_eq_of_mem (s := (N : Set Ω[B⁄R])) (KaehlerDifferential.map_D R R A B a).symm (this trivial)

theorem unramified_mul (ht : IsLinearSystem X t) (ht' : IsLinearSystem X t')
    (h : ∀ z : Point F, z.stalk X t ⊆ z.stalk X t')
    (hu : ∀ s ∈ t', Submodule.span (chart X t' s) (KaehlerDifferential.D Qbar (chart X t' s) '' {f | f.1 * s ∈ t'}) = ⊤) :
    ∀ s ∈ t * t', Submodule.span (chart X (t * t') s)
      (KaehlerDifferential.D Qbar (chart X (t * t') s) '' {f | f.1 * s ∈ t * t'}) = ⊤ := by
  intro _ hm
  obtain ⟨s, hs, s', hs', rfl⟩ := Set.mem_mul.1 hm
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le, Set.range_subset_iff]
  refine derivation_mem ht ht' h hs hs' _ (derivation_mem_of_span _ (hu s' hs') fun f hf =>
    Submodule.subset_span (Set.mem_image_of_mem _ ?_))
  rw [Set.mem_ofPred_eq, Subalgebra.coe_inclusion, mul_left_comm]
  exact Set.mul_mem_mul hs hf

end MainClauses.AnabelianReciprocity.Forms.Hecke.Product
