import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Hull
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Groups
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Fields
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Filter ProP.Count
open Specialise (subset_hull toRingHom mem_hull_of_mem_adjoin mem_algebraicOver_of_mem_hull)

variable {S G Y : Set ℂ} {ψ : ℂ → ℂ} {σ σ' τ τ' : ℂ ≃+* ℂ} {a b c : ℂ} {m : ℕ} {t : Fin (m + 1) → ℂ}

theorem apply_mem_hull (h : ∀ s ∈ G, σ s = s) (hc : c ∈ hull G) : σ c ∈ hull G :=
  Package.apply_mem_hull (fun s hs => (h s hs).symm ▸ hs) hc

theorem lifts_mul (h : Lifts G ψ σ σ') (k : Lifts G ψ τ τ') : Lifts G ψ (σ * τ) (σ' * τ') :=
  ⟨fun c hc => (congrArg σ (k.1 c hc)).trans (h.1 c hc),
    fun c hc => (h.2 _ (apply_mem_hull k.1 hc)).trans (congrArg σ' (k.2 c hc))⟩

theorem lifts_inv (h : Lifts G ψ σ σ') : Lifts G ψ σ⁻¹ σ'⁻¹ :=
  have fixes (c) (hc : c ∈ G) : σ.symm c = c := σ.symm_apply_eq.2 (h.1 c hc).symm
  ⟨fixes, fun c hc => σ'.eq_symm_apply.2
    ((h.2 _ (apply_mem_hull fixes hc)).symm.trans (congrArg ψ (σ.apply_symm_apply c)))⟩

theorem isSpecialisation_comp (h : IsSpecialisation G ψ) (hτ : FixesAlgebraic τ) : IsSpecialisation G (τ ∘ ψ) :=
  ⟨fun c hc => by simp [h.1 c hc, hτ c hc], by simp +contextual [h.map_add], by simp +contextual [h.map_mul]⟩

theorem decompositionSet_comp (τ : ℂ ≃+* ℂ) : decompositionSet G (τ ∘ ψ) = decompositionSet G ψ :=
  Set.ext fun _ => ⟨fun ⟨σ', h⟩ => ⟨τ⁻¹ * σ' * τ, h.1, fun c hc => τ.eq_symm_apply.2 (h.2 c hc)⟩,
    fun ⟨σ', h⟩ => ⟨τ.symm.trans (σ'.trans τ), h.1, fun c hc => by simp [h.2 c hc]⟩⟩

variable (G ψ t) in
def geometricLifts : Set (ℂ ≃+* ℂ) := {σ | ∃ σ' ∈ geometricGalois t (ψ '' G), Lifts G ψ σ σ'}

theorem geometricLifts_subset : geometricLifts G ψ t ⊆ decompositionSet G ψ := fun _ ⟨σ', _, h⟩ => ⟨σ', h⟩

theorem fixesAlgebraic_of_mem (hψ : IsSpecialisation G ψ) (h : σ ∈ geometricLifts G ψ t) : FixesAlgebraic σ := by
  obtain ⟨σ', mem, h⟩ := h
  intro c hc
  have := h.2 c (Specialise.mem_hull_of_isAlgebraic hc)
  rw [hψ.1 c hc, hψ.1 (σ c) (hc.algHom σ.toRingHom.toRatAlgHom)] at this
  exact this.trans (mem ⟨c, .inr (hc.tower_top _)⟩)

theorem conj_mem_geometricLifts (ht : Set.range t ⊆ ψ '' G) (hτ : τ ∈ decompositionSet G ψ)
    (h : σ ∈ geometricLifts G ψ t) : τ * σ * τ⁻¹ ∈ geometricLifts G ψ t := by
  obtain ⟨σ', mem, h⟩ := h
  obtain ⟨τ', k⟩ := hτ
  have k' := lifts_inv k
  have fixes : ∀ c ∈ ψ '' G, τ'⁻¹ c = c :=
    Set.forall_mem_image.2 fun c hc => by rw [← k'.2 c (subset_hull hc), k'.1 c hc]
  refine ⟨_, fun ⟨c, hc⟩ => ?_, lifts_mul (lifts_mul k h) k'⟩
  refine τ'.eq_symm_apply.1 (mem ⟨τ'⁻¹ c, hc.imp (fun hc => ?_) fun hc => ?_⟩)
  · rwa [fixes c (Set.insert_subset (ht ⟨0, rfl⟩) le_rfl hc)]
  · have : τ'⁻¹ ∈ fixingSubgroup (ℂ ≃+* ℂ) (Set.range (Fin.tail t)) := fun ⟨x, a, e⟩ => fixes x (ht ⟨a.succ, e⟩)
    exact Package.image_subset_of_fixes le_rfl this ⟨c, hc, rfl⟩

theorem exists_mul_mem_hull (h : c ∈ algebraicOver G) : ∃ d ∈ Algebra.adjoin ℚ G, d ≠ 0 ∧ d * c ∈ hull G :=
  have ⟨d, ne, hd⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 h).exists_integral_multiple
  ⟨d, d.2, by simpa using ne, hd⟩

theorem apply_eq_of_mem_adjoin (h : ∀ s ∈ G, σ s = s) (hc : c ∈ Algebra.adjoin ℚ G) : σ c = c :=
  AlgHom.adjoin_le_equalizer σ.toRingHom.toRatAlgHom (.id ℚ ℂ) h hc

theorem finite_conjugates (hc : c ∈ hull G) : ((· c) '' {σ : ℂ ≃+* ℂ | ∀ s ∈ G, σ s = s}).Finite := by
  obtain ⟨P, monic, root⟩ : IsIntegral (Algebra.adjoin ℚ G) c := hc
  refine (P.rootSet_finite ℂ).subset (Set.image_subset_iff.2 fun σ hσ => ?_)
  exact Polynomial.rootSet_mapsTo ⟨σ.toRingHom, fun d => apply_eq_of_mem_adjoin hσ d.2⟩ (monic.mem_rootSet.2 root)

theorem apply_mem_algebraicOver (hψ : IsSpecialisation G ψ) (h : ψ '' G ⊆ algebraicOver Y) (hc : c ∈ hull G) :
    ψ c ∈ Relations.hull Y := by
  have base (d) (hd : d ∈ Algebra.adjoin ℚ G) : ψ d ∈ Relations.hull Y := by
    induction hd using Algebra.adjoin_induction with
    | mem x hx => exact Relations.mem_hull.2 (h ⟨x, hx, rfl⟩)
    | algebraMap q => rw [hψ.1 _ (isAlgebraic_algebraMap q)]; simp
    | add x y hx hy ix iy =>
      exact hψ.map_add x (mem_hull_of_mem_adjoin hx) y (mem_hull_of_mem_adjoin hy) ▸ add_mem ix iy
    | mul x y hx hy ix iy =>
      exact hψ.map_mul x (mem_hull_of_mem_adjoin hx) y (mem_hull_of_mem_adjoin hy) ▸ mul_mem ix iy
  let f : integralClosure (Algebra.adjoin ℚ G) ℂ →+* ℂ := toRingHom hψ
  exact Relations.mem_hull_of_isAlgebraic ((integralClosure.isIntegral ⟨c, hc⟩).map_of_comp_eq
    ((f.comp (algebraMap (Algebra.adjoin ℚ G) _)).codRestrict (Relations.hull Y) fun d => base d d.2) f rfl).isAlgebraic
    Subtype.property

variable {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} (Ψ : Specialisations ι S)

theorem eventually_isSpecialisation (finite : G.Finite) (h : G ⊆ algebraicOver S) :
    ∀ᶠ j in Ψ.filter, IsSpecialisation G (Ψ.map j) := by
  lift G to Finset ℂ using finite
  exact Ψ.isSpecialisation G h

theorem eventually_injective (ha : a ∈ algebraicOver S) (hb : b ∈ algebraicOver S) :
    ∀ᶠ j in Ψ.filter, Ψ.map j a = Ψ.map j b → a = b := by
  have hc := Relations.mem_hull.1 (inv_mem (sub_mem (Relations.mem_hull.2 ha) (Relations.mem_hull.2 hb)))
  filter_upwards [eventually_isSpecialisation Ψ (G := {a, b, (a - b)⁻¹}) (Set.toFinite _)
    (by simp [Set.insert_subset_iff, ha, hb, hc])] with j h e
  by_contra ne
  have : (⟨a, subset_hull (by simp)⟩ - ⟨b, subset_hull (by simp)⟩) * ⟨(a - b)⁻¹, subset_hull (by simp)⟩ =
    (1 : hull {a, b, (a - b)⁻¹}) := Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.2 ne))
  replace this := congrArg (toRingHom h) this
  rw [map_mul, map_sub] at this
  exact left_ne_zero_of_mul_eq_one (this.trans (map_one _)) (sub_eq_zero.2 e)

theorem free_notMem (finite : G.Finite) (hG : G ⊆ algebraicOver S)
    (h : ∀ᶠ j in Ψ.filter, Ψ.map j '' G ⊆ algebraicOver (Set.range (Fin.tail Ψ.free))) :
    Ψ.free 0 ∉ algebraicOver G := fun mem => by
  obtain ⟨d, hd, ne, product⟩ := exists_mul_mem_hull mem
  replace hd := mem_hull_of_mem_adjoin hd
  have le := Specialise.hull_mono (G.subset_insert (Ψ.free 0))
  refine eventually_const (f := Ψ.filter.toFilter).1 ?_
  filter_upwards [h, Ψ.map_free, eventually_isSpecialisation Ψ (finite.insert _) (Set.insert_subset (Ψ.free_mem 0) hG),
    eventually_injective Ψ (b := 0) (Package.algebraicOver_subset hG (mem_algebraicOver_of_mem_hull hd))
      isAlgebraic_zero] with j h free hψ injective
  have hψ' := Specialise.isSpecialisation_of_le hψ le
  have := div_mem (apply_mem_algebraicOver hψ' h product) (apply_mem_algebraicOver hψ' h hd)
  rw [hψ.1 0 isAlgebraic_zero] at injective
  rw [hψ.map_mul _ (le hd) _ (subset_hull (.inl rfl)), mul_div_cancel_left₀ _ (mt injective ne), free] at this
  refine Ψ.independent.transcendental_adjoin (s := Set.range Fin.succ) (i := 0) (by simp) ?_
  rw [← Set.range_comp]
  exact IntermediateField.isAlgebraic_adjoin_iff.1 (Relations.mem_hull.1 this)

theorem tendsto_lifts (hG : G ⊆ algebraicOver S) (fixes : ∀ c ∈ G, σ c = c)
    (commute : ∀ c ∈ algebraicOver S, ∀ᶠ j in Ψ.filter, σ (Ψ.map j c) = Ψ.map j (σ c)) {s : ℕ → ℂ ≃+* ℂ}
    (h : ∀ᶠ j in Ψ.filter, Lifts G (Ψ.map j) (s j) σ) : Tendsto (σ⁻¹ * s ·) Ψ.filter (fixing (algebraicOver G)) := by
  refine tendsto_fixing.2 fun c hc => ?_
  obtain ⟨d, hd, ne, mem⟩ := exists_mul_mem_hull hc
  have le {x} (hx : x ∈ hull G) := Package.algebraicOver_subset hG (mem_algebraicOver_of_mem_hull hx)
  have separate := (finite_conjugates mem).eventually_all.2 fun x ⟨τ, hτ, e⟩ =>
    eventually_injective Ψ (a := x) (e ▸ le (apply_mem_hull hτ mem)) (le (apply_mem_hull fixes mem))
  filter_upwards [h, commute _ (le mem), separate] with j h commute separate
  refine σ.symm_apply_eq.2 ?_
  simpa [apply_eq_of_mem_adjoin fixes hd, apply_eq_of_mem_adjoin h.1 hd, ne] using
    separate _ ⟨s j, h.1, rfl⟩ ((h.2 _ mem).trans commute)

theorem isSmall_mono {D D' : ℕ} (h : IsSmall t D c) (le : D ≤ D') : IsSmall t D' c :=
  h.imp fun _ ⟨ne, size, root⟩ =>
    ⟨ne, ⟨size.1.trans le, fun μ => (size.2 μ).trans (pow_le_pow_right₀ one_le_two le)⟩, root⟩

theorem eventually_isSmall {G : Finset ℂ} (hG : ↑G ⊆ algebraicOver S) (C D₀ : ℕ) :
    ∀ᶠ j in Ψ.filter, ∃ D, D₀ ≤ D ∧ D ^ C ≤ Ψ.scale j ∧ ∀ c ∈ G, IsSmall Ψ.free D (Ψ.map j c) := by
  induction G using Finset.induction with
  | empty => exact (Ψ.tendsto_scale.eventually_ge_atTop (D₀ ^ C)).mono fun j h => ⟨D₀, le_rfl, h, by simp⟩
  | insert c G _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hG
    filter_upwards [ih hG.2, Ψ.isSmall c hG.1 C] with j ⟨D, le, bound, h⟩ ⟨D', bound', h'⟩
    exact ⟨max D D', le_sup_of_le_left le, max_rec' (· ^ C ≤ _) bound bound', (Finset.forall_mem_insert ..).2
      ⟨isSmall_mono h' le_sup_right, fun c hc => isSmall_mono (h c hc) le_sup_left⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Large
