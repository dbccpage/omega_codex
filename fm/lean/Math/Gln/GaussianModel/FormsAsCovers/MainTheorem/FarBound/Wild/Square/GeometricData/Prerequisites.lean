import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.TotalSpaceAtlas

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Robustness Robustness.Polytopes Counted Diagonal.True OpHom
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Kept (port exponents Outline)
open Robustness.Whole (Charts)
open scoped Pointwise Grand.Volume
open FormsAsCovers.Graph (Meets IsGauss)
open NumberField Total

variable {L : Lin} [World L] [Arith L] {n d o : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}

set_option maxHeartbeats 1000000

variable {d₀ : ℕ} {P₀ P' P ι : Type} [Meets d₀ P₀] [MulAction (Special n) P₀] [Meets d P'] [Divisors P] [Fintype ι] {W : Counted P₀} {W' : Counted P'} {B₀ : W'.Atlas} {Y : B₀.Places P}
  {turn : (ι → Special n) → P → P}

theorem rest_congr {i E p q} (m : E ∈ (rest Y i).cone) (h : ∀ ψ : W'.E, ψ i = 0 → Y.val p ψ = Y.val q ψ) : E p = E q := eq_of_forall_dist_le fun ε z => by
  obtain ⟨⟨Q, near, has⟩, δ, pos, small⟩ := And.intro m (exists_pos_mul_lt z (Y.model.weak p + Y.model.weak q))
  obtain ⟨k, l⟩ := (near.3 δ pos).exists
  obtain ⟨s, ne, eq⟩ := near.2 k
  have : Q k (Y.model.val k p) = Q k (Y.model.val k q) := by
    rw [eq]
    refine Finset.sup'_congr ne rfl fun ψ m => ?_
    obtain ⟨χ, zero, -, e⟩ := (has k).is (ψ := ψ) fun G => by rw [eq]; exact Finset.le_sup' G m
    exact h ψ.1 (W'.scalars.injective (e.trans ((B₀.piece k).x ψ)) ▸ zero)
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 (l p), abs_le.1 (l q)]

structure IsReady {H : W.Fibres 𝓖 Unit} {H' : W'.Fibres 𝓖 ι} (N : Power H H' Y turn) (C : H'.base.Small) (R : Footed 𝓖 Y.model turn) (G : Outline R.ready.B)
    (r : ι → P → ℝ) : Prop where
  slow : IsSlow H' C R G
  label (g) : R.label g = (N.sym g).change.hom
  dim : R.ready.B.e = 2
  size (i) : ∃ u, IsConvex u ∧ u ∘ N.pr i = R.size
  eq (i) : r i = 0 ∧ d = d₀ ∨ ∃ j ≠ i, r i = majorant ∘ N.pr j ∧ d = d₀ + (2 * frank n - 2)
  le (i) : majorant ≤ majorant ∘ N.pr i + r i
  deep (i) : ∀ᶠ B in W'.aligned, ∀ s : Suits Y B, ∀ E ∈ (rest s.places (H'.index i)).cone, ∃ x ≥ (0 : ℝ), s.places.model.Effective (x • (r i + R.size) - E)

theorem IsReady.eventually_basis [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n} {H : W.Fibres c.𝓖 Unit} {H' : W'.Fibres c.𝓖 ι} {N : Power H H' Y turn} {C C' R G r χ sym Λ j e}
    (h : IsReady N C' R G r) (T : Whole.IsTotal H χ sym) (later : ExtendsSlowerAtlas c Λ R.Γ G.𝓡 G.E) (E : Whole.IsAveragedEmbedding c H χ C j e) (welcomes : EventuallyHostsWithLines ι c H χ C j e 0) (i) :
    ∀ᶠ B in W'.aligned, ∀ s : Suits Y B, ∃ (A₂ A₁ : _) (good : IsGood P₀ H C A₁), Nonempty (Basis c i s.places.model s.charts (N.lower j T h.slow later h.label A₂ good) (r i)) := by
  have order (i) : Order Y.model (2 * frank n - 2 + R.ready.B.e) (majorant ∘ N.pr i + R.size) := by
    obtain ⟨u, c, e⟩ := h.size i
    rw [← e, h.dim, show 2 * frank n - 2 + 2 = d₀ + 1 from congrArg (· + 1) T.dim]; exact (order_pull (N.toSlow i) (Divisors.add_mem Divisors.majorant_mem c) :)
  have le := (h.le i).trans (add_le_add le_rfl (le_add_of_nonneg_right R.size_nonneg))
  have dim {k} (e : d = d₀ + k) : 2 * frank n - 2 + k + R.ready.B.e = d + 1 ∧ R.ready.B.e ≠ 0 := by have := T.dim; have := h.dim; omega
  obtain ⟨eq, e⟩ | ⟨k, ne, eq, e⟩ := h.eq i
  · exact N.eventually_basis T h.slow later h.label E welcomes i (other := 0) (.inl eq) (fun _ _ _ => ⟨eq ▸ Divisors.unit_mem (zero_mem _), eq.ge, fun _ => by rw [eq]; rfl, le, dim e,
      h.slow.grounds.order, order i, by simpa only [eq, zero_add] using h.slow.grounds.order, fun _ => eq⟩) (h.deep i)
  exact N.eventually_basis T h.slow later h.label E welcomes i (.inr ⟨k, ne, eq⟩) (fun _ _ _ => ⟨eq ▸ (N.toSlow k).isPull.convex Divisors.majorant_mem, eq ▸ fun _ => (majorant_pos _).le,
    fun one => funext (by simp [eq, N.pr_action, one k ne]), le, dim e, h.slow.grounds.order, order i, eq ▸ order k, (absurd · (NeZero.ne _))⟩) (h.deep i)

abbrev single {H : W.Fibres 𝓖 Unit} {χ sym} (T : Whole.IsTotal H χ sym) (A : W.Atlas) : Power H H A.places fun (g : Unit → Special n) p => (g ())⁻¹ • p where
  f _ := same W
  beside _ := ⟨SitedFieldEmbedding.ext fun _ _ _ => rfl, fun _ => id, .id _, fun _ => rfl, fun _ => sub_self _, fun ψ => (T.base _).1 ⟨ψ, rfl⟩⟩
  pr _ := id
  sym g := sym (g ())
  total := A
  toSlow _ := .refl A.model
  pr_action _ _ _ := rfl
  injective _ _ h := h ()
  val_exp _ _ _ := rfl
  back _ := ⟨1, one_pos, (⟨·, rfl, (one_mul _).ge⟩)⟩
  exp_inclusion _ _ := rfl
  apart h := (h rfl).elim
  proj_base _ _ := id
  base ψ _ := (T.base _).1 ⟨ψ, rfl⟩
  isLabel g := T.isLabel (g ())
  const _ := (T.move _).j
  one := T.one
  mul _ _ := T.mul ..
  wide h := (h rfl).elim
  sym_low g ψ z := (z ()).elim (fun e => W.scalars.injective (((sym _).change_x ψ).symm.trans (by rw [e, T.one]; rfl))) fun z => let ⟨_, e⟩ := (T.base ψ).2 z; e ▸ T.exp ..
  sym_inclusion _ _ := T.exp_inclusion _
  val_sym _ := (T.move _).val
  bound _ := (T.move _).bound

theorem isReady_single {H : W.Fibres 𝓖 Unit} {χ sym} (T : Whole.IsTotal H χ sym) {A : W.Atlas} {R : Footed 𝓖 A.places.model fun (g : Unit → Special n) p => (g ())⁻¹ • p}
    {C G s} {good : IsGood P₀ H C A} (slow : IsSlow H C R G) (eq : R.ready.B = good.fibred A.places s) (label : R.label = fun g => (sym (g ())).change.hom)
    (exceeds : ∀ᶠ B in W.aligned, ∀ E ∈ (rest B.places (H.index ())).cone, ∃ x ≥ (0 : ℝ), B.model.Effective (x • (good.fibred A.places s).Z - E)) :
    IsReady (single T A) C R G 0 := by
  obtain ⟨u, c, le⟩ := R.flow_over_base.cube
  obtain ⟨M, l⟩ := Footed.Comes.exists_le (R := R) ⟨u, c, rfl⟩
  refine ⟨slow, congrFun label, congrArg (·.e) eq, fun _ => ⟨_, R.comes_size.convex, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩, fun _ => (add_zero _).ge, fun _ => exceeds.mono fun B h _ E m => ?_⟩
  obtain ⟨x, z, h⟩ := h E m
  refine ⟨x * |M|, by positivity, h.mono (sub_le_sub_right ?_ _)⟩
  rw [mul_smul, Pi.zero_apply, zero_add, ← eq]
  exact smul_le_smul_of_nonneg_left (le.trans (l.trans (smul_le_smul_of_nonneg_right (le_abs_self M) R.size_nonneg))) z

end FormsAsCovers.Summit.Far.Halves
