import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.Prerequisites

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

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S}

theorem eventually_box (full : T.IsFull) (C) : ∀ᶠ B in T.counted.aligned, ∀ {A} (good : IsGood (W := T.counted) T.P full.fibres C A) (s) {E}, IsConvex E →
    IsLimit (T.toBase full).val E → ∃ x ≥ (0 : ℝ), B.model.Effective (x • (good.fibred A.places s).Z - E) :=
  (@Whole.eventually_exceeds _ _ _ _ _ (T.toBase full) C.V C.chart.finite).mono fun _ h A good s _ c l =>
    (h (good.fibred A.places s).isPolytope_cube (Finset.sum_nonneg fun _ _ => le_sup_right) (div_pos (good.box_pos A.places s) (by positivity)) c l).imp fun _ =>
      .imp le_of_lt fun k => k.mono (le_of_eq (congrArg (_ • · - _) (funext fun _ => Finset.sum_apply ..)))

theorem eventually_single (full : T.IsFull) (gen : Powers.HasGenerators S.F.consts) (C) :
    ∃ Γ : Set (Special n), Γ.Countable ∧ ∀ ⦃o⦄, HasGauge full o → ∀ᶠ A in T.counted.aligned,
    ∃ R : Far.ModelWithoutLines o 𝓖 A.model (fun (g : Unit → Special n) p => (g ())⁻¹ • p) (T.place · |>.1.det),
      R.Γ ⊆ Γ ∧ IsTrueBase full R.toFooted id ∧ ∃ G, IsReady (single (isTotal full) A) C R.toFooted G 0 := by
  let B := T.innerBase full
  obtain ⟨⟨Γ, count, ready⟩, A₀, ⟨low, dense⟩, flow_over_base⟩ := And.intro (true_total (layered T.rank full.left) gen full)
    (((eventually_legs full).and (B.counted.eventually_dense (inner_dense full))).and (eventually_flow_over_base (P' := T.P) (W := T.counted) (W₀ := B.counted) full.fibres B.hom rfl C)).exists
  refine ⟨Γ ∪ Γ⁻¹, count.union (count.preimage inv_injective), fun o large => ?_⟩
  filter_upwards [B.eventually_hom A₀, A₀.eventually_maps (W' := T.counted) B.hom, aligned_le (ready (Γ ∪ Γ⁻¹) subset_union_left (count.union (count.preimage inv_injective)) C),
    aligned_le (Kept.eventually_isEven (W := T.counted) full.fibres), aligned_le T.eventually_inscribes, eventually_box full C]
  rintro A ⟨f₀, -⟩ maps ⟨h, good, s, a, b⟩ even inscribes box
  have val (ψ) := (Base.descends_unit (B := B) ψ).pull_eq.symm
  let f := Atlas.hom (A := A₀) (B := A) (f := B.hom) maps B.isPull val f₀.weak
  obtain ⟨R, eq, ⟨-, group⟩, label, k⟩ := exists_polarisationWithoutLines_over full large (π := id) (f := f) low count h (flow_over_base (Y := A.places) good s h.Φ f a b rfl val) Function.surjective_id
    (fun _ => ⟨_, fun _ => rfl⟩) (fun g m φ => by erw [(A.piece m).x φ, (T.symmetry _).change_x, (T.symmetry _).change_x]; exact congrArg _ (funext fun _ => moves_inv ..))
    (by simp) (fun _ _ => T.moves.convex _) (T.glides ()) (T.envelops ()) (b ▸ flow_const full full.hom fun p _ => full.fibres.flow p _)
  have size := Base.descends_size (B := B)
  have exceeds := box good s size.1 size.2
  have slow := exists_isSlow (W' := T.counted) full (H' := full.fibres) (Y := A.places) (R := R.toFooted) (π := id) (good := good) (s := s) f (eq.trans a)
  replace slow := slow k dense (fun _ => le_rfl) even inscribes (fun φ _ => exp_fibre full φ)
  replace slow := slow (fun ψ z => ((mem_lower full ψ).2 (z ())).imp fun _ e p => congrArg (T.val p) e.symm) (fun _ φ _ => exp_fibre full φ.1)
  obtain ⟨base, G, slow⟩ := slow (fun a => ⟨a, B.hom.change_emb a⟩) exceeds
  exact ⟨R, group.le, base, G, isReady_single (isTotal full) slow (eq.trans a) label ((eventually_box full C).mono fun A' h E m => h good s (Kind.convex m)
    (Whole.isLimit_of_mem (B := T.toBase full) (A := A') (fun ψ => (mem_lower full ψ).2) (Kind.fst_mem m) :))⟩

end FormsAsCovers.Summit.Far.Halves
