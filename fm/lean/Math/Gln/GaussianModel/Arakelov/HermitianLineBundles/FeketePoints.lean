import Gln.GaussianModel.Arakelov.HermitianLineBundles.DivisionBySections
import Gln.GaussianModel.Arakelov.HermitianLineBundles.SmallForms

noncomputable section
namespace Arakelov.Locus
open Filter Finset Real
open Fintype (card)
variable {σ ι A κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {τ : Maass.Scale} {E : κ → MetrisedLineBundle σ ι}
  {D L : MetrisedLineBundle σ ι} {n : ℕ} {t : κ → τ → A} {f g : τ → A}

variable (Y t E D f) in
def Multiple : Prop := ∃ g : κ → τ → A, (∀ k, Y.Small (D - E k) (g k)) ∧ ∀ᶠ i in τ.𝒰, ∑ k, t k i * g k i = f i

theorem multiple_iff : Y.Multiple E D t f ↔ ∀ ε > 0, ∀ᶠ i in τ.𝒰, ∃ g : κ → A, (∀ k, Y.Sec (τ.N i • (D - E k + .const ε)) (g k)) ∧ ∑ k, t k i * g k = f i :=
  ⟨fun ⟨_, h, e⟩ ε p => ((eventually_all.2 (h · ε p)).and e).mono fun _ h => ⟨_, h⟩, fun h =>
    let ⟨g, a, b⟩ := exists_small (fun _ => (D - E ·)) h; ⟨Function.swap g, fun j ε p => (a ε p).mono fun _ h => h j, b⟩⟩

instance : SumClosed (Y.Multiple E D t) where
  congr h e := h.imp fun _ h => ⟨h.1, EventuallyEq.trans h.2 e⟩
  neg := fun ⟨g, h, e⟩ => ⟨-g, (h · |>.neg), by simpa⟩
  long_sum {V _ x} poly h := multiple_iff.2 fun ε p => by
    filter_upwards [eventually_forall (a := x) (p := fun i f => ∃ g : κ → A, (∀ k, Y.Sec (τ.N i • (D - E k + .const (ε / 2))) (g k)) ∧ ∑ k, t k i * g k = f)
      fun y k => multiple_iff.1 (h y k) _ (half_pos p), poly.le_exp (half_pos p)] with i h l
    choose g s e using h
    exact ⟨(∑ u, g u ·), fun k => (Sec.sum (fun u _ => s u k) l).cast, by simp only [mul_sum, ← e]; exact sum_comm⟩

theorem Multiple.mul (h : Y.Multiple E D t f) (k : Y.Small L g) : Y.Multiple E (D + L) t (f * g) :=
  h.imp' (fun u k => u k * g) fun _ h => ⟨fun j => ((h.1 j).mul k).cast, h.2.mono fun _ e => by simp [← e, sum_mul, mul_assoc]⟩

section
variable [Nonempty ι] (dvd : ∀ n > 0, ∀ᶠ i in τ.𝒰, n ∣ τ.N i)
include dvd

theorem multiple_fixed {m : ℕ} {u : κ → A} (m0 : 0 < m) (sec : ∀ k, Y.Sec (m • E k) (u k)) (large : ∀ v, ∃ k, exp (m * (E k).2 v.1) ≤ ‖Y.ev v (u k)‖)
    (hE : ∀ k, Y.Positive (.unit - E k)) (l : card κ * card σ < n) (h : Y.Small ((2 * n) • .unit) f) : Y.Multiple E ((2 * n) • .unit) (fun k i => u k ^ (τ.N i / m)) f :=
  multiple_iff.2 fun ε p => by
    have q : 0 < ε / (2 * n + 6) := by positivity
    filter_upwards [divide_near dvd m0 q sec (fun v => (large v).imp fun _ => le_trans (by gcongr; linarith)) hE l, h _ q] with i h k
    simpa only [mul_div_cancel₀ ε (by positivity : (2 * n + 6 : ℝ) ≠ 0)] using h _ k

theorem exists_generators (h : Y.Positive L) (ample : ∀ i, 0 < L.1 i) {D : ℕ → _} (big : ∀ n, Y.Positive (D n - (card σ + 1) • L)) :
    ∃ t : Fin (card σ) → τ → A, (∀ k, Y.Small L (t k)) ∧ ∀ n f, Y.Small (D n) f → Y.Multiple (fun _ => L) (D n) t f := by
  choose m pos s base using fun n : ℕ => h.exists_fin (ε := 1 / (n + 1)) (fun e => by simp [e] at ample) le_rfl (by positivity)
  obtain ⟨n, top, k⟩ := τ.exists_slow fun n => (dvd _ (pos n)).and <| (eventually_all_finset (range n)).2 fun j _ =>
    (base n).exact (D := D j - card (Fin (card σ)) • L) dvd (pos n) (by positivity) h ample ((big j).cast (by rw [Fintype.card_fin]; module))
  refine ⟨fun j i => s (n i) j ^ (τ.N i / m (n i)), fun j => .of_sec (k.mono fun i h => ?_), fun j f small => multiple_iff.2 fun ε p => ?_⟩
  · exact (((base _).sec j).pow _).cast (by rw [smul_smul, Nat.div_mul_cancel h.1])
  filter_upwards [k, top.eventually_gt_atTop j, small _ (half_pos p), top.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (card (Fin (card σ)) + 2 : ℝ)).eventually_le_const
    (u := ε / 2) (by simpa))] with i h l k small
  simpa only [add_halves] using ((h.2 j (mem_range.2 l)).mono small).divide k

end

theorem exists_nodes {K J : Type} [TopologicalSpace K] [CompactSpace K] [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ J] (e : K → Module.Dual ℂ J) (c : ∀ f, Continuous (e · f))
    (inj : ∀ f, (∀ v, e v f = 0) → f = 0) : ∃ (x : Fin (Module.finrank ℂ J) → K) (g : _ → J), (∀ k v, ‖e v (g k)‖ ≤ 1) ∧ ∀ f, ∑ k, e (x k) f • g k = f := by
  let b := (Module.finBasis ℂ J).dualBasis
  have span : Submodule.span ℂ (.range e) = ⊤ := Submodule.span_eq_top_of_ne_zero fun f n => by simpa using mt (inj f) n
  let B := (Module.Basis.ofSpan span.ge).reindex ((Module.Basis.ofSpan span.ge).indexEquiv b)
  choose y hy using fun k => Module.Basis.ofSpan_subset span.ge (show B k ∈ _ by simp [B])
  obtain ⟨x, -, max⟩ := isCompact_univ.exists_isMaxOn (f := fun x : _ → K => ‖b.det (e ∘ x)‖) ⟨y, trivial⟩ <| Continuous.continuousOn <| .norm <| .matrix_det <|
    continuous_matrix fun _ _ => by simpa [Module.Basis.toMatrix, b] using (c _).comp' (continuous_apply _)
  have pos : 0 < ‖b.det (e ∘ x)‖ := lt_of_lt_of_le (by simpa [Function.comp_def, hy] using b.isUnit_det B) (@max y trivial)
  obtain ⟨free, top⟩ := b.is_basis_iff_det.2 (norm_pos_iff.1 pos).isUnit
  let C := Module.Basis.mk free top.ge
  refine ⟨x, fun k => (Module.evalEquiv ℂ J).symm (C.coord k), fun k v => ?_, fun f => ?_⟩
  · have eq := congr($(b.det_smul_mk_coord_eq_det_update free top.ge k) (e v))
    rw [Module.apply_evalEquiv_symm_apply, ← mul_le_iff_le_one_right pos, ← norm_mul]
    exact le_of_eq_of_le (congrArg _ (eq.trans (by simp [Function.comp_update]))) (@max (Function.update x k v) trivial)
  · have := congr((Module.evalEquiv ℂ J).symm $(C.sum_dual_apply_smul_coord (Module.evalEquiv ℂ J f)))
    rw [LinearEquiv.symm_apply_apply] at this; simpa [C] using this

theorem exists_fekete {K : Set Y.sphere} (c : IsCompact K) (J : Submodule ℂ A) [FiniteDimensional ℂ J] (inj : ∀ f ∈ J, (∀ v ∈ K, Y.ev v f = 0) → f = 0) :
    ∃ (x : Fin (Module.finrank ℂ J) → K) (g : _ → J), (∀ k, ∀ v ∈ K, ‖Y.ev v (g k)‖ ≤ 1) ∧ ∀ f ∈ J, ∑ k, Y.ev (x k) f • (g k : A) = f :=
  have := isCompact_iff_compactSpace.1 c
  let ⟨x, g, l, e⟩ := exists_nodes (fun v : K => (Y.ev v).toLinearMap ∘ₗ J.subtype) (fun _ => by dsimp; fun_prop) fun f z => Subtype.ext (inj f f.2 (z ⟨·, ·⟩))
  ⟨x, g, fun k v m => l k ⟨v, m⟩, fun f m => by simpa using congrArg Subtype.val (e ⟨f, m⟩)⟩

end Arakelov.Locus
