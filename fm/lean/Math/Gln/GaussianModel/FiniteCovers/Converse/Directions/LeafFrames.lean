import Gln.GaussianModel.FiniteCovers.Converse.Directions.Characters
import Gln.GaussianModel.FiniteCovers.Converse.Directions.StripBasis
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace FiniteCoverTheory.Converse.Directions
open Matrix Module Submodule Filter Topology Set
open scoped Finset

theorem eventually_compact {α β : Type*} [TopologicalSpace β] {l : Filter α} {K : Set β} {Q : α → β → Prop} (c : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ q in l ×ˢ 𝓝 y, Q q.1 q.2) : ∀ᶠ x in l, ∀ y ∈ K, Q x y :=
  (Eventually.curry (c.mem_prod_nhdsSet_of_forall h)).mono fun _ h => h.self_of_nhdsSet

variable {P : Type} [TopologicalSpace P] {s : ℕ} (b : P → ℂ → Fin s → ℝ) (m J : ℕ) (step : P → ℂ) (e : ℂ) (θ₀ : P)

def Unseen (u : P → Fin s → ℝ) : Prop := Continuous u ∧ ∃ i < J, ∃ h, Flat m e h ∧ ∀ θ t, u θ ⬝ᵥ b θ (i * step θ + t) = h t

def HasFrames : Prop := ∀ᶠ q in atTop ×ˢ 𝓝 θ₀, ∃ W c S, Frame (b q.2) m J (step q.2) e q.1 W c S

def realised : Submodule ℝ (ℂ → ℝ) where
  carrier := {h | ∃ v : C(P, Fin s → ℝ), ∀ θ t, v θ ⬝ᵥ b θ t = h t}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨u, p⟩ ⟨v, q⟩ => ⟨u + v, by simp [p, q]⟩
  smul_mem' := fun r _ ⟨u, p⟩ => ⟨r • u, by simp [p]⟩

structure Realises {E : Submodule ℝ (ℂ → ℝ)} (σ : P → E →ₗ[ℝ] Fin s → ℝ) : Prop where
  cont {h : P → E} : Continuous h → Continuous fun θ => σ θ (h θ)
  eq (θ h t) : σ θ h ⬝ᵥ b θ t = h.1 t

theorem exists_basis {U : Set (P → Fin s → ℝ)} (cont : ∀ u ∈ U, Continuous u) : ∃ (W : P → Matrix (Fin s) (Fin s) ℝ) (S : Finset (Fin s)),
    Continuous W ∧ (W θ₀).det ≠ 0 ∧ (∀ p ∈ S, (W · p) ∈ U) ∧ finrank ℝ (span ℝ ((· θ₀) '' U)) ≤ #S := by
  classical
  obtain ⟨T, sub, eq, li : LinearIndepOn ℝ id T⟩ := exists_linearIndependent ℝ ((· θ₀) '' U)
  obtain ⟨B, ext⟩ : ∃ B : Basis (Fin s) ℝ (Fin s → ℝ), T ⊆ range B :=
    ⟨(Basis.extend li).reindex ((Basis.extend li).indexEquiv (Pi.basisFun ..)), by
      rw [Basis.range_reindex, Basis.range_extend]; exact Basis.subset_extend _⟩
  have this (p) : ∃ u : P → Fin s → ℝ, Continuous u ∧ u θ₀ = B p ∧ (B p ∈ T → u ∈ U) := by
    by_cases h : B p ∈ T
    · obtain ⟨u, m, q⟩ := sub h
      exact ⟨u, cont u m, q, fun _ => m⟩
    · exact ⟨fun _ => B p, continuous_const, rfl, (h ·|>.elim)⟩
  choose u c q mem using this
  refine ⟨fun θ => .of (u · θ), Finset.univ.filter (B · ∈ T), continuous_pi c, ?_, fun p h => mem p (by simpa using h), ?_⟩
  · simp only [q]
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 B.linearIndependent)).ne_zero
  · rw [← eq]
    refine (Submodule.finrank_mono (span_mono fun v h => ?_)).trans ((finrank_span_finset_le_card _).trans (Finset.card_image_le (f := B)))
    obtain ⟨p, rfl⟩ := ext h
    exact Finset.mem_image_of_mem _ (by simpa)

variable {b m J step e θ₀}

theorem exists_realises {E : Submodule ℝ (ℂ → ℝ)} [FiniteDimensional ℝ E] (le : E ≤ realised b) : ∃ σ : P → E →ₗ[ℝ] _, Realises b σ := by
  have B := finBasis ℝ E
  choose v h using fun k => le (B k).2
  refine ⟨fun θ => B.constr ℝ (v · θ), fun c => ?_, fun θ f t => ?_⟩
  · simp only [B.constr_apply_fintype ℝ]
    exact continuous_finsetSum _ fun k _ => ((B.coord k).continuous_of_finiteDimensional.comp c).smul (v k).continuous
  · conv_rhs => rw [← B.sum_equivFun f]
    simp [-Basis.sum_repr, sum_dotProduct, h]

variable (cb : Continuous b.uncurry) (cs : Continuous step)
include cs

include cb in
theorem hasFrames_of {W : P → Matrix (Fin s) (Fin s) ℝ} {S : Finset (Fin s)} {v : P → Fin s → ℝ} (cW : Continuous W) (cv : Continuous v)
    (det : (W θ₀).det ≠ 0) (unseen : ∀ p ∈ S, Unseen b m J step e (W · p))
    (const : S = .univ ∨ ∀ θ, (W θ).det ≠ 0 → v θ ∈ span ℝ (range fun p : S => W θ p) ∧ ∀ t, v θ ⬝ᵥ b θ t = 1) :
    HasFrames b m J step e θ₀ := by
  have bdd {α : Type} {l : Filter α} {f C : α → ℝ} {a} (h : Tendsto f l (𝓝 a)) (k : Tendsto C l atTop) : ∀ᶠ q in l, |f q| ≤ C q := by
    filter_upwards [h.abs.eventually_le_const (lt_add_one _), k.eventually_ge_atTop (|a| + 1)] with q using le_trans
  have near {f : P → ℝ} (h : ContinuousAt f θ₀) : ∀ᶠ q in atTop ×ˢ 𝓝 θ₀, |f q.2| ≤ q.1 := bdd (h.tendsto.comp tendsto_snd) tendsto_fst
  have inv (i p) : ContinuousAt (fun θ => (W θ)⁻¹ i p) θ₀ := (continuous_id.matrix_elem i p).continuousAt.comp <|
    (continuousAt_matrix_inv _ (by simpa using continuousAt_inv₀ det)).comp cW.continuousAt
  have bound (p) (i : Fin J) : ∀ᶠ q in atTop ×ˢ 𝓝 θ₀, ∀ t ∈ Metric.closedBall 0 1, |W q.2 p ⬝ᵥ b q.2 (i.1 * step q.2 + t)| ≤ q.1 := by
    have : Continuous fun q : P × ℂ => W q.1 p ⬝ᵥ b q.1 (i.1 * step q.1 + q.2) :=
      ((continuous_apply p).comp cW.fst').dotProduct (cb.comp (f := fun q : P × ℂ => (q.1, i.1 * step q.1 + q.2)) (by fun_prop))
    exact eventually_compact (isCompact_closedBall ..) fun t _ =>
      bdd ((this.tendsto (θ₀, t)).comp ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)) (tendsto_fst.comp tendsto_fst)
  have flat (p) (mem : p ∈ S) : ∀ᶠ q in atTop ×ˢ 𝓝 θ₀, ∃ i < J, ∀ t, ‖t‖ ≤ 1 →
      |W q.2 p ⬝ᵥ b q.2 (i * step q.2 + t)| ≤ q.1 * |(t / e).re| ^ (m + 1) := by
    obtain ⟨-, i, lt, h, ⟨C, le⟩, eq⟩ := unseen p mem
    exact (tendsto_fst.eventually_ge_atTop C).mono fun q l => ⟨i, lt, fun t ht => by grw [eq, le t ht, l]⟩
  filter_upwards [tendsto_snd.eventually (cW.matrix_det.continuousAt.eventually_ne det),
    eventually_all.2 fun p => eventually_all.2 fun i => near (cW.matrix_elem p i).continuousAt,
    eventually_all.2 fun i => eventually_all.2 fun p => near (inv i p),
    eventually_all.2 fun p => near (f := fun θ => ∑ i, v θ i * (W θ)⁻¹ i p)
      (tendsto_finsetSum _ fun i _ => ((continuous_apply i).comp cv).continuousAt.mul (inv i p)),
    eventually_all.2 fun p => eventually_all.2 (bound p), (eventually_all_finset S).2 flat] with q det h₁ h₂ h₃ bound flat
  refine ⟨W q.2, v q.2 ᵥ* (W q.2)⁻¹, S, ⟨det, h₁, h₂, h₃⟩, fun p i lt t ht => bound p ⟨i, lt⟩ t (by simpa), flat,
    const.imp_right fun h => ⟨fun p n => ?_, by simpa [det] using (h _ det).2⟩⟩
  refine (span_le (p := (LinearMap.proj p ∘ₗ vecMulLinear (W q.2)⁻¹).ker)).2 ?_ (h _ det).1
  rintro _ ⟨k, rfl⟩
  exact (congrFun₂ (mul_nonsing_inv _ det.isUnit) k.1 p).trans (one_apply_ne (ne_of_mem_of_not_mem k.2 n))

variable {X : Finset (ℂ × ℂ)} (al : Aligned X e) (he : ‖e‖ = 1) (many : m + 1 < #X) (le : #X ≤ J) (inj : InjOn (char · (step θ₀)) X)
include al he many le inj

theorem Realises.range_le {σ : P → (combo X).range →ₗ[ℝ] Fin s → ℝ} (r : Realises b σ) :
    (σ θ₀).range ≤ span ℝ ((· θ₀) '' {u | Unseen b m J step e u ∧ ∀ θ, u θ ∈ (σ θ).range}) := by
  obtain ⟨c, ne, flat⟩ := al.exists_flat he many
  rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, ← map_le_map_iff_of_injective (injective_subtype _), map_subtype_top]
  refine range_combo_le inj le ne fun i lt a => ?_
  let h (θ) : (combo X).range := ⟨fun t => combo X (a • c) (t - i * step θ), _, funext fun t => (combo_sub ..).symm⟩
  refine ⟨h θ₀, subset_span ⟨fun θ => σ θ (h θ), ⟨⟨r.cont (.subtype_mk ?_ _), i, lt, _, flat a, fun θ t => ?_⟩, fun θ => ⟨_, rfl⟩⟩, rfl⟩, rfl⟩
  · simp only [combo_apply]; fun_prop
  · simp only [r.eq, h, add_sub_cancel_left]

include cb

theorem hasFrames_of_zero (real : (combo X).range ≤ realised b) (zero : 0 ∈ X) : HasFrames b m J step e θ₀ := by
  classical
  obtain ⟨σ, r⟩ := exists_realises real
  obtain ⟨W, S, cW, det, mem, card⟩ := exists_basis θ₀ (U := {u | Unseen b m J step e u ∧ ∀ θ, u θ ∈ (σ θ).range}) fun _ h => h.1.1
  have one : 1 ∈ (combo X).range := ⟨fun p => if p = 0 then 1 else 0, funext fun t => by simp [-Complex.re_sum, combo_apply, zero]⟩
  refine hasFrames_of cb cs cW (r.cont (continuous_const (y := ⟨1, one⟩))) det (fun p h => (mem p h).1) (.inr fun θ det => ⟨?_, r.eq θ _⟩)
  refine (eq_of_le_of_finrank_le (span_le.2 (range_subset_iff.2 fun p => (mem _ p.2).2 θ)) ?_).ge (LinearMap.mem_range_self ..)
  rw [finrank_span_eq_card (b := fun p : S => W θ p) ((linearIndependent_rows_of_det_ne_zero det).comp _ Subtype.val_injective),
    Fintype.card_coe]
  refine (LinearMap.finrank_range_le _).trans (le_trans ?_ ((finrank_mono (r.range_le cs al he many le inj)).trans card))
  exact (LinearMap.finrank_range_of_inj fun f g q => Subtype.ext (funext fun t => by rw [← r.eq θ₀, q, r.eq])).ge

theorem hasFrames_of_all (real : (combo X).range ≤ realised b) (all : ∀ θ v, (v ⬝ᵥ b θ ·) ∈ (combo X).range) :
    HasFrames b m J step e θ₀ := by
  obtain ⟨σ, r⟩ := exists_realises real
  obtain ⟨W, S, cW, det, mem, card⟩ := exists_basis θ₀ (U := {u | Unseen b m J step e u}) fun _ h => h.1
  refine hasFrames_of cb cs (v := 0) cW continuous_zero det mem (.inl (Finset.eq_of_subset_of_card_le (Finset.subset_univ S) ?_))
  suffices span ℝ ((· θ₀) '' {u | Unseen b m J step e u}) = ⊤ by rw [this] at card; simpa using card
  refine eq_top_iff'.2 fun v => (sub_mem_iff_left _ (span_mono (image_mono fun _ h => h.1)
    (r.range_le cs al he many le inj ⟨⟨_, all θ₀ v⟩, rfl⟩))).1 (subset_span ⟨fun θ => v - σ θ ⟨_, all θ v⟩, ?_, rfl⟩)
  exact ⟨continuous_const.sub (r.cont (.subtype_mk (continuous_pi fun t => continuous_const.dotProduct (cb.uncurry_right t)) _)),
    0, by omega, 0, ⟨0, by simp⟩, by simp [r.eq]⟩

end FiniteCoverTheory.Converse.Directions
