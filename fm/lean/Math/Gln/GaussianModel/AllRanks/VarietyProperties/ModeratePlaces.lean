import Gln.GaussianModel.AllRanks.Values.Rank.Main
import Gln.GaussianModel.AllRanks.ShtukaField.Legs
import Gln.GaussianModel.AllRanks.VarietyProperties.Positivity

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Far Place FarHeightComposite Lower
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

variable (L n) in
theorem Sht.exists_rational : ∃ x : GenericPoint (matrices L) n, ∀ {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι),
    (∃ Y : ℕ → L.Sub ι, (∀ i, legField L n (Y i)) ∧ x.emb X = ulim x.𝒰 Y) ∧ ∀ Z, x.emb X = udiag x.𝒰 L Z → legField L n Z := by
  obtain ⟨x, h⟩ := GenericPoint.exists_int (W := matrices L) (n := n) (tendsto_shrink_stableRecedingFilter.comp tendsto_natCast_atTop_atTop)
  refine ⟨x, fun X => ?_⟩
  obtain ⟨Y, v, m⟩ := Sht.exists_values X
  have mem (i) : legField L n (Y (x.pt i)) := FarPoint.legField_invariant (m _) (let ⟨_, α, e⟩ := h i; fun a => e ▸ ⟨_, rfl⟩)
  refine ⟨⟨_, mem, v.emb_eq x⟩, fun Z e => (legField L n).closed.of_dist fun ε p => ?_⟩
  obtain ⟨i, d⟩ := ((tendsto_dist_ultralimit x.𝒰 (fun _ => Z) (Y <| x.pt ·)).eventually_lt_const (u := ε) (by rwa [← v.emb_eq, e, ulim_const_eq_ultrapowerDiagonal, dist_self])).exists
  exact ⟨_, mem i, d⟩

namespace Setting

theorem exists_places (𝓖 : Setting L n) : ∃ (S : ModeratePlaces (listed (heights 𝓖.sights)) (hyperfilter ℕ)) (ψ : _), ∃ᵐ x ∂S.μ, S.order (𝓖.u ψ) x ≠ 0 := by
  by_contra! no
  obtain ⟨d, dim⟩ : ∃ d, 2 * frank n = d + 1 := ⟨2 * frank n - 1, by have := fieldRank_pos n; omega⟩
  have pos : 0 < Volume.vol 𝓖.numbers (cube 𝓖.edge) := 𝓖.vol_cube ▸ one_pos
  obtain ⟨M, p, h⟩ := hasPlaces_units 𝓖.isUnits 𝓖.stable dim (isPolytope_cube _) (cube_nonneg _) pos (val := fun _ : Unit => 0) fun S s c =>
    ((ae_ball_iff c).2 fun ψ _ => no S ψ).mono fun x h => ⟨(), fun ψ m => by simp [h ψ m]⟩
  have all : ∀ ψ : Exponent n, ∃ b ≥ (0 : ℝ), ∀ j, (listed (heights 𝓖.sights) j).matrixSizes.Within (hyperfilter ℕ) (𝓖.u ψ) b := fun ψ => by
    choose b h using fun j => 𝓖.isUnits.bounded (listed_mem j) ψ
    obtain ⟨B, l⟩ := Finite.exists_le b
    exact ⟨max B 0, le_max_right .., fun j => (h j).mono ((l j).trans (le_max_left ..))⟩
  choose b z w using all
  obtain ⟨X, _, μ, G, -, -, le, ae⟩ := (h (b · * M) (fun ψ => mul_nonneg (z ψ) p.le) (by simpa [p.ne'] using w)).out (isPolytope_cube _) (cube_nonneg _) le_rfl
  let j : Fin (2 * frank n) := ⟨0, by omega⟩
  have split : cube 𝓖.edge = Toric.seg (𝓖.edge j) + cube fun i : {i // i ≠ j} => 𝓖.edge i := Fintype.sum_eq_add_sum_subtype_ne _ j
  have k := (edge_pos _ dim pos j).trans_le (le _ (by rw [split]; exact fun G => le_add_of_le_of_nonneg (le_max_left ..) (cube_nonneg _ G))
    (by rw [split, add_sub_cancel_left]; exact isPolytope_cube _))
  rw [integral_eq_zero_of_ae ((ae {𝓖.edge j} (by simp)).mono fun x ⟨_, e⟩ => by simp [Toric.seg, Toric.lin, ← e _ rfl])] at k
  exact k.false

theorem scalarlike (𝓖 : Setting L n) (ψ) : IsBoundedSelfAgreeing (listed (heights 𝓖.sights)) (hyperfilter ℕ) (𝓖.u ψ) := by
  refine ⟨fun i => InvertibleMatrixClass.over_top, ?_, fun b => ?_⟩
  · choose b h using fun j => 𝓖.isUnits.bounded (listed_mem j) ψ
    obtain ⟨B, l⟩ := Finite.exists_le b
    exact ⟨B, fun j => (h j).mono (l j)⟩
  refine (forall_heights (P := fun h => h.matrixSizes.Agree _ _ _)).2 (fun s m => ?_) _ (listed_mem b)
  have a := (𝓖.agrees m ψ).mono_left Nat.hyperfilter_le_atTop
  exact s.agree_of_gap a a

variable (L n) in
theorem ae_single : ∀ᶠ s in atTop, ∀ (𝓖 : Setting L n) (S : ModeratePlaces (listed (heights 𝓖.sights)) (hyperfilter ℕ)) (t : Set (Exponent n)), t.Countable →
    ∀ᵐ x ∂S.μ, ∃ c : Chain n, c.IsFixed ∧ Limit.Build.HasOrder s c ∧ ((∃ m, ∀ h ∈ 𝓖.sights, h.UsesOnly m) → c.IsPlanar) ∧
      ∀ σ ∈ t, (S.place x).Finite (ultralimitAuto _ fun i => (𝓖.u σ i).rep) ∧
        QuaternionForms.Within (c.val σ) (c.val σ) ((S.place x).val (ultralimitAuto _ fun i => (𝓖.u σ i).rep)) := by
  obtain ⟨j, size⟩ : ∃ j, ∀ s : FarHeightComposite L n, ∃ C, ∀ φ, (s.ρ φ).Size (C * φ.gauge j) 0 := by
    obtain ⟨j, D, q, k⟩ := Test.cheb_le_gauge n
    refine ⟨n + 1 + j, fun s => ?_⟩
    obtain ⟨C, p, h⟩ := s.ρ.bound
    refine ⟨C * D, fun φ => (h φ).mono ?_ le_rfl⟩
    grw [Test.chebNorm, k, ← φ.le_gauge (le_refl (n + 1 + j)) le_add_self, Test.gauge]; exact le_of_eq (by ring)
  filter_upwards [Export.exists_majorant n j] with s h 𝓖 S t count
  obtain ⟨φ, sum, under⟩ := h 1 le_rfl
  replace size : ∀ s ∈ heights 𝓖.sights, ∀ᶠ B : ℝ in atTop, ∀ ψ, s.matrixSizes.Within (hyperfilter ℕ) (𝓖.u ψ) (B * ψ.gauge j) := forall_heights.2 fun s m => by
    obtain ⟨C, w⟩ := size s
    exact (eventually_ge_atTop C).mono fun B l ψ ε e => Nat.hyperfilter_le_atTop <|
      (𝓖.tracks ψ).within m (fun _ => (w _).mono (mul_le_mul_of_nonneg_right l (Test.gauge_nonneg ..)) le_rfl) ε e
  obtain ⟨B, w⟩ := ((eventually_all_finset _).2 size).exists
  obtain ⟨C, -, le⟩ := S.lintegral_order
  have fin : ∀ᵐ x ∂S.μ, ∑' i, ‖S.order (𝓖.u (φ i)) x‖ₑ < ⊤ := ae_lt_top (by fun_prop) <| by
    rw [lintegral_tsum fun _ => by fun_prop]
    exact ne_top_of_le_ne_top ((sum.mul_left B).mul_left C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun i => le _ _ (𝓖.scalarlike _) fun b => w _ (listed_mem b) _)
  have chains {t : Set (Exponent n)} (count : t.Countable) :
      ∀ᵐ x ∂S.μ, ∃ c : Chain n, c.IsFixed ∧ ((∃ m, ∀ h ∈ 𝓖.sights, h.UsesOnly m) → c.IsPlanar) ∧ ∀ σ ∈ t, c.val σ = S.order (𝓖.u σ) x := by
    by_cases h : ∃ m, ∀ h ∈ 𝓖.sights, h.UsesOnly m
    · exact (Value.hasPlanar 𝓖 h.choose_spec S t count).mono fun _ ⟨c, f, p, e⟩ => ⟨c, f, fun _ => p, e⟩
    · exact (Value.hasChains 𝓖 S t count).mono fun _ ⟨c, f, e⟩ => ⟨c, f, (absurd · h), e⟩
  filter_upwards [fin, chains (count.union (Set.countable_range φ)), (ae_ball_iff count).2 fun σ _ =>
    (S.ae_finite (IsBoundedSelfAgreeing.bounded (a := fun i => (𝓖.u σ i).rep) (by simpa using 𝓖.scalarlike σ))).and (S.ae_within_rep (𝓖.scalarlike σ))] with x fin ⟨c, f, p, e⟩ w
  exact ⟨c, f, (under (Summable.hasSum ((tsum_enorm_ne_top_iff_summable_norm.1 fin.ne).congr fun i => by rw [e _ (.inr ⟨i, rfl⟩)]; rfl))).1, p,
    fun σ m => e σ (.inl m) ▸ w σ m⟩
end Setting
end Grand
