import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.TestProfileCells
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Counts

noncomputable section
namespace FiniteCoverTheory.Converse.Global.Board
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Values Filter Topology MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] {Z : Flow} {w : ℕ} {τ η ρ : ℝ} {χ : Z → ℝ} {X X' : L.Sub Unit} (B : Board L Z)

structure Low (w : ℕ) (τ : ℝ) (χ : Z → ℝ) : Prop where
  isOpen : IsOpenProfile χ
  pos_le (z) : 0 < χ z → Z.pos z ≤ B.a - 1
  mass_eq : mass χ = w - B.top + τ

def count (K : (Z → ℝ) → L.Sub Unit) (w : ℕ) (τ : ℝ) : ℝ := w * rk (B.poly K ⊓ K (constIndicatorProfile (w - B.top + τ) (Z.pos ⁻¹' Ioo (B.a - 2) (B.a - 1))))

theorem low_slab_preimage_Ioo (n : 0 < w) (l : -B.top ≤ τ) : B.Low w τ (constIndicatorProfile (w - B.top + τ) (Z.pos ⁻¹' Ioo (B.a - 2) (B.a - 1))) :=
  have p : 0 < w - B.top + τ := by linarith [B.top_lt, show (1 : ℝ) ≤ w from mod_cast n]
  ⟨isOpenProfile_slab_preimage_Ioo p.le .., fun _ m => ((slab_pos_iff_mem p).1 m).2.le, by norm_num [Values.mass_constIndicatorProfile_preimage]⟩

theorem low_smul (n : 0 < w) (l : -B.top ≤ τ) (o : IsOpenProfile χ) (m : mass χ = 1) (k : ∀ z, 0 < χ z → Z.pos z ≤ B.a - 1) :
    B.Low w τ ((w - B.top + τ) • χ) :=
  have p : 0 ≤ w - B.top + τ := by linarith [B.top_lt, show (1 : ℝ) ≤ w from mod_cast n]
  ⟨o.smul p, fun z q => k z (pos_of_mul_pos_right q p), by simp [m]⟩

theorem count_comap {Z'} (f : Onto Z' Z) {K K'} (e : ∀ ψ, K' (ψ ∘ f) = K ψ) : (B.comap f).count K' = B.count K := by
  ext w τ; rw [count, count, B.poly_comap f e, ← e]; congr 4; ext z; simp [constIndicatorProfile, indicator, f.pos_hom, top]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : Motives.Curve D Z)

abbrev farAvg (p : ℝ × ℝ) : L.SubspaceFlag := B.avg C (place p) p.1 (Z.real p.2)

def Under (w : ℕ) (τ : ℝ) (X : L.Sub Unit) : Prop :=
  ∀ σ < τ, ∀ ε > 0, ∀ᶠ p in far, w * exc X (C.K w (probe C p) ⊔ B.farAvg C p σ) ≤ ε * mass (probe C p)

variable {B C}

theorem Under.sup (h : B.Under C w τ X) (k : B.Under C w τ X') : B.Under C w τ (X ⊔ X') := fun σ l ε p =>
  ((h σ l _ (half_pos p)).and (k σ l _ (half_pos p))).mono fun _ h => by grw [excess_sup_le₂]; linarith

theorem Under.bot : B.Under C w τ ⊥ := fun _ _ ε p => (far_share C one_pos).mono fun _ h => by
  rw [excess_eq_zero₂.2 bot_le, mul_zero]; exact (mul_pos p h.1).le

namespace Fits
variable (h : B.Fits C) (n : 0 < w) (t : τ ∈ Ico (-B.top) B.top)
include h n t

theorem rk_piece (l : B.Low w τ χ) : w * rk (B.poly (C.K w) ⊓ C.K w χ) = B.count (C.K w) w τ := by
  have free {χ} (l : B.Low w τ χ) : (h.back n).Free χ := fun i z z' a b => by linarith [(B.subset i ((slab_pos_iff_mem B.μ_pos).1 a)).1, l.2 z' b]
  have k {χ χ'} (l : B.Low w τ χ) (l' : B.Low w τ χ') :=
    Stepanov.rk_free l.1 l'.1 (free l) (free l') (l.3.trans l'.3.symm).le (by linarith [l'.3, t.2])
  rw [count, ← h.sections_eq n, (k l (B.low_slab_preimage_Ioo n t.1)).antisymm (k (B.low_slab_preimage_Ioo n t.1) l)]

theorem tendsto_surplus : Tendsto (fun p => surplus (B.farAvg C p) τ) far (𝓝 (B.count (C.K w) w τ)) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨δ, δ0, l⟩ := exists_between (lt_min one_half_pos (by positivity : 0 < ε / (1000 * w)))
  rw [lt_min_iff, lt_div_iff₀ (c := 1000 * (w : ℝ)) (by positivity)] at l
  filter_upwards [h.far_sees n ⟨δ0, l.1.le⟩, eventually_isTestProfile_of_far C, far_small (by positivity : 0 < δ ^ 2 / 4), eventually_le_mass_testProfile_pow_mul_exp C 1 (pow_pos δ0 4) (h.back n).cost,
    far_share C n] with q s P small large m
  obtain ⟨ϑ, o, one, low, X, -, k, -⟩ := exists_filling s (P.widen small.2 (by nlinarith)) (by simpa using large) (B.a - 1)
  rw [h.top_eq, h.sections_eq] at k
  replace k := (k τ t).2.2
  rw [h.rk_piece n t (B.low_smul n t.1 o one low), abs_sub_comm] at k
  simp only [meanAbove, Finset.univ_unique, Finset.sum_singleton, mul_div_cancel_left₀ _ m.1.ne'] at k
  exact k.trans_lt (by linarith)

theorem count_eq : B.count (C.K w) w τ = B.count (C.K 1) 1 τ := tendsto_nhds_unique (h.tendsto_surplus n t) (h.tendsto_surplus one_pos t)

omit t in
theorem bdl_poly_K : Bdl (B.poly (C.K w)) := h.sections_eq n ▸ (h.back n).isSections.bdl

theorem under_piece (l : B.Low w τ χ) (b : Bdl (C.K w χ)) : B.Under C w τ (B.poly (C.K w) ⊓ C.K w χ) := fun σ lt ε p => by
  have w0 : (0 : ℝ) < w := mod_cast n
  obtain ⟨δ, δ0, k⟩ := exists_between (lt_min one_half_pos (lt_min (div_pos (sub_pos.2 lt) w0) (by positivity : 0 < ε / 200)))
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ w0] at k
  have m : mass χ < w := by linarith [l.3, t.2]
  have bX := Bdl.inf (h.bdl_poly_K n) b
  set X := B.poly (C.K w) ⊓ C.K w χ
  filter_upwards [h.far_sees n ⟨δ0, k.1.le⟩, far_vanishes C l.1 ((C.bdl_K l.1 m).1 b) m (by positivity : 0 < δ ^ 2 * w), far_small one_pos,
    eventually_le_mass_testProfile_pow_mul_exp C 2 (by positivity : 0 < ε / 2 * δ ^ 2) (w * ht X), far_share C n] with q s z small large ⟨m0, _⟩
  set H := δ ^ 2 * mass (probe C q) * exp (place q)
  have le := trim_le bX H
  have a := Stepanov.below (τ := τ) (X := trim H X) s (h.sections_eq n ▸ le.trans inf_le_left)
    (fun _ => (z.of_le (trimmed_trim bX H).bdl (le.trans inf_le_right)).mono (fun r ⟨x, a, e⟩ => by
      rw [mem_ofPred_eq, Finsupp.smul_apply, load_apply, ite_eq_right fun c => by rw [place] at c; linarith [c.1, l.2 x a, small.2], smul_zero])
      (by rw [h.top_eq, l.3])) (by simpa using trimmed_trim bX H)
  simp only [Finset.univ_unique, Finset.sum_singleton] at a
  have b : w * exc X (trim H X) ≤ ε / 2 * mass (probe C q) := le_of_mul_le_mul_left (a := H) (by
    rw [excess_of_ge₂ le, mul_left_comm]; grw [rk_sub_trim_le bX H]; simp only [H]; linarith) (by positivity)
  grw [excess_triangle₄ _ (trim H X), mul_add, b, excess_mono₃ le_rfl (sup_le_sup_left ((B.farAvg C q).step_le (by linarith : σ ≤ τ - δ * w)) _)]
  unfold farAvg avg; nlinarith

omit t in
theorem thin_of_under (b : Bdl X) (u : B.Under C w τ X) (p : 0 < η) (l : -B.top ≤ τ - 2 * η) (l' : τ ≤ B.top)
    (k : B.count (C.K 1) 1 (τ - 2 * η) - B.count (C.K 1) 1 (τ - η) ≤ η * ρ) : Thin (C.K w) w ρ X := thin_of_far C b fun ε e => by
  have t := ((h.tendsto_surplus one_pos ⟨l, by linarith⟩).sub (h.tendsto_surplus (τ := τ - η) one_pos ⟨by linarith, by linarith⟩)).eventually_le_const
    (u := η * (ρ + ε / 2)) (by nlinarith)
  filter_upwards [t, u (τ - η) (by linarith) _ (half_pos e), far_share C n, h.far_sees n ⟨one_half_pos, le_rfl⟩] with q t u ⟨m0, eq⟩ s
  have r : rk (B.farAvg C q (τ - η)) ≤ ρ + ε / 2 :=
    le_of_mul_le_mul_left (by linarith [le_surplus_sub (B.farAvg C q) (by linarith : τ - 2 * η ≤ τ - η)]) p
  have a : w * (rk (C.K w (probe C q) ⊔ B.farAvg C q (τ - η)) - _) = _ * rk (B.farAvg C q (τ - η)) := s.rk_sup () (τ - η)
  refine le_of_mul_le_mul_right ?_ m0
  grw [← eq, excess_triangle₄ _ (C.K w (probe C q) ⊔ B.farAvg C q (τ - η)), mul_add, u, excess_of_ge₂ le_sup_left, a, r]; linarith

end Fits

structure IsSlope (b : ℝ) (k r : ℝ → ℝ) : Prop where
  anti : Antitone r
  mem (τ : ℝ) : r τ ∈ Icc 0 1
  le : ∀ τ ∈ Ico (-b) b, ∀ σ ∈ Ico (-b) b, k τ - k σ ≤ (σ - τ) * r τ
  bounds : ∀ τ ∈ Ico (-b) b, k τ ∈ Icc (-τ) (b - τ)

theorem Fits.exists_slope (h : B.Fits C) : ∃ r, IsSlope B.top (B.count (C.K 1) 1) r := by
  choose r m t using fun τ => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' ((Ultrafilter.of far).map fun p => rk (B.farAvg C p τ))
    (Ultrafilter.mem_map.2 (univ_mem' fun _ => ⟨rk_nonneg _, rk_le_one _⟩))
  replace t τ : Tendsto (fun p => rk (B.farAvg C p τ)) (Ultrafilter.of far) (𝓝 (r τ)) := t τ
  refine ⟨r, fun a b l => le_of_tendsto_of_tendsto' (t b) (t a) fun _ => antitone_rk _ l, m, fun τ a σ b => le_of_tendsto_of_tendsto'
    (((h.tendsto_surplus one_pos a).sub (h.tendsto_surplus one_pos b)).mono_left (Ultrafilter.of_le far)) ((t τ).const_mul _) fun p => ?_, fun τ a => ?_⟩
  · rcases le_total τ σ with l | l
    exacts [surplus_sub_le _ l, by linarith [le_surplus_sub (B.farAvg C p) l]]
  have l := B.low_slab_preimage_Ioo one_pos a.1
  have e := C.rk_K (w := 1) l.1 (by linarith [l.3, a.2])
  have k := (h.back one_pos).isSections.le_rk
  rw [l.3] at e; rw [h.top_eq, h.sections_eq] at k; rw [count]
  generalize C.K 1 (constIndicatorProfile _ _) = K at e
  simp only [Nat.cast_one, one_mul, div_one] at *
  exact ⟨by linarith [rk_sup_add_inf (B.poly (C.K 1)) K, rk_le_one (B.poly (C.K 1) ⊔ K)], by grw [inf_le_right]; linarith⟩

end FiniteCoverTheory.Converse.Global.Board
