import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.SubadditiveDefect

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Motives MeasureTheory Set Filter Real
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {S : Finset Nat.Primes} {Δ a e η : ℝ} {p : Nat.Primes}
  {N : PrimePlace L → L.Sub Unit} {X K E : L.Sub Unit}

variable (P) in
def Vanishes (p : Nat.Primes) (a : ℝ) (X K : L.Sub Unit) : Prop :=
  ∀ᵐ v ∂placesOver P.D p, redAt v (a * P.D.ord p v) X ≤ redAt v (a * P.D.ord p v) K

theorem Vanishes.mono {X' K'} (h : Vanishes P p a X K) (x : X' ≤ X) (k : K ≤ K') : Vanishes P p a X' K' :=
  Eventually.mono h fun _ l => ((Lax.mono _ x).trans l).trans (Lax.mono _ k)

theorem Vanishes.mean (h : Vanishes P p a X K) (pa : 0 ≤ a) (out : p ∉ S) (n : S.Nonempty) (d : 0 < Δ) (x : Bdl X) (k : Bdl K) :
    MeanLE P S ((ht X + ht K - ht (X ⊓ K) - ht (X ⊔ K) - a * exc X K) / (Δ * weight S))
      fun ω => rk (X ⊔ K) - rk (red P Δ ω X ⊔ red P Δ ω K) := by
  classical
  obtain ⟨δ, i, -, sum, le⟩ := (cost_lengthBound_sup x k).exists_loss P.D
  have w := weight_pos n
  refine ⟨fun q v => δ q v / (Δ * (log q / q)), fun q _ => (i q).div_const _, fun q _ => (le q).mono fun v l => ?_, ?_⟩
  · have := mul_pos d (log_div_pos q)
    exact (le_div_iff₀' this).2 (l _ this)
  · have at_p : a * exc X K ≤ ∫ v, δ p v ∂placesOver P.D p := by
      rcases pa.eq_or_lt with rfl | pa
      · rw [zero_mul]
        exact integral_nonneg_of_ae ((le p).mono fun v l => le_trans (by rw [one_mul, ← excess_spec_sup]; exact exc_nonneg ..) (l 1 one_pos))
      refine le_of_eq_of_le (by simp) (integral_mono_ae (integrable_const (a * exc X K)) (i p) ?_)
      filter_upwards [h, le p] with v z l
      simpa only [sup_eq_right.2 z, Spec.rk_eq, exc] using l a pa
    have := sum (insert p S)
    rw [Finset.sum_insert out] at this
    rw [Finset.sum_congr rfl (g := fun q => (∫ v, δ q v ∂placesOver P.D q) / Δ) fun q _ => by
      have := log_div_pos q; rw [integral_div]; generalize log q / q = t at *; field_simp, ← Finset.sum_div, ← div_div, div_mul_cancel₀ _ w.ne']
    gcongr; linarith

variable (n : S.Nonempty) (d : 0 < Δ) (pa : 0 ≤ a) (out : p ∉ S) (o : ∀ ω, P.IsSubspaceOfW (N ω)) (x : Bdl X) (k : Bdl K) (ok : On P.sites K)
  (ce : P.Const E) (oe : On P.sites E) (c : IsCompl E K) (vx : Vanishes P p a X K) (ve : Vanishes P p a E K)
  (obey : Over P S fun ω => exc (red P Δ ω X) (red P Δ ω (N ω) ⊔ red P Δ ω K) ≤ η)
include n d pa out o x k ok ce oe c vx ve obey

theorem loses_cell : Loses P S Δ N (η + (ht X - ht (X ⊓ K) + 2 * (ht K - a * cork K)) / (Δ * weight S)) (E ⊓ (X ⊔ K)) := by
  have e := P.neutral_of_const ce
  have y := Bdl.sup x k
  have top : E ⊔ (X ⊔ K) = ⊤ := by rw [sup_left_comm, c.sup_eq_top, sup_top_eq]
  have m := mean_nonneg ((ve.mono le_rfl (le_sup_right (a := X))).mean pa out n d e.1 y) n fun ω => excess_spec_sup (red P Δ ω) _ _ ▸ exc_nonneg ..
  refine ⟨n, d, Bdl.inf e.1 y, (((vx.mean pa out n d x k).add (.const η)).add (ve.mean pa out n d e.1 k)).mono ?_ fun q i => ?_⟩
  · simp only [exc, top, c.sup_eq_top, c.inf_eq_bot, e.2, Degrees.ht_top, ht_bot, cork, div_eq_mul_inv] at m ⊢
    linarith
  filter_upwards [obey q i] with v l
  set φ := red P Δ (q, v)
  refine (excess_triangle₄ _ (φ E ⊓ (φ (N (q, v)) ⊔ φ K)) _).trans (add_le_add ?_ ?_)
  · calc _ ≤ exc (φ E ⊓ φ (X ⊔ K)) (φ E ⊓ (φ (N (q, v)) ⊔ φ K)) := excess_mono₃ (φ.inf_le ..) le_rfl
      _ ≤ exc (φ (X ⊔ K)) (φ (N (q, v)) ⊔ φ K) := by simpa using excess_inf_inf (φ E) (φ (X ⊔ K)) (φ E) (φ (N (q, v)) ⊔ φ K)
      _ ≤ _ := (excess_triangle₄ _ (φ X ⊔ φ K) _).trans (add_le_add (excess_spec_sup ..).le
        ((excess_sup_le₂ ..).trans (by rw [excess_eq_zero₂.2 le_sup_right, add_zero]; exact l)))
  · have : φ E ⊓ (φ (N (q, v)) ⊔ φ K) ≤ φ E ⊓ φ K ⊔ φ (N (q, v)) :=
      (inf_le_inf le_sup_left (sup_comm ..).le).trans (inf_sup_redAt (on_redAt oe) (on_redAt ok) (o _)).ge
    refine (excess_mono₃ this le_rfl).trans ((excess_sup_le₂ ..).trans ?_)
    have r := rk_sup_add_inf (φ E) (φ K)
    have r' := rk_sup_add_inf E K
    rw [c.inf_eq_bot, rk_bot] at r'
    rw [φ.rk_eq, φ.rk_eq] at r
    rw [excess_self₃]; linarith [excess_le_rk₂ (φ E ⊓ φ K) (φ (N (q, v)))]

theorem exists_values (cn : (range N).Countable) (rx : P.Rat X) (rk' : P.Rat K) (pe : 0 < e) (pk : 0 < cork K)
    (l : η + (ht X - ht (X ⊓ K) + 2 * (ht K - a * cork K)) / (Δ * weight S) ≤ e ^ 2 * cork K) :
    ∃ Y, P.Rat Y ∧ P.IsSubspaceOfW Y ∧ Loses P S Δ N e Y ∧ exc X (Y ⊔ K) ≤ 2 * e * cork K := by
  obtain ⟨Y, r, w, h, b⟩ := ((loses_cell n d pa out o x k ok ce oe c vx ve obey).mono l).exists_rat_inW_loses cn o
    (P.Rat.inf (P.rat_of_const ce) (P.Rat.sup rx rk')) (by positivity) pe
  have : X ≤ E ⊓ (X ⊔ K) ⊔ K := by rw [inf_comm, inf_sup_assoc_of_le _ le_sup_right, c.sup_eq_top]; simp
  exact ⟨Y, r, w, h, ((excess_mono₃ this le_rfl).trans (excess_sup_right_le ..)).trans (le_of_mul_le_mul_left (by linarith) pe)⟩

end FiniteCoverTheory.Generic.Prime
