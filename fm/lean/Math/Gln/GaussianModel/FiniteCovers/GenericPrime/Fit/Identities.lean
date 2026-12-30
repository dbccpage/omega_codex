import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.LiouvilleFlags
import Gln.GaussianModel.FiniteCovers.CostFunction.CellwiseGates

noncomputable section
namespace FiniteCoverTheory.Generic.Fits
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Real
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {S S' : Finset Nat.Primes} {Δ Δ' ε ε' η c : ℝ}
  {A A' : L.SubspaceFlag} {F F' : PrimePlace L → L.SubspaceFlag}

theorem const (n : S.Nonempty) (p : 0 < Δ) (c : A.In P.ConstW) : Fits P S Δ 0 A fun _ => A :=
  have k : A.In (Neutral ·) := fun t => P.neutral_of_const (c t).1
  ⟨n, p, fun t => P.rat_of_const (c t).1, fun t => (c t).2, fun _ => k, by simp [height_eq_zero.2 k], by simpa using MeanLE.const 0⟩

variable (h : Fits P S Δ ε A F)
include h

theorem nonneg : 0 ≤ ε := h.near.le h.nonempty fun _ _ => .of_forall fun _ => flagDist_nonneg ..

theorem finite : A.height ≠ ⊤ := ne_top_of_le_ne_top (by simp) h.height

theorem height_le : A.height.toReal ≤ ε * (Δ * weight S) :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.nonneg (mul_pos h.pos (weight_pos h.nonempty)).le) (mul_assoc ε .. ▸ h.height)

theorem mono (l : ε ≤ ε') : Fits P S Δ ε' A F :=
  have := h.pos; have := weight_pos h.nonempty
  { h with height := h.height.trans (by gcongr), near := h.near.weaken l }

theorem congr (n : ∀ ω, (F' ω).In (Neutral ·)) (l : ∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, dist (F (q, v)) (F' (q, v)) ≤ η) :
    Fits P S Δ (ε + η) A F' :=
  have e : 0 ≤ η := (MeanLE.const (P := P) η).le h.nonempty fun q m => (l q m).mono fun _ => dist_nonneg.trans
  { h.mono (le_add_of_nonneg_right e) with
    neutral := n
    near := (h.near.add (.const η)).mono le_rfl fun q m => by
      filter_upwards [l q m, ae_order P h.pos q] with v l o
      exact (flagDist_triangle _ _ (F (q, v)) _ o.2).trans (add_le_add le_rfl ((flagDist_le_dist ..).trans l)) }

theorem restrict (s : S' ⊆ S) (n : S'.Nonempty) : Fits P S' Δ (ε * weight S / weight S') A F :=
  { h with
    nonempty := n
    height := h.height.trans_eq (congrArg _ (by have := weight_pos n; field_simp))
    near := h.near.restrict (fun _ => flagDist_nonneg ..) s n }

theorem gate {τ : Aut L} (m : τ ∈ P.Gate) : Fits P S Δ ε (τ • A) fun ω => τ • F ω :=
  ⟨h.nonempty, h.pos, fun t => by simpa using Aut.mem_emb (P.rat_of_const m.1) (h.rat t), fun t => Aut.on_smul m.2 (h.inW t),
    fun ω t => by simpa using h.neutral ω t, by simpa using h.height, by simpa using h.near⟩

theorem smul (p : 0 ≤ c) : Fits P S Δ (c * ε) (c • A) fun ω => c • F ω := by
  refine ⟨h.nonempty, h.pos, h.rat.smul (isLat_class _) c, h.inW.smul (isLat_class _) c, fun ω => (h.neutral ω).smul (isLat_class _) c, ?_,
    (h.near.const_mul p).mono' h.pos le_rfl fun ω r o => ?_⟩
  · rw [height_smul, mul_assoc c, mul_assoc c, ENNReal.ofReal_mul p]; gcongr; exact h.height
  · simp only [r.flagDist_eq o, Flag.map_smul, Flag.dist_smul _ _ p, le_rfl]

variable (k : Fits P S Δ ε' A' F')
include k

theorem add : Fits P S Δ (5 * (ε + ε')) (A + A') fun ω => F ω + F' ω := by
  have p := mul_pos h.pos (weight_pos h.nonempty)
  have e := h.nonneg
  have e' := k.nonneg
  have exact (ω : PrimePlace L) {y z : L.SubspaceFlag} (a : y.In (Neutral ·)) (b : z.In (Neutral ·)) :=
    (isSpec_redMap ω.2 (order P Δ ω)).scales.map_add (y := y) (z := z) fun s t => redAt_inf (a s) (b t)
  have m : MeanLE P S (4 * (ε + ε')) fun ω =>
      dist ((A + A').map (redMap ω.2 (order P Δ ω))) (A.map (redMap ω.2 (order P Δ ω)) + A'.map (redMap ω.2 (order P Δ ω))) := by
    rcases (add_nonneg e e').eq_or_lt' with z | z
    · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg e e').1 z
      have a := height_eq_zero.1 (by simpa using h.height)
      have b := height_eq_zero.1 (by simpa using k.height)
      simpa [exact _ a b] using MeanLE.const 0
    · exact meanLE_add P h.nonempty h.pos h.finite k.finite ((div_lt_iff₀ p).2 (by linarith [h.height_le, k.height_le, mul_pos z p]))
  refine ⟨h.nonempty, h.pos, h.rat.add k.rat (isLat_class _) (P.c.closed_alg _), h.inW.add k.inW (isLat_class _) (On.closed _ _),
    fun ω => (h.neutral ω).add (k.neutral ω) (isLat_class _) (closed_neutral _), ?_,
    (m.add (h.near.add k.near)).mono' h.pos (by linarith) fun ω r o => ?_⟩
  · refine ((height_add_le ..).trans (add_le_add h.height k.height)).trans ?_
    simp only [mul_assoc _ Δ]
    rw [← ENNReal.ofReal_add (mul_nonneg e p.le) (mul_nonneg e' p.le)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · simp only [r.flagDist_eq o]
    rw [exact ω (h.neutral ω) (k.neutral ω)]
    exact (dist_triangle ..).trans (add_le_add le_rfl (dist_add_add_le' ..))

theorem mid : Fits P S Δ (3 * (ε + ε')) (mid A A') fun ω => mid (F ω) (F' ω) :=
  ((h.add k).smul (c := 2⁻¹) (by simp)).mono (by linarith [h.nonneg, k.nonneg])

theorem dist_le (l : ∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, dist (F (q, v)) (F' (q, v)) ≤ η) : dist A A' ≤ η + 3 * (ε + ε') := by
  have m := (meanLE_loss P h.nonempty h.pos h.finite k.finite).weaken (ε' := 2 * (ε + ε')) <| (div_le_iff₀ (mul_pos h.pos (weight_pos h.nonempty))).2
    (by linarith [h.height_le, k.height_le, (A ⊓ A').height.toReal_nonneg, (A ⊔ A').height.toReal_nonneg])
  refine ((m.add ((h.congr k.neutral l).near.add k.near)).le h.nonempty fun q _ => (ae_order P h.pos q).mono fun v o => ?_).trans (by linarith)
  linarith [flagDist_triangle v A (F' (q, v)) A' o.2, flagDist_comm v (order P Δ (q, v)) A' (F' (q, v))]

theorem le_dist (l : ∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, η ≤ dist (F (q, v)) (F' (q, v))) : η ≤ dist A A' + (ε + ε') := by
  refine ((MeanLE.const (dist A A')).add (h.near.add k.near)).le h.nonempty fun q m => ?_
  filter_upwards [l q m, ae_order P h.pos q] with v l ⟨r, o⟩
  have s := isSpec_redMap v (order P Δ (q, v))
  rw [← s.dist_eq fun s t => redAt_inf (h.neutral _ s) (k.neutral _ t)] at l
  simp only [r.flagDist_eq o]
  refine l.trans ((dist_triangle4_left (A.map (redMap v _)) (A'.map (redMap v _)) _ _).trans ?_)
  exact add_le_add (s.dist_le ..) le_rfl

end FiniteCoverTheory.Generic.Fits
