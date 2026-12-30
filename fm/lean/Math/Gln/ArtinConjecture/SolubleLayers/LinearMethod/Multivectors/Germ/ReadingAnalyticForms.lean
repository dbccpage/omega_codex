import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.ReadingDefs
noncomputable section
namespace ArtinSoluble.L.Multivectors.GermScalars
open Filter Topology
open Op hiding Level
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {L : LimitField p} {Λ R A : Type} [CommRing Λ] [IsLocalRing Λ] {Y : Fam.Forms B W L Λ}
  [CommRing R] [Algebra ℂ_[p] R] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A]

theorem le_one {f : Λ →+* Ultra ℂ_[p]} (h : IsPoint f) (a) : ‖f a‖ ≤ 1 := by
  obtain ⟨M, _, -, -, h⟩ := h
  exact not_lt.mp fun l => (pow_unbounded_of_one_lt M l).elim fun n l => l.not_ge (by simpa using h 0 (a ^ n))

theorem norm_le {I : Type} (ℓ : (I → ℂ_[p]) →L[ℂ_[p]] ℂ_[p]) (h : ∀ w : I → Witt p, ‖ℓ (w ·)‖ ≤ 2) {k : I → ℂ_[p]} {M : ℝ} (pos : 0 ≤ M) (le : ∀ i, ‖k i‖ ≤ M) :
    ‖ℓ k‖ ≤ 2 * M := by
  classical
  have : HasSum (fun i => k i • fun j => ((if i = j then 1 else 0 : Witt p) : ℂ_[p])) k := Pi.hasSum.mpr fun j => by
    convert hasSum_ite_eq j (k j) with i
    by_cases e : i = j <;> simp [e]
  rw [← (ℓ.hasSum this).tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun i => by
    rw [map_smul, norm_smul, mul_comm]; exact mul_le_mul (h _) (le i) (norm_nonneg _) zero_le_two

variable {I : ℕ → Type} {ι : Type} [Fintype ι] {ℓ : Y.pts → ∀ m, (I m × ι → ℂ_[p]) →L[ℂ_[p]] ℂ_[p]}
  (h : ∀ w : ∀ m, I m × ι → Witt p, ∃ a, ∀ x, Ultra.HasLim (fun m => ℓ x m (w m ·)) (x.1 a))
include h

theorem ev_le (x) : ∀ᶠ m in NatHyperfilter, ∀ w : I m × ι → Witt p, ‖ℓ x m (w ·)‖ ≤ 2 := by
  by_contra n
  simp only [← Ultrafilter.eventually_not, not_forall, not_le] at n
  obtain ⟨w, hw⟩ := Filter.skolem.mp n
  obtain ⟨a, ha⟩ := h w
  obtain ⟨y, e, -⟩ := Y.lim x x.2
  obtain ⟨m, a, b⟩ := (hw.and ((ha x).eventually_lt (C := 2) (by rw [← e]; exact (le_one y.C.isPoint_ultralimitRing (y.f a)).trans_lt one_lt_two))).exists
  exact a.asymm b

theorem has_tsum (J : Jet Y R A) {σ : Type} {t : σ → ι → ℂ_[p]} (ht : Tendsto t cofinite (𝓝 0)) (k : ∀ m, I m × ι → ℂ_[p])
    (hk : ∀ᶠ m in NatHyperfilter, ∃ w : I m × ι → σ → Witt p, ∀ z, HasSum (fun α => w z α * t α z.2) (k m z)) : ∃ a, J.Has (fun x m => ℓ x m (k m)) a := by
  classical
  obtain ⟨w, hw⟩ := Filter.skolem.mp hk
  refine J.closed fun ε pos => ?_
  obtain ⟨s, hs⟩ := (eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp ht _ (half_pos pos))).exists_finset
  have fin (s : Finset (σ × ι)) : ∃ b, J.Has (fun x m => ℓ x m (∑ j ∈ s, t j.1 j.2 • fun z => ((if z.2 = j.2 then w m z j.1 else 0 : Witt p) : ℂ_[p]))) b := by
    simp only [map_sum, map_smul]
    induction s using Finset.induction with
    | empty => exact ⟨_, J.const 0⟩
    | insert j s n ih =>
      obtain ⟨a, ha⟩ := h fun m z => if z.2 = j.2 then w m z j.1 else 0
      simp only [Finset.sum_insert n]
      exact ⟨_, J.add (J.mul (J.const _) (J.has a _ ha)) ih.choose_spec⟩
  obtain ⟨b, hb⟩ := fin (s ×ˢ .univ)
  refine ⟨_, b, hb, fun x => ?_⟩
  filter_upwards [hw, ev_le h x] with m hw le
  rw [← map_sub]
  refine (norm_le _ le (half_pos pos).le fun z => ?_).trans (by linarith)
  suffices ‖k m z - ∑ α ∈ s, w m z α * t α z.2‖ ≤ ε / 2 by simpa [Finset.sum_product, apply_ite Subtype.val, mul_comm] using this
  rw [← (s.hasSum_iff_compl.mp (hw z)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos pos).le fun α => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Z.wittSubring_le_integers (w ..).2)).trans ((norm_le_pi_norm _ _).trans (not_not.mp (mt (hs _).mpr α.2)).le)

end ArtinSoluble.L.Multivectors.GermScalars
