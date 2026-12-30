import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.ContractedGraph

namespace AbsoluteGrothendieck.LevelTreeComparison.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n}

theorem exists_injective_fin_missing_point {m : ℕ} (w : Fin m) : ∃ (m' : ℕ) (φ : Fin m' → Fin m), m = m' + 1 ∧ Function.Injective φ ∧
    (∀ v, (∃ u, φ u = v) ↔ v ≠ w) ∧ ∀ f : Fin m → ℕ, ∑ v, f v = f w + ∑ u, f (φ u) := by
  obtain _ | m := m
  · exact w.elim0
  exact ⟨m, w.succAbove, rfl, Fin.succAbove_right_injective, fun v => Fin.exists_succAbove_eq_iff,
    fun f => Fin.sum_univ_succAbove f w⟩

theorem exists_nonloop_edge_at_bivalent_vertex {g : ℕ} (hg : 3 ≤ 2 * g + n) (hC : G.Conn p)
    (hN : ∑ v : Fin (G.r + 1), (2 * G.gv v + G.nv v) + 2 = 2 * g + n + 2 * (G.r + 1)) {w : Fin (G.r + 1)}
    (hw : Mid G w) : ∃ (e : Fin k) (s : Bool), G.vx (Sum.inl (e, s)) = w ∧ G.vx (Sum.inl (e, !s)) ≠ w := by
  by_contra hno
  push Not at hno
  have h1 : ∀ u, u = w := fun u => by
    have h := hC (fun u _ => if u = w then 1 else 0) (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl)
      (fun e _ => if_congr ⟨hno e false, hno e true⟩ rfl rfl) w u 1 1
    by_contra hne
    simp [hne] at h
  have h2 : G.r = 0 := by
    have h := congrArg Fin.val ((h1 (Fin.last _)).trans (h1 0).symm)
    simpa using h
  rw [Finset.sum_eq_single w (fun b _ hb => absurd (h1 b) hb) (fun h => absurd (Finset.mem_univ _) h),
    hw.1, hw.2.1] at hN
  omega

theorem exists_other_flag_of_two_flags {w : Fin (G.r + 1)} (hw : G.nv w = 2) (b1 : GraphFlag k n) (h1 : G.vx b1 = w) :
    ∃ b2 : GraphFlag k n, G.vx b2 = w ∧ b2 ≠ b1 ∧ ∀ b, G.vx b = w → b = b1 ∨ b = b2 := by
  have hc : Nat.card {b : GraphFlag k n // G.vx b = w} = 2 := by rw [← Nat.card_congr (G.ev w), Nat.card_fin, hw]
  obtain ⟨b2, h2, h3⟩ := (Nat.card_eq_two_iff' ⟨b1, h1⟩).1 hc
  refine ⟨b2.1, b2.2, fun h => h2 (Subtype.ext h), fun b hb => ?_⟩
  by_cases h : b = b1
  · exact Or.inl h
  · exact Or.inr (congrArg Subtype.val (h3 ⟨b, hb⟩ fun h' => h (congrArg Subtype.val h')))

theorem flagInclusion_injective {ε : Fin k' → Fin k} (h : Function.Injective ε) : Function.Injective (flagInclusion n ε) :=
  (h.prodMap Function.injective_id).sumMap Function.injective_id

theorem mem_range_flagInclusion_iff {ε : Fin k' → Fin k} {e0 : Fin k} (h : ∀ e, (∃ u, ε u = e) ↔ e ≠ e0) (s0 : Bool) (b : GraphFlag k n) :
    (∃ b', flagInclusion n ε b' = b) ↔ b ≠ Sum.inl (e0, s0) ∧ b ≠ Sum.inl (e0, !s0) := by
  constructor
  · rintro ⟨⟨e, s⟩ | j, rfl⟩
    · have h1 := (h _).1 ⟨e, rfl⟩
      simp [flagInclusion, h1]
    · simp [flagInclusion]
  · rintro ⟨h1, h2⟩
    rcases b with ⟨e, s⟩ | j
    · obtain ⟨u, rfl⟩ := (h e).2 (by
        rintro rfl
        cases s <;> cases s0 <;> simp at h1 h2)
      exact ⟨Sum.inl (u, s), rfl⟩
    · exact ⟨Sum.inr j, rfl⟩

theorem sum_nv_eq_two_mul_add (G : CuspidalGraphOfGroups F k n) : ∑ v, G.nv v = 2 * k + n := by
  have h : ∀ v, G.nv v = Fintype.card {b : GraphFlag k n // G.vx b = v} := fun v => by
    rw [← Fintype.card_congr (G.ev v), Fintype.card_fin]
  simp only [h]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv G.vx)]
  simp [mul_comm]

end
end AbsoluteGrothendieck.LevelTreeComparison.Gd
