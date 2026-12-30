import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Value
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function

theorem distinctLegsCount_of_twistedTraceComparison : E0 → L0 → L2 → L3 → TwistedTraceComparison → WeightLiftsMatch → DistinctLegsProduct → DistinctLegsCount := by
  rintro h l0 l2 l3 hC hW hT ka K _ _ _ X Om _ _ k hX hk ac D N' hD hP r l Φ' Φ ⟨-, hl⟩ nd ho ⟨W', w', H'⟩ ⟨W, w, H⟩ e' e
  have h1 := (h ka K X ℚ 1 hX le_rfl).1
  have p1 : IsPullbackDivisor (one ka K) D.N D.N := fun x V h => by rw [show V = x from Subtype.ext h]
  obtain ⟨T, F', F, a, b, c, -⟩ : ∃ T F' F, IsProductOfLocalFunctions X D.N T (kr (l.map (·.1)) Φ') F' ∧ IsProductOfLocalFunctions (one ka K) D.N T (kr (l.map (·.2)) Φ) F ∧
      (∀ x ∈ T, HasMatchingOrbitalIntegrals X x (D.N x) (F' x) (F x)) ∧ ∀ x ∈ T, x ∈ D.T ∨ x ∈ l.map (·.2.1) := by
    clear e e'
    induction l with
    | nil =>
      refine ⟨_, _, _, H', H, fun x hx => ?_, fun x hx => .inl hx⟩
      obtain ⟨a, b⟩ := ((hW ka K (one ka K) Om k h1 hk ac D _ hD p1).1 x hx).2 (D.W x) fun c _ κ _ γ γ' p q => by
        rw [show c = γ from (mul_one c).symm.trans p, show γ' = κ from Units.ext (sub_left_injective (q.trans (Finset.sum_range_one _)))]
      have m := l2 ka K X Om k hX hk x _ _ _ _ (nl_and_subset_of_mem_support hD hx).1 (((hW ka K X Om k hX hk ac D _ hD hP).1 x hx).2 _ (w' x hx)).1 a
      rw [show wt (one ka K) x (D.N x) (D.J x) (D.W x) = wt (one ka K) x (D.N x) (D.J x) (W x) from
        funext fun δ => if_ctx_congr Iff.rfl (fun p => by rw [b _ (w x hx) δ p]) fun _ => rfl] at m
      unfold bx
      split_ifs
      · have := l0 ka K X Om k hX hk x _ _ _ (D.t ^ (D.M * r)) m
        rwa [← zpow_natCast, ← _root_.zpow_mul, mul_assoc, mul_comm r] at this
      · exact m
    | cons y l ih =>
      rw [List.map_cons, List.nodup_cons] at nd
      obtain ⟨T, F', F, a, b, c, d⟩ := ih (fun a p => hl a (List.mem_cons_of_mem _ p)) nd.2 fun a p => ho a (List.mem_cons_of_mem _ p)
      obtain ⟨⟨V, j⟩, x, i⟩ := y
      obtain ⟨o1, o2⟩ := ho _ List.mem_cons_self
      obtain ⟨o3, o4⟩ := hl (V, j) List.mem_cons_self
      have hx : x ∉ T := fun p => (d x p).elim (fun q => o4 x q o1) nd.1
      refine ⟨_, _, _, (hT ka K X Om k hX hk _ _ _ _ x V j a o1).1 hx, (hT ka K (one ka K) Om k h1 hk _ _ _ _ x x i b rfl).1 hx, fun y hy => ?_, fun y hy => ?_⟩
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · rw [update_self, update_self, a.2.1 _ hx, show (lg (one ka K) y y i : G (one ka K) k → Om) = fj y i from
            funext fun _ => if_pos fun _ h e => (e (Subtype.ext h)).elim]
          exact l3 ka K X Om k hX hk y V j i o1 o3 o2
        · have : y ≠ x := fun p => hx (p ▸ hy)
          rw [update_of_ne this, update_of_ne this]; exact c y hy
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact .inr List.mem_cons_self
        · exact (d y hy).imp_right (List.mem_cons_of_mem _)
  exact (hC ka K X Om k hX hk _ _ _ _ _ _ _ D.z D.M hP a b c e' e).2
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
