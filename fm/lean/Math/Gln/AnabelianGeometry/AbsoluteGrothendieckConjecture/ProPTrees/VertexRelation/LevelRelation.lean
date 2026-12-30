import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.FlagSums
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NoUnitVectorIsJump {F : Type} [Group F] [TopologicalSpace F] {k R : ℕ} (c : Fin k → F) {V : Type}
    [MulAction F V] (r : Fin R → V) (ωs : Fin k × Bool → Fin R) (xs : Fin k × Bool → F) : Prop :=
  ∀ s0, ¬ ∃ h : Fin R → F → ZMod p, (∀ ω, isLocallyConstantHomZMod p (stabilizer F (r ω)) (h ω)) ∧ ∀ s,
    h (ωs (s, true)) ((xs (s, true))⁻¹ * c s * xs (s, true)) -
      h (ωs (s, false)) ((xs (s, false))⁻¹ * c s * xs (s, false)) = if s = s0 then 1 else 0

theorem exists_unit_relation_of_noUnitVectorIsJump (hD : ConnectingMapJumps p) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F))
    (k : ℕ) (c : Fin k → F) (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V)
    (hP : ProP p F) (hS : SurfSys p ⊤ g a b) (hT : isProfiniteTreeModP p c V o t) (R : ℕ) (r : Fin R → V)
    (ωs : Fin k × Bool → Fin R) (xs : Fin k × Bool → F) (hR : Reps c o t r ωs xs)
    (hc : ∀ s, c s ≠ 1) (hN : NoUnitVectorIsJump p c r ωs xs) :
    ∃ ε : Fin k → ℤ_[p]ˣ, ∀ ω l, IsHom p (stabilizer F (r ω)) l →
      ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω),
        ((if f.2 then ε f.1 else -ε f.1 : ℤ_[p]ˣ) : ℤ_[p]) * l ((xs f)⁻¹ * c f.1 * xs f) = 0 := by
  classical
  have hD' := hD F g a b k c V o t hP hS hT R r ωs xs hR hc
  have hex : ∀ m : ℕ, ∃ u : Fin k → ZMod (p ^ m), 1 ≤ m →
      (∀ h : Fin R → F → ZMod (p ^ m), (∀ ω, IsHomModPrimePow p m (stabilizer F (r ω)) (h ω)) →
        ∑ s, u s * (h (ωs (s, true)) ((xs (s, true))⁻¹ * c s * xs (s, true)) -
          h (ωs (s, false)) ((xs (s, false))⁻¹ * c s * xs (s, false))) = 0) ∧
      ∀ s, (((u s).val : ℕ) : ZMod p) ≠ 0 := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨u, h1, h2⟩ := hD' m hm
      refine ⟨u, fun _ => ⟨h1, fun s0 h0 => hN s0 (h2 (fun s => if s = s0 then 1 else 0) ?_)⟩⟩
      rw [Finset.sum_eq_single s0 (fun s _ hs => by rw [if_neg hs, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one, h0]
    · exact ⟨0, fun h => absurd h hm⟩
  choose u hu using hex
  obtain ⟨ε, hε⟩ := lim_padic p u (fun m hm s => (hu m hm).2 s)
  refine ⟨ε, fun ω l hl => ?_⟩
  rw [sum_flags]
  have key := hε (fun s => (if ωs (s, true) = ω then l ((xs (s, true))⁻¹ * c s * xs (s, true)) else 0) -
    (if ωs (s, false) = ω then l ((xs (s, false))⁻¹ * c s * xs (s, false)) else 0)) (fun m hm => by
    have e := (hu m hm).1 (fun ω' => if ω' = ω then fun x => PadicInt.toZModPow m (l x) else fun _ => 0)
      (fun ω' => by
        by_cases h : ω' = ω
        · subst h; rw [if_pos rfl]; exact isHomModPrimePow_toZModPow p m _ l hl
        · rw [if_neg h]; exact isHomModPrimePow_zero p m _)
    rw [← e]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [map_sub]
    congr 1
    · by_cases h : ωs (s, true) = ω
      · simp only [if_pos h]
      · simp only [if_neg h, map_zero]
    · by_cases h : ωs (s, false) = ω
      · simp only [if_pos h]
      · simp only [if_neg h, map_zero])
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : ωs (s, true) = ω <;> by_cases h2 : ωs (s, false) = ω <;>
    simp [h1, h2] <;> ring
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
