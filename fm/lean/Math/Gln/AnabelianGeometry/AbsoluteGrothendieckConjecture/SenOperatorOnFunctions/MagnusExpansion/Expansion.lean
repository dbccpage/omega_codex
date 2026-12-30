import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section dif
variable {V : Type} [Group V]

theorem dif_pair {A : Type} [AddCommGroup A] (v u : V) (m : List V) (h : V → A) :
    dif (v :: u :: m) h = dif ((v * u) :: m) h - dif (u :: m) h - dif (v :: m) h := by
  simp only [dif]
  rw [← AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_sub, ← AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_sub]
  congr 1; funext y; simp only [mul_assoc]; abel

theorem dif_succ {A : Type} [AddCommGroup A] (h : V → A) (n : ℕ) (hn : 1 ≤ n)
    (h0 : ∀ l : List V, l.length = n → dif l h = 0) : ∀ l : List V, l.length = n + 1 → dif l h = 0
  | [], hl => by simp only [List.length_nil] at hl; omega
  | [_], hl => by simp only [List.length_cons, List.length_nil] at hl; omega
  | v :: u :: m, hl => by
    simp only [List.length_cons] at hl
    rw [dif_pair, h0 _ (by simp only [List.length_cons]; omega),
      h0 _ (by simp only [List.length_cons]; omega), h0 _ (by simp only [List.length_cons]; omega)]
    simp

end dif

variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {R : ℕ}
  {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}

theorem dif_magnusCoeff_eq_zero_of_length_lt (hμ : IsMagnusSeries₂ p b μ) (l : List V) (w : List (Fin R)) (h : w.length < l.length) :
    dif l (fun z => padicIntToComplexPadic p (μ z w)) = 0 := by
  have e1 := AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.denseSubmonoid_low p hμ l w 1 h
  simp only [mul_one] at e1
  have e2 := AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_map (AddMonoidHom.mk' (padicIntToComplexPadic p) fun x y => by simp only [padicIntToComplexPadic, map_add]) l (fun z => μ z w)
  simp only [AddMonoidHom.mk'_apply] at e2
  rw [e2, e1]; simp [padicIntToComplexPadic]

theorem dif_generators_magnusCoeff (hμ : IsMagnusSeries₂ p b μ) (w' w : List (Fin R)) :
    dif (w'.map fun r => (b r : V)) (fun y => padicIntToComplexPadic p (μ y w)) = if w = w' then 1 else 0 := by
  have e1 := AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_bw_magnus_coordinate p hμ w' w
  have e2 := AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_map (AddMonoidHom.mk' (padicIntToComplexPadic p) fun x y => by simp only [padicIntToComplexPadic, map_add])
    (w'.map fun r => (b r : V)) (fun z => μ z w)
  simp only [AddMonoidHom.mk'_apply] at e2
  rw [e2]
  rw [show AbsoluteGrothendieck.SenOperatorTraceBound.bw b w' = w'.map fun r => (b r : V) from rfl] at e1
  rw [e1]
  split_ifs <;> simp

theorem eq_zero_of_dif_eq_zero (hD : ∀ K : Set V, IsClosed K → 1 ∈ K → (∀ v ∈ K, ∀ r, (b r : V) * v ∈ K) → K = Set.univ)
    (j : ℕ) (h : V → ℂ_[p]) (hc : Continuous h) (h2 : ∀ l : List V, l.length = j + 1 → dif l h = 0)
    (h3 : ∀ s : List (Fin R), s.length ≤ j → dif (s.map fun r => (b r : V)) h = 0) (v : V) : h v = 0 := by
  let C : Set (V → ℂ_[p]) := {h | Continuous h ∧ (∀ l : List V, l.length = j + 1 → dif l h = 0) ∧
    ∀ s : List (Fin R), s.length ≤ j → dif (s.map fun r => (b r : V)) h = 0}
  let K : Set V := ⋂ h ∈ C, {v | h v = 0}
  have hK : K = Set.univ := by
    refine hD K (isClosed_biInter fun h hh => isClosed_eq hh.1 continuous_const) ?_ ?_
    · simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
      intro h hh
      exact hh.2.2 [] (Nat.zero_le _)
    · simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
      intro v hv r h hh
      obtain ⟨h1, h2, h3⟩ := hh
      have e : h ((b r : V) * v) = h v + (fun z => h ((b r : V) * z) - h z) v := by simp
      rw [e, hv h ⟨h1, h2, h3⟩, zero_add]
      refine hv _ ⟨(h1.comp (continuous_const_mul _)).sub h1, fun l hl => ?_, fun s hs => ?_⟩
      · show dif ((b r : V) :: l) h = 0
        exact dif_succ h (j + 1) (by omega) h2 _ (by simp [hl])
      · show dif ((b r : V) :: s.map fun r => (b r : V)) h = 0
        rcases Nat.lt_or_ge s.length j with hlt | hge
        · exact h3 (r :: s) (by simp only [List.length_cons]; omega)
        · exact h2 _ (by simp only [List.length_cons, List.length_map]; omega)
  have hv : v ∈ K := hK ▸ Set.mem_univ v
  simp only [K, Set.mem_iInter, Set.mem_ofPred_eq] at hv
  exact hv h ⟨hc, h2, h3⟩

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
