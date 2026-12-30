import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.FiniteCuspExponent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.CocycleRoots

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k}
  {m : ℕ} {x : Fin (m + 3) → E} {K : Type} [Field K] [Algebra k K] {y : Fin (m + 2) → K} {Ω : Type}
  [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]
  {ι : Kb k →+* Ω} {N : Subgroup E} [N.Normal] {π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N} {M : ℕ+}

theorem exists_uniform_unit_cusp_exponent [CharZero K] (hK : Kum_Cut) (hG : InertiaMovesRootsAtPoint) (hGI : InertiaMovesRootsAtInfinity) (hε : Eps ε) (hm : Mark pr x)
    (hy : Function.Injective y) (hL : L0d pr x K y ι N π) (hk : KilledByCharacters pr N M) :
    ∃ (O : Fin (m + 2) → ValuationSubring Ω) (f x' : Fin (m + 2) → E) (ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω))
      (r : Fin (m + 2) → Ω) (h : ZMod M), Dat pr x K y N π M (ι (ε M)) O f x' ν r ∧ IsUnit h ∧
      ∀ c : Fin (m + 2), ∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → l (x' c) = h * l (x c.castSucc) := by
  have hζ : IsPrimitiveRoot (ι (ε M)) (M : ℕ) := (hε.1 M).map_of_injective ι.injective
  obtain ⟨O, f, x', ν, r, hD⟩ := exists_inertia_generator_data hG hL hζ
  choose la hla hv using fun c : Fin (m + 2) => exists_character_dual_cusp hm c M
  have hNk := le_ker_of_compatible_action hL.2.2.1
  refine ⟨O, f, x', ν, r, la 0 (x' 0), hD, isUnit_cusp_exponent hK hm hy hL hk hζ hD 0 (hla 0) (hv 0), fun c l hl => ?_⟩
  rw [character_eq_mul_of_mem_closedCyclic_sup hm hNk hk (hla c) (by rw [hv c c, if_pos rfl]) (hD c).2.2.2.2.2.1 l hl,
    finite_cusp_exponents_eq hK hGI hm hy hL hk hζ hD la hla hv c 0]

omit [CompactSpace E] [TotallyDisconnectedSpace E] in
theorem line_of_uniform_exponent {O : Fin (m + 2) → ValuationSubring Ω} {f x' : Fin (m + 2) → E}
    {ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)} {r : Fin (m + 2) → Ω} {h : ZMod M} (hL : L0d pr x K y ι N π)
    (hk : KilledByCharacters pr N M) (hn : Nrm pr.ker N M x) (hD : Dat pr x K y N π M (ι (ε M)) O f x' ν r)
    (hh : ∀ c : Fin (m + 2), ∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → l (x' c) = h * l (x c.castSucc)) :
    Line pr ε x K y M h :=
  ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, N, inferInstance, π, hL.1, hk,
    hn, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun c => ⟨O c, f c, x' c, ν c, (hD c).1, (hD c).2.1.1, (hD c).2.1.2,
      (hD c).2.2.1, (hD c).2.2.2.1, (hD c).2.2.2.2.1, hh c⟩⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
