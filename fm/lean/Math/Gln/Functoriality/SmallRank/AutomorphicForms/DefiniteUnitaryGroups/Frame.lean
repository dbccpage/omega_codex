import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.OrdersInSplitAlgebra

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix Filter

namespace DefiniteUnitaryGroup

theorem tFrame : TFrame := by
  intro n E _ _ _ B _ _ _ _ _ C S hn hD hN hS hH
  classical
  let e := Module.finBasisOfFinrankEq E B hD.dim
  obtain ⟨T₀, hT₀, hg⟩ := good_ae hn e
  let T : Set (Pl E) := S ∪ T₀ ∪ conjPlace E ⁻¹' T₀
  have hT : T.Finite := (S.finite_toSet.union hT₀).union (hT₀.preimage cPl_inj.injOn)
  have hSc : ∀ w, conjPlace E w ∈ S → w ∈ S := fun w h => cPl_cPl w ▸ (hD.spl _ h).2
  have hTc : ∀ w, conjPlace E w ∈ T → w ∈ T := by
    rintro w ((h | h) | h)
    exacts [.inl (.inl (hSc w h)), .inr h, .inl (.inr (by simpa [cPl_cPl] using h))]
  let P : ∀ w, Subring (LocalAlgebraAt B w) → Prop := fun w O =>
    (w ∉ S → ∃ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), (O : Set _) = ordOf B ψ) ∧
    (w ∈ S → ∀ x, x ∈ O ↔ Valued.v (reducedNorm₂ n (Ew E w) x) ≤ 1) ∧ IsOpen (O : Set (LocalAlgebraAt B w)) ∧
    IsCompact (O : Set (LocalAlgebraAt B w)) ∧ (w ∉ T → ∀ x, x ∈ O ↔ x ∈ localBasisLattice e w)
  have hP : ∀ w ∉ S, ∀ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w),
      (w ∉ T → ordOf B ψ = localBasisLattice e w) → P w (matrixOrderSubring ψ) := fun w hw ψ h =>
    ⟨fun _ => ⟨ψ, rfl⟩, fun h => absurd h hw, (ord_top ψ).1, (ord_top ψ).2,
      fun h' => Set.ext_iff.1 (h h')⟩
  have s1 : ∀ w, ∃ O, P w O ∧ (w ∈ T → ∀ h : conjPlace E w = w, ∀ x ∈ O, localDagger C h x ∈ O) := fun w => by
    by_cases hw : w ∈ S
    · obtain ⟨L⟩ := hS w hw
      exact ⟨L.O, ⟨fun h => absurd hw h, fun _ => L.mem, L.opn, L.cpt,
        fun h => absurd (.inl (.inl hw)) h⟩, fun _ h => absurd h (hD.spl w hw).1⟩
    obtain ⟨ψ₀⟩ := hD.split w hw
    by_cases hw' : w ∈ T
    · by_cases hc : conjPlace E w = w
      · obtain ⟨H, ψ, h1, -⟩ := hH w hc
        refine ⟨_, hP w hw ψ fun h => absurd hw' h, fun _ h x hx => ?_⟩
        have := h1 (singleAdelicAlgebra w x) (by rwa [pr_singleAdelicAlgebra])
        rwa [pr_dagger_eq_localDagger C h, pr_singleAdelicAlgebra] at this
      · exact ⟨_, hP w hw ψ₀ fun h => absurd hw' h, fun _ h => absurd h hc⟩
    · obtain ⟨ψ, hψ⟩ := (hg w fun h => hw' (.inl (.inr h))).2 ψ₀
      exact ⟨_, hP w hw ψ fun _ => hψ, fun h => absurd h hw'⟩
  choose O₀ hO₀ hO₀' using s1
  let r : Pl E → Pl E → Prop := WellOrderingRel
  let Q : Pl E → Prop := fun w => w ∈ T ∧ w ∉ S ∧ r (conjPlace E w) w
  have s2 : ∀ w, ∃ O, P w O ∧ (Q w → ∀ x, x ∈ O ↔ localDagger C rfl x ∈ O₀ (conjPlace E w)) ∧
      (¬ Q w → O = O₀ w) := fun w => by
    by_cases hq : Q w
    · obtain ⟨ψ, hψ⟩ := (hO₀ (conjPlace E w)).1 fun h => hq.2.1 (hSc w h)
      obtain ⟨ψ', hψ'⟩ := transport C rfl ψ
      exact ⟨_, hP w hq.2.1 ψ' fun h => absurd hq.1 h,
        fun _ x => (hψ' x).trans (Set.ext_iff.1 hψ _).symm, fun h => absurd hq h⟩
    · exact ⟨_, hO₀ w, fun h => absurd h hq, fun _ => rfl⟩
  choose O hO hQ hQ' using s2
  choose ψ hψ using fun w => (hO w).1
  have s3 : ∀ w, ∃ N : ℕ, 0 < N ∧ (∀ x ∈ localBasisLattice e w, N • x ∈ O w) ∧ ∀ x ∈ O w, N • x ∈ localBasisLattice e w :=
    fun w => by
      obtain ⟨N, h1, h2⟩ := exists_N (lat_top e w).2 (O w).toAddSubgroup (hO w).2.2.1
      obtain ⟨M, h3, h4⟩ := exists_N (hO w).2.2.2.1 (localBasisLattice e w) (lat_top e w).1
      exact ⟨N * M, mul_pos h1 h3, fun x hx => by rw [mul_comm, mul_smul]; exact nsmul_mem (h2 x hx) _,
        fun x hx => by rw [mul_smul]; exact nsmul_mem (h4 x hx) _⟩
  choose N hN0 hN1 hN2 using s3
  refine ⟨⟨O, ψ, hψ, fun w => (hO w).2.1, fun w => (hO w).2.2.1, fun w x hx => ?_,
    e, ∏ w ∈ hT.toFinset, N w, Finset.prod_pos fun w _ => hN0 w, fun w x => ?_⟩⟩
  · by_cases hw : w ∈ S
    · rw [(hO _).2.1 (hD.spl w hw).2, valuation_reducedNorm_pr_dagger C hN, ← (hO w).2.1 hw]; exact hx
    rw [pr_dagger_eq_localDagger C rfl]
    generalize pr B w x = y at hx
    by_cases hw' : w ∈ T
    swap
    · rw [(hO _).2.2.2.2 fun h => hw' (hTc w h)]
      exact localDagger_mem_latW C e rfl (hg _ fun h => hw' (.inr h)).1 (((hO w).2.2.2.2 hw' y).1 hx)
    rcases trichotomous_of r (conjPlace E w) w with h | h | h
    · rw [hQ' _ fun hq => asymm_of r h (by simpa only [cPl_cPl] using hq.2.2)]
      exact (hQ w ⟨hw', hw, h⟩ y).1 hx
    · have hq : ¬ Q w := fun hq => irrefl_of r w (by simpa only [h] using hq.2.2)
      have : ∀ u (h' : conjPlace E w = u), u = w → localDagger C h' y ∈ O u := by
        rintro u h' rfl
        rw [hQ' _ hq] at hx ⊢
        exact hO₀' _ hw' h' y hx
      exact this _ rfl h
    · rw [hQ' _ fun hq => asymm_of r h hq.2.2] at hx
      rw [hQ _ ⟨hTc _ (by rwa [cPl_cPl]), fun h => hw (hSc w h), by rwa [cPl_cPl]⟩]
      have : ∀ u (h' : conjPlace E (conjPlace E w) = u), u = w → localDagger C h' (localDagger C rfl y) ∈ O₀ u := by
        rintro u h' rfl
        rwa [localDagger_localDagger]
      exact this _ rfl (cPl_cPl w)
  · have key : (x ∈ localBasisLattice e w → (∏ w ∈ hT.toFinset, N w) • x ∈ O w) ∧
        (x ∈ O w → (∏ w ∈ hT.toFinset, N w) • x ∈ localBasisLattice e w) := by
      by_cases hw : w ∈ T
      · rw [← Finset.prod_erase_mul _ _ (hT.mem_toFinset.2 hw), mul_smul]
        exact ⟨fun h => nsmul_mem (hN1 w x h) _, fun h => nsmul_mem (hN2 w x h) _⟩
      · exact ⟨fun h => nsmul_mem (((hO w).2.2.2.2 hw x).2 h) _,
          fun h => nsmul_mem (((hO w).2.2.2.2 hw x).1 h) _⟩
    refine ⟨fun h => nsmul_eq_mul _ x ▸ key.1 h, fun h i => ?_⟩
    have := key.2 h i
    rwa [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at this

end DefiniteUnitaryGroup
