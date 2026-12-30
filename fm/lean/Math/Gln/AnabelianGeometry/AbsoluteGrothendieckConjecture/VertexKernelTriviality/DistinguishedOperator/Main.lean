import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.DistinguishedOperator.PrimaryPart
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.DistinguishedOperator.TrivialOperatorNeighbourhood
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.OneLevelTrees
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.MarkedExtensionTwoLevels.ConjugateSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation

namespace AbsoluteGrothendieck.LeglessGraphSystems.DistinguishedOperator
open Filter Topology AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.Ba AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj cE)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_normalizer_iff_conjNormal_preserves {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] (π : E →* Γ) {e : E} {X : Subgroup π.ker} :
    e ∈ MarkedGraphOfGroups.ExtensionNormaliser π X ↔ PreservesSubgroup (MulAut.conjNormal e : MulAut π.ker) X := (LevelTreeComparison.Ba.mem_extNormaliser_iff_conj_eq π).trans preserves_iff_autImage_eq.symm

variable (p) in
theorem distinguishedOperator_main : LevelTreeOperatorExists p := by
  intro h hp Γ E _ _ _ _ _ _ π g α β N0 hA
  have hπ : Continuous π := hA.2.1
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage hπ))
  have hκ : Continuous fun z : E × π.ker => (MulAut.conjNormal : E →* MulAut π.ker) z.1 z.2 :=
    ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv).subtype_mk _
  have o : OperatorSystem E (MulAut.conjNormal : E →* MulAut π.ker) π.ker.subtype :=
    ⟨fun e => LevelTreeComparison.Ba.continuous_conjNormal_ker₂ π e, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨S, s0, hS, hkS, hs0, tor, hchi⟩ := h.chi hp Γ E π g 0 α β _ hA
  obtain ⟨σ, τ, e1, e2, e3⟩ := exists_primaryPart_decomposition (p := p) s0
  let χ : E →* ℤ_[p]ˣ := padicCyclotomicChar.comp (Γ.subtype.comp π)
  have hχ : Continuous fun e : E => (χ e : ℤ_[p]) := padicCyclotomicChar_cont.comp (continuous_subtype_val.comp hπ)
  have ce : ∀ e : E, MarkedGraphOfGroups.chE π e = χ e := fun _ => rfl
  have tame := char_pow_pred_eq_one_of_prime_to_p χ hχ fun U hU => (e3 U hU).2
  have p1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have pp : ∀ a : ℕ, 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos
  obtain ⟨a, ha⟩ := (e3 _ (eventually_operator_mul_inv_mem hκ N0.isOpen)).1
  have hσ : σ ^ p ^ a ∈ S := S.pow_mem (e2 S (S.isClosed_of_isOpen hS) hs0) _
  refine ⟨σ ^ p ^ a, MarkedGraphOfGroups.chE π (σ ^ p ^ a), fun j hj hu => ?_, operator_preserves_of_mul_inv_mem (ha a le_rfl).1, fun N hN => ?_⟩
  · refine tor (p ^ a * j * (p - 1)) (Nat.mul_pos (Nat.mul_pos (pp a) hj) p1) ?_
    rw [ce, map_pow, Units.val_pow_eq_pow_val, ← pow_mul] at hu
    rw [ce, ← e1, map_mul, Units.val_mul, mul_pow, pow_mul, hu, mul_comm (p ^ a * j), pow_mul, tame]
    simp
  have : Fact (ClosedGroupLevels.HasFiniteProcyclicOrbit π (N : Subgroup π.ker)) := ⟨hN⟩
  have ax := extension_trees_one_level h.lvl h.one h.k hp π g α β _ hA N
  obtain ⟨oN, -, -, hL⟩ := h.lvl hp Γ E π g 0 α β _ hA N N.isOpen
  obtain ⟨o1, -, -, -, oE, -, -, -, -, -, -, -, -, r, Vs, de, v1, v2, -⟩ := h.one hp Γ E π g 0 α β _ hA N N.isOpen
  obtain ⟨-, hK⟩ := h.k hp Γ E π g 0 α β _ hA N N.isOpen
  obtain ⟨n1, -, -, n4, -⟩ := h.nde hp Γ E π g 0 α β _ hA N N.isOpen
  have eV : ∀ e : E, PreservesSubgroup (MulAut.conjNormal e : MulAut π.ker) N → ∀ V ∈ ClosedGroupLevels.LevelVertices₂ π (nil π.ker) N,
      cA (MulAut.conjNormal e) V ∈ ClosedGroupLevels.LevelVertices₂ π (nil π.ker) N := fun e he V hV => by
    have := (hL e V).1 hV
    rwa [(LevelTreeComparison.Ba.mem_extNormaliser_iff_conj_eq π).1 ((mem_normalizer_iff_conjNormal_preserves π).2 he)] at this
  have eE : ∀ e : E, PreservesSubgroup (MulAut.conjNormal e : MulAut π.ker) N → ∀ V ∈ ClosedGroupLevels.LevelEdges₂ π (nil π.ker) N,
      cA (MulAut.conjNormal e) V ∈ ClosedGroupLevels.LevelEdges₂ π (nil π.ker) N := fun e he V hV => by
    have := (hL e V).2.1 hV
    rwa [(LevelTreeComparison.Ba.mem_extNormaliser_iff_conj_eq π).1 ((mem_normalizer_iff_conjNormal_preserves π).2 he)] at this
  refine ⟨eV, eE, fun C hC => ?_, n4, n1.1 hN, fun V hV => ?_, fun V hV => (o1 V (Or.inl hV)).1,
    fun C V1 V2 hE => (hK V2 hE.2.2.1).2.2.2.2 C (Or.inl hE.1) hE.2.2.2.2.2, ?_, ?_⟩
  · obtain ⟨V1, a1, V2, a2, hne, l1, l2, -⟩ := oE C hC
    exact ⟨V1, V2, hC, a1, a2, hne, l1, l2⟩
  · obtain ⟨i, ⟨u, hu, rfl⟩, -⟩ := v2 V hV
    rw [vertexDegree_conj π _ hu, vertexDegree_eq_of_rank π _ (v1 i).2.2]
    exact VertexKernelTriviality.MarkedExtensionTwoLevels.Rk_Op_cj_of_mem_nz p (le_normaliser_self _ hu) (v1 i).2.2
  · have hKo : IsOpen {e : E | PreservesSubgroup (MulAut.conjNormal e : MulAut π.ker) N} := by
      convert oN using 1
      exact Set.ext fun e => (mem_normalizer_iff_conjNormal_preserves π).symm
    obtain ⟨b, hb⟩ := (e3 _ (operators_near_one_act_by_conj o hκ continuous_subtype_val (td0 p π (nil π.ker)) N.isOpen hKo
      (fun e he C V1 V2 hE => ⟨eE e he _ hE.1, eV e he _ hE.2.1, eV e he _ hE.2.2.1,
        fun h' => hE.2.2.2.1 (autImage_inj h'), autImage_mono _ hE.2.2.2.2.1, autImage_mono _ hE.2.2.2.2.2⟩)
      (fun C V1 V2 hE => ⟨(o1 C (Or.inr (Or.inl hE.1))).1, (o1 V1 (Or.inl hE.2.1)).1, (o1 V2 (Or.inl hE.2.2.1)).1⟩)
      ax.finE)).1
    refine ⟨b, ?_⟩
    rw [← pow_mul, ← pow_add]
    exact (hb (a + b) (Nat.le_add_left b a)).1
  · intro C V1 V2 hE m i k1 k2 k3 k ψ hψ c c' hc hc'
    have e : MarkedGraphOfGroups.chE π (π.ker.subtype m * (σ ^ p ^ a) ^ i) = MarkedGraphOfGroups.chE π (σ ^ p ^ a) ^ i := by
      have : χ (π.ker.subtype m) = 1 := by
        show padicCyclotomicChar (Γ.subtype (π (m : E))) = 1
        rw [m.2, map_one, map_one]
      rw [ce, ce, map_mul, this, one_mul, map_pow, Units.val_pow_eq_pow_val]
    rw [← e]
    exact hchi _ (S.mul_mem (hkS m.2) (S.pow_mem hσ i)) N N.isOpen C hE.1 V2 hE.2.2.1 hE.2.2.2.2.2
      ⟨⟨(mem_normalizer_iff_conjNormal_preserves π).2 k1, (mem_normalizer_iff_conjNormal_preserves π).2 k2⟩, (mem_normalizer_iff_conjNormal_preserves π).2 k3⟩ k ψ hψ c c' hc hc'

end
end AbsoluteGrothendieck.LeglessGraphSystems.DistinguishedOperator
