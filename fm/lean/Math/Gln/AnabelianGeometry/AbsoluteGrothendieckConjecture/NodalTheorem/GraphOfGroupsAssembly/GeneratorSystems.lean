import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.FiniteQuotientsDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Statement

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem as_gens {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (h : PreAll α β x) : Gens α β x := by
  refine ⟨h.1, PuncturedLineGroup.LineFundamentalGroup.as_dense _ fun N hN hO => ?_⟩
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hO
  have : DiscreteTopology (F ⧸ N) := QuotientGroup.discreteTopology hO
  set H := Subgroup.closure (Set.range α ∪ Set.range β ∪ Set.range x)
  let q := QuotientGroup.mk' N
  have hq : IsLocallyConstant q := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  let K := H.map q
  let a : Fin g → K := fun i => ⟨q (α i), α i, Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩)), rfl⟩
  let b : Fin g → K := fun i => ⟨q (β i), β i, Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩)), rfl⟩
  let ξ : Fin n → K := fun i => ⟨q (x i), x i, Subgroup.subset_closure (Or.inr ⟨i, rfl⟩), rfl⟩
  have r : ∀ {A B : Type} [Group A] [Group B] (φ : A →* B) (a b : Fin g → A) (ξ : Fin n → A),
      φ (rel a b ξ) = rel (fun i => φ (a i)) (fun i => φ (b i)) fun i => φ (ξ i) := fun φ a b ξ => by
    simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]
  have r1 : rel (fun i => q (α i)) (fun i => q (β i)) (fun i => q (x i)) = 1 := by rw [← r, h.1, map_one]
  obtain ⟨t, ⟨t1, t2, t3, t4⟩, -⟩ := h.2 K a b ξ (K.subtype_injective (by rw [r, map_one]; exact r1))
  have e : K.subtype.comp t = q := (h.2 _ _ _ _ r1).unique
    ⟨t1.comp K.subtype, fun i => congrArg Subtype.val (t2 i), fun i => congrArg Subtype.val (t3 i),
      fun i => congrArg Subtype.val (t4 i)⟩ ⟨hq, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine top_le_iff.1 fun f _ => ?_
  obtain ⟨u, hu, e1⟩ := (t f).2
  have e2 : q u = q f := e1.trans (DFunLike.congr_fun e f)
  simpa using mul_mem (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right (QuotientGroup.eq.1 e2))

theorem typeTheorem_of_generators (p : ℕ) [Fact p.Prime] (hT : CurveGroupType.TypeTheorem) (hE : CurveFundamentalGroupGenerators.FundamentalGroupExists) (hC : CurveFundamentalGroupGenerators.PadicAlgClCardContinuum) : TypeTheorem p := by
  intro M _ _ _ _ _ F _ _ _ _ _ _ n b S ρ _ hb hS hc hs hin
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨F0, _, _, _, _, _, _, π, p1, p2, p3⟩ := hE (Qb p) M (AlgebraicClosure M) S
  obtain ⟨α, β, x, -, h1, h2, -⟩ := hT (Qb p) M F0 n b S π (hC p).le ⟨hb, hS⟩ ⟨p1, p2, p3⟩
  let q : F0 →* F := π.liftOfSurjective p2 ⟨ρ, fun γ hγ => hin γ ((p3 γ).1 hγ)⟩
  have hq : ∀ γ : GaM M, q (π γ) = ρ γ := fun γ => π.liftOfRightInverse_comp_apply _ _ _ γ
  have qc : Continuous q := ((p1.isClosedMap.isQuotientMap p1 p2).continuous_iff).2 (by
    rw [show q ∘ π = ρ from funext hq]; exact hc)
  have g := as_gens h1
  refine ⟨fun i => q (α i), fun i => q (β i), fun i => q (x i), ⟨?_, top_le_iff.1 fun f _ => ?_⟩, fun c => ?_⟩
  · have := congrArg q h1.1
    simpa [rel, map_list_prod, List.map_ofFn, Function.comp_def] using this
  · obtain ⟨γ, rfl⟩ := hs f
    rw [← hq]
    refine Subgroup.topologicalClosure_minimal _ (t := Subgroup.comap q (Subgroup.closure (Set.range (fun i => q (α i)) ∪
      Set.range (fun i => q (β i)) ∪ Set.range fun i => q (x i))).topologicalClosure) ((Subgroup.closure_le _).2 ?_)
      (IsClosed.preimage qc (Subgroup.isClosed_topologicalClosure _)) (g.2 ▸ Subgroup.mem_top (π γ))
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))),
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))),
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))]
  · obtain ⟨O, o1, o2⟩ := h2 c
    refine ⟨O, o1, fun f => ⟨?_, fun hf => ?_⟩⟩
    · rintro ⟨γ, a, rfl⟩
      rw [← hq]
      exact TreeMatching.map_mem_procyclic_map₂ q qc ((o2 _).1 ⟨γ, a, rfl⟩)
    · obtain ⟨u, hu, rfl⟩ := TreeMatching.procyclic_le_of_isClosed (K := (Cyc (x c)).map q)
        ((Subgroup.isClosed_topologicalClosure _).isCompact.image qc).isClosed ⟨x c, TreeMatching.self_mem_procyclic₂ _, rfl⟩ hf
      obtain ⟨γ, a, rfl⟩ := (o2 u).2 hu
      exact ⟨γ, a, (hq γ).symm⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels
