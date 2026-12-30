import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SeriesGrowthTranscendence
theorem up_holds : GenericPointsLieOnCurves := by
  intro p h D _ _ _ _ hp hn C _ _ _ e Φ Ψ s c c' N 𝓕 he hU hs hΨ hw hF h0
  have : Countable SeriesGrowthTranscendence.Ab := countable_algebraicClosure₂ ℚ
  choose A hA hA' using fun v => descentToCountableSubfield_holds D h (c' v)
  choose T hT using fun ζ => (IsNoetherian.noetherian (Ψ ζ) : ∃ T : Finset (Ix h → D), Submodule.span D T = Ψ ζ)
  let S : Set D := Set.range (algebraMap SeriesGrowthTranscendence.Ab D) ∪ (⋃ v, A v) ∪ (⋃ n ∈ N, Set.range n) ∪ (⋃ f ∈ 𝓕, Set.range fun m => f.coeff m) ∪ ⋃ ζ, ⋃ w ∈ T ζ, Set.range w
  have hS : S.Countable :=
    ((((Set.countable_range _).union (Set.countable_iUnion hA)).union (N.countable_toSet.biUnion fun _ _ => Set.countable_range _)).union
      (hF.biUnion fun _ _ => Set.countable_range _)).union (Set.countable_iUnion fun ζ => (T ζ).countable_toSet.biUnion fun _ _ => Set.countable_range _)
  obtain ⟨B, b1, b2⟩ := descentToCountableSubfield_holds D h (c.mp (e : C →+* D))
  let k := Subfield.closure (S ∪ B)
  have hk : Countable k := countable_subfield_closure (hS.union b1)
  obtain ⟨c₁, hc⟩ := b2 k (algebraMap k D) fun x o => ⟨⟨x, Subfield.subset_closure (.inr o)⟩, rfl⟩
  refine ⟨e ⁻¹' {x | IsAlgebraic k x}, (Algebraic.countable k D).preimage e.injective, fun z z0 z1 z2 z3 db f o => ?_⟩
  obtain ⟨⟨d, hd⟩, f0⟩ := h0 f o
  obtain ⟨x, x1, x2, x3, x4, x5, x6⟩ := exists_descent_jt_on_sm_wr parametrisedCurveBaseChange_holds (e : C →+* D) c c₁ hc z
  have hL : Countable (IntermediateField.adjoin k (Set.range ((e : C →+* D) ∘ z))) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (IntermediateField.cardinalMk_adjoin_le _ _).trans (sup_le (sup_le Cardinal.mk_le_aleph0 (Cardinal.mk_le_aleph0_iff.2 (Set.countable_range _))) le_rfl)
  exact genericPoint_transfer_of_coeff_mem t_head.2.2.1 (genericTangentHyperplaneAbstract_of_tangent tan_holds) parametrisedCurveBaseChange_holds twoFormsKernelSpanned_holds rowsTransportAlongIsometry_holds genericElementsExist_holds hp hn (e : C →+* D) (RingHom.id D) he (fun _ => rfl) e.commutes (fun _ => rfl) hU hs hL hΨ
    (fun m ζ a w b => hw m ζ a b) hd (fun v z a => f0 _ ⟨⟨v, z⟩, a, rfl⟩) hS (fun x a => ⟨⟨x, Subfield.subset_closure (.inl a)⟩, rfl⟩) (fun x => .inl (.inl (.inl (.inl ⟨x, rfl⟩))))
    (fun v ψ a => hA' v _ ψ fun x b => a (.inl (.inl (.inl (.inr (Set.mem_iUnion.2 ⟨v, b⟩)))))) (fun n a i => .inl (.inl (.inr (Set.mem_iUnion₂.2 ⟨n, a, i, rfl⟩))))
    (fun m => .inl (.inr (Set.mem_iUnion₂.2 ⟨f, o, m, rfl⟩))) (fun ζ => ⟨T ζ, hT ζ, fun w a i => .inr (Set.mem_iUnion.2 ⟨ζ, Set.mem_iUnion₂.2 ⟨w, a, i, rfl⟩⟩)⟩)
    c₁ x x1 (x4.2 z1) (x5.2 z2) (x6.2 z3) (fun a => z0 (show IsAlgebraic k ((e : C →+* D) (z 0)) from x2 ▸ a.algebraMap (A := D))) _ _ (x3 0) (x3 1)
    fun α a1 a2 a3 a4 => db α a1 a2 ⟨z1, a3, a4⟩
end ProPGrothendieck.HyperbolicCurves
