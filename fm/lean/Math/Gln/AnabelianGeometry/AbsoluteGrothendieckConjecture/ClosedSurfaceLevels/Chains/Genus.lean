import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.Counting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Dichotomy.VertexInvariants

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.LevelDichotomy
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem rank_le_one_of_eq_cyclic_sup {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {A O : Subgroup F} {z : F}
    (hA : IsClosed (A : Set F)) (e : A = Cyc z ⊔ O) {ρ : ℕ} (h : HasCharacterRank p O A ρ) : ρ ≤ 1 := by
  have hz : z ∈ A := e ▸ Subgroup.mem_sup_left (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers z))
  have hO : O ≤ A := e ▸ le_sup_right
  have inj : Function.Injective fun χ : {χ : A →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧
      ∀ d : A, (d : F) ∈ O → χ d = 1} => χ.1 ⟨z, hz⟩ := by
    intro χ χ' q
    have hcl : IsClosed (((χ.1.eqLocus χ'.1).map A.subtype : Subgroup F) : Set F) :=
      hA.isClosedEmbedding_subtypeVal.isClosedMap _
        (by
          have k : ((χ.1.eqLocus χ'.1 : Subgroup A) : Set A) = {s : A | ((χ.1 : A → _) / (χ'.1 : A → _)) s = 1} :=
            Set.ext fun s => div_eq_one.symm
          rw [k]; exact (χ.2.1.div χ'.2.1).isClosed_fiber 1)
    have l : A ≤ (χ.1.eqLocus χ'.1).map A.subtype := e.le.trans (sup_le
      (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨⟨z, hz⟩, q, rfl⟩) hcl)
      fun o ho => ⟨⟨o, hO ho⟩, (χ.2.2 _ ho).trans (χ'.2.2 _ ho).symm, rfl⟩)
    refine Subtype.ext (MonoidHom.ext fun s => ?_)
    obtain ⟨t, ht, k⟩ := l s.2
    obtain rfl : t = s := Subtype.ext k
    exact ht
  have := Nat.card_le_card_of_injective _ inj
  rw [show Nat.card _ = p ^ ρ from h, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 (by rwa [pow_one])
theorem generationStatement_of_hypotheses (hL : LevelTrees p) (hE : LevelNodeIffTree p) (hO : OneCaseStatement p) (hT : TwistedConjugationAction p) (hD : InvertedEdgeVanishes p) (hA : A_Cut p)
    (hB : B_Cut p) (hAl : Alv_Cut p) (hF : Fld_Cut p) (hI : Id_Cut p) : GenusFormulaStatement p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ _ h1 h2 h3 a b V C γ m O z X hV hC hl hh
  have c := twoLevelCombinatorics_of_isOpen₂ hL hO hE hD hAl hp hH h1 h2 h3
  have c' := lowerLevelCombinatorics_of_hypA hL hE hO hD hp hH h1 h2 h3
  have l1 := fun (i : Fin a) (j : Fin (m i)) => And.intro ((hl i).1 j).1 ((hl i).1 j).2.1
  have m1 : ∀ i : Fin a, 1 ≤ m i := fun i => by
    obtain ⟨Y, hY, l⟩ := c'.vE _ (hV.1 i)
    obtain ⟨j, -⟩ := (hl i).2 Y (Or.inl hY) l
    exact j.pos
  refine ⟨sum_flags_add_card_inverted_eq_two_mul c' hV hC l1 fun i => (hl i).2, ?_, fun w hw => ?_⟩
  · have k := compatibleCharacterCountEq_of_hypotheses hL hE hO hT hD hA hB hAl hF hp Γ E π g n α β x hH N N' h1 h2 h3 a b V C _ hV hC hh
    have := sum_two_mul_add_sub_one_add_card (γ := γ) m1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    omega
  choose γ' ρ al m' X' q1 q2 q3 q4 q5 q6 q7 q8 q9 using fun i : Fin a => exists_vertexInvariants hL hT hF hp hH h1 h2 h3 (hV.1 i)
  obtain ⟨k1, -⟩ := vertexNumbers_eq_of_sum_bounds (P := fun i => γ' i = 0)
    (fun i => ⟨q3 i, q4 i, fun e => (q8 i e).imp_right fun k => ⟨k.1, k.2.1, k.1⟩, q9 i⟩)
    (hA hp Γ E π g n α β x hH N N' h1 h2 h3 a b V C _ hV hC q6)
    (hB hp Γ E π g n α β x hH N N' h1 h2 h3 a b V C _ hV hC q7) (card_collapsedFlags_eq c hV hC q1 q2)
    (by rw [Finset.filter_congr fun i _ => q5 i]; exact card_not_alive_le_card_collapsedEdges c hV hC)
  have e1 : m w ≤ m' w := card_conj_representatives_le (S := fun Y => Y ∈ LevelFlags₂ π x N' ∧ Y ≤ V w) (l1 w) (q1 w)
    (fun Y h => (hl w).2 Y h.1 h.2) fun Y h => (q2 w Y h.1 h.2).exists
  have e2 : m' w ≤ m w := card_conj_representatives_le (S := fun Y => Y ∈ LevelFlags₂ π x N' ∧ Y ≤ V w) (q1 w) (l1 w)
    (fun Y h => q2 w Y h.1 h.2) fun Y h => ((hl w).2 Y h.1 h.2).exists
  have e3 := Nat.pow_right_injective (Fact.out : p.Prime).two_le ((hh w).symm.trans (q6 w))
  have e4 := m1 w
  by_cases e : al w = 0
  · have : γ' w = 0 := ((k1 w).1 e).2
    omega
  have e5 := (k1 w).2 (by omega)
  obtain ⟨o1, -, -, -, -, -, -, -, o9, -⟩ := hO hp Γ E π g n α β x hH N (Subgroup.isOpen_mono h2 h1)
  rcases (hI hp Γ E π g n α β x hH N N' h1 h2 h3).1 _ (hV.1 w) with k | k | k
  · exact (hw k).elim
  · obtain ⟨y, hy⟩ := o9 _ k
    have := rank_le_one_of_eq_cyclic_sup (o1 _ (Or.inr k)).1 hy (q7 w)
    omega
  · obtain ⟨-, Y, hY, l, ne⟩ := not_not.1 (mt (q5 w).2 e)
    exact (ne (stabiliserImage_eq_proPResidual_iff.2 fun s hs => stabiliserImage_eq_proPResidual_iff.1 k ⟨hs.1, c.d2 Y hY _ (hV.1 w) l (fun i => ne (c.d1 Y i)) hs⟩)).elim

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
