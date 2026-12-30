import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.EqualityCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.VertexInvariants

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

open Classical in
theorem card_not_alive_eq_card_collapsedEdges (hA : A_Cut p) (hB : B_Cut p) (hp : p ≠ 2) [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hH : IsClosedSurfaceWeightExtension p π α β x) [Fact (HasFiniteProcyclicOrbit π N')]
    (c : TwoLevelCombinatorics₂ π x N N')
    {a b : ℕ} {V : Fin a → Subgroup π.ker} {C : Fin b → Subgroup π.ker}
    (hV : IsConjugacyRepresentatives (LevelVertices₂ π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges₂ π x N') N C) {γ ρ al : Fin a → ℕ}
    (h : ∀ i : Fin a, hasVertexInvariants π x N N' (V i) (γ i) (ρ i) (al i)) :
    (∀ i : Fin a, (¬ HasNontrivialFlagStabiliser π x N N' (V i) → ρ i = 0 ∧ Im p N (V i) = Op p N) ∧
      (1 ≤ al i → ρ i + 1 = 2 * γ i + al i)) ∧
    (Finset.univ.filter fun i : Fin a => ¬ HasNontrivialFlagStabiliser π x N N' (V i)).card =
      (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card ∧
    N.index * (2 * g + n - 2) + a = ∑ i : Fin a, ρ i +
      (Finset.univ.filter fun i : Fin a => ¬ HasNontrivialFlagStabiliser π x N N' (V i)).card := by
  choose m X h1 h2 h3 h4 h5 h6 h7 h8 h9 using h
  have e : (Finset.univ.filter fun i : Fin a => al i = 0) = Finset.univ.filter fun i : Fin a => ¬ HasNontrivialFlagStabiliser π x N N' (V i) :=
    Finset.filter_congr fun i _ => h5 i
  obtain ⟨k1, k2, k3⟩ := vertexNumbers_eq_of_sum_bounds (fun i => ⟨h3 i, h4 i, h8 i, h9 i⟩)
    (hA hp Γ E π g n α β x hH N N' c.op c.le c.nn a b V C _ hV hC h6)
    (hB hp Γ E π g n α β x hH N N' c.op c.le c.nn a b V C _ hV hC h7) (card_collapsedFlags_eq c hV hC h1 h2)
    (by rw [e]; exact card_not_alive_le_card_collapsedEdges c hV hC)
  rw [e] at k2
  exact ⟨fun i => ⟨fun q => (k1 i).1 ((h5 i).2 q), (k1 i).2⟩, k2, by rw [k2]; exact k3⟩
theorem levelEquality_of_hypotheses (hL : LevelTrees p) (hE : LevelNodeIffTree p) (hO : OneCaseStatement p) (hT : TwistedConjugationAction p) (hD : InvertedEdgeVanishes p) (hA : A_Cut p)
    (hB : B_Cut p) (hAl : Alv_Cut p) (hF : Fld_Cut p) : Eq_Cut p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ _ h1 h2 h3
  have c := twoLevelCombinatorics_of_isOpen₂ hL hO hE hD hAl hp hH h1 h2 h3
  have dat : ∀ W ∈ LevelVertices₂ π x N', ∃ γ ρ al : ℕ, hasVertexInvariants π x N N' W γ ρ al := by
    intro W hW
    obtain ⟨⟨KK, _, _, ac, tw⟩, -⟩ := hT hp Γ E π g n α β x hH N' h1 W hW
    obtain ⟨-, ⟨L, hL'⟩, -⟩ := hL hp Γ E π g n α β x hH N (Subgroup.isOpen_mono h2 h1)
    obtain ⟨-, γ, m, ρ, al, z, X, a, q1, q2, q3, q4, q5, q6, -, q8, q9⟩ :=
      hF hp Γ E π g n α β x hH N N' h1 h2 h3 W hW KK ac tw L.F1 L.q hL'.2.1
    exact ⟨γ, ρ, al, hasVertexInvariants_of_rank_bounds hW q1 q2 q3 q4 q5 q6 q8 fun h => (q9 h).1⟩
  obtain ⟨_, _, fE⟩ := c.finE
  obtain ⟨_, _, fV⟩ := c.finV
  obtain ⟨b, C, hC⟩ := exists_isConjugacyRepresentatives fE
  obtain ⟨a, V, hV⟩ := exists_isConjugacyRepresentatives fV
  choose γ ρ al hd using fun i : Fin a => dat _ (hV.1 i)
  obtain ⟨k1, k2, -⟩ := card_not_alive_eq_card_collapsedEdges hA hB hp hH c hV hC hd
  refine ⟨fun W hW na => ?_, alive_vertices_connected c hV hC ?_, fun W O γ0 m ρ0 al0 z X a0 hW q1 q2 q3 q4 q5 q6 q7 => ?_, ?_,
    fun a' A ρ' hA' hρ => ?_⟩
  · obtain ⟨i, ⟨u, hu, rfl⟩, -⟩ := hV.2 W hW
    exact (Im_cj_eq_Op_iff (mem_normaliser_of_mem_level hu) _).2 ((k1 i).1 fun q => na (alive_conj c hu q)).2
  · rw [← k2]
    exact Finset.card_le_card fun i hi => by
      have := (Finset.mem_filter.1 hi).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this, ((k1 i).1 this).2⟩
  · obtain ⟨i, ⟨u, hu, e⟩, -⟩ := hV.2 W hW
    have hV' : IsConjugacyRepresentatives (LevelVertices₂ π x N') N (Function.update V i W) := Rp_of_cj_representatives hV fun j => by
      by_cases q : j = i
      · subst q; rw [Function.update_self]; exact ⟨hW, u, hu, e⟩
      · rw [Function.update_of_ne q]; exact ⟨hV.1 j, 1, N.one_mem, (cj_one_left _).symm⟩
    have d0 := hasVertexInvariants_of_rank_bounds hW q1 (a0 ⟨0, q4⟩).pos q2 q3 q5 q6 (fun h => by omega) fun _ => q7
    have := ((card_not_alive_eq_card_collapsedEdges hA hB hp hH c hV' hC (γ := Function.update γ i γ0) (ρ := Function.update ρ i ρ0)
      (al := Function.update al i al0) fun j => by
        by_cases q : j = i
        · subst q; simpa only [Function.update_self] using d0
        · simpa only [Function.update_of_ne q] using hd j).1 i).2
    simp only [Function.update_self] at this
    exact this q4
  · obtain ⟨k, A, hA'⟩ := exists_isConjugacyRepresentatives (S := {V' : Subgroup π.ker | HasNontrivialFlagStabiliser π x N N' V'}) fun W hW => fV W hW.1
    obtain ⟨W, hW⟩ := c.alv
    obtain ⟨i, -⟩ := hA'.2 W hW
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by have := i.pos; omega⟩
    exact ⟨r, A, hA'⟩
  · choose e u hu he using fun v : Fin a' => (hV.2 _ (hA'.1 v).1).exists
    have inj : Function.Injective e := fun v v' q => (hA'.2 _ (hA'.1 v)).unique ⟨1, N.one_mem, (cj_one_left _).symm⟩
      ⟨u v * (u v')⁻¹, N.mul_mem (hu _) (N.inv_mem (hu _)), by rw [cj_mul_left, he v', cj_inv_cj₂, ← q, ← he v]⟩
    have hV' : IsConjugacyRepresentatives (LevelVertices₂ π x N') N (Function.extend e A V) := Rp_of_cj_representatives hV fun j => by
      by_cases q : ∃ v : Fin a', e v = j
      · obtain ⟨v, rfl⟩ := q; rw [inj.extend_apply]; exact ⟨(hA'.1 v).1, _, hu v, he v⟩
      · rw [Function.extend_apply' _ _ _ q]; exact ⟨hV.1 j, 1, N.one_mem, (cj_one_left _).symm⟩
    have al' : ∀ j : Fin a, HasNontrivialFlagStabiliser π x N N' (Function.extend e A V j) ↔ j ∈ Finset.univ.image e := fun j => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun q => ?_, by rintro ⟨v, rfl⟩; rw [inj.extend_apply]; exact hA'.1 v⟩
      obtain ⟨v, ⟨s, hs, r⟩, -⟩ := hA'.2 _ q
      exact ⟨v, (hV'.2 _ (hV'.1 j)).unique ⟨s, hs, by rw [inj.extend_apply]; exact r⟩ ⟨1, N.one_mem, (cj_one_left _).symm⟩⟩
    choose γ2 ρ2 al2 hd2 using fun i : Fin a => dat _ (hV'.1 i)
    obtain ⟨j1, -, j3⟩ := card_not_alive_eq_card_collapsedEdges hA hB hp hH c hV' hC hd2
    have s1 : ∑ v : Fin a', ρ' v = ∑ i : Fin a, ρ2 i := Fintype.sum_of_injective e inj _ _
      (fun i hi => ((j1 i).1 (by simpa [al'] using hi)).1) fun v => by
        obtain ⟨m, X, -, -, -, -, -, -, r, -⟩ := hd2 (e v)
        rw [inj.extend_apply] at r
        exact Nat.pow_right_injective (Fact.out : p.Prime).two_le ((hρ v).symm.trans r)
    have s2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin a => HasNontrivialFlagStabiliser π x N N' (Function.extend e A V j))
    have s3 : (Finset.univ.filter fun j : Fin a => HasNontrivialFlagStabiliser π x N N' (Function.extend e A V j)) = Finset.univ.image e := by
      ext j; rw [Finset.mem_filter, al']; simp
    rw [s3, Finset.card_image_of_injective _ inj, Finset.card_fin, Finset.card_fin] at s2
    omega

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
