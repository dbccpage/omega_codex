import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalFactorsStrongLifting
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.ExponentBound
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc CharactersWithLocalConditions AutomorphyLiftingStatement
open Red (th good_dual₂)
theorem weak_lifting_is_strong (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (S : T.SatRes) (A : CyclicBaseChangeLocalParameters) : WeakLiftingIsStrong := by
  intro k k' _ _ d s σ η C hd n m r π Pi hm hn u u' ⟨B0, w⟩
  obtain ⟨β, a, e, c, -⟩ := AutomorphicComparison.exists_blocks (n := n) (Finset.univ.val : Multiset (Fin r)) (fun _ => m)
    (fun _ => 0) (fun _ _ => hm) (by simp [hn, mul_comm])
  have sm : ∀ {α : Type} [AddCommMonoid α] (f : Fin r → α), ∑ j, f j = ∑ i, f (a i) := fun f => by
    rw [Finset.sum, e, AutomorphicComparison.sum_sing, Multiset.map_map]; rfl
  have l := fun j P hP => (B k' m (Pi j) (ptk k' P hP).v).1
  obtain ⟨B1, h1⟩ := GaloisRepresentationBasics.cof_ae (k := k) inferInstance (F _ _ π).unr
  obtain ⟨B2, h2⟩ := GaloisRepresentationBasics.cof_ae (k := k') inferInstance (eventually_all.2 fun j => (F _ _ (Pi j)).unr)
  obtain ⟨A1, A2, A3⟩ := A k k' d s σ η C hd n m β (fun j => Fintype.equivFinOfCardEq (c j)) π (fun i => Pi (a i))
    hm u (fun _ => u' _) ⟨B0 ∪ B1 ∪ B2, fun Q hQ o => by
      have l0 := (B k n π (ptk k Q hQ).v).1
      have s0 := h1 Q hQ (fun p hp => o p (by simp [hp])) hQ _ l0
      obtain ⟨z, z1, -, z3⟩ := Lt.hecke_ex W P (x := ptk k Q hQ) l0.1 s0
      choose y y1 _ y3 using fun j => Lt.hecke_ex W P (x := ptk k' Q hQ) (l j Q hQ).1
        (h2 Q hQ (fun p hp => o p (by simp [hp])) hQ j _ (l j Q hQ))
      refine ⟨_, _, z1, fun i => y1 (a i), ?_⟩
      rw [← z3, ← sm fun j => ms fun b => (SymplecticTransfer.qv (ptk k' Q hQ).v : ℂ) ^ (-y j b)]
      refine (S.1 (ptk k Q hQ) (ptk k' Q hQ) _ ⟨C.le, rfl⟩ ((P.cas _ _ _ l0.1).1 s0)).2.symm.trans ?_
      refine (congrArg sat (w Q hQ fun p hp => o p (by simp [hp]))).trans ?_
      simp only [← y3]
      exact map_sum (Multiset.mapAddMonoidHom _) _ _⟩
  refine ⟨fun Q hQ => ?_, fun φ => (A2 φ).trans (sm fun j => (Pi j).parameterAtEmbedding φ).symm,
    fun w' w h => (A3 w' w h).trans (sm fun j => (Pi j).parR w').symm⟩
  have g := fun i => good_reidx (Fintype.equivFinOfCardEq (c i)) (l (a i) Q hQ).1
  obtain ⟨ρ, gρ, q⟩ := Ld.ex_quo (z := 0) g
  have e2 := fun i => rec_reidx (x := ptk k' Q hQ) P (Fintype.equivFinOfCardEq (c i)) (l (a i) Q hQ).1
  rw [← A1 Q hQ ρ gρ q, (zelevinsky_irreducible_induced_and_rec_eq_sum (x := ptk k' Q hQ) W P g (unlinked_small fun b hb => ?_)).2 ρ gρ q, sm]
  · simp only [e2]; rfl
  · obtain ⟨i, -, hb⟩ := Multiset.mem_sum.1 hb
    exact LocalHarmonicAnalysis.cuspidal_exponents_small W P B (ptk k' Q hQ) _ _ hm (u' _) b (e2 i ▸ hb)
end AutomorphicRepresentationsGL
