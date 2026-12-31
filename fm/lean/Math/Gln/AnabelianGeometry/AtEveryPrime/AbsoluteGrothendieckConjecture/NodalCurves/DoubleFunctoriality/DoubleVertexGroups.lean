import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleVertexGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ MulAction

noncomputable section

section
variable {p : ℕ} [Fact p.Prime]

theorem markSys_not_commutative_atEveryPrime {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [TotallyDisconnectedSpace K] (hp : 2 ≤ p) (hP : ProP p K) {g n : ℕ} {α β : Fin g → K} {x : Fin n → K}
    (hM : MarkSys p α β x) (hc : ∀ u v : K, u * v = v * u) : False := by
  obtain ⟨hmax, hnc, hmal⟩ := cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp K g n α β x hP hM
  have hcomm : (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 := by
    have e : (fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) = fun _ => (1 : K) :=
      funext fun i => by rw [hc (α i) (β i)]; group
    rw [e, List.ofFn_const, List.prod_replicate, one_pow]
  have hrel : (List.ofFn x).prod = 1 := by
    have h := hM.2.2.1
    simp only [rel] at h
    rwa [hcomm, one_mul] at h
  obtain _ | _ | n := n
  · exact absurd hM.1 (by norm_num)
  · apply (hmax 0).1
    simpa using hrel
  · have h1 := (hmal 0 0 (x 1) (x 0) (hmax 0).1 (grp_self _)
      (by rw [hc (x 1) (x 0), mul_inv_cancel_right]; exact grp_self _)).2
    apply hnc 0 1 (fun h => absurd (congrArg Fin.val h) (by simp))
    refine ⟨1, ?_⟩
    simp only [one_mul, inv_one, mul_one]
    exact le_antisymm (grp_le_of_mem h1) ((hmax 1).2 _ (grp_le_of_mem h1))
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {x : Fin n → F} {G : CuspidalGraphOfGroups F k n}

theorem vertex_group_not_le_procyclic_atEveryPrime (hp : 2 ≤ p) (hP : ProP p F) (hS : G.Str p x) (a : Fin (G.r + 1)) (w : F)
    (h : ∀ d ∈ G.D a, d ∈ Cyc w) : False := by
  obtain ⟨hcl, hM, -⟩ := hS.1 a
  have : CompactSpace (G.D a) := isCompact_iff_compactSpace.1 hcl.isCompact
  exact markSys_not_commutative_atEveryPrime hp (ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP _) hM (fun u v => Subtype.ext (as_comm hP (h _ u.2) (h _ v.2)))
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {G0 : ℕ} {A B : Fin G0 → (⊤ : Subgroup D)} {i i' : F →* D}
  {r : D →* F} {t : Fin n → D} {c0 : Fin n}

theorem double_vertex_group_not_le_procyclic_atEveryPrime (hD : Dbl p x A B i i' r t c0) (hp : 2 ≤ p) (hP : ProP p F) (hS : G.Str p x)
    (v : Fin (G.r + 1 + (G.r + 1))) (w : D) : ¬ ∀ d ∈ doubleVertexGroup G i i' v, d ∈ Cyc w := by
  intro h
  induction v using Fin.addCases with
  | left a =>
    refine vertex_group_not_le_procyclic_atEveryPrime hp hP hS a (r w) (fun d hd => ?_)
    have h1 := grp_map_mem r hD.2.2.2.2.1 (h (i d) (by rw [doubleVertexGroup_castAdd]; exact ⟨d, hd, rfl⟩))
    rwa [hD.2.2.2.2.2.1] at h1
  | right a =>
    refine vertex_group_not_le_procyclic_atEveryPrime hp hP hS a (r w) (fun d hd => ?_)
    have h1 := grp_map_mem r hD.2.2.2.2.1 (h (i' d) (by rw [doubleVertexGroup_natAdd]; exact ⟨d, hd, rfl⟩))
    rwa [hD.2.2.2.2.2.2.1] at h1

theorem maxCyc_doubleGraphTargetGenerator_atEveryPrime (hD : Dbl p x A B i i' r t c0) (hp : 2 ≤ p) (hP : ProP p F) {g : ℕ} {α β : Fin g → F}
    (hM : MarkSys p α β x) (hS : G.Str p x) (hCl : G.Cls x) (E : Fin (k + k + n)) :
    MaxCyc (doubleGraphTargetGenerator G i i' E) := by
  have hSD : Surf p (⊤ : Subgroup D) := ⟨_, A, B, hD.2.1⟩
  induction E using Fin.addCases with
  | left E1 =>
    induction E1 using Fin.addCases with
    | left e =>
      simp only [doubleGraphTargetGenerator, Fin.append_left]
      exact grp_max p hD.1 hSD i r hD.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2.1 (hCl.1 e).1
    | right e =>
      simp only [doubleGraphTargetGenerator, Fin.append_left, Fin.append_right]
      exact grp_max p hD.1 hSD i' r hD.2.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2.2.1 (hCl.1 e).1
  | right j =>
    simp only [doubleGraphTargetGenerator, Fin.append_right]
    exact grp_max p hD.1 hSD i' r hD.2.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2.2.1 (maxCyc_flag_generator_atEveryPrime hp hP hM hS hCl _)

end

end

end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
