import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.DoubleCosetsCharacters

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
open Subgroup DoubleCoset

variable {q : ℕ} [Fact q.Prime] {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {π : G →* LocalGalois q} {P : Subgroup G} {C : L → Subgroup G} {m : ℤ} (S : Skeleton π P C m)

theorem card_vertices_le (h : S.IsStable) : Fintype.card S.V ≤ m := by
  simpa [S.sum_weight] using Finset.univ.card_nsmul_le_sum S.weight 1 fun v _ => h v

theorem card_flags_le (v : S.V) : Nat.card {b // S.vertex b = v} ≤ 2 + S.weight v := by
  obtain ⟨γ, h, -⟩ := (S.component v).curve.hurwitz (S.vertexGroup v) ⟨le_rfl, by simp⟩
  have e : cusps (S.vertexGroup v) (S.vertexGroup v) (S.flagGroup v) =
      Set.range fun b => (b, doubleCoset (1 : G) (S.vertexGroup v) (S.flagGroup v b)) :=
    subset_antisymm (fun c ⟨d, hd, e⟩ => ⟨c.1, Prod.ext rfl (e.trans
      (doubleCoset_eq_of_mem (mem_doubleCoset.2 ⟨d, hd, 1, one_mem _, by simp⟩))).symm⟩)
      (Set.range_subset_iff.2 fun _ => ⟨1, one_mem _, rfl⟩)
  rw [e, Set.ncard_range_of_injective fun _ _ => congrArg Prod.fst, relIndex_self] at h
  omega

theorem card_edges_le [Finite L] (h : S.IsStable) : Fintype.card S.E ≤ 2 * m := by
  have flags := Finset.univ.sum_le_sum fun v _ => card_flags_le S v
  rw [← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _), Nat.card_sum,
    Finset.sum_add_distrib, S.sum_weight] at flags
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at flags
  have := card_vertices_le S h
  omega

theorem conjugates_cusps_subset :
    conjugates P (fun l => C l ⊓ π.ker) ⊆ conjugates P S.vertexGroup := by
  rintro x ⟨l, d, hd, h⟩
  rw [mem_conjugate, mem_inf] at h
  refine ⟨S.vertex (.inr l), d * (S.t (.inr l)).1⁻¹, mul_mem hd (inv_mem (S.t _).2),
    mem_conjugate.2 ((S.component _).curve.le ⟨.inr l, rfl⟩ (mem_inf.2 ⟨?_, ?_⟩))⟩
  · simpa [mul_assoc] using h.1
  · convert π.normal_ker.conj_mem _ h.2 (S.t (.inr l)) using 1
    group

theorem isClosed_vertexGroup (hπ : Continuous π) (v : S.V) : IsClosed (S.vertexGroup v : Set G) :=
  (S.component v).isClosed.inter (isClosed_singleton.preimage hπ)

variable [CompactSpace G]

theorem exists_generator [T2Space G] (e : S.E) : ∃ y, S.edgeGroup e = (zpowers y).topologicalClosure := by
  obtain ⟨y, hy⟩ := (S.component _).curve.procyclicClosure ⟨.inl (e, false), rfl⟩
  let φ := MulAut.conj (S.t (.inl (e, false))).1⁻¹
  refine ⟨φ.toMonoidHom y, ?_⟩
  rw [← MonoidHom.map_zpowers,
    ← map_topologicalClosure (f := φ.toMonoidHom) (IsTopologicalGroup.continuous_conj _), ← hy]
  ext x
  rw [mem_map_equiv, mem_inf, mem_inf, MulAut.conj_symm_apply, inv_inv, mem_conjugate,
    π.normal_ker.mem_comm_iff]
  simp [mul_assoc]

theorem vertexGroup_eq [TotallyDisconnectedSpace G] [IsEmpty S.E] (hπ : Continuous π) (v : S.V) :
    S.vertexGroup v = P := by
  refine (S.vertex_le v).antisymm fun x hx => ?_
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, isClosed_vertexGroup S hπ v⟩).ge
    (mem_sInf.2 fun H ⟨ho, hH⟩ => ?_)
  have hc : IsLocallyConstant (· ∈ H) := (IsLocallyConstant.iff_exists_open _).2 fun y =>
    ⟨_, ho.preimage (f := (y⁻¹ * ·)) (by fun_prop), by simp, fun z hz => by
      simpa using H.mul_mem_cancel_right (y := y) hz⟩
  refine (S.connected (fun w y => w = v ∧ y.1 ∈ H)
    (fun w => (hc.comp_continuous continuous_subtype_val).comp (w = v ∧ ·))
    (fun w y d hd => and_congr_right fun e => ?_) isEmptyElim v v 1 ⟨x, hx⟩ ⟨rfl, H.one_mem⟩).2
  exact H.mul_mem_cancel_right (hH ⟨e ▸ hd, S.le_ker d.2⟩)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
