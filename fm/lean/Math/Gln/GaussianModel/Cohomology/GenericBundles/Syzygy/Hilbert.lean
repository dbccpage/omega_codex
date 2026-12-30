import Gln.GaussianModel.Ramanujan.Module.Free.FiniteResolution

namespace GaussianCohomology.Angles.Syzygy
open Matrix MvPolynomial Submodule RamanujanBound.RegularLocal

variable {k σ : Type} [Field k]

local notation "A" => MvPolynomial σ k

abbrev HasDegree (g : ℤ) (p : A) : Prop := p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) g

noncomputable abbrev part (g : ℤ) : A →ₗ[k] A := weightedHomogeneousComponent (fun _ => (1 : ℤ)) g

theorem weight_eq (m : σ →₀ ℕ) : m.weight (fun _ => (1 : ℤ)) = (m.weight 1 : ℕ) := by simp [Finsupp.weight_apply]

theorem part_zero (p : A) : part 0 p = C (constantCoeff p) := by
  classical
  refine .trans (MvPolynomial.ext _ _ fun m => ?_) (homogeneousComponent_zero p)
  simp only [homogeneousComponent, coeff_weightedHomogeneousComponent, weight_eq, Nat.cast_eq_zero]

theorem part_mul {h : ℤ} {q : A} (H : HasDegree h q) (g : ℤ) (p : A) : part g p * q = part (g + h) (p * q) := by
  induction p using MvPolynomial.induction_on' with
  | add p p' a b => simp only [add_mul, map_add, a, b]
  | monomial m c =>
    have := isWeightedHomogeneous_monomial (fun _ => (1 : ℤ)) m c rfl
    rw [weightedHomogeneousComponent_of_mem this, weightedHomogeneousComponent_of_mem (this.mul H)]
    simp

theorem exists_sum_part {ι : Type} [Fintype ι] (e : ι → ℤ) (u : ι → A) : ∃ s : Finset ℤ, ∑ g ∈ s, (fun a => part (g - e a) (u a)) = u := by
  classical
  refine ⟨Finset.univ.biUnion fun a => (u a).support.image fun m => m.weight (fun _ => (1 : ℤ)) + e a, ?_⟩
  ext a m
  simp only [Finset.sum_apply, coeff_sum, coeff_weightedHomogeneousComponent, eq_sub_iff_add_eq, Finset.sum_ite_eq, ite_eq_left_iff]
  exact not_imp_comm.1 fun h => Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨m, mem_support_iff.2 (Ne.symm h), rfl⟩⟩

variable (k σ) in
structure Stage where
  ι : Type
  [fintype : Fintype ι]
  deg : ι → ℤ
  N : Submodule A (ι → A)
  graded : N ≤ span A {v | v ∈ N ∧ ∃ g, ∀ i, HasDegree (g - deg i) (v i)}

attribute [instance] Stage.fintype

structure Covers (S T : Stage k σ) (d : Matrix T.ι S.ι A) : Prop where
  degree (a b) : HasDegree (T.deg a - S.deg b) (d a b)
  range : d.vecMulLinear.range = S.N
  ker : d.vecMulLinear.ker = T.N
  minimal (u) : u ᵥ* d = 0 → ∀ a, constantCoeff (u a) = 0

variable {S T : Stage k σ} {d : Matrix T.ι S.ι (MvPolynomial σ k)}

theorem Covers.pd (c : Covers S T d) {n : ℕ} (h : ProjectiveDimensionAtMost A S.N (n + 1)) : ProjectiveDimensionAtMost A T.N n := by
  rw [← c.range] at h
  rw [← c.ker, ← LinearMap.ker_rangeRestrict]
  exact (projectiveDimensionAtMost_succ_iff (injective_subtype _) (LinearMap.exact_subtype_ker_map _) d.vecMulLinear.surjective_rangeRestrict).1 h

theorem Covers.isEmpty (c : Covers S T d) (h : S.N = ⊥) : IsEmpty T.ι :=
  ⟨fun a => by simpa using c.minimal 1 ((c.range.trans h).le ⟨1, rfl⟩) a⟩

variable [Finite σ]

theorem Covers.eq_bot (c : Covers S T d) (h : ProjectiveDimensionAtMost A S.N 0) : T.N = ⊥ := by
  classical
  rw [← c.range, projectiveDimensionAtMost_zero_iff] at h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property _ .id d.vecMulLinear.surjective_rangeRestrict
  let p := LinearMap.id - s ∘ₗ d.vecMulLinear.rangeRestrict
  have mem u : p u ∈ T.N := c.ker.le (LinearMap.sub_mem_ker_iff.2 congr(($hs (d.vecMulLinear.rangeRestrict u)).1).symm)
  obtain ⟨x, hx, z⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (RingHom.ker (constantCoeff : A →+* k)) T.N (IsNoetherian.noetherian _) fun u hu => by
    have : p u = u := by simp [p, show d.vecMulLinear.rangeRestrict u = 0 from Subtype.ext (c.ker.ge hu)]
    rw [← this, p.pi_apply_eq_sum_univ]
    exact sum_mem fun a _ => smul_mem_smul (c.minimal u (c.ker.ge hu) a) (mem _)
  exact (Submodule.eq_bot_iff _).2 fun u hu => (smul_eq_zero.1 (z u hu)).resolve_left fun e => by simp [e] at hx

theorem Stage.exists_covers (S : Stage k σ) : ∃ T d, Covers S T d := by
  classical
  obtain ⟨t, ⟨ht, sp⟩, least⟩ := exists_minimal_of_wellFoundedLT _ <|
    (fg_span_iff_fg_span_finset_subset (R := A) {v | v ∈ S.N ∧ ∃ g, ∀ i, HasDegree (g - S.deg i) (v i)}).1 (IsNoetherian.noetherian _)
  choose e he using fun a : t => (ht a.2).2
  let d : Matrix t S.ι A := .of Subtype.val
  have key {u} (h : u ᵥ* d = 0) g : (fun a => part (g - e a) (u a)) ᵥ* d = 0 := funext fun b => by
    simpa [vecMul, dotProduct, d, part_mul (he _ b)] using congr(part (g - S.deg b) ($h b))
  refine ⟨⟨t, e, d.vecMulLinear.ker, fun u h => ?_⟩, d, he, ?_, rfl, fun (u : t → A) h (a : t) => ?_⟩
  · obtain ⟨s, hs⟩ := exists_sum_part e u
    rw [← hs]
    exact sum_mem fun g _ => subset_span ⟨key h g, g, fun _ => weightedHomogeneousComponent_isWeightedHomogeneous ..⟩
  · exact (range_vecMulLinear d).trans <| (congr_arg _ Subtype.range_val).trans <| sp.symm.trans <| S.graded.antisymm' (span_le.2 fun _ h => h.1)
  by_contra n
  have z := key h (e a)
  rw [vecMul_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, part_zero, add_eq_zero_iff_eq_neg] at z
  have : d a ∈ span A (t.erase a : Set (S.ι → A)) := by
    rw [← smul_mem_iff_of_isUnit _ ((Ne.isUnit n).map (C (σ := σ))), z]
    exact neg_mem (sum_mem fun b hb => smul_mem _ _ (subset_span (Finset.mem_erase.2 ⟨Subtype.val_injective.ne (Finset.ne_of_mem_erase hb), b.2⟩)))
  refine t.notMem_erase a.1 (least ⟨fun _ h => ht (Finset.mem_of_mem_erase h), sp.trans ?_⟩ (t.erase_subset a.1) a.2)
  rw [← span_insert_eq_span this, ← Finset.coe_insert]
  exact congr(span A (SetLike.coe $(Finset.insert_erase a.2))).symm

theorem Stage.exists_chain (S : Stage k σ) :
    ∃ (T : ℕ → Stage k σ) (d : ∀ n, Matrix (T (n + 1)).ι (T n).ι A), T 0 = S ∧ (∀ n, Covers (T n) (T (n + 1)) (d n)) ∧ ∃ N, ∀ n ≥ N, IsEmpty (T n).ι := by
  choose next d c using Stage.exists_covers (k := k) (σ := σ)
  let T (n : ℕ) : Stage k σ := n.rec S fun _ => next
  have stop m : ∀ n, ProjectiveDimensionAtMost A (T n).N m → ∃ N, (T N).N = ⊥ := by
    induction m with
    | zero => exact fun n h => ⟨n + 1, (c _).eq_bot h⟩
    | succ m ih => exact fun n h => ih (n + 1) ((c _).pd h)
  obtain ⟨N, h⟩ := stop _ 0 (RamanujanBound.Free.hasProjectiveDimensionLE_mvPolynomial k σ _)
  exact ⟨T, fun n => d (T n), rfl, fun n => c _, N + 1, Nat.le_induction ((c _).isEmpty h) fun n _ (e : IsEmpty (T n).ι) =>
    (c (T n)).isEmpty ((Submodule.eq_bot_iff _).2 fun _ _ => funext e.elim)⟩

end GaussianCohomology.Angles.Syzygy
