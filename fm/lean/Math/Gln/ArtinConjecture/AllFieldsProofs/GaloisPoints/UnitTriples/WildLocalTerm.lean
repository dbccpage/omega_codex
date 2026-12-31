import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.UnitTriples.OpenConditions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YUnit
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)} {v : F.Prime}

theorem co_loc (v : F.Prime) (i k : Fin (n + 1)) (j : Fin n) :
    IsAdicContinuous₃ (fun g => ((upt n b S).loc v g).y i k) ∧ IsAdicContinuous₃ fun g => ((upt n b S).loc v g).e j := by
  have key (m : ℕ) : IsLocallyConstant fun g => ((upt n b S).map (Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ m))).x g := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => (co_y (b := b) (S := S) i k m).eventually_eq g,
      Filter.eventually_all.2 fun l => (co_e (b := b) (S := S) l m).eventually_eq g] with h hy he
    refine El.ext (Matrix.ext fun i k => ?_) (funext fun l => ?_)
    · simpa [GPt.map] using hy i k
    · simpa [GPt.map] using he l
  refine ⟨fun m => ?_, fun m => ?_⟩
  · show IsLocallyConstant fun g => (((upt n b S).loc v g).map (Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ m))).y i k
    rw [funext fun g => congrArg (fun x : El n (Y n b S ⧸ maximalIdeal (Y n b S) ^ m) => x.y i k) (GPt.loc_map _ _ v g).symm]
    exact (key m).comp fun x => (unipotentConj ((upt n b S).map (Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ m))).t
      (((upt n b S).map (Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ m))).k v) x).y i k
  · show IsLocallyConstant fun g => (((upt n b S).loc v g).map (Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ m))).e j
    rw [funext fun g => congrArg (fun x : El n (Y n b S ⧸ maximalIdeal (Y n b S) ^ m) => x.e j) (GPt.loc_map _ _ v g).symm]
    exact (key m).comp fun x => (unipotentConj ((upt n b S).map (Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ m))).t
      (((upt n b S).map (Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ m))).k v) x).e j

theorem localTerm_eq_zero_of_wild (h0 : I0 n b S ≤ z.ker) (hw : Wild v) (j : Fin n) {g : ↥v.D} (hg : g ∈ clKer v.D Set.univ) :
    trm z.pt j v (rep v g) = 0 := by
  have et : ∀ a, trm z.pt j v a = (z.pt.loc v a).e j / ∏ i : Fin (n + 1) with j.1 < i.1, (z.pt.loc v a).y i i := fun a => by
    simp [trm, if_pos hw, minor_zero]
  let M (a : ↥v.D) : Y n b S := ((upt n b S).loc v (rep v a)).e j *
    ∏ i : Fin (n + 1) with j.1 < i.1, ((upt n b S).loc v (rep v a⁻¹)).y i i
  have hd (i : Fin (n + 1)) (a : F.G) : (z.pt.loc v a).y i i * (z.pt.loc v a⁻¹).y i i = 1 := by
    have := congrArg (fun x : El n z.k => x.y i i) (loc_mul z v a a⁻¹)
    simp only [mul_inv_cancel, loc_one, El.one_y, Matrix.one_apply_eq, groupLaw₂, pt_t h0, triangularAlgebraMul_zero_diag] at this
    exact this.symm
  have hM (a : ↥v.D) : z.f (M a) = trm z.pt j v (rep v a) := by
    rw [et, div_eq_mul_inv, ← Finset.prod_inv_distrib, Finset.prod_congr rfl fun i _ => inv_eq_of_mul_eq_one_right (hd i (rep v a))]
    simp only [M, map_mul, map_prod, Point.pt, GPt.loc_map]
    rfl
  have hadd (a c : ↥v.D) : trm z.pt j v (rep v (a * c)) = trm z.pt j v (rep v a) + trm z.pt j v (rep v c) := by
    have ta := (Point.isPt z).tri v hw (rep v a) a.2.1
    have tc := (Point.isPt z).tri v hw (rep v c) c.2.1
    rw [et, et, et, show rep v (a * c) = rep v a * rep v c from map_mul _ _ _, loc_mul]
    simp only [groupLaw₂, pt_t h0, defect_tri _ ta tc, minor_tri _ ta, minor_tri _ tc, triangularAlgebraMul_zero_diag, Finset.prod_mul_distrib, Pi.zero_apply,
      zero_mul, sub_zero, zero_add]
    have na : ∏ i : Fin (n + 1) with j.1 < i.1, (z.pt.loc v (rep v a)).y i i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => left_ne_zero_of_mul_eq_one (hd i _)
    have nc : ∏ i : Fin (n + 1) with j.1 < i.1, (z.pt.loc v (rep v c)).y i i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => left_ne_zero_of_mul_eq_one (hd i _)
    field_simp; ring
  have hco : IsAdicContinuous₃ M := by
    refine IsAdicContinuous₃.mul ?_ (IsAdicContinuous₃.prod _ fun i => ?_)
    · exact (co_loc (b := b) (S := S) v 0 0 j).2.comp (continuous_inclusion inf_le_right)
    · exact (co_loc (b := b) (S := S) v i i j).1.comp ((continuous_inclusion inf_le_right).comp continuous_inv)
  by_contra hne
  obtain ⟨m, hm⟩ := exists_notMem_sup z (y := M g) (by rw [hM]; exact hne)
  apply hm
  let K : Ideal (Y n b S) := RingHom.ker z.f ⊔ maximalIdeal (Y n b S) ^ m
  letI : TopologicalSpace (Multiplicative (Y n b S ⧸ K)) := ⊥
  haveI : DiscreteTopology (Multiplicative (Y n b S ⧸ K)) := ⟨rfl⟩
  have lc : IsLocallyConstant fun a => Multiplicative.ofAdd (Ideal.Quotient.mk K (M a)) := by
    have := (hco m).comp fun x => Multiplicative.ofAdd (Ideal.Quotient.factor (le_sup_right : _ ≤ K) x)
    simpa [Function.comp_def] using this
  let f : ↥v.D →ₜ* Multiplicative (Y n b S ⧸ K) := ⟨.mk' (fun a => .ofAdd (Ideal.Quotient.mk K (M a))) fun a c => by
    rw [← ofAdd_add, ← map_add]
    congr 1
    refine Ideal.Quotient.eq.2 (Ideal.mem_sup_left (RingHom.mem_ker.2 ?_))
    rw [map_sub, map_add, hM, hM, hM, hadd, sub_self], lc.continuous⟩
  have hpow : ∀ x : Multiplicative (Y n b S ⧸ K), x ^ p ^ 1 ∈ (⊥ : Subgroup (Multiplicative (Y n b S ⧸ K))) := fun x => by
    rw [pow_one, Subgroup.mem_bot]
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul]
    have e : ((p : ℕ) : Y n b S ⧸ K) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk K), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left ((I0_le_iff.1 h0).1 : (p : Y n b S) ∈ RingHom.ker z.f)
    rw [e, zero_mul]
  have := clKer_le_comap_open f ⟨⊥, isOpen_discrete _⟩ ⟨1, hpow⟩ (fun w hw => absurd (Set.mem_univ w) hw) hg
  exact Ideal.Quotient.eq_zero_iff_mem.1 (Multiplicative.ofAdd.injective (Subgroup.mem_bot.1 this))

end ArtinAllFieldsProofs.YUnit
