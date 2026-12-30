import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.SchwartzImageStatement
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsLemmas.ProjectionSchwartzTorsion
open ArtinAllFieldsProofs.P3_11

section alg
variable {G : Type} [Group G] [TopologicalSpace G] {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V]
  [AddCommGroup M] [Module O M]

theorem ellTensorId_tensorCoeffAction {J : Subgroup G} (σ : Representation O J V) (ell : V →ₗ[O] O) (j : J) (c : O)
    (h : ell ∘ₗ σ j = c • ell) (y : V ⊗[O] M) :
    SchwartzLifting.ellTensorId ell (SchwartzLifting.tensorCoeffAction J σ j y) = c • SchwartzLifting.ellTensorId ell y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
    have := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at this
    simp [SchwartzLifting.ellTensorId, SchwartzLifting.tensorCoeffAction, this, mul_smul]
  | add a b ha hb => simp [map_add, ha, hb]

theorem act_one {J : Subgroup G} (σ : Representation O J V) (y : V ⊗[O] M) : SchwartzLifting.tensorCoeffAction J σ 1 y = y := by
  simp [SchwartzLifting.tensorCoeffAction, Module.End.one_eq_id]

theorem act_triv {J : Subgroup G} (σ : Representation O J V) (q : O) (hq : ∀ m : M, q • m = 0) (j : J)
    (h : ∀ x : V, ∃ z : V, σ j x - x = q • z) (y : V ⊗[O] M) : SchwartzLifting.tensorCoeffAction J σ j y = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
    obtain ⟨z, hz⟩ := h x
    rw [sub_eq_iff_eq_add] at hz
    simp [SchwartzLifting.tensorCoeffAction, hz, TensorProduct.add_tmul, TensorProduct.smul_tmul, hq]
  | add a b ha hb => simp [map_add, ha, hb]

theorem killed (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] O] [Finite M] : ∃ n : ℕ, ∀ m : M, (p : O) ^ n • m = 0 := by
  have key : ∀ m : M, ∃ n : ℕ, (p : O) ^ n • m = 0 := fun m => by
    obtain ⟨i, k, hik, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (p : O) ^ n • m)
    wlog hlt : i < k generalizing i k
    · exact this k i (Ne.symm hik) he.symm (by omega)
    refine ⟨i, ?_⟩
    have hu : IsUnit (1 - (p : O) ^ (k - i)) := by
      have hz : IsUnit (1 - (p : ℤ_[p]) ^ (k - i)) := by
        refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ?_
        rw [mem_nonunits_iff, isUnit_pow_iff (by omega)]
        exact PadicInt.p_nonunit
      simpa using hz.map (algebraMap ℤ_[p] O)
    have h0 : (1 - (p : O) ^ (k - i)) • ((p : O) ^ i • m) = 0 := by
      rw [sub_smul, one_smul, smul_smul, ← pow_add, Nat.sub_add_cancel hlt.le]
      exact sub_eq_zero.2 he
    exact hu.smul_eq_zero.1 h0
  choose f hf using key
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  refine ⟨b, fun m => ?_⟩
  have hm : f m ≤ b := hb ⟨m, rfl⟩
  rw [← Nat.sub_add_cancel hm, pow_add, mul_smul, hf, smul_zero]

end alg

section top
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : Type} [Zero W]

theorem uniform {F : G → W} (hc : HasCompactSupport F) (hl : IsLocallyConstant F) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ u ∈ U, ∀ x, F (u * x) = F x := by
  have hopen : IsOpen {q : G × G | F (q.1 * q.2) = F q.2} :=
    (IsLocallyConstant.prodMk (hl.comp_continuous (continuous_mul (M := G))) (hl.comp_continuous continuous_snd))
      {z : W × W | z.1 = z.2}
  obtain ⟨U, S, hU, -, h1, hS, hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : G))) hc hopen
    (by rintro ⟨u, x⟩ ⟨hu, -⟩; simp_all)
  refine ⟨U ∩ U⁻¹, hU.inter hU.inv, ⟨h1 rfl, ?_⟩, fun u hu x => ?_⟩
  · simpa using h1 (Set.mem_singleton (1 : G))
  by_cases hx : x ∈ tsupport F
  · exact @hsub (u, x) ⟨hu.1, hS hx⟩
  by_cases hux : u * x ∈ tsupport F
  · have h : F (u⁻¹ * (u * x)) = F (u * x) := @hsub (u⁻¹, u * x) ⟨hu.2, hS hux⟩
    rw [inv_mul_cancel_left] at h
    exact h.symm
  rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hux]

end top

section main
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {O V M : Type} [CommRing O]
  [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M]

theorem loc {J : Subgroup G} (σ : Representation O J V) (hJ : IsOpen (J : Set G)) (q : O)
    (hq : ∀ m : M, q • m = 0) (hc : IsOpen {j : J | ∀ x : V, ∃ y : V, σ j x - x = q • y})
    {F : G → V ⊗[O] M} (hF : F ∈ SchwartzLifting.A M J σ) : IsLocallyConstant F := by
  refine (IsLocallyConstant.iff_exists_open F).2 fun g => ?_
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' (Subtype.val '' {j : J | ∀ x : V, ∃ y : V, σ j x - x = q • y}),
    (hJ.isOpenMap_subtype_val _ hc).preimage (continuous_const.mul continuous_id), ⟨1, fun x => ⟨0, ?_⟩, ?_⟩, ?_⟩
  · simp
  · simp
  rintro x ⟨j, hj, hx⟩
  obtain rfl : x = g * (j : G) := by rw [hx, mul_inv_cancel_left]
  have := hF.2 (g * j) j⁻¹
  rw [Subgroup.coe_inv, mul_inv_cancel_right, inv_inv, act_triv σ q hq j hj] at this
  exact this.symm

variable {N J J0 : Subgroup G} {t : G} {σ : Representation O J V} {ell : V →ₗ[O] O}

theorem term_mk (hfix : ∀ n : J, (n : G) ∈ N → ell ∘ₗ σ n = ell) {F : G → V ⊗[O] M} (hF : F ∈ SchwartzLifting.A M J σ)
    (x : G) (n : N) :
    SchwartzLifting.ellTensorId ell (F (x * ((Quotient.out (QuotientGroup.mk n : N ⧸ J.subgroupOf N) : N) : G))) =
      SchwartzLifting.ellTensorId ell (F (x * (n : G))) := by
  obtain ⟨⟨k, hk⟩, h⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf N) n
  rw [h]
  have := hF.2 (x * (n : G)) ⟨k, Subgroup.mem_subgroupOf.1 hk⟩
  simp only [Subgroup.coe_mul, ← mul_assoc] at *
  rw [this, ellTensorId_tensorCoeffAction σ ell _ 1, one_smul]
  rw [one_smul]
  exact hfix _ (inv_mem k.2)

theorem finite_terms (hN : IsClosed (N : Set G)) (hJ : IsOpen (J : Set G))
    {F : G → V ⊗[O] M} (hF : F ∈ SchwartzLifting.A M J σ) (x : G) :
    (Function.support fun c : N ⧸ J.subgroupOf N =>
      SchwartzLifting.ellTensorId ell (F (x * ((Quotient.out c : N) : G)))).Finite := by
  have hP : IsOpen (J.subgroupOf N : Set N) := hJ.preimage continuous_subtype_val
  have := QuotientGroup.discreteTopology hP
  have hK : IsCompact ((Subtype.val : N → G) ⁻¹' (Homeomorph.mulLeft x ⁻¹' tsupport F)) :=
    hN.isClosedEmbedding_subtypeVal.isCompact_preimage ((Homeomorph.mulLeft x).isCompact_preimage.2 hF.1)
  refine ((hK.image (QuotientGroup.continuous_mk (N := J.subgroupOf N))).finite_of_discrete).subset fun c hc => ?_
  refine ⟨Quotient.out c, ?_, QuotientGroup.out_eq' c⟩
  refine subset_tsupport F fun h => hc ?_
  simp only [Homeomorph.coe_mulLeft] at h
  simp [h]

def conjOnSubgroup₂ (N : Subgroup G) (a : G) (ha : ∀ n ∈ N, a * n * a⁻¹ ∈ N) (n : N) : N := ⟨a * n * a⁻¹, ha n n.2⟩

def conjOnCosets (N J : Subgroup G) (a : G) (ha : ∀ n ∈ N, a * n * a⁻¹ ∈ N) (c : N ⧸ J.subgroupOf N) :
    N ⧸ J.subgroupOf N := QuotientGroup.mk (conjOnSubgroup₂ N a ha (Quotient.out c))

theorem conjOnCosets_mk (a : G) (haJ : a ∈ J) (ha : ∀ n ∈ N, a * n * a⁻¹ ∈ N) (n : N) :
    conjOnCosets N J a ha (QuotientGroup.mk n) = QuotientGroup.mk (conjOnSubgroup₂ N a ha n) := by
  obtain ⟨⟨k, hk⟩, h⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf N) n
  rw [conjOnCosets, h, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have e : ((conjOnSubgroup₂ N a ha (n * k))⁻¹ * conjOnSubgroup₂ N a ha n : N) = (a * (k : G)⁻¹ * a⁻¹ : G) := by
    simp [conjOnSubgroup₂]; group
  rw [e]
  exact mul_mem (mul_mem haJ (inv_mem (Subgroup.mem_subgroupOf.1 hk))) (inv_mem haJ)

def conjOnCosetsEquiv (a : G) (haJ : a ∈ J) (ha : ∀ n ∈ N, a * n * a⁻¹ ∈ N) (ha' : ∀ n ∈ N, a⁻¹ * n * a⁻¹⁻¹ ∈ N) :
    (N ⧸ J.subgroupOf N) ≃ (N ⧸ J.subgroupOf N) where
  toFun := conjOnCosets N J a ha
  invFun := conjOnCosets N J a⁻¹ ha'
  left_inv c := by
    induction c using QuotientGroup.induction_on with
    | H n =>
      rw [conjOnCosets_mk a haJ, conjOnCosets_mk _ (inv_mem haJ)]
      congr 1
      exact Subtype.ext (by simp [conjOnSubgroup₂, mul_assoc])
  right_inv c := by
    induction c using QuotientGroup.induction_on with
    | H n =>
      rw [conjOnCosets_mk _ (inv_mem haJ), conjOnCosets_mk a haJ]
      congr 1
      exact Subtype.ext (by simp [conjOnSubgroup₂, mul_assoc])

theorem main (hN : IsClosed (N : Set G)) (hJ : IsOpen (J : Set G)) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ)
    (normN : ∀ n, n ∈ N ↔ t * n * t⁻¹ ∈ N) (normJ0 : ∀ a ∈ J0, ∀ n ∈ N, a * n * a⁻¹ ∈ N)
    (commJ0 : ∀ a ∈ J0, t * a = a * t)
    (functional_invariant : ∀ n : J, (n : G) ∈ N → ell ∘ₗ σ n = ell)
    (functional_character : ∀ a : J0, ell ∘ₗ σ (Subgroup.inclusion hJ0 a)⁻¹ = ((lam a : Oˣ) : O) • ell)
    (q : O) (hq : ∀ m : M, q • m = 0) (hc : IsOpen {j : J | ∀ x : V, ∃ y : V, σ j x - x = q • y})
    (l : ℕ) {F : G → V ⊗[O] M} (hF : F ∈ SchwartzLifting.A M J σ) : SchwartzLifting.e N J t l ell F ∈ SchwartzModule.sub M N J0 lam := by
  have hpow : ∀ k : ℕ, ∀ n, n ∈ N ↔ t ^ k * n * (t ^ k)⁻¹ ∈ N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro n
      rw [ih n, normN, pow_succ']
      simp [mul_assoc]
  refine ⟨fun g m hm => ?_, fun g a => ?_, ?_, ?_⟩
  · have hm' : (t ^ l)⁻¹ * m * t ^ l ∈ N := by
      rw [hpow l]
      simpa [mul_assoc] using hm
    rw [SchwartzLifting.e, SchwartzLifting.e]
    conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm (⟨_, hm'⟩ : N) : Equiv.Perm (N ⧸ J.subgroupOf N))]
    refine finsum_congr fun c => ?_
    induction c using QuotientGroup.induction_on with
    | H n =>
      rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, term_mk functional_invariant hF, term_mk functional_invariant hF]
      simp [mul_assoc]
  · have ha' : ∀ n ∈ N, (a : G)⁻¹ * n * (a : G)⁻¹⁻¹ ∈ N := normJ0 _ (inv_mem a.2)
    rw [SchwartzLifting.e, SchwartzLifting.e, smul_finsum' _ (finite_terms hN hJ hF _)]
    conv_rhs => rw [← finsum_comp_equiv (conjOnCosetsEquiv (J := J) (a : G) (hJ0 a.2) (normJ0 _ a.2) ha')]
    refine finsum_congr fun c => ?_
    induction c using QuotientGroup.induction_on with
    | H n =>
      change _ = _ • SchwartzLifting.ellTensorId ell (F (g * t ^ l * ((Quotient.out (conjOnCosets N J (a : G) (normJ0 _ a.2) (QuotientGroup.mk n)) : N) : G)))
      rw [conjOnCosets_mk _ (hJ0 a.2), term_mk functional_invariant hF, term_mk functional_invariant hF]
      have e : g * (a : G) * t ^ l * (n : G) = g * t ^ l * (conjOnSubgroup₂ N (a : G) (normJ0 _ a.2) n : G) *
          ((Subgroup.inclusion hJ0 a : J) : G) := by
        have : Commute t (a : G) := commJ0 _ a.2
        simp only [conjOnSubgroup₂, Subgroup.coe_inclusion, mul_assoc, inv_mul_cancel, mul_one]
        rw [← mul_assoc (a : G) (t ^ l), ← (this.pow_left l).eq, mul_assoc]
      rw [e, hF.2, ellTensorId_tensorCoeffAction σ ell _ _ (functional_character a)]
  · obtain ⟨U, hU, h1, hinv⟩ := uniform hF.1 (loc σ hJ q hq hc hF)
    refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(fun x => x * g⁻¹) ⁻¹' U,
      hU.preimage (continuous_id.mul continuous_const), by simpa using h1, fun x hx => ?_⟩
    refine finsum_congr fun c => ?_
    have := hinv _ hx (g * t ^ l * ((Quotient.out c : N) : G))
    simp only [← mul_assoc, inv_mul_cancel_right] at this
    rw [this]
  · refine ⟨(fun y => y * (t ^ l)⁻¹) '' tsupport F, hF.1.image (continuous_id.mul continuous_const), fun g hg => ?_⟩
    obtain ⟨c, hcne⟩ : ∃ c : N ⧸ J.subgroupOf N, SchwartzLifting.ellTensorId ell (F (g * t ^ l * ((Quotient.out c : N) : G))) ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (finsum_eq_zero_of_forall_eq_zero h)
    refine Set.mem_mul.2 ⟨_, ⟨g * t ^ l * ((Quotient.out c : N) : G), subset_tsupport F fun h => hcne (by rw [h, map_zero]), rfl⟩,
      t ^ l * ((Quotient.out c : N) : G)⁻¹ * (t ^ l)⁻¹, (hpow l _).1 (inv_mem (Quotient.out c).2), ?_⟩
    simp [mul_assoc]

end main

end ArtinAllFieldsLemmas.ProjectionSchwartzTorsion
end
