import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerBlockLifting.Diagonalization
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.BlockJoinCoordinates
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient ArtinAllFieldsProofs.TwoBlockLinking
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

theorem toKap_eq [𝔶.IsPrime] (r : 𝒰 O D.K n) : toKap 𝔶 r = algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 r) := rfl

theorem xRep_y [𝔶.IsPrime] (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) (g : D.K.G) :
    (xRep h hs g).y = ((uS O D.K n).x g).y.map (toKap 𝔶) := rfl

theorem frob_inj [𝔶.IsPrime] (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) {v : D.K.Prime} (hv : v.place ∈ A.set) :
    Function.Injective fun i => (xRep h hs (frob v)).y i i := fun i k e => by
  by_contra hik
  refine h.sep hv hik (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [map_sub, sub_eq_zero]
  apply IsFractionRing.injective (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)
  simpa only [xRep_y, Matrix.map_apply, toKap_eq] using e

theorem isClosed_zero {G R : Type} [TopologicalSpace G] [CommRing R] [IsCNL R] {f : G → R} (hf : IsCont R f) :
    IsClosed {g | f g = 0} := by
  have : IsLocalRing R := IsCNL.isLocalRing
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro g hg
  obtain ⟨N, -, -, c⟩ := hf
  obtain ⟨m, hm⟩ : ∃ m, f g ∉ maximalIdeal R ^ m := by
    by_contra! hall
    exact hg ((IsCNL.isAdicComplete (R := R)).toIsHausdorff.haus _ fun m => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact hall m)
  filter_upwards [c m g] with g' e (eq : f g' = 0)
  rw [ringJacobson_eq_maximalIdeal] at e
  have le : maximalIdeal R ^ m • N ≤ maximalIdeal R ^ m :=
    le_trans (Submodule.smul_mono le_rfl le_top) (by rw [smul_eq_mul, Ideal.mul_top])
  refine hm ?_
  simpa [eq] using le e

theorem exists_tame_conj [𝔶.IsPrime] (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) {v : D.K.Prime} (hv : v.place ∈ A.set) :
    ∃ j : (MatrixVectorAlgebra n (Kap 𝔶))ˣ, ∀ g ∈ Dec v, ∀ i l, i ≠ l → ((↑j⁻¹ : MatrixVectorAlgebra n (Kap 𝔶)) * xRep h hs g * ↑j).y i l = 0 := by
  classical
  let X := xRep h hs
  obtain ⟨j, hj⟩ := exists_diag (X (frob v)) (frob_inj h hs hv)
  refine ⟨j, fun g hg i l il => ?_⟩
  have : IsCNL (𝒰 O D.K n ⧸ 𝔶) := isCNL_quotient_of_sols_le₂ hs
  have : IsLocalRing (𝒰 O D.K n ⧸ 𝔶) := IsCNL.isLocalRing
  have : IsLocalHom (Ideal.Quotient.mkₐ O 𝔶) :=
    ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔶) Ideal.Quotient.mk_surjective).map_nonunit⟩
  let P := (uS O D.K n).map (Ideal.Quotient.mkₐ O 𝔶)
  have hP : IsSol S P := (sols_le_ker (Ideal.Quotient.mkₐ O 𝔶)).1 (hs.trans (Ideal.Quotient.mkₐ_ker O 𝔶).ge)
  obtain ⟨S₁, hS₁⟩ := h.level
  have t0 : P.t = 0 := funext fun j => eq_zero_iff_mem.2
    (hS₁ <| Ideal.mem_sup_left <| Ideal.mem_sup_right <| Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _)))
  have hd := deep_of_mem hv
  have hw : ¬ Wild v := hd.not_wild
  let cj : MatrixVectorAlgebra n (Kap 𝔶) → MatrixVectorAlgebra n (Kap 𝔶) := fun a => ↑j⁻¹ * a * ↑j
  let T : Subgroup D.K.G :=
    { carrier := {g | ∀ i l, i ≠ l → (cj (X g)).y i l = 0}
      one_mem' := fun i l il => by simp [cj, il]
      mul_mem' := fun {a b} ha hb i l il => by
        rw [show cj (X (a * b)) = cj (X a) * cj (X b) by simp [cj, mul_assoc], MatrixVectorAlgebra.mul_y, orderMul_apply]
        exact Finset.sum_eq_zero fun m _ => by
          rcases eq_or_ne i m with rfl | im
          · simp [hb i l il]
          · simp [ha i m im]
      inv_mem' := fun {a} ha i l il => by
        have e : cj (X a) * cj (X a⁻¹) = 1 := by
          rw [show cj (X a) * cj (X a⁻¹) = cj (X (a * a⁻¹)) by simp only [cj, map_mul, mul_assoc, Units.mul_inv_cancel_left], mul_inv_cancel, map_one]
          simp [cj]
        have e' := congrArg (fun x : MatrixVectorAlgebra n (Kap 𝔶) => x.y i l) e
        have hne : (cj (X a)).y i i ≠ 0 := fun z => by
          simpa [triangularAlgebraMul_zero_apply_diag, z] using congrArg (fun x : MatrixVectorAlgebra n (Kap 𝔶) => x.y i i) e
        rw [MatrixVectorAlgebra.mul_y, orderMul_apply, Finset.sum_eq_single i (fun m _ mi => by simp [ha i m mi.symm]) (by simp)] at e'
        simpa [il, hne] using e' }
  have cl : IsClosed (T : Set D.K.G) := by
    have : (T : Set D.K.G) = ⋂ i, ⋂ l, ⋂ (_ : i ≠ l), {g | (cj (X g)).y i l = 0} := by
      ext g; simp [T]
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun l => isClosed_iInter fun il => ?_
    let f : MatrixVectorAlgebra n (Kap 𝔶) →ₗ[Kap 𝔶] Kap 𝔶 :=
      { toFun := fun a => (cj a).y i l
        map_add' := fun a b => by simp [cj, mul_add, add_mul, orderMul_add, add_orderMul]
        map_smul' := fun c a => by simp [cj, mul_smul_comm, smul_mul_assoc, orderMul_smul, smul_orderMul] }
    obtain ⟨⟨b, hb⟩, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝒰 O D.K n ⧸ 𝔶))
      fun rs : Fin (n + 1) × Fin (n + 1) => f (MatrixVectorAlgebra.e rs.1 rs.2)
    choose c hc using hc
    have hF : IsCont (𝒰 O D.K n ⧸ 𝔶) fun g => ∑ rs : Fin (n + 1) × Fin (n + 1), c rs * (P.x g).y rs.1 rs.2 := by
      refine IsCont.sum _ fun rs _ => (IsCont.const (c rs)).mul ?_
      have := (hP.rep.cont (.y rs.1 rs.2)).add (.const ((1 : Mat n (𝒰 O D.K n ⧸ 𝔶)) rs.1 rs.2))
      simpa [ElementCoordinate.val] using this
    have hb0 : algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) b ≠ 0 := fun z =>
      nonZeroDivisors.ne_zero hb ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 z)
    convert isClosed_zero hF using 1
    ext g
    simp only [Set.mem_setOf_eq]
    rw [← map_eq_zero_iff _ (IsFractionRing.injective (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)), map_sum]
    have hz : ∀ m, f (MatrixVectorAlgebra.z m) = 0 := fun m => by simp [f, cj]
    have key : f (X g) = ∑ rs : Fin (n + 1) × Fin (n + 1), (X g).y rs.1 rs.2 * f (MatrixVectorAlgebra.e rs.1 rs.2) := by
      conv_lhs => rw [MatrixVectorAlgebra.eq_sum (X g)]
      simp [map_sum, hz, Fintype.sum_prod_type]
    have : ∑ rs : Fin (n + 1) × Fin (n + 1), algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (c rs * (P.x g).y rs.1 rs.2)
        = algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) b * f (X g) := by
      rw [key, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rs _ => ?_
      rw [map_mul, hc rs, Algebra.smul_def, mul_assoc, mul_comm (f (MatrixVectorAlgebra.e rs.1 rs.2))]
      rfl
    rw [this, mul_eq_zero, or_iff_right hb0]
    rfl
  have hf : frob v ∈ T := fun i l il => by simp only [cj, X] at hj ⊢; rw [hj]; simp [il]
  have ht : tau v ∈ T := fun i l il => by
    refine diag_poly hj (fun m => algebraMap _ (Kap 𝔶) (P.η ⟨v, hw⟩ m)) ?_ il
    have hc := congrArg (fun y : Mat n (𝒰 O D.K n ⧸ 𝔶) => y.map (algebraMap _ (Kap 𝔶))) (hP.chart ⟨v, hw⟩)
    simp only [t0, Matrix.map_add _ (map_add (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))), Matrix.map_one _ (map_zero _) (map_one _), map_orderPolyShift] at hc
    rw [show ((algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) ∘ (0 : Fin n → 𝒰 O D.K n ⧸ 𝔶)) = 0 from funext fun _ => map_zero _] at hc
    exact hc
  obtain ⟨g', hg', e⟩ := hd.marked.toIsOver.D_le (K := D.K.K) (H := T.map D.K.G.subtype)
    (D.K.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ cl) ⟨_, ht, rfl⟩ ⟨_, hf, rfl⟩ ⟨hg, g.2⟩
  cases Subtype.ext e
  exact hg' i l il

end ArtinAllFieldsProofs.BlockJoinCoordinates
