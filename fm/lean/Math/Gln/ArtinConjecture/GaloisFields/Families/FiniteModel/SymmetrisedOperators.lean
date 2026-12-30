import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.EigenCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.HomotopyEndomorphismRing
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainEndomorphismSymmetrisation
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {A : Type} [CommRing A] {rk : ℕ → ℕ} (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A)

theorem scal_cm (a : A) : IsCM d d fun i => a • (1 : Matrix (Fin (rk i)) (Fin (rk i)) A) := fun i => by simp

def sc (a : A) : HomotopyEndomorphismRing d := cls d (scal_cm d a)

theorem sc_comm (a : A) (q : HomotopyEndomorphismRing d) : sc d a * q = q * sc d a := by
  obtain ⟨F, rfl⟩ := (hCon d).mk'_surjective q
  rw [sc, cls, ← map_mul, ← map_mul]
  exact congrArg _ (Subtype.ext (funext fun i => by simp [Pi.mul_apply]))

theorem act_sc {R : Type} [CommRing R] (φ : A →+* R) (i : ℕ) (a : A) : act d φ i (sc d a) = φ a • 1 := by
  rw [sc, act_smul d φ i a (F := fun _ => 1) (fun i => by simp) (scal_cm d a), ← map_one (act d φ i)]
  rfl

theorem cls_mul_iff {F G F' G' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hF : IsCM d d F) (hG : IsCM d d G)
    (hF' : IsCM d d F') (hG' : IsCM d d G') :
    cls d hF * cls d hG = cls d hF' * cls d hG' ↔ ChainHomotopic d (fun i => F i * G i) (fun i => F' i * G' i) := by
  rw [cls, cls, cls, cls, ← map_mul, ← map_mul]
  exact (hCon d).eq

theorem homotopyClass_smul_pow {F : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hF : IsCM d d F) (a : A) (e : ℕ) :
    ∃ h : IsCM d d fun i => a • F i ^ e, cls d h = sc d a * cls d hF ^ e := by
  let P : ChainEndomorphismSubring d := (⟨_, scal_cm d a⟩ : ChainEndomorphismSubring d) * (⟨F, hF⟩ : ChainEndomorphismSubring d) ^ e
  have e1 : (fun i => a • F i ^ e) = P.1 := by
    funext i
    simp [P, Pi.mul_apply, Pi.pow_apply]
  refine ⟨e1 ▸ P.2, ?_⟩
  rw [sc, cls, cls, cls, ← map_pow, ← map_mul]
  exact congrArg _ (Subtype.ext e1)

theorem semi_prod {Q S : Type} [Ring Q] [CommRing S] (v : S →+* Q) {ι : Type} (u : ι → S) (σ : ι ↪ ι) (t : Q)
    (h : ∀ j, t * v (u j) = v (u (σ j)) * t) (T : Finset ι) :
    t * v (∏ j ∈ T, u j) = v (∏ j ∈ T.map σ, u j) * t := by
  induction T using Finset.induction with
  | empty =>
    simp only [Finset.map_empty, Finset.prod_empty, map_one, mul_one, one_mul]
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, Finset.map_insert, Finset.prod_insert (by simpa using hj), map_mul, map_mul, ← mul_assoc, h,
      mul_assoc, ih, ← mul_assoc]

theorem aeval_fibreCohomologyAction_mk {R : Type} [CommRing R] (φ : A →+* R) (i : ℕ) (F : ChainEndomorphismSubring d) (q : Polynomial R) (x : Fin (rk i) → R)
    (hx : x ∈ Cy (fun i => (d i).map φ) i) :
    ∃ hy : aeval ((F.1 i).map φ) q *ᵥ x ∈ Cy (fun i => (d i).map φ) i,
      aeval (fibreCohomologyAction d φ i F) q (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨_, hy⟩ := by
  induction q using Polynomial.induction_on generalizing x with
  | C a =>
    have e : aeval ((F.1 i).map φ) (C a) *ᵥ x = a • x := by
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    refine ⟨e ▸ Submodule.smul_mem _ a hx, ?_⟩
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, ← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext e.symm)
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp x hx
    obtain ⟨h2, e2⟩ := hq x hx
    have e : aeval ((F.1 i).map φ) (p + q) *ᵥ x = aeval ((F.1 i).map φ) p *ᵥ x + aeval ((F.1 i).map φ) q *ᵥ x := by
      rw [map_add, Matrix.add_mulVec]
    refine ⟨e ▸ Submodule.add_mem _ h1 h2, ?_⟩
    rw [map_add, LinearMap.add_apply, e1, e2, ← Submodule.Quotient.mk_add]
    exact congrArg _ (Subtype.ext e.symm)
  | monomial k a ih =>
    obtain ⟨h1, e1⟩ := ih _ (mulVec_mem_matrixComplexCycles (IsCM.map F.2 φ) i x hx)
    have e : aeval ((F.1 i).map φ) (C a * X ^ (k + 1)) *ᵥ x =
        aeval ((F.1 i).map φ) (C a * X ^ k) *ᵥ ((F.1 i).map φ *ᵥ x) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Matrix.mulVec_mulVec]
    refine ⟨e ▸ h1, ?_⟩
    conv_lhs => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply, fibreCohomologyAction_mk, e1]
    exact congrArg _ (Subtype.ext e.symm)

theorem act_le {B : Base} (φ : A →+* Ql B.p) (hφ : ∀ a, ‖φ a‖ ≤ 1) (i : ℕ) (z : HomotopyEndomorphismRing d) (a : Ql B.p)
    (v : MatrixComplexCohomology (fun i => (d i).map φ) i) (hv : v ≠ 0) (he : act d φ i z v = a • v) : ‖a‖ ≤ 1 := by
  obtain ⟨F, rfl⟩ := (hCon d).mk'_surjective z
  change fibreCohomologyAction d φ i F v = a • v at he
  let q := (F.1 i).charpoly.map φ
  have hq : q = ((F.1 i).map φ).charpoly := (Matrix.charpoly_map _ φ).symm
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨hy, e⟩ := aeval_fibreCohomologyAction_mk d φ i F q x hx
  have h0 : aeval (fibreCohomologyAction d φ i F) q (Submodule.Quotient.mk ⟨x, hx⟩) = 0 := by
    rw [e]
    have : (⟨_, hy⟩ : Cy (fun i => (d i).map φ) i) = 0 :=
      Subtype.ext (by simp [hq, Matrix.aeval_self_charpoly])
    rw [this]; rfl
  rw [Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 he, hv⟩] at h0
  have hr : q.eval a = 0 := (smul_eq_zero.1 h0).resolve_right hv
  by_contra hc
  have hm : q.Monic := (Matrix.charpoly_monic _).map φ
  have hq' := hm.as_sum
  rw [hq', eval_add, eval_pow, eval_X, eval_finsetSum] at hr
  have hlt : ∀ T : Finset ℕ, (∀ k ∈ T, k < q.natDegree) →
      ‖∑ k ∈ T, (C (q.coeff k) * X ^ k).eval a‖ < ‖a ^ q.natDegree‖ := by
    intro T
    induction T using Finset.induction with
    | empty => simp; exact pow_pos (lt_trans zero_lt_one (not_le.1 hc)) _
    | insert k T hk ih =>
      intro hT
      rw [Finset.sum_insert hk]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt ?_ (ih fun k' hk' => hT k' (Finset.mem_insert_of_mem hk')))
      rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, norm_pow]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) ?_)
        (pow_lt_pow_right₀ (not_le.1 hc) (hT k (Finset.mem_insert_self k T)))
      rw [Polynomial.coeff_map]; exact hφ _
  have h2 := hlt _ fun k hk => Finset.mem_range.1 hk
  rw [eq_neg_of_add_eq_zero_left hr, norm_neg] at h2
  exact lt_irrefl _ h2

theorem sym_ops {ι κ τ : Type} [Fintype ι] [Fintype κ] (uZ : ι → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A)
    (nZ : κ → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (hu : ∀ j, IsCM d d (uZ j)) (hn : ∀ k, IsCM d d (nZ k))
    (hc : ∀ x y : ι ⊕ κ, ChainHomotopic d (fun i => Sum.elim uZ nZ x i * Sum.elim uZ nZ y i)
      (fun i => Sum.elim uZ nZ y i * Sum.elim uZ nZ x i))
    (s : ι → Aˣ) (e : ι → ℕ) (he : ∀ j, 1 ≤ e j) (tZ : τ → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A)
    (ht : ∀ t, IsCM d d (tZ t))
    (hp : ∀ t, ∃ (σ : Equiv.Perm ι) (π : Equiv.Perm κ),
      (∀ j, cls d (ht t) * (sc d (s j) * cls d (hu j) ^ e j) =
        (sc d (s (σ j)) * cls d (hu (σ j)) ^ e (σ j)) * cls d (ht t)) ∧
      ∀ k, cls d (ht t) * cls d (hn k) = cls d (hn (π k)) * cls d (ht t)) :
    ∃ (U : Unit → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A)
      (N : Fin (Fintype.card κ) → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A)
      (hU : ∀ j, IsCM d d (U j)) (hN : ∀ k, IsCM d d (N k)),
      (∀ (x : Unit ⊕ Fin (Fintype.card κ)) (y : (Unit ⊕ Fin (Fintype.card κ)) ⊕ τ),
        ChainHomotopic d (fun i => Sum.elim U N x i * Sum.elim (Sum.elim U N) tZ y i)
          (fun i => Sum.elim (Sum.elim U N) tZ y i * Sum.elim U N x i)) ∧
      (∀ (R : Type) [CommRing R] [Finite R] (φ : A →+* R) (i : ℕ),
        ((⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap (IsCM.map (hu j) φ) i)) ⊓ ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap (IsCM.map (hn k) φ) i)) =
        (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap (IsCM.map (hU j) φ) i)) ⊓ ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap (IsCM.map (hN k) φ) i)) ∧
      (∀ (B : Base) (φ : A →+* Ql B.p), (∀ a, ‖φ a‖ ≤ 1) → (∀ j, ‖φ (s j)‖ = 1) → ∀ i,
        ((⨅ j, unitPart (B := B) (cohomologyMapOfChainMap (IsCM.map (hu j) φ) i)) ⊓
          ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap (IsCM.map (hn k) φ) i)) =
        (⨅ j, unitPart (B := B) (cohomologyMapOfChainMap (IsCM.map (hU j) φ) i)) ⊓
          ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap (IsCM.map (hN k) φ) i)) := by
  let X : ι ⊕ κ → HomotopyEndomorphismRing d := Sum.elim (fun j => cls d (hu j)) fun k => cls d (hn k)
  let G : Set (HomotopyEndomorphismRing d) := Set.range X ∪ Set.range (sc d)
  have hG : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a := by
    rintro a (⟨x, rfl⟩ | ⟨r, rfl⟩) b (⟨y, rfl⟩ | ⟨r', rfl⟩)
    · have := hc x y
      rcases x with j | k <;> rcases y with j' | k' <;> exact (cls_mul_iff d _ _ _ _).2 this
    · exact (sc_comm d r' _).symm
    · exact sc_comm d r _
    · exact sc_comm d r _
  let S := Subring.closure G
  letI : CommRing S := Subring.closureCommRingOfComm (fun a_ ha_ b_ hb_ _ => (hG) a_ ha_ b_ hb_)
  let uS : ι → S := fun j => ⟨cls d (hu j), Subring.subset_closure (Or.inl ⟨Sum.inl j, rfl⟩)⟩
  let sS : ι → S := fun j => ⟨sc d (s j), Subring.subset_closure (Or.inr ⟨_, rfl⟩)⟩
  let nS : κ → S := fun k => ⟨cls d (hn k), Subring.subset_closure (Or.inl ⟨Sum.inr k, rfl⟩)⟩
  let u' : ι → S := fun j => sS j * uS j ^ e j
  obtain ⟨U, hU⟩ := (hCon d).mk'_surjective (∏ j, u' j : S).1
  choose N hN using fun k : Fin (Fintype.card κ) => (hCon d).mk'_surjective (elementarySymmetricSum₂ nS (k.val + 1)).1
  let Y : Unit ⊕ Fin (Fintype.card κ) → S := Sum.elim (fun _ => ∏ j, u' j) fun k => elementarySymmetricSum₂ nS (k.val + 1)
  have hY : ∀ x, ∃ h : IsCM d d (Sum.elim (fun _ : Unit => U.1) (fun k => (N k).1) x), cls d h = (Y x).1 := by
    rintro (_ | k)
    exacts [⟨U.2, hU⟩, ⟨(N k).2, hN k⟩]
  refine ⟨fun _ => U.1, fun k => (N k).1, fun _ => U.2, fun k => (N k).2, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨h1, e1⟩ := hY x
    rcases y with y | t
    · obtain ⟨h2, e2⟩ := hY y
      refine (cls_mul_iff d h1 h2 h2 h1).1 ?_
      rw [e1, e2]
      exact congrArg Subtype.val (mul_comm (Y x) (Y y))
    · refine (cls_mul_iff d h1 (ht t) (ht t) h1).1 ?_
      rw [e1]
      obtain ⟨σ, π, hσ, hπ⟩ := hp t
      rcases x with _ | k
      · have := semi_prod S.subtype u' σ.toEmbedding (cls d (ht t)) hσ Finset.univ
        rw [Finset.map_univ_equiv] at this
        exact this.symm
      · have key : ∀ T : Finset (Finset κ), cls d (ht t) * (∑ a ∈ T, ∏ j ∈ a, nS j : S).1 =
            (∑ a ∈ T.map (Finset.mapEmbedding π.toEmbedding).toEmbedding, ∏ j ∈ a, nS j : S).1 * cls d (ht t) := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | insert a T ha ih =>
            rw [Finset.sum_insert ha, Finset.map_insert, Finset.sum_insert (by simpa using ha)]
            show _ * ((∏ j ∈ a, nS j : S).1 + (∑ a ∈ T, ∏ j ∈ a, nS j : S).1) = (_ + _) * _
            rw [mul_add, add_mul, ih]
            congr 1
            exact semi_prod S.subtype nS π.toEmbedding (cls d (ht t)) hπ a
        have := key (Finset.univ.powersetCard (k.val + 1))
        rw [← Finset.powersetCard_map, Finset.map_univ_equiv] at this
        exact this.symm
  · intro R _ _ φ i
    let σ : S →+* Module.End R (MatrixComplexCohomology (fun i => (d i).map φ) i) := (act d φ i).comp S.subtype
    haveI : Finite (MatrixComplexCohomology (fun i => (d i).map φ) i) :=
      Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
    congr 1
    · refine ((fittingInvertiblePart_prod σ uS u' (fun j => φ (s j)) (fun j => (s j).isUnit.map φ) e he fun j => ?_).trans
        (iInf_const (ι := Unit)).symm).trans (iInf_congr fun _ => ?_)
      · show act d φ i (sc d (s j) * cls d (hu j) ^ e j) = _
        rw [map_mul, map_pow, act_sc, smul_mul_assoc, one_mul]; rfl
      · show fittingInvertiblePart (act d φ i (∏ j, u' j : S).1) = _
        rw [← hU]; rfl
    · refine (iInf_fittingNilpotentPart_elementarySymmetric σ nS).trans (iInf_congr fun k => ?_)
      show fittingNilpotentPart (act d φ i (elementarySymmetricSum₂ nS (k.val + 1)).1) = _
      rw [← hN]; rfl
  · intro B φ hφ hs i
    let σ : S →+* Module.End (Ql B.p) (MatrixComplexCohomology (fun i => (d i).map φ) i) := (act d φ i).comp S.subtype
    have hev : ∀ (z : S) (a : Ql B.p) v, v ≠ 0 → σ z v = a • v → ‖a‖ ≤ 1 := fun z => act_le d φ hφ i z.1
    congr 1
    · refine ((unit_prod σ hev uS u' (fun j => φ (s j)) hs e he fun j => ?_).trans
        (iInf_const (ι := Unit)).symm).trans (iInf_congr fun _ => ?_)
      · show act d φ i (sc d (s j) * cls d (hu j) ^ e j) = _
        rw [map_mul, map_pow, act_sc, smul_mul_assoc, one_mul]; rfl
      · show unitPart (B := B) (act d φ i (∏ j, u' j : S).1) = _
        rw [← hU]; rfl
    · refine (iInf_nilPart_elementarySymmetric σ hev nS).trans (iInf_congr fun k => ?_)
      show nilPart (B := B) (act d φ i (elementarySymmetricSum₂ nS (k.val + 1)).1) = _
      rw [← hN]; rfl

end ArtinGaloisProofs.ChainEndomorphismSymmetrisation
