import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 800000
open Polynomial Module
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SlopeZeroCount
variable {K : Type} [Field K] {n : ℕ}

theorem cop_prod (s t : Multiset K) (h : ∀ a ∈ s, ∀ b ∈ t, a ≠ b) :
    IsCoprime (s.map fun a => X - C a).prod (t.map fun a => X - C a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [isCoprime_one_left]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine IsCoprime.mul_left ?_ (ih fun x hx b hb => h x (Multiset.mem_cons_of_mem hx) b hb)
    have ha : ∀ b ∈ t, a ≠ b := fun b hb => h a (Multiset.mem_cons_self a s) b hb
    clear ih h
    induction t using Multiset.induction_on with
    | empty => simp [isCoprime_one_right]
    | cons b t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine IsCoprime.mul_right ?_ (ih fun x hx => ha x (Multiset.mem_cons_of_mem hx))
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (ha b (Multiset.mem_cons_self b t))).isUnit

theorem aeval_comm (T : Module.End K (Fin n → K)) (Q : K[X]) (x : Fin n → K) :
    aeval T Q (T x) = T (aeval T Q x) := by
  have : aeval T Q * T = T * aeval T Q :=
    calc aeval T Q * T = aeval T Q * aeval T (X : K[X]) := by rw [aeval_X]
      _ = aeval T (Q * X) := (map_mul _ _ _).symm
      _ = aeval T (X * Q) := by rw [mul_comm]
      _ = aeval T (X : K[X]) * aeval T Q := map_mul _ _ _
      _ = T * aeval T Q := by rw [aeval_X]
  exact congrFun (congrArg DFunLike.coe this) x

theorem root_of_restrict (T : Module.End K (Fin n → K)) (Q : K[X]) (h : ∀ x ∈ LinearMap.ker (aeval T Q), T x ∈ LinearMap.ker (aeval T Q))
    (α : K) (hα : (T.restrict h).charpoly.IsRoot α) : Q.IsRoot α := by
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 hα).exists_hasEigenvector
  have h1 : T.HasEigenvector α v.1 := by
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun e => hv.2 (Subtype.ext e)⟩
    have := Module.End.mem_eigenspace_iff.1 hv.1
    exact congrArg Subtype.val this
  have h2 := Module.End.aeval_apply_of_hasEigenvector h1 (p := Q)
  rw [LinearMap.mem_ker.1 v.2] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_right h1.2

theorem roots_prod_mem (s : Multiset K) (α : K) (h : ((s.map fun a => X - C a).prod).IsRoot α) : α ∈ s := by
  have hne : (s.map fun a => X - C a).prod ≠ 0 := (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
  rw [← (mem_roots hne)] at h
  rwa [roots_multiset_prod_X_sub_C] at h

theorem charpoly_split (T : Module.End K (Fin n → K)) (E E' : Submodule K (Fin n → K)) (hc : IsCompl E E')
    (hE : ∀ x ∈ E, T x ∈ E) (hE' : ∀ x ∈ E', T x ∈ E') :
    T.charpoly = (T.restrict hE).charpoly * (T.restrict hE').charpoly := by
  let F := T.restrict hE
  let G := T.restrict hE'
  let ψ := F.prodMap G
  let e := Submodule.prodEquivOfIsCompl E E' hc
  let b := (Module.Free.chooseBasis K E).prod (Module.Free.chooseBasis K E')
  have hψ : ψ = e.symm.conj T := by
    apply b.ext
    simp only [Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, LinearMap.prodMap_apply, LinearEquiv.conj_apply,
      LinearEquiv.symm_symm, Submodule.coe_prodEquivOfIsCompl, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.coprod_apply, Submodule.coe_subtype, map_add, Sum.forall, Sum.elim_inl,
      map_zero, ZeroMemClass.coe_zero, add_zero, LinearEquiv.eq_symm_apply, and_self,
      Submodule.coe_prodEquivOfIsCompl', LinearMap.coe_restrict_apply, implies_true, Sum.elim_inr, zero_add,
      e, ψ, F, G, b]
  rw [← e.symm.charpoly_conj T, ← hψ, LinearMap.charpoly_prodMap]

theorem part_ex [IsAlgClosed K] (P : K → Prop) [DecidablePred P] (R : Matrix (Fin n) (Fin n) K) :
    ∃ (e : ℕ) (Y : Matrix (Fin e) (Fin n) K) (Yr : Matrix (Fin n) (Fin e) K) (A : Matrix (Fin e) (Fin e) K),
      Y * Yr = 1 ∧ A * Y = Y * R ∧ (∀ α, A.charpoly.IsRoot α → P α) ∧ (R.charpoly.roots.filter P).card ≤ e := by
  set T : Module.End K (Fin n → K) := Rᵀ.mulVecLin with hT
  have hχ : T.charpoly = R.charpoly := by rw [hT, Matrix.charpoly_mulVecLin, Matrix.charpoly_transpose]
  set su := R.charpoly.roots.filter P with hsu
  set sn := R.charpoly.roots.filter (fun a => ¬ P a) with hsn
  set Qu := (su.map fun a => X - C a).prod with hQu
  set Qn := (sn.map fun a => X - C a).prod with hQn
  have hsplit : Qu * Qn = R.charpoly := by
    rw [hQu, hQn, ← Multiset.prod_add, ← Multiset.map_add, hsu, hsn, Multiset.filter_add_not]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic R)
      (splits_iff_card_roots.1 (IsAlgClosed.splits _))
  have hcop : IsCoprime Qu Qn := cop_prod su sn fun a ha b hb e => by
    rw [hsu, Multiset.mem_filter] at ha
    rw [hsn, Multiset.mem_filter] at hb
    exact hb.2 (e ▸ ha.2)
  have hc : IsCompl (LinearMap.ker (aeval T Qu)) (LinearMap.ker (aeval T Qn)) := by
    refine ⟨disjoint_ker_aeval_of_isCoprime T hcop, ?_⟩
    rw [codisjoint_iff, sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcop, hsplit, ← hχ, LinearMap.aeval_self_charpoly,
      LinearMap.ker_zero]
  have hu : ∀ x ∈ LinearMap.ker (aeval T Qu), T x ∈ LinearMap.ker (aeval T Qu) := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [aeval_comm, hx, map_zero]
  have hn : ∀ x ∈ LinearMap.ker (aeval T Qn), T x ∈ LinearMap.ker (aeval T Qn) := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [aeval_comm, hx, map_zero]
  set F := T.restrict hu with hF
  set G := T.restrict hn with hG
  have hprod : R.charpoly = F.charpoly * G.charpoly := by rw [← hχ]; exact charpoly_split T _ _ hc hu hn
  have hrF : ∀ α, F.charpoly.IsRoot α → P α := fun α h => by
    have := roots_prod_mem su α (root_of_restrict T Qu hu α h)
    rw [hsu, Multiset.mem_filter] at this; exact this.2
  have hrG : ∀ α, G.charpoly.IsRoot α → ¬ P α := fun α h => by
    have := roots_prod_mem sn α (root_of_restrict T Qn hn α h)
    rw [hsn, Multiset.mem_filter] at this; exact this.2
  set e := finrank K (LinearMap.ker (aeval T Qu)) with he
  let b := Module.finBasisOfFinrankEq K (LinearMap.ker (aeval T Qu)) he.symm
  let Y : Matrix (Fin e) (Fin n) K := fun i => (b i : Fin n → K)
  let M := LinearMap.toMatrix b b F
  have hli : LinearIndependent K (fun i => (b i : Fin n → K)) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hrank : Y.rank = e := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin e)
  have hsurj : LinearMap.range Y.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← Matrix.rank, hrank, Module.finrank_fin_fun])
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective Y.mulVecLin hsurj
  have hFb : ∀ i, (F (b i) : Fin n → K) = ∑ j, M j i • (b j : Fin n → K) := fun i => by
    have h := b.sum_repr (F (b i))
    conv_lhs => rw [← h]
    simp only [Submodule.coe_sum, Submodule.coe_smul, M, LinearMap.toMatrix_apply]
  have hcharA : (Mᵀ).charpoly = F.charpoly := by rw [Matrix.charpoly_transpose, LinearMap.charpoly_toMatrix]
  refine ⟨e, Y, LinearMap.toMatrix' g, Mᵀ, ?_, ?_, ?_, ?_⟩
  · have := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
    rw [← this]
    exact congrArg (· * LinearMap.toMatrix' g) (LinearMap.toMatrix'_toLin' Y).symm
  · ext i k
    have h1 : (Y * R) i k = (F (b i) : Fin n → K) k := by
      simp only [hF, LinearMap.coe_restrict_apply, hT, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      simp only [Matrix.vecMul, dotProduct]
      exact Matrix.mul_apply
    rw [h1, hFb]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Matrix.mul_apply
  · intro α h
    rw [hcharA] at h
    exact hrF α h
  · have hne : F.charpoly * G.charpoly ≠ 0 := (F.charpoly_monic.mul G.charpoly_monic).ne_zero
    rw [hsu, hprod, roots_mul hne, Multiset.filter_add,
      Multiset.filter_eq_self.2 (fun a ha => hrF a (isRoot_of_mem_roots ha)),
      Multiset.filter_eq_nil.2 (fun a ha => hrG a (isRoot_of_mem_roots ha)), add_zero]
    exact (card_roots' _).trans (LinearMap.charpoly_natDegree F).le

end ArtinGaloisProofs.SlopeZeroCount
