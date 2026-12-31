import Mathlib

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition
open Matrix IsLocalRing

variable {R R' k σ Ω ι : Type} [CommRing R] [CommRing R'] [Field k] [Fintype σ] [DecidableEq σ] {y y' : σ → Ω → R} {I : σ → Ω}

def pl (y : σ → Ω → R) (I : σ → Ω) : R := (of fun l k => y k (I l)).det

def plA : (Ω → R) [⋀^σ]→ₗ[R] ((σ → Ω) → R) := .pi fun I => detRowAlternating.compLinearMap (.funLeft R R I)

@[simp] theorem plA_apply : plA y = pl y := funext fun I => det_transpose (of fun l k => y k (I l))

theorem map_plucker₂ (f : R →+* R') : f (pl y I) = pl (fun k ω => f (y k ω)) I := f.map_det _

theorem plucker_linearCombination (c : Matrix σ σ R) : pl (fun k => ∑ j, c k j • y j) I = c.det * pl y I := by
  rw [pl, pl, mul_comm, ← c.det_transpose, ← det_mul]; congr 1; ext; simp [Matrix.mul_apply, mul_comm]

theorem exists_pl_eq_mul_of_mem_span (h : ∀ k, y' k ∈ Submodule.span R (.range y)) : ∃ u, ∀ I, pl y' I = u * pl y I := by
  choose c e using fun k => (Submodule.mem_span_range_iff_exists_fun R).1 (h k)
  exact ⟨_, fun I => funext e ▸ plucker_linearCombination (of c)⟩

theorem plucker_smul₂ (c : R) : pl (fun k => c • y k) I = c ^ Fintype.card σ * pl y I := det_smul (of fun l k => y k (I l)) c

theorem plucker_mulVec [Fintype Ω] (M : Matrix ι Ω R) (I) : pl (fun k => M *ᵥ y k) I = ∑ J, (∏ l, M (I l) (J l)) * pl y J := by
  rw [pl, show (fun l k => (M *ᵥ y k) (I l)) = fun l => ∑ ω, M (I l) ω • (y · ω) by ext; simp [mulVec, dotProduct]]
  exact ((detRowAlternating (R := R)).toMultilinearMap.map_sum fun l ω => M (I l) ω • (y · ω)).trans
    (Finset.sum_congr rfl fun _ _ => MultilinearMap.map_smul_univ _ _ _)

theorem plucker_perm (π : Equiv.Perm σ) : pl y (I ∘ π) = π.sign * pl y I := det_permute π (of fun l k => y k (I l))

def ctr (Z : (σ → Ω) → R) (I : σ → Ω) (l : σ) (ω : Ω) : R := Z (update I l ω)

theorem ctr_plucker_eq_adjugate : ctr (pl y) I = fun l => ∑ k, adjugate (of fun k l => y k (I l)) l k • y k := by
  ext l ω
  rw [Finset.sum_apply]
  refine .trans ?_ (congrFun (cramer_eq_adjugate_mulVec (of fun k l => y k (I l)) (y · ω)) l)
  rw [cramer_apply, ctr, pl, ← det_transpose]; congr 1; ext k j
  by_cases h : j = l <;> simp [h]

theorem ctr_plucker_mem_span (l) : ctr (pl y) I l ∈ Submodule.span R (.range y) :=
  (Submodule.mem_span_range_iff_exists_fun R).2 ⟨_, (congrFun ctr_plucker_eq_adjugate l).symm⟩

theorem sum_smul_ctr_pl (k) : ∑ l, y k (I l) • ctr (pl y) I l = pl y I • y k := by
  have := congrFun₂ (mul_adjugate (of fun k l => y k (I l))) k
  simp only [Matrix.mul_apply, of_apply] at this
  simp only [ctr_plucker_eq_adjugate, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, pl]; simp [← Finset.sum_smul, this, one_apply]; rw [← det_transpose]; rfl

theorem mem_span_of_pl_eq_smul {u : R} (h : pl y' = u • pl y) (hu : IsUnit (pl y' I)) (k) : y' k ∈ Submodule.span R (.range y) := by
  rw [← Submodule.smul_mem_iff_of_isUnit _ hu, ← sum_smul_ctr_pl, h]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ u (ctr_plucker_mem_span l))

theorem plucker_ctr_plucker (J) : pl (ctr (pl y) I) J = pl y I ^ (Fintype.card σ - 1) * pl y J := by
  rw [ctr_plucker_eq_adjugate, plucker_linearCombination, det_adjugate, ← det_transpose]; rfl

theorem indep_iff {y : σ → Ω → k} : LinearIndependent k y ↔ ∃ I, pl y I ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨I, h⟩ => by_contra fun n => h (by simp [← plA_apply, plA.map_linearDependent y n])⟩
  have sp := (span_flip_eq_top_iff_linearIndependent.2 h).ge
  let e := (Pi.basisFun k σ).indexEquiv (.ofSpan sp)
  choose I hI using fun l => Module.Basis.ofSpan_subset sp ⟨e l, rfl⟩
  have := (Module.Basis.ofSpan sp).linearIndependent.comp e e.injective
  simp only [comp_def, ← hI] at this
  exact ⟨I, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 this)).ne_zero⟩

theorem exists_leftInv [Fintype Ω] (φ : R →+* k) (M : Matrix Ω σ R) (h : ∀ x, M.map φ *ᵥ x = 0 → x = 0) :
    ∃ (f : R) (N : Matrix σ Ω R), φ f ≠ 0 ∧ N * M = f • 1 := by
  classical
  obtain ⟨I, hI⟩ := indep_iff.1 (mulVec_injective_iff.1 ((injective_iff_map_eq_zero (M.map φ).mulVecLin).2 h))
  refine ⟨(M.submatrix I id).det, adjugate (M.submatrix I id) * (1 : Matrix Ω Ω R).submatrix I id, by rwa [φ.map_det], ?_⟩
  rw [Matrix.mul_assoc, ← adjugate_mul]; congr 1; ext; simp [Matrix.mul_apply, one_apply]

theorem exists_solve [Fintype Ω] [Fintype ι] (φ : R →+* k) (D : Matrix ι σ R) (M : Matrix Ω σ R)
    (h : ∀ x, D.map φ *ᵥ x = 0 → M.map φ *ᵥ x = 0 → x = 0) : ∃ (f : R) (N : Matrix σ Ω R), φ f ≠ 0 ∧
      ∀ {R' : Type} [CommRing R'] (ψ : R →+* R') x, D.map ψ *ᵥ x = 0 → N.map ψ *ᵥ M.map ψ *ᵥ x = ψ f • x := by
  obtain ⟨f, N, z, e⟩ := exists_leftInv φ (fromRows D M) fun x e => h x congr($e ∘ .inl) congr($e ∘ .inr)
  refine ⟨f, N.toCols₂, z, fun ψ x d => ?_⟩
  rw [← N.fromCols_toCols, fromCols_mul_fromRows, smul_one_eq_diagonal] at e
  simpa [Matrix.map_add, add_mulVec, ← mulVec_mulVec, d] using congr(($e).map ψ *ᵥ x)

theorem alt_expand [Fintype Ω] [DecidableEq Ω] (F : (Ω → R) [⋀^σ]→ₗ[R] R) :
    ∑ I, F (fun k => Pi.single (I k) 1) * pl y I = (Fintype.card σ).factorial * F y := by
  have ex : ∀ y, F y = ∑ I : σ → Ω, F (fun k => Pi.single (I k) 1) * ∏ k, y k (I k) := fun y =>
    (congrArg F (funext fun k => pi_eq_sum_univ' (y k))).trans ((F.toMultilinearMap.map_sum _).trans
      (Finset.sum_congr rfl fun _ _ => (F.map_smul_univ _ _).trans (mul_comm _ _)))
  simp only [pl, ← det_transpose (of _)]
  simp only [det_apply, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm, Finset.sum_eq_card_nsmul (b := F y) fun π _ => by rw [F.map_congr_perm y π, ex, Finset.smul_sum]; rfl]
  simp [Fintype.card_perm]

theorem const_ratio [IsLocalRing R'] [Algebra R R'] {M : σ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (f g : MultilinearMap R M (ι → R')) (prop : ∀ x I, IsUnit (g x I) → ∃ c : R', f x = c • g x)
    (two : ∀ x I, IsUnit (g x I) → ∀ i, ∃ v J, IsUnit (g x I * g (update x i v) J - g x J * g (update x i v) I))
    {x I} (hx : IsUnit (g x I)) : ∃ c : R', f = c • g := by
  obtain ⟨c, hc⟩ := prop x I hx
  suffices ∀ (s : Finset σ) y, (∀ i ∉ s, y i = x i) → f y = c • g y from ⟨c, MultilinearMap.ext fun y => this .univ y (by simp)⟩
  intro s
  induction s using Finset.induction generalizing x I with
  | empty => exact fun y h => (funext fun i => h i (by simp)) ▸ hc
  | insert i s _ ih =>
    intro y h
    obtain ⟨v, J, hv⟩ := two x I hx i
    have un : ∀ {z : ι → R'}, IsUnit (g x I * z J - g x J * z I) → ∃ K, IsUnit (z K) := fun u => by
      rw [sub_eq_add_neg, ← neg_mul] at u
      obtain u | u := isUnit_or_isUnit_of_isUnit_add u <;> exact ⟨_, isUnit_of_mul_isUnit_right u⟩
    have key : ∀ v, IsUnit (g x I * g (update x i v) J - g x J * g (update x i v) I) → f (update y i v) = c • g (update y i v) := fun v u => by
      obtain ⟨K, hK⟩ := un u
      obtain ⟨a, ha⟩ := prop _ K hK
      obtain ⟨b, hb⟩ := (un (by convert u using 1; simp; ring)).elim (prop (update x i (x i + v)))
      simp [ha, hc, funext_iff] at hb
      obtain rfl : a = c := u.mul_left_cancel (by linear_combination (g x I + g (update x i v) I) * hb J - (g x J + g (update x i v) J) * hb I)
      exact ih hK ha _ fun j n => by by_cases e : j = i; exacts [by subst e; simp, by simp [e, h j (by simp [e, n])]]
    obtain u | u := isUnit_or_isUnit_of_isUnit_add (a := g x I * g (update x i (y i)) J - g x J * g (update x i (y i)) I)
      (b := g x I * g (update x i (v - y i)) J - g x J * g (update x i (v - y i)) I) (by convert hv using 1; simp; ring)
    · simpa using key _ u
    · simpa [key v hv, smul_sub] using key _ u

end ArtinSoluble.L.Crys.PositionCondition
