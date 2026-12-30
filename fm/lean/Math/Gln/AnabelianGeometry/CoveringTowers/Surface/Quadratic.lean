import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Integral
import Gln.AnabelianGeometry.CoveringTowers.Surface.Fox

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
  {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]

theorem exponents_mul (u v : FreeProP p ι) : exponents (u * v) = exponents u + exponents v := by
  simp [exponents]

theorem exponents_inv (u : FreeProP p ι) : exponents u⁻¹ = -exponents u := by simp [exponents]

theorem exponents_gen (i : ι) : exponents (FreeProP.gen p i) = Pi.single i 1 := by simp [exponents]

theorem continuous_exponents : Continuous (exponents : FreeProP p ι → _) :=
  continuous_toAdd.comp (FreeProP.abelianize p ι).continuous

theorem exponents_relator (g : ℕ) : exponents (relator p g) = 0 := by
  simp [exponents, map_surfaceRelator, surfaceRelator_eq_one]

theorem eq_sum_exponents_smul {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
    [T2Space M] [ContinuousAdd M] [ContinuousSMul ℤ_[p] M] (f : FreeProP p κ → M) (hf : Continuous f)
    (h : ∀ u v, f (u * v) = f u + f v) (u : FreeProP p κ) :
    f u = ∑ i, exponents u i • f (FreeProP.gen p i) := by
  have : T2Space (Multiplicative M) := ‹T2Space M›
  let f₁ : FreeProP p κ →ₜ* Multiplicative M := ⟨.mk' (fun u => .ofAdd (f u)) h, hf⟩
  let f₂ : FreeProP p κ →ₜ* Multiplicative M :=
    ⟨.mk' (fun u => .ofAdd (∑ i, exponents u i • f (FreeProP.gen p i))) fun u v => by
      simp only [exponents_mul, Pi.add_apply, add_smul, Finset.sum_add_distrib, ofAdd_add],
      continuous_ofAdd.comp <| continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_exponents).smul continuous_const⟩
  refine DFunLike.congr_fun (FreeProP.hom_ext (f := f₁) (f' := f₂) fun j => ?_) u
  change f _ = ∑ i, exponents (FreeProP.gen p j) i • f (FreeProP.gen p i)
  simp [exponents_gen, Pi.single_apply]

theorem exponents_apply (φ : FreeProP p κ →ₜ* FreeProP p ι) (u : FreeProP p κ) :
    exponents (φ u) = exponentMatrix φ *ᵥ exponents u := by
  rw [eq_sum_exponents_smul (fun u => exponents (φ u)) (continuous_exponents.comp φ.continuous)
    (fun u v => by rw [map_mul, exponents_mul]) u]
  ext i
  simp [exponentMatrix, mulVec, dotProduct, mul_comm]

theorem exponents_eq_zero_iff (u : FreeProP p κ) : exponents u = 0 ↔ u ∈ derived ⊤ 1 := by
  rw [← FreeProP.ker_abelianize]
  rfl

namespace Fox

variable (e : D →ₜ* Multiplicative (ι → ℤ_[p]))

def linearPart : Iwasawa p D →L[ℤ_[p]] ι → ℤ_[p] :=
  Iwasawa.integral p ⟨fun x => (e x).toAdd, continuous_toAdd.comp e.continuous⟩

omit [DecidableEq ι] in
@[simp]
theorem linearPart_of (x : D) : linearPart e (Iwasawa.of p x) = (e x).toAdd := Iwasawa.integral_of _ x

omit [DecidableEq ι] in
@[simp]
theorem linearPart_one : linearPart e 1 = 0 := by simpa using linearPart_of e 1

omit [DecidableEq ι] in
theorem linearPart_mul (a b : Iwasawa p D) : linearPart e (a * b) =
    Iwasawa.augmentation p D b • linearPart e a + Iwasawa.augmentation p D a • linearPart e b := by
  have hε := Iwasawa.continuous_augmentation (p := p) (H := D)
  have hL := (linearPart e).continuous
  induction a using Iwasawa.induction_on with
  | closed =>
    exact isClosed_eq (hL.comp' (continuous_mul_const b))
      ((hL.fun_const_smul _).fun_add (hε.fun_smul continuous_const))
  | add a a' h h' => simp only [add_mul, map_add, h, h']; module
  | of x =>
    induction b using Iwasawa.induction_on with
    | closed =>
      exact isClosed_eq (hL.comp' (continuous_const_mul _))
        ((hε.fun_smul continuous_const).fun_add (hL.fun_const_smul _))
    | add b b' h h' => simp only [mul_add, map_add, h, h']; module
    | of y => rw [← map_mul, linearPart_of]; simp

theorem isQuadraticPart_linearPart {π : FreeProP p ι →ₜ* D}
    (h : ∀ u, e (π u) = FreeProP.abelianize p ι u) :
    IsQuadraticPart fun u => .of fun i j => linearPart e (fox π u j) i where
  continuous := continuous_matrix fun i j => (continuous_apply i).comp <|
    (linearPart e).continuous.comp <| (continuous_apply j).comp (continuous_fox π)
  map_mul u v := by
    ext i j
    simp only [of_apply, fox_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, linearPart_mul,
      augmentation_fox, linearPart_of, h, Iwasawa.augmentation_of, Matrix.add_apply, vecMulVec_apply]
    ring
  map_gen k := by
    ext i j
    by_cases hj : j = k <;> simp [hj]

end Fox

theorem isQuadraticPart : IsQuadraticPart (quadraticPart (p := p) (ι := ι)) :=
  Classical.epsilon_spec
    ⟨_, Fox.isQuadraticPart_linearPart (FreeProP.abelianize p ι) (π := .id _) fun _ => rfl⟩

theorem continuous_quadraticPart : Continuous (quadraticPart (p := p) (ι := ι)) :=
  isQuadraticPart.continuous

theorem quadraticPart_mul (u v : FreeProP p ι) : quadraticPart (u * v) =
    quadraticPart u + quadraticPart v + vecMulVec (exponents u) (exponents v) :=
  isQuadraticPart.map_mul u v

@[simp]
theorem quadraticPart_one : quadraticPart (1 : FreeProP p ι) = 0 := by
  simpa [exponents] using quadraticPart_mul (1 : FreeProP p ι) 1

theorem quadraticPart_inv (u : FreeProP p ι) :
    quadraticPart u⁻¹ = vecMulVec (exponents u) (exponents u) - quadraticPart u := by
  have h := quadraticPart_mul u u⁻¹
  rw [mul_inv_cancel, quadraticPart_one, exponents_inv, vecMulVec_neg] at h
  linear_combination (norm := abel) -h

theorem quadraticPart_commutator (u v : FreeProP p ι) : quadraticPart (u * v * u⁻¹ * v⁻¹) =
    vecMulVec (exponents u) (exponents v) - vecMulVec (exponents v) (exponents u) := by
  simp only [quadraticPart_mul, quadraticPart_inv, exponents_mul, exponents_inv, add_vecMulVec,
    vecMulVec_neg, neg_vecMulVec]
  abel

theorem quadraticPart_conj (u : FreeProP p ι) {w : FreeProP p ι} (hw : exponents w = 0) :
    quadraticPart (u * w * u⁻¹) = quadraticPart w := by
  simp only [quadraticPart_mul, quadraticPart_inv, exponents_mul, exponents_inv, hw, vecMulVec_neg,
    vecMulVec_zero, add_zero]
  abel

theorem quadraticPart_padicPow {w : FreeProP p ι} (hw : exponents w = 0) (m : ℤ_[p]) :
    quadraticPart (padicPow w m) = m • quadraticPart w := by
  refine Profinite.padic_ext (f := fun m => quadraticPart (padicPow w m))
    (f' := (· • quadraticPart w)) (continuous_quadraticPart.comp (continuous_padicPow_right w))
    (by fun_prop) (fun n => ?_) m
  rw [padicPow_natCast]
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, quadraticPart_mul, hw, ih, add_smul]

theorem quadraticPart_relator (g : ℕ) : quadraticPart (relator p g) = -J (Fin g) ℤ_[p] := by
  have h (l : List (FreeProP p (Fin g ⊕ Fin g))) (hl : ∀ u ∈ l, exponents u = 0) :
      quadraticPart l.prod = (l.map quadraticPart).sum := by
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.forall_mem_cons] at hl
      simp [quadraticPart_mul, hl.1, ih hl.2]
  rw [relator, surfaceRelator, h _ (by simp [exponents]), List.map_ofFn, List.sum_ofFn]
  ext (i | i) (j | j) <;>
    simp [quadraticPart_commutator, exponents_gen, J, Matrix.sum_apply, vecMulVec_apply,
      Pi.single_apply, one_apply]

theorem quadraticPart_apply (φ : FreeProP p κ →ₜ* FreeProP p ι) {w : FreeProP p κ}
    (hw : exponents w = 0) :
    quadraticPart (φ w) = exponentMatrix φ * quadraticPart w * (exponentMatrix φ)ᵀ := by
  refine sub_eq_zero.1 <| (eq_sum_exponents_smul
    (fun u => quadraticPart (φ u) - exponentMatrix φ * quadraticPart u * (exponentMatrix φ)ᵀ)
    ((continuous_quadraticPart.comp φ.continuous).sub
      ((continuous_const.matrix_mul continuous_quadraticPart).matrix_mul continuous_const))
    (fun u v => ?_) w).trans (by simp [hw])
  simp only [map_mul, quadraticPart_mul, exponents_apply, Matrix.mul_add, Matrix.add_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  abel

variable [Fintype ι]

theorem quadraticPart_alternating {w : FreeProP p ι} (hw : exponents w = 0) :
    (quadraticPart w)ᵀ = -quadraticPart w ∧ ∀ i, quadraticPart w i i = 0 := by
  have h : (quadraticPart w)ᵀ + quadraticPart w = 0 := by
    have := eq_sum_exponents_smul
      (fun u => (quadraticPart u)ᵀ + quadraticPart u - vecMulVec (exponents u) (exponents u))
      ((continuous_quadraticPart.matrix_transpose.add continuous_quadraticPart).sub
        (continuous_exponents.matrix_vecMulVec continuous_exponents))
      (fun u v => by
        simp only [quadraticPart_mul, exponents_mul, transpose_add, transpose_vecMulVec,
          add_vecMulVec, vecMulVec_add]
        abel) w
    simpa [hw] using this
  exact ⟨eq_neg_of_add_eq_zero_left h, fun i => by simpa using congr_fun₂ h i i⟩

open commutatorElement

omit [Fact p.Prime] [DecidableEq ι] [Fintype ι] in
theorem FreeProP.derived_le_of_commutator_gen_mem {N : Subgroup (FreeProP p ι)} [N.Normal]
    (hN : IsClosed (N : Set (FreeProP p ι))) (h : ∀ i j : ι, ⁅gen p i, gen p j⁆ ∈ N) :
    derived ⊤ 1 ≤ N := by
  have iff (u v : FreeProP p ι) : ⁅u, v⁆ ∈ N ↔ Commute (u : _ ⧸ N) v := by
    rw [← commutatorElement_eq_one_iff_commute, ← QuotientGroup.eq_one_iff]
    rfl
  have key (x : FreeProP p ι ⧸ N) (hx : ∀ i, Commute x (gen p i : FreeProP p ι)) (u : FreeProP p ι) :
      Commute x u :=
    (topologicallyGenerates p ι).mem (U := (Subgroup.centralizer {x}).comap (QuotientGroup.mk' N))
      ((Set.isClosed_centralizer {x}).preimage QuotientGroup.continuous_mk)
      (Set.range_subset_iff.2 fun i _ hy => hy ▸ hx i) u x rfl
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun u _ v _ => (iff u v).2 <|
    key _ (fun i => (key _ (fun j => (iff _ _).1 (h i j)) u).symm) v) hN

open scoped IsMulCommutative in
theorem apply_eq_one_of_quadraticPart_eq_zero [TotallyDisconnectedSpace D] [IsProP p D]
    (π : FreeProP p ι →ₜ* D) (hπ : ∀ u v : FreeProP p ι, π ⁅u, v⁆ ∈ Subgroup.center D)
    {w : FreeProP p ι} (hw : exponents w = 0) (hq : quadraticPart w = 0) : π w = 1 := by
  have : CompactSpace (Subgroup.center D) := Profinite.compactSpace_of_isClosed <| by
    rw [← Subgroup.centralizer_univ]
    exact Set.isClosed_centralizer _
  let n := Fintype.equivFin ι
  let c (k : ι × ι) : Subgroup.center D :=
    if n k.1 < n k.2 then ⟨_, hπ (FreeProP.gen p k.1) (FreeProP.gen p k.2)⟩ else 1
  let s (M : Matrix ι ι ℤ_[p]) := padicCombination p c (.ofAdd fun k => M k.1 k.2)
  have s_zero : s 0 = 1 := map_one (padicCombination p c)
  have s_add (M M') : s (M + M') = s M * s M' := map_mul (padicCombination p c) _ _
  have s_neg (M) : s (-M) = (s M)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← s_add]; simpa)
  have s_single (i j) : s (vecMulVec (Pi.single i 1) (Pi.single j 1)) = c (i, j) := by
    rw [← padicPow_one (p := p) (c _), ← padicCombination_single]
    refine congr_arg (fun v => padicCombination p c (.ofAdd v)) (funext fun ⟨k, l⟩ => ?_)
    by_cases hl : l = j <;> simp [vecMulVec_apply, Pi.single_apply, hl]
  have hs : Continuous s := (padicCombination p c).continuous.comp <| continuous_ofAdd.comp <|
    continuous_pi fun k => continuous_id.matrix_elem _ _
  let N : Subgroup (FreeProP p ι) :=
    { carrier := {u | exponents u = 0 ∧ π u = s (quadraticPart u)}
      one_mem' := by simp [exponents, s_zero]
      mul_mem' := fun hu hv => ⟨by rw [exponents_mul, hu.1, hv.1, add_zero], by
        simp [quadraticPart_mul, hu.1, hu.2, hv.2, s_add]⟩
      inv_mem' := fun hu => ⟨by rw [exponents_inv, hu.1, neg_zero], by
        simp [quadraticPart_inv, hu.1, hu.2, s_neg]⟩ }
  have : N.Normal := ⟨fun u hu v => ⟨by simp [exponents_mul, exponents_inv, hu.1], by
    rw [quadraticPart_conj v hu.1, map_mul, map_mul, map_inv, hu.2,
      Subgroup.mem_center_iff.1 (s _).2, mul_inv_cancel_right]⟩⟩
  have hN : derived ⊤ 1 ≤ N := by
    refine FreeProP.derived_le_of_commutator_gen_mem
      ((isClosed_eq continuous_exponents continuous_const).inter
        (isClosed_eq π.continuous (hs.comp continuous_quadraticPart).subtype_val))
      fun i j => ⟨by simp [exponents, commutatorElement_def], ?_⟩
    rw [commutatorElement_def, quadraticPart_commutator, exponents_gen, exponents_gen, sub_eq_add_neg,
      s_add, s_neg, s_single, s_single]
    rcases lt_trichotomy (n i) (n j) with h | h | h
    · simp [c, h, h.not_gt, commutatorElement_def]
    · simp [n.injective h]
    · simp [c, h, h.not_gt, commutatorElement_def, mul_assoc]
  rw [(hN ((exponents_eq_zero_iff w).1 hw)).2, hq, s_zero, Subgroup.coe_one]

theorem mem_of_quadraticPart_eq_zero {w : FreeProP p ι} (hw : exponents w = 0)
    (hq : quadraticPart w = 0) :
    w ∈ ⁅commutator (FreeProP p ι), (⊤ : Subgroup (FreeProP p ι))⁆.topologicalClosure := by
  set N := ⁅commutator (FreeProP p ι), (⊤ : Subgroup (FreeProP p ι))⁆.topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  have := Profinite.totallyDisconnectedSpace_quotient N (Subgroup.isClosed_topologicalClosure _)
  refine (QuotientGroup.eq_one_iff w).1 <| apply_eq_one_of_quadraticPart_eq_zero
    (Profinite.quotientMap N) (fun u v => Subgroup.mem_center_iff.2 fun x => ?_) hw hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  refine (commutatorElement_eq_one_iff_mul_comm.1 ?_).symm
  exact (QuotientGroup.eq_one_iff ⁅⁅u, v⁆, x⁆).2 <| Subgroup.le_topologicalClosure _ <|
    Subgroup.commutator_mem_commutator (Subgroup.commutator_mem_commutator trivial trivial) trivial

theorem quadraticPart_eq_linearPart {e : D →ₜ* Multiplicative (ι → ℤ_[p])} {π : FreeProP p ι →ₜ* D}
    (h : ∀ u, e (π u) = FreeProP.abelianize p ι u) (u : FreeProP p ι) (i j : ι) :
    quadraticPart u i j = Fox.linearPart e (fox π u j) i := by
  have unique {q} (hq : IsQuadraticPart q) : quadraticPart u = q u :=
    sub_eq_zero.1 <| (eq_sum_exponents_smul (fun u => quadraticPart u - q u)
      (continuous_quadraticPart.sub hq.continuous)
      (fun u v => by rw [quadraticPart_mul, hq.map_mul]; abel) u).trans <| by
        simp [hq.map_gen, isQuadraticPart.map_gen]
  rw [unique (Fox.isQuadraticPart_linearPart e h), of_apply]

variable [T2Space D] {π : FreeProP p ι →ₜ* D}

theorem quadraticPart_eq_smul (hπ : Function.Surjective π)
    (hker : π.toMonoidHom.ker ≤ derived ⊤ 1) {u w : FreeProP p ι} (hw : exponents w = 0)
    {a : Iwasawa p D} (h : fox π u = a • fox π w) :
    quadraticPart u = Iwasawa.augmentation p D a • quadraticPart w := by
  have he := Profinite.descend_apply π hπ _ (hker.trans (FreeProP.ker_abelianize p ι).ge)
  ext i j
  simp [quadraticPart_eq_linearPart he, h, Fox.linearPart_mul, augmentation_fox, hw]

theorem isUnit_quadraticPart (hπ : Function.Surjective π)
    (hker : π.toMonoidHom.ker ≤ derived ⊤ 1) {w : FreeProP p ι} (hw : exponents w = 0)
    (h : ∀ a ∈ Iwasawa.augmentationIdeal p D, a ∈ TwoSidedIdeal.span (Set.range (fox π w))) :
    IsUnit (quadraticPart w) := by
  obtain ⟨e, he⟩ : ∃ e : D →ₜ* Multiplicative (ι → ℤ_[p]), ∀ u, e (π u) = FreeProP.abelianize p ι u :=
    ⟨_, Profinite.descend_apply π hπ _ (hker.trans (FreeProP.ker_abelianize p ι).ge)⟩
  have key (a) (ha : a ∈ TwoSidedIdeal.span (Set.range (fox π w))) : Iwasawa.augmentation p D a = 0 ∧
      Fox.linearPart e a ∈ LinearMap.range (quadraticPart w).mulVecLin := by
    induction ha using TwoSidedIdeal.span_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      exact ⟨by simp [augmentation_fox, hw], Pi.single j 1,
        funext fun i => by simp [quadraticPart_eq_linearPart he]⟩
    | zero => simp only [map_zero, zero_mem, and_self]
    | add a b _ _ ha hb => exact ⟨by simp [ha.1, hb.1], by rw [map_add]; exact add_mem ha.2 hb.2⟩
    | neg a _ ha => exact ⟨by simp [ha.1], by rw [map_neg]; exact neg_mem ha.2⟩
    | left_absorb b a _ ha =>
      rw [Fox.linearPart_mul, map_mul, ha.1, zero_smul, zero_add]
      exact ⟨mul_zero _, Submodule.smul_mem _ _ ha.2⟩
    | right_absorb b a _ ha =>
      rw [Fox.linearPart_mul, map_mul, ha.1, zero_smul, add_zero]
      exact ⟨zero_mul _, Submodule.smul_mem _ _ ha.2⟩
  refine mulVec_surjective_iff_isUnit.1 fun v => ?_
  obtain ⟨u, hu⟩ := FreeProP.abelianize_surjective p ι (.ofAdd v)
  simpa [he, hu] using (key _ (h _ (Iwasawa.of_sub_one_mem (π u)))).2

end MainClauses.AnabelianReciprocity.Tower
