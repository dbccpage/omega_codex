import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.DescendedObstruction
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Reciprocity
import Mathlib.GroupTheory.FiniteAbelian.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KernelCharLinearisation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres IsLocalRing TensorProduct ArtinAllFieldsProofs.LiftOfKilledObstruction ArtinAllFieldsProofs.BasePointObstruction

variable {n : ℕ} {C R₀ : Type} [CommRing C] [CommRing R₀]

theorem prod_one_add {ι : Type} [DecidableEq ι] {N : Ideal C} (hJ : ∀ a ∈ N, ∀ b ∈ N, a * b = 0) (s : Finset ι)
    (f : ι → C) (hf : ∀ i, f i ∈ N) : ∏ i ∈ s, (1 + f i) = 1 + ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    linear_combination hJ (f a) (hf a) _ (N.sum_mem (t := s) fun i _ => hf i)

theorem det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] {N : Ideal C} (hJ : ∀ a ∈ N, ∀ b ∈ N, a * b = 0)
    (M : Matrix ι ι C) (hM : ∀ i k, M i k ∈ N) : (1 + M).det = 1 + ∑ i, M i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simpa using prod_one_add hJ Finset.univ (fun i => M i i) fun i => hM i i
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := not_forall.1 fun h => hσ (Equiv.ext h)
    have hi' : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hi, Finset.mem_univ (σ i)⟩), ← mul_assoc,
      Matrix.add_apply, Matrix.add_apply, Matrix.one_apply_ne hi, Matrix.one_apply_ne hi', zero_add, zero_add,
      hJ _ (hM _ _) _ (hM _ _), zero_mul, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

def chars' (t : Fin n → C) (g : El n C) : Fin (n + 1) → C := Fin.cases (toMat t g.y).det (El.a t g)

theorem characters_gmul (t : Fin n → C) (g h : El n C) : chars' t (groupLaw₂ t g h) = chars' t g * chars' t h := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [chars', toMat_orderMul]
  · simp [chars']

theorem chars'_eq_one (t : Fin n → C) {g : El n C} (hd : (toMat t g.y).det = 1) (ha : ∀ j, El.a t g j = 1) :
    chars' t g = 1 := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa [chars'] using hd
  · simpa [chars'] using ha k

theorem chars'_res [IsLocalRing C] (t : Fin n → C) {g : El n C} (hg : g - 1 ∈ el (maximalIdeal C)) (j : Fin (n + 1)) :
    chars' t g j - 1 ∈ maximalIdeal C := by
  let f := Ideal.Quotient.mk (maximalIdeal C)
  have h1 : g.map f = 1 := res_iff.1 hg
  have hy : g.y.map f = 1 := congrArg El.y h1
  refine Ideal.Quotient.eq.1 (?_ : f (chars' t g j) = f 1)
  rw [map_one]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [chars', RingHom.map_det, map_toMat, hy]
  · have : f (El.a t g k) = El.a (f ∘ t) (g.map f) k := by simp [El.a, map_minor]
    simp [chars', this, h1]

theorem chars'_one_add {N : Ideal C} (hN : N * N = ⊥) (t : Fin n → C) (ht : ∀ j, ∀ z ∈ N, t j * z = 0) (z : El n C)
    (hz : z ∈ el N) (j : Fin (n + 1)) :
    chars' t (1 + z) j = 1 + ∑ i : Fin (n + 1) with j.1 ≤ i.1, z.y i i := by
  have hJ : ∀ a ∈ N, ∀ b ∈ N, a * b = 0 := fun a ha b hb => by
    have := Ideal.mul_mem_mul ha hb; rwa [hN, Ideal.mem_bot] at this
  have hm : ∀ i k, toMat t z.y i k ∈ N := fun i k => N.mul_mem_left _ (hz.1 i k)
  have e : toMat t (1 + z).y = 1 + toMat t z.y := by
    rw [add_y, El.one_y]
    exact ((toMatLin t).map_add 1 z.y).trans (congrArg (· + toMat t z.y) (toMat_one t))
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [chars', Fin.cases_zero, e]
    rw [det_one_add hJ _ hm]
    simp [toMat_apply]
  · have eb : blk t k (1 + z).y = 1 + blk t k z.y := by
      ext a b
      show toMat t (1 + z).y a b = _
      rw [e]
      simp [blk, Matrix.one_apply, Subtype.ext_iff]
    have he : t k * (1 + z).e k = 0 := by simpa using ht k _ (hz.2 k)
    simp only [chars', Fin.cases_succ, El.a, minor, eb, he, sub_zero]
    have hd : (1 + blk t k z.y).det = 1 + ∑ i : {i : Fin (n + 1) // k.1 < i.1}, blk t k z.y i i :=
      det_one_add hJ (blk t k z.y) fun a b => hm a b
    refine hd.trans ?_
    have hs : ∑ i : Fin (n + 1) with k.succ.1 ≤ i.1, z.y i i = ∑ i : {i : Fin (n + 1) // k.1 < i.1}, z.y i i :=
      Finset.sum_subtype _ (by simp [Fin.val_succ]) fun i => z.y i i
    rw [hs]
    simp [blk, toMat_apply]

variable (N : Ideal C) [Module R₀ N]

def tailTraceContraction (N₀ : Submodule R₀ N) (j : Fin (n + 1)) : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀ →ₗ[R₀] N₀ :=
  TensorProduct.lift <| LinearMap.mk₂ R₀ (fun (x : MatrixVectorAlgebra n R₀) (z : N₀) => (∑ i : Fin (n + 1) with j.1 ≤ i.1, x.y i i) • z)
    (by intro a b z; simp [Finset.sum_add_distrib, add_smul])
    (by intro c a z; simp [← Finset.mul_sum, mul_smul])
    (by intro a z z'; simp [smul_add])
    (by intro c a z; exact smul_comm _ _ _)

@[simp] theorem dia_tmul_eq_sum_diagonal_smul (N₀ : Submodule R₀ N) (j : Fin (n + 1)) (x : MatrixVectorAlgebra n R₀) (z : N₀) :
    tailTraceContraction N N₀ j (x ⊗ₜ z) = (∑ i : Fin (n + 1) with j.1 ≤ i.1, x.y i i) • z := rfl

theorem coe_dia_eq_sum_diagonal (N₀ : Submodule R₀ N) (j : Fin (n + 1)) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) :
    ((tailTraceContraction N N₀ j m : N) : C) = ∑ i : Fin (n + 1) with j.1 ≤ i.1, (ι₀ N N₀ m).y i i := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul x z => simp [ι₀, ιN, ιpair, Finset.sum_smul]
  | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]

theorem tailTraceContraction_conj (N₀ : Submodule R₀ N) {a b : MatrixVectorAlgebra n R₀} (h : a * b = 1) (j : Fin (n + 1)) (x : MatrixVectorAlgebra n R₀) (z : N₀) :
    tailTraceContraction N N₀ j ((a * x * b) ⊗ₜ z) = tailTraceContraction N N₀ j (x ⊗ₜ z) := by
  have : ∀ i, (a * x * b).y i i = x.y i i := fun i => by
    have h1 : a.y i i * b.y i i = 1 := by
      have := congrArg (fun c : MatrixVectorAlgebra n R₀ => c.y i i) h
      simpa [triangularAlgebraMul_zero_apply_diag] using this
    simp only [MatrixVectorAlgebra.mul_y, triangularAlgebraMul_zero_apply_diag]
    linear_combination x.y i i * h1
  simp only [dia_tmul_eq_sum_diagonal_smul, this]

def oneAdd (hN : N * N = ⊥) : N →+ Additive Cˣ where
  toFun z := .ofMul ⟨1 + z.1, 1 - z.1, by
    have := Ideal.mul_mem_mul z.2 z.2; rw [hN, Ideal.mem_bot] at this; linear_combination -this, by
    have := Ideal.mul_mem_mul z.2 z.2; rw [hN, Ideal.mem_bot] at this; linear_combination -this⟩
  map_zero' := congrArg Additive.ofMul (Units.ext (by simp))
  map_add' a b := congrArg Additive.ofMul (Units.ext (by
    have := Ideal.mul_mem_mul a.2 b.2; rw [hN, Ideal.mem_bot] at this
    show (1 : C) + (a.1 + b.1) = (1 + a.1) * (1 + b.1)
    linear_combination -this))

def charsKer (hN : N * N = ⊥) (N₀ : Submodule R₀ N) : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀ →+ Additive (Fin (n + 1) → Cˣ) where
  toFun m := .ofMul fun j => Additive.toMul (oneAdd N hN (tailTraceContraction N N₀ j m : N))
  map_zero' := congrArg Additive.ofMul (funext fun j => by simp)
  map_add' a b := congrArg Additive.ofMul (funext fun j => by simp)

theorem charsKer_range_finite (hN : N * N = ⊥) (N₀ : Submodule R₀ N) [Finite N₀] :
    (Set.range (charsKer (n := n) N hN N₀)).Finite :=
  (Set.finite_range fun v : Fin (n + 1) → N₀ => Additive.ofMul fun j => Additive.toMul (oneAdd N hN (v j : N))).subset
    (by rintro _ ⟨m, rfl⟩; exact ⟨fun j => tailTraceContraction N N₀ j m, rfl⟩)

theorem tailTraceContraction_eq_zero (hN : N * N = ⊥) (N₀ : Submodule R₀ N) {m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀} (h : charsKer N hN N₀ m = 0)
    (j : Fin (n + 1)) : tailTraceContraction N N₀ j m = 0 := by
  have h1 : ((Additive.toMul (oneAdd N hN (tailTraceContraction N N₀ j m : N)) : Cˣ) : C) = 1 := by
    have := congrArg (fun v : Additive (Fin (n + 1) → Cˣ) => ((Additive.toMul v j : Cˣ) : C)) h
    simpa [charsKer] using this
  have h2 : (1 : C) + ((tailTraceContraction N N₀ j m : N) : C) = 1 := h1
  exact Subtype.ext (Subtype.ext (by simpa using h2))

open Classical in
def toUnits (f : Fin (n + 1) → C) : Additive (Fin (n + 1) → Cˣ) :=
  .ofMul fun j => if h : IsUnit (f j) then h.unit else 1

theorem toUnits_coe (v : Fin (n + 1) → Cˣ) : toUnits (fun j => (v j : C)) = .ofMul v := by
  refine congrArg Additive.ofMul (funext fun j => ?_)
  rw [dif_pos (v j).isUnit]
  exact Units.ext rfl

open Classical in
theorem toUnits_mul {f g : Fin (n + 1) → C} (hf : ∀ j, IsUnit (f j)) (hg : ∀ j, IsUnit (g j)) :
    toUnits (f * g) = toUnits f + toUnits g := by
  have e : f * g = fun j => (((hf j).unit * (hg j).unit : Cˣ) : C) := funext fun j => by simp
  rw [e, toUnits_coe]
  refine congrArg Additive.ofMul (funext fun j => ?_)
  show (hf j).unit * (hg j).unit = (if h : IsUnit (f j) then h.unit else 1) * (if h : IsUnit (g j) then h.unit else 1)
  rw [dif_pos (hf j), dif_pos (hg j)]

theorem toUnits_one : toUnits (1 : Fin (n + 1) → C) = 0 := by
  have := toUnits_coe (C := C) (1 : Fin (n + 1) → Cˣ)
  exact this

theorem toUnits_one_add (hN : N * N = ⊥) (t : Fin n → C) (ht : ∀ j, ∀ z ∈ N, t j * z = 0) (N₀ : Submodule R₀ N)
    (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) :
    (∀ j, IsUnit (chars' t (1 + ι₀ N N₀ m) j)) ∧ toUnits (chars' t (1 + ι₀ N N₀ m)) = charsKer N hN N₀ m := by
  have e : chars' t (1 + ι₀ N N₀ m) = fun j => ((Additive.toMul (oneAdd N hN (tailTraceContraction N N₀ j m : N)) : Cˣ) : C) :=
    funext fun j => (chars'_one_add hN t ht _ (ιN_mem N _) j).trans (congrArg (1 + ·) (coe_dia_eq_sum_diagonal N N₀ j m).symm)
  exact ⟨fun j => e ▸ Units.isUnit _, e ▸ toUnits_coe _⟩

theorem pow_sub_one_mem {𝔪 : Ideal C} {p : ℕ} (hp : (p : C) ∈ 𝔪) {a : C} (ha : a - 1 ∈ 𝔪) (k : ℕ) :
    a ^ p ^ k - 1 ∈ 𝔪 ^ (k + 1) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    have hs : ∑ i ∈ Finset.range p, (a ^ p ^ k) ^ i ∈ 𝔪 := by
      have h1 : Ideal.Quotient.mk 𝔪 a = 1 := by rw [← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq]; exact ha
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [h1] using (Ideal.Quotient.eq_zero_iff_mem.2 hp)
    rw [pow_succ p k, pow_mul, ← geom_sum_mul, pow_succ' 𝔪]
    exact Ideal.mul_mem_mul hs ih

theorem exists_exponent [IsLocalRing C] [IsArtinianRing C] {p : ℕ} (hp : (p : C) ∈ maximalIdeal C) :
    ∃ e : ℕ, (p : C) ^ e = 0 ∧ ∀ a : C, a - 1 ∈ maximalIdeal C → a ^ p ^ e = 1 := by
  obtain ⟨e, he⟩ : ∃ e, maximalIdeal C ^ e = ⊥ := by
    rw [← jacobson_eq_maximalIdeal (⊥ : Ideal C) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  refine ⟨e, by simpa [he] using Ideal.pow_mem_pow hp e, fun a ha => ?_⟩
  have h := pow_sub_one_mem hp ha e
  rw [pow_succ, he, Ideal.bot_mul, Ideal.mem_bot] at h
  exact sub_eq_zero.1 h

theorem toUnits_nsmul {q : ℕ} {f : Fin (n + 1) → C} (hf : ∀ j, IsUnit (f j)) (h : ∀ j, f j ^ q = 1) :
    q • toUnits f = 0 := by
  have e : f = fun j => (((hf j).unit : Cˣ) : C) := funext fun j => rfl
  rw [e, toUnits_coe, ← ofMul_pow]
  exact congrArg Additive.ofMul (funext fun j => Units.ext (by simp [h j]))

theorem charsKer_nsmul (hN : N * N = ⊥) (N₀ : Submodule R₀ N) {q : ℕ} (hq : (q : C) = 0) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) :
    q • charsKer N hN N₀ m = 0 := by
  have hz : ∀ z : N₀, q • z = 0 := fun z => Subtype.ext (Subtype.ext (by simp [hq]))
  rw [← map_nsmul]
  refine congrArg Additive.ofMul (funext fun j => ?_)
  simp [map_nsmul, hz]

theorem closure_finite {A : Type} [AddCommGroup A] {s : Set A} (hs : s.Finite) {q : ℕ} (hq : 0 < q)
    (h : ∀ x ∈ s, q • x = 0) : Finite (AddSubgroup.closure s) ∧ ∀ x ∈ AddSubgroup.closure s, q • x = 0 := by
  have h' : ∀ x ∈ AddSubgroup.closure s, q • x = 0 := fun x hx =>
    (AddSubgroup.closure_le (K := (nsmulAddMonoidHom q : A →+ A).ker)).2 h hx
  have : AddGroup.FG (AddSubgroup.closure s) :=
    (AddGroup.fg_iff_addSubgroup_fg _).2 ((AddSubgroup.fg_iff _).2 ⟨s, rfl, hs⟩)
  exact ⟨AddCommGroup.finite_of_fg_isAddTorsion _ fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨q, hq, Subtype.ext (h' _ x.2)⟩, h'⟩

theorem exists_factor {q : ℕ} [NeZero q] {A B : Type} [AddCommGroup A] [AddCommGroup B] (hB : ∀ b : B, q • b = 0)
    (φ : A →+ B) (ψ : A →+ ZMod q) (h : ∀ a, φ a = 0 → ψ a = 0) :
    ∃ f : B →+ ZMod q, ∀ a, f (φ a) = ψ a := by
  let g := QuotientAddGroup.lift φ.ker ((ZMod.toAddCircle (N := q)).comp ψ) fun a ha => by
    simp [h a ha]
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift φ) (QuotientAddGroup.kerLift_injective φ) g
  have hr : ∀ b, ∃ x : ZMod q, ZMod.toAddCircle x = F b := fun b => by
    have h0 : q • F b = 0 := by rw [← map_nsmul, hB, map_zero]
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos q)).1 h0
    exact ⟨m, by rw [ZMod.toAddCircle_natCast, ← hm, mul_one]⟩
  choose f hf using hr
  refine ⟨AddMonoidHom.mk' f fun a b => ZMod.toAddCircle_injective q (by rw [map_add, hf, hf, hf, map_add]), fun a => ?_⟩
  refine ZMod.toAddCircle_injective q ((hf _).trans ?_)
  exact DFunLike.congr_fun hF (a : A ⧸ φ.ker)

end ArtinAllFieldsProofs.KernelCharLinearisation
