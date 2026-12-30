import Mathlib
section

open scoped TensorProduct
open Matrix

namespace DefiniteUnitaryGroup.CyclicAlgebraConstruction
section
variable {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]

noncomputable def bG : Module.Basis (L ≃ₐ[E] L) E L :=
  (Module.finBasis E L).reindex (Finite.equivFinOfCardEq (IsGalois.card_aut_eq_finrank E L)).symm

open Classical in
theorem unit_X : IsUnit (Matrix.of fun g h : L ≃ₐ[E] L => g (bG h)) := by
  rw [← linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
  intro c hc
  have h := (linearIndependent_toLinearMap E L L).comp (fun g : L ≃ₐ[E] L => (g : L →ₐ[E] L))
    AlgEquiv.coe_toAlgHom_injective
  refine Fintype.linearIndependent_iff.1 h c (bG.ext fun j => ?_)
  simpa [Matrix.row] using congrFun hc j

open Classical in
theorem sep (g₀ : L ≃ₐ[E] L) : ∃ c b : (L ≃ₐ[E] L) → L,
    ∀ g : L ≃ₐ[E] L, ∑ j, c j * g (b j) = if g = g₀ then 1 else 0 := by
  obtain ⟨Y, hY⟩ := (unit_X (E := E) (L := L)).exists_right_inv
  refine ⟨fun j => Y j g₀, bG, fun g => ?_⟩
  simpa [mul_apply, one_apply, mul_comm] using congrFun (congrFun hY g) g₀

variable (K : Type) [CommRing K] [Algebra E K]

noncomputable def T (g : L ≃ₐ[E] L) : K ⊗[E] L →ₐ[K] K ⊗[E] L :=
  Algebra.TensorProduct.map (AlgHom.id K K) (g : L →ₐ[E] L)

omit [FiniteDimensional E L] [IsGalois E L] in
theorem T_tmul (g : L ≃ₐ[E] L) (k : K) (x : L) : T K g (k ⊗ₜ x) = k ⊗ₜ g x := rfl

omit [FiniteDimensional E L] [IsGalois E L] in
theorem T_pow (g : L ≃ₐ[E] L) (m : ℕ) (y : K ⊗[E] L) : (T K g)^[m] y = T K (g ^ m) y := by
  induction y with
  | add x y h h' => rw [← AlgHom.coe_pow] at *; rw [map_add, map_add, h, h']
  | tmul k x =>
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, T_tmul, T_tmul, T_tmul, pow_succ']; rfl

open Classical in
theorem norm_eq (y : K ⊗[E] L) : algebraMap K _ (Algebra.norm K y) = ∏ g : L ≃ₐ[E] L, T K g y := by
  let b := (bG (E := E) (L := L)).baseChange K
  let i : L →+* K ⊗[E] L := Algebra.TensorProduct.includeRight.toRingHom
  have hX := (unit_X (E := E) (L := L)).map i.mapMatrix
  have e : diagonal (fun g => T K g y) * i.mapMatrix (Matrix.of fun g h : L ≃ₐ[E] L => g (bG h)) =
      i.mapMatrix (Matrix.of fun g h : L ≃ₐ[E] L => g (bG h)) *
        (algebraMap K (K ⊗[E] L)).mapMatrix (Algebra.leftMulMatrix b y) := by
    ext g h
    have hb : ∀ j, T K g (b j) = i (g (bG j)) := fun j => by
      simp only [b, Module.Basis.baseChange_apply]; rfl
    rw [diagonal_mul]
    simp only [mul_apply, RingHom.mapMatrix_apply, map_apply, of_apply, ← hb,
      Algebra.leftMulMatrix_eq_repr_mul]
    rw [← map_mul]
    conv_lhs => rw [← b.sum_repr (y * b h)]
    simp [Algebra.smul_def, mul_comm, T_tmul]
  have := congrArg det e
  rw [det_mul, det_mul, det_diagonal, mul_comm, ((isUnit_iff_isUnit_det _).1 hX).mul_right_inj] at this
  rw [this, Algebra.norm_eq_matrix_det b, RingHom.map_det]

variable {n : ℕ} {σ : L ≃ₐ[E] L} (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
include hn hσ

theorem ord : orderOf σ = n := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank, hn]

theorem pow_bij : Function.Bijective fun i : Fin n => σ ^ (i : ℕ) := by
  rw [Nat.bijective_iff_injective_and_card, IsGalois.card_aut_eq_finrank, hn]
  refine ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf ?_ ?_ h), by simp⟩ <;> simp [ord hn hσ]

theorem norm_eq' (y : K ⊗[E] L) :
    algebraMap K _ (Algebra.norm K y) = ∏ i ∈ Finset.range n, (T K σ)^[i] y := by
  rw [norm_eq, Finset.prod_range, ← (pow_bij hn hσ).prod_comp]
  simp only [T_pow]

theorem sep' (i₀ : Fin n) : ∃ c b : (L ≃ₐ[E] L) → L,
    ∀ i : Fin n, ∑ j, c j * σ^[i] (b j) = if i = i₀ then 1 else 0 := by
  classical
  obtain ⟨c, b, h⟩ := sep (σ ^ (i₀ : ℕ))
  refine ⟨c, b, fun i => ?_⟩
  rw [← AlgEquiv.coe_pow, h]
  exact if_congr (pow_bij hn hσ).1.eq_iff rfl rfl

theorem exists_sum_mul_iterate_eq_ite (i₀ : Fin n) : ∃ c b : (L ≃ₐ[E] L) → K ⊗[E] L,
    ∀ i : Fin n, ∑ j, c j * (T K σ)^[i] (b j) = if i = i₀ then 1 else 0 := by
  obtain ⟨c, b, h⟩ := sep' hn hσ i₀
  refine ⟨fun j => 1 ⊗ₜ c j, fun j => 1 ⊗ₜ b j, fun i => ?_⟩
  simp only [T_pow, T_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum,
    AlgEquiv.coe_pow, h]
  split_ifs <;> simp [Algebra.TensorProduct.one_def]
end

section
variable {R A : Type} [CommRing R] [Ring A] {ι : R →+* A} {s : R → R} {u : A} {n : ℕ}

def Phi (n : ℕ) (ι : R →+* A) (u : A) : (Fin n → R) →+ A where
  toFun f := ∑ i, ι (f i) * u ^ (i : ℕ)
  map_zero' := by simp
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]

theorem Phi_apply (f : Fin n → R) : Phi n ι u f = ∑ i, ι (f i) * u ^ (i : ℕ) := rfl

theorem Phi_single (i : Fin n) (x : R) : Phi n ι u (Pi.single i x) = ι x * u ^ (i : ℕ) := by
  rw [Phi_apply, Finset.sum_eq_single i] <;> simp +contextual

theorem mono_eq (hn : 0 < n) {a : R} (ha : u ^ n = ι a) (x : R) (k : ℕ) :
    ι x * u ^ k = Phi n ι u (Pi.single ⟨k % n, Nat.mod_lt _ hn⟩ (x * a ^ (k / n))) := by
  rw [Phi_single, map_mul, map_pow, ← ha, mul_assoc, ← pow_mul, ← pow_add, Nat.div_add_mod]

variable (hu : ∀ x, u * ι x = ι (s x) * u)
include hu

theorem pow_comm (m : ℕ) (x : R) : u ^ m * ι x = ι (s^[m] x) * u ^ m := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, hu, ← mul_assoc, ih, mul_assoc]; rfl

theorem mono_mul (x y : R) (i k : ℕ) :
    ι x * u ^ i * (ι y * u ^ k) = ι (x * s^[i] y) * u ^ (i + k) := by
  rw [mul_assoc, ← mul_assoc (u ^ i), pow_comm hu, map_mul, pow_add]; simp only [mul_assoc]

theorem proj {G : Type} [Fintype G] {c b : G → R} {i₀ : Fin n}
    (h : ∀ i : Fin n, ∑ j, c j * s^[i] (b j) = if i = i₀ then 1 else 0) (f : Fin n → R) :
    ∑ j, ι (c j) * Phi n ι u f * ι (b j) = ι (f i₀) * u ^ (i₀ : ℕ) := by
  have : ∀ i : Fin n, ∑ j, ι (c j) * (ι (f i) * u ^ (i : ℕ)) * ι (b j) =
      ι (f i * if i = i₀ then 1 else 0) * u ^ (i : ℕ) := fun i => by
    rw [← h, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_assoc, pow_comm hu, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2; ring
  simp only [Phi_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [this]
  rw [Finset.sum_eq_single i₀] <;> simp +contextual

theorem Phi_mul (hn : 0 < n) {a : R} (ha : u ^ n = ι a) (f g : Fin n → R) :
    Phi n ι u f * Phi n ι u g = Phi n ι u (∑ i : Fin n, ∑ k : Fin n,
      Pi.single ⟨(i + k) % n, Nat.mod_lt _ hn⟩ (f i * s^[i] (g k) * a ^ ((i + k) / n))) := by
  simp only [map_sum, ← mono_eq hn ha, ← mono_mul hu]
  rw [Phi_apply, Phi_apply, Finset.sum_mul_sum]

theorem univ (hn : 0 < n) {a : R} (ha : u ^ n = ι a) (hb : Function.Bijective (Phi n ι u))
    {A' : Type} [Ring A'] {j : R →+* A'} {U : A'} (hU : ∀ x, U * j x = j (s x) * U) (ha' : U ^ n = j a) :
    ∃ F : A →+* A', ∀ f, F (Phi n ι u f) = Phi n j U f := by
  let e := AddEquiv.ofBijective _ hb
  let F : A →+ A' := (Phi n j U).comp e.symm.toAddMonoidHom
  have hF : ∀ f, F (Phi n ι u f) = Phi n j U f := fun f => congrArg (Phi n j U) (e.symm_apply_apply f)
  refine ⟨{ F with map_one' := ?_, map_mul' := fun x y => ?_ }, hF⟩
  · simpa [Phi_single] using hF (Pi.single ⟨0, hn⟩ 1)
  · obtain ⟨f, rfl⟩ := hb.2 x
    obtain ⟨g, rfl⟩ := hb.2 y
    change F _ = F _ * F _
    rw [Phi_mul hu hn ha, hF, hF, hF, Phi_mul hU hn ha']

theorem ideal_case (hR : IsField R) (hu' : IsUnit u) {G : Type} [Fintype G]
    (h : ∀ i₀ : Fin n, ∃ c b : G → R,
      ∀ i : Fin n, ∑ j, c j * s^[i] (b j) = if i = i₀ then 1 else 0)
    (I : TwoSidedIdeal A) {f : Fin n → R} (hf : Phi n ι u f ∈ I) : f = 0 ∨ I = ⊤ := by
  rw [or_iff_not_imp_left]
  intro h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  obtain ⟨c, b, h⟩ := h i
  obtain ⟨y, hy⟩ := hR.mul_inv_cancel hi
  obtain ⟨v, hv⟩ := (hu'.pow i).exists_right_inv
  have : ι (f i) * u ^ (i : ℕ) ∈ I :=
    proj hu h f ▸ sum_mem fun j _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ hf)
  have := I.mul_mem_right _ (v * ι y) this
  rwa [mul_assoc, ← mul_assoc _ v, hv, one_mul, ← map_mul, hy, map_one,
    TwoSidedIdeal.one_mem_iff] at this
end
end DefiniteUnitaryGroup.CyclicAlgebraConstruction
end
section

open scoped TensorProduct
open Matrix NumberField

namespace DefiniteUnitaryGroup.CyclicAlgebraConstruction

structure Pres (n : ℕ) {E L B : Type} [Field E] [Field L] [Algebra E L] [Ring B] [Algebra E B]
    (σ : L ≃ₐ[E] L) (a : E) (ι : L →ₐ[E] B) (u : B) : Prop where
  hu : ∀ x, u * (ι : L →+* B) x = (ι : L →+* B) (σ x) * u
  un : u ^ n = (ι : L →+* B) (algebraMap E L a)
  surj : Function.Surjective (Phi n (ι : L →+* B) u)

section
variable {E L : Type} [Field E] [NumberField E] [IsCMField E] [Field L] [Algebra E L]
  [FiniteDimensional E L] [IsGalois E L] {n : ℕ} {σ : L ≃ₐ[E] L} {cL : L ≃+* L} {a : E}
  (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
  (hc : ∀ (φ : L →+* ℂ) x, φ (cL x) = star (φ x)) (ha : a * star a = 1)
include hn hσ hc ha

open Classical in
theorem modelG (φ : E →+* ℂ) : ∃ (j : L →+* Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) ℂ)
    (U : Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) ℂ), (∀ x, U * j x = j (σ x) * U) ∧
    U ^ n = j (algebraMap E L a) ∧ (∀ e, j (algebraMap E L e) = scalar _ (φ e)) ∧
    (∀ x, j (cL x) = (j x)ᴴ) ∧ Uᴴ * U = 1 := by
  let _ := φ.toAlgebra
  let ψ : L →ₐ[E] ℂ := IsAlgClosed.lift
  have h0 : 0 < n := hn ▸ Module.finrank_pos
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (φ a) h0
  have h1 : ‖φ a‖ = 1 := by
    have := congrArg (fun x => ‖φ x‖) ha
    simp only [map_mul, map_one, norm_one, norm_mul] at this
    rw [show φ (star a) = _ from IsCMField.complexEmbedding_complexConj E φ a,
      RCLike.norm_conj, ← sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have h2 : star α * α = 1 := by
    rw [← hα, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) h0.ne'] at h1
    simp [Complex.conj_mul', h1]
  let j : L →+* Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) ℂ :=
    (diagonalRingHom _ _).comp (RingHom.pi fun g => (ψ : L →+* ℂ).comp (g : L →+* L))
  have hj : ∀ x, j x = diagonal fun g => ψ (g x) := fun x => rfl
  have hs : ∀ e, j (algebraMap E L e) = scalar _ (φ e) := fun e => by
    rw [hj]; simp only [AlgEquiv.commutes, AlgHom.commutes]; rfl
  let U : Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) ℂ := of fun g h => if h = g * σ then α else 0
  have hU : ∀ m, U ^ m = of fun g h => if h = g * σ ^ m then α ^ m else 0 := fun m => by
    induction m with
    | zero => ext g h; simp [one_apply, eq_comm]
    | succ m ih => 
      ext g h
      rw [pow_succ, ih, mul_apply, Finset.sum_eq_single (g * σ ^ m)] <;>
        simp +contextual [pow_succ, U, mul_assoc]
  refine ⟨j, U, fun x => ?_, ?_, hs, fun x => ?_, ?_⟩
  · ext g h
    rw [hj, hj, mul_diagonal, diagonal_mul]
    simp only [U, of_apply]
    split_ifs with e
    · rw [e, mul_comm]; rfl
    · simp
  · rw [hU, hs, hα, ← ord hn hσ, pow_orderOf_eq_one]
    ext g h; simp [diagonal_apply, eq_comm]
  · rw [hj, hj, diagonal_conjTranspose]
    exact congrArg _ (funext fun g => hc ((ψ : L →+* ℂ).comp (g : L →+* L)) x)
  · rw [mul_eq_one_comm]
    ext g h
    simp only [mul_apply, U, of_apply, conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, mul_left_inj, one_apply]
    split_ifs
    · rw [mul_comm, h2]
    · simp

theorem model (φ : E →+* ℂ) : ∃ (j : L →+* Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ), (∀ x, U * j x = j (σ x) * U) ∧
    U ^ n = j (algebraMap E L a) ∧ (∀ e, j (algebraMap E L e) = scalar _ (φ e)) ∧
    (∀ x, j (cL x) = (j x)ᴴ) ∧ Uᴴ * U = 1 := by
  classical
  obtain ⟨j, U, h1, h2, h3, h4, h5⟩ := modelG hn hσ hc ha φ
  let r := reindexAlgEquiv ℂ ℂ (Equiv.ofBijective _ (pow_bij hn hσ)).symm
  have hr : ∀ M, (r M)ᴴ = r Mᴴ := fun M => rfl
  refine ⟨(r : _ →+* _).comp j, r U, fun x => ?_, ?_, fun e => ?_, fun x => ?_, ?_⟩
  · simpa only [map_mul] using! congrArg r (h1 x)
  · simpa only [map_pow] using! congrArg r h2
  · exact (congrArg r (h3 e)).trans (r.commutes (φ e))
  · exact congrArg r (h4 x)
  · rw [hr, ← map_mul, h5, map_one]

theorem exists_B : ∃ (B : Type) (_ : Ring B) (_ : Algebra E B) (_ : StarRing B) (_ : StarModule E B)
    (_ : Nontrivial B) (ι : L →ₐ[E] B) (u : B), Pres n σ a ι u ∧ (∀ x, ι (cL x) = star (ι x)) ∧
    star u * u = 1 := by
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨j, U, h1, h2, h3, h4, h5⟩ := model hn hσ hc ha φ
  have h0 : 0 < n := hn ▸ Module.finrank_pos
  have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
  let _ := φ.toAlgebra
  have : StarModule E ℂ := ⟨fun e z => by
    change star (φ e * z) = φ (star e) * star z
    rw [star_mul', show φ (star e) = _ from IsCMField.complexEmbedding_complexConj E φ e]; rfl⟩
  have mono : ∀ x k, j x * U ^ k ∈ (Phi n j U).range := fun x k => ⟨_, (mono_eq h0 h2 x k).symm⟩
  have ha0 : algebraMap E L a ≠ 0 := by
    rw [map_ne_zero]; rintro rfl; simp at ha
  have hs : Uᴴ = j (algebraMap E L a)⁻¹ * U ^ (n - 1) := by
    have : U * U ^ (n - 1) * j (algebraMap E L a)⁻¹ = 1 := by
      rw [mul_pow_sub_one h0.ne', h2, ← map_mul, mul_inv_cancel₀ ha0, map_one]
    rw [← mul_one Uᴴ, ← this, mul_assoc, ← mul_assoc, h5, one_mul, pow_comm h1,
      ← AlgEquiv.coe_pow, map_inv₀, AlgEquiv.commutes]
  let B₀ : Subring (Matrix (Fin n) (Fin n) ℂ) :=
    { (Phi n j U).range with
      one_mem' := by simpa using mono 1 0
      mul_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨_, (Phi_mul h1 h0 h2 f g).symm⟩ }
  have hj : ∀ x, j x ∈ B₀ := fun x => by simpa using! mono x 0
  let B : StarSubalgebra E (Matrix (Fin n) (Fin n) ℂ) :=
    { B₀ with
      algebraMap_mem' := fun e => by
        have := hj (algebraMap E L e)
        rw [h3] at this; exact this
      star_mem' := by
        rintro _ ⟨f, rfl⟩
        change _ ∈ B₀
        rw [Phi_apply, star_sum]
        refine sum_mem fun i _ => ?_
        rw [star_mul, star_pow, star_eq_conjTranspose, star_eq_conjTranspose, ← h4, hs]
        exact mul_mem (pow_mem (show _ ∈ B₀ from mono _ _) _) (hj _) }
  let ι : L →ₐ[E] B := { j.codRestrict B hj with commutes' := fun e => Subtype.ext (h3 e) }
  let u : B := ⟨U, by simpa using! mono 1 1⟩
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, u,
    ⟨fun x => Subtype.ext (h1 x), Subtype.ext h2, ?_⟩, fun x => Subtype.ext (h4 x), Subtype.ext h5⟩
  rintro ⟨_, f, rfl⟩
  refine ⟨f, Subtype.ext ?_⟩
  rw [Phi_apply, AddSubmonoidClass.coe_finsetSum]
  rfl
end

section
variable {E L B : Type} [Field E] [Field L] [Algebra E L] [Ring B] [Algebra E B] [Nontrivial B]
  [FiniteDimensional E L] [IsGalois E L] {n : ℕ} {σ : L ≃ₐ[E] L} {a : E} {ι : L →ₐ[E] B} {u : B}
  (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (ha : a ≠ 0) (h : Pres n σ a ι u)
include hn ha h

omit [IsGalois E L] [Nontrivial B] in
theorem Pres.unit : IsUnit u := by
  have h0 : 0 < n := hn ▸ Module.finrank_pos
  rw [← isUnit_pow_iff h0.ne', h.un]
  exact (IsUnit.mk0 _ ((map_ne_zero _).2 ha)).map _

include hσ

theorem Pres.bij : Function.Bijective (Phi n (ι : L →+* B) u) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, h.surj⟩
  exact (ideal_case h.hu (Field.toIsField L) (h.unit hn ha) (sep' hn hσ) ⊥ (by simpa using hf)).resolve_right
    bot_ne_top

theorem Pres.dim : FiniteDimensional E B ∧ Module.finrank E B = n ^ 2 := by
  let e : (Fin n → L) ≃ₗ[E] B := LinearEquiv.ofBijective
    { Phi n (ι : L →+* B) u with
      map_smul' := fun c f => by simp [Phi_apply, Finset.smul_sum] } (h.bij hn hσ ha)
  exact ⟨e.finiteDimensional, by simp [← e.finrank_eq, Module.finrank_pi_fintype, hn, sq]⟩

theorem Pres.central : Algebra.IsCentral E B := by
  have h0 : 0 < n := hn ▸ Module.finrank_pos
  refine ⟨fun z hz => ?_⟩
  rw [Subalgebra.mem_center_iff] at hz
  obtain ⟨f, rfl⟩ := h.surj z
  obtain ⟨c, b, hcb⟩ := sep' hn hσ ⟨0, h0⟩
  have h1 := proj h.hu hcb f
  have h2 := hcb ⟨0, h0⟩
  simp only [Function.iterate_zero, id, if_true] at h2
  simp only [mul_assoc, ← hz] at h1
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h2, map_one, one_mul, pow_zero,
    mul_one] at h1
  rw [h1] at hz ⊢
  have h3 := hz u
  rw [h.hu, (h.unit hn ha).mul_left_inj] at h3
  have h4 := (ι : L →+* B).injective h3
  obtain ⟨e, he⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := E) (f ⟨0, h0⟩)).2 fun g => by
    obtain ⟨i, rfl⟩ := (pow_bij hn hσ).2 g
    simp only [AlgEquiv.coe_pow]
    exact Function.iterate_fixed h4 _
  rw [← he]
  exact ⟨e, (ι.commutes e).symm⟩

theorem Pres.lift {A : Type} [Ring A] {j : L →+* A} {U : A} (hU : ∀ x, U * j x = j (σ x) * U)
    (ha' : U ^ n = j (algebraMap E L a)) : ∃ F : B →+* A, (∀ x, F (ι x) = j x) ∧ F u = U := by
  have h0 : 0 < n := hn ▸ Module.finrank_pos
  obtain ⟨F, hF⟩ := univ h.hu h0 h.un (h.bij hn hσ ha) hU ha'
  refine ⟨F, fun x => by simpa [Phi_single] using hF (Pi.single ⟨0, h0⟩ x), ?_⟩
  have h1 := mono_eq h0 h.un 1 1
  have h2 := mono_eq h0 ha' 1 1
  rw [← hF, ← h1] at h2
  simpa using h2.symm
end
end DefiniteUnitaryGroup.CyclicAlgebraConstruction
end
section

open scoped TensorProduct
open Matrix

namespace DefiniteUnitaryGroup.CyclicAlgebraConstruction
section
variable {E L B : Type} [Field E] [Field L] [Algebra E L] [Ring B] [Algebra E B]
  {n : ℕ} {σ : L ≃ₐ[E] L} {a : E} {ι : L →ₐ[E] B} {u : B} (K : Type) [Field K] [Algebra E K]

noncomputable def iK (ι : L →ₐ[E] B) : K ⊗[E] L →ₐ[K] K ⊗[E] B :=
  Algebra.TensorProduct.map (AlgHom.id K K) ι

theorem iK_apply_tmul (k : K) (x : L) : iK K ι (k ⊗ₜ x) = k ⊗ₜ ι x := rfl

theorem prod_succ (y : K ⊗[E] L) (m : ℕ) : ∏ i ∈ Finset.range (m + 1), (T K σ)^[i] y =
    y * T K σ (∏ i ∈ Finset.range m, (T K σ)^[i] y) := by
  rw [Finset.prod_range_succ', map_prod, mul_comm]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]

variable (h : Pres n σ a ι u)
include h

theorem Pres.huK (x : K ⊗[E] L) : (1 ⊗ₜ u) * (iK K ι : K ⊗[E] L →+* K ⊗[E] B) x =
    (iK K ι : K ⊗[E] L →+* K ⊗[E] B) (T K σ x) * (1 ⊗ₜ u) := by
  induction x with
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul k x => simpa [T_tmul, iK_apply_tmul] using congrArg (k ⊗ₜ[E] ·) (h.hu x)

theorem Pres.unK : ((1 : K) ⊗ₜ[E] u) ^ n = algebraMap K _ (algebraMap E K a) := by
  rw [Algebra.TensorProduct.tmul_pow, h.un, one_pow, ← IsScalarTower.algebraMap_apply,
    Algebra.TensorProduct.algebraMap_apply']
  simp

theorem Pres.surjective_twistedSum_baseChange : Function.Surjective (Phi n (iK K ι : K ⊗[E] L →+* K ⊗[E] B) (1 ⊗ₜ u)) := by
  intro z
  induction z with
  | add x y hx hy =>
    obtain ⟨f, rfl⟩ := hx; obtain ⟨g, rfl⟩ := hy
    exact ⟨f + g, map_add ..⟩
  | tmul k b =>
    obtain ⟨f, rfl⟩ := h.surj b
    exact ⟨fun i => k ⊗ₜ f i, by simp [Phi_apply, iK_apply_tmul, TensorProduct.tmul_sum]⟩

variable [Nontrivial B] [FiniteDimensional E L] [IsGalois E L]
  (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (ha : a ≠ 0)
include hn hσ ha

theorem Pres.simple (hK : IsField (K ⊗[E] L)) : IsSimpleRing (K ⊗[E] B) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_right, eq_bot_iff]
  intro hI z hz
  obtain ⟨f, rfl⟩ := h.surjective_twistedSum_baseChange K z
  have := (ideal_case (h.huK K) hK ((h.unit hn ha).map
    (Algebra.TensorProduct.includeRight (R := E) (A := K))) (exists_sum_mul_iterate_eq_ite K hn hσ) I hz).resolve_right hI
  simp [this]

theorem Pres.split [IsSimpleRing (K ⊗[E] B)] {y : K ⊗[E] L}
    (hy : Algebra.norm K y = algebraMap E K a) :
    Nonempty (K ⊗[E] B ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  let j : L →ₐ[E] Module.End K (K ⊗[E] L) :=
    ((Algebra.lmul K (K ⊗[E] L)).restrictScalars E).comp Algebra.TensorProduct.includeRight
  let U : Module.End K (K ⊗[E] L) := Algebra.lmul K _ y * (T K σ).toLinearMap
  have hU : ∀ m r, (U ^ m) r = (∏ i ∈ Finset.range m, (T K σ)^[i] y) * (T K σ)^[m] r := fun m r => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, prod_succ, Function.iterate_succ_apply']
      simp [U, mul_assoc]
  obtain ⟨F, h1, -⟩ := h.lift hn hσ ha (j := (j : L →+* _)) (U := U)
    (fun x => LinearMap.ext fun r => by simp [U, j, T_tmul, mul_left_comm])
    (LinearMap.ext fun r => by
      rw [hU, ← norm_eq' K hn hσ, hy, T_pow, ← ord hn hσ, pow_orderOf_eq_one,
        ← IsScalarTower.algebraMap_apply, RingHom.coe_coe, j.commutes, ← pow_zero σ, ← T_pow]
      simp [Algebra.smul_def])
  let F' : B →ₐ[E] Module.End K (K ⊗[E] L) :=
    { F with commutes' := fun e => by rw [← ι.commutes, ← j.commutes]; exact h1 _ }
  let G := F'.liftEquiv E K B _
  obtain ⟨_, hd⟩ := h.dim hn hσ ha
  have hd' : Module.finrank K (K ⊗[E] L) = n := by rw [Module.finrank_baseChange, hn]
  have : Nontrivial (K ⊗[E] L) := Module.nontrivial_of_finrank_pos (R := K)
    (by rw [hd', ← hn]; exact Module.finrank_pos)
  have hi : Function.Injective G := G.toRingHom.injective
  have hs : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := G.toLinearMap) (by
      rw [Module.finrank_baseChange, hd, Module.finrank_linearMap, hd', sq])).1 hi
  exact ⟨(AlgEquiv.ofBijective G ⟨hi, hs⟩).trans
    (algEquivMatrix (Module.finBasisOfFinrankEq K _ hd'))⟩

theorem Pres.div (hp : n.Prime) (hK : IsField (K ⊗[E] L))
    (hy : ∀ y : K ⊗[E] L, Algebra.norm K y ≠ algebraMap E K a) (x : K ⊗[E] B) (hx : x ≠ 0) :
    IsUnit x := by
  have := h.simple K hn hσ ha hK
  obtain ⟨_, hd⟩ := h.dim hn hσ ha
  have : IsArtinianRing (K ⊗[E] B) := IsArtinianRing.of_finite K _
  obtain ⟨m, _, D, _, _, _, ⟨ψ⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K (K ⊗[E] B)
  have hm := ψ.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, hd, Module.finrank_matrix, Fintype.card_fin, ← sq] at hm
  rcases (Nat.dvd_prime hp).1 ((Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hm⟩) with rfl | rfl
  · have e : ψ x = scalar (Fin 1) (ψ x 0 0) := by
      ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have h0 : ψ x 0 0 ≠ 0 := fun h0 => hx (ψ.injective (by rw [e, h0, map_zero, map_zero]))
    have hu := (IsUnit.mk0 _ h0).map (scalar (Fin 1))
    rw [← e] at hu
    simpa using hu.map ψ.symm
  · exfalso
    have h1 : Module.finrank K D = 1 :=
      (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) ((mul_one _).trans hm)).symm
    let v : Fin m → D := 1
    have hv : v ≠ 0 := one_ne_zero
    let g : K ⊗[E] L →ₗ[K] (Fin m → D) :=
      { toFun := fun r => ψ (iK K ι r) *ᵥ v
        map_add' := fun r s => by simp [add_mulVec]
        map_smul' := fun c r => by simp [smul_mulVec] }
    have hg : ∀ r, g r = ψ (iK K ι r) *ᵥ v := fun r => rfl
    have hi : Function.Injective g := (injective_iff_map_eq_zero g).2 fun r hr => by
      by_contra h0
      obtain ⟨s, hs⟩ := hK.mul_inv_cancel h0
      apply hv
      rw [← one_mulVec v, ← map_one ψ, ← map_one (iK K ι), ← hs, mul_comm, map_mul, map_mul,
        ← mulVec_mulVec, ← hg, hr, mulVec_zero]
    obtain ⟨y, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [hn, Module.finrank_pi_fintype, h1])).1 hi (ψ (1 ⊗ₜ u) *ᵥ v)
    have key : ∀ k, ψ ((1 ⊗ₜ u) ^ k) *ᵥ v = g (∏ i ∈ Finset.range k, (T K σ)^[i] y) := fun k => by
      induction k with
      | zero => simp [hg]
      | succ k ih =>
        rw [pow_succ', map_mul, ← mulVec_mulVec, ih, hg, mulVec_mulVec, ← map_mul,
          ← RingHom.coe_coe (iK K ι), h.huK K, map_mul, ← mulVec_mulVec, ← e, hg, mulVec_mulVec,
          prod_succ, hg, mul_comm y, map_mul, map_mul]
        rfl
    have := key m
    rw [h.unK K, ← norm_eq' K hn hσ, ← (iK K ι).commutes, ← hg] at this
    have := hK.nontrivial
    exact hy y ((algebraMap K (K ⊗[E] L)).injective (hi ‹_›)).symm

omit hn hσ ha h [FiniteDimensional E L] [IsGalois E L] [Nontrivial B] in
theorem div_desc [FiniteDimensional E B] (hK : ∀ x : K ⊗[E] B, x ≠ 0 → IsUnit x) (b : B) :
    IsUnit b ∨ b = 0 := by
  rw [or_iff_not_imp_right]
  intro hb
  let i := Algebra.TensorProduct.includeRight (R := E) (A := K) (B := B)
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (algebraMap E K).injective
  have hu := hK (i b) ((map_ne_zero_iff i hi).2 hb)
  have : IsArtinianRing B := IsArtinianRing.of_finite E B
  refine (IsArtinianRing.isUnit_iff_isRightRegular (R := B)).2 fun x y e => hi (hu.mul_right_cancel ?_)
  rw [← map_mul, ← map_mul]; exact congrArg i e
end
end DefiniteUnitaryGroup.CyclicAlgebraConstruction
end
section

open scoped TensorProduct Topology
open Polynomial

namespace DefiniteUnitaryGroup.HasseNormPrinciple
open CyclicAlgebraConstruction
section
variable {E L : Type} [Field E] [Field L] [Algebra E L] {K : Type} [Field K] [Algebra E K]

theorem T_T (g h : L ≃ₐ[E] L) (x : K ⊗[E] L) : T K g (T K h x) = T K (g * h) x := by
  induction x with
  | add x y a b => simp only [map_add, a, b]
  | tmul k x => rfl

theorem T_one (x : K ⊗[E] L) : T K 1 x = x := by
  induction x with
  | add x y a b => simp only [map_add, a, b]
  | tmul k x => rfl

theorem one_tmul_inj {x y : L} (h : (1 : K) ⊗ₜ[E] x = 1 ⊗ₜ y) : x = y :=
  Algebra.TensorProduct.includeRight_injective (A := K) (algebraMap E K).injective h

theorem not_range {σ : L ≃ₐ[E] L} {θ : L} (h : σ θ ≠ θ) :
    (1 : K) ⊗ₜ[E] θ ∉ (algebraMap K (K ⊗[E] L)).range := by
  rintro ⟨k, hk⟩
  have := (T K σ).commutes k
  rw [hk, T_tmul] at this
  exact h (one_tmul_inj this)

variable [FiniteDimensional E L] [IsGalois E L]

theorem tr_mem (y : K ⊗[E] L) : ∃ t : K, ∑ g : L ≃ₐ[E] L, T K g y = algebraMap K _ t := by
  induction y with
  | add x y a b =>
    obtain ⟨s, a⟩ := a; obtain ⟨t, b⟩ := b
    exact ⟨s + t, by simp only [map_add, Finset.sum_add_distrib, a, b]⟩
  | tmul k x =>
    refine ⟨Algebra.trace E L x • k, ?_⟩
    simp only [T_tmul, ← TensorProduct.tmul_sum, ← trace_eq_sum_automorphisms]
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    rfl

theorem isField_tensor_or_norm_surjective (hp : (Module.finrank E L).Prime) :
    IsField (K ⊗[E] L) ∨ ∀ a : K, ∃ y : K ⊗[E] L, Algebra.norm K y = a := by
  classical
  have : Nontrivial (K ⊗[E] L) := Module.nontrivial_of_finrank_pos (R := K)
    (by rw [Module.finrank_baseChange]; exact hp.pos)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[E] L)
  let _ := Ideal.Quotient.field m
  let π := Ideal.Quotient.mk m
  have hi : Function.Injective (π.comp (algebraMap K _)) := RingHom.injective _
  by_cases H : ∀ (g : L ≃ₐ[E] L) x, π x = 0 → π (T K g x) = 0
  · left
    refine Ring.isField_iff_maximal_bot.2 ?_
    suffices m = ⊥ from this ▸ hm
    refine (Submodule.eq_bot_iff m).2 fun x hx => ?_
    obtain ⟨c, b, h⟩ := sep (E := E) (L := L) 1
    have h0 : ∀ j, ∑ g : L ≃ₐ[E] L, T K g (1 ⊗ₜ b j * x) = 0 := fun j => by
      obtain ⟨t, ht⟩ := tr_mem (K := K) (1 ⊗ₜ[E] b j * x)
      have : t = 0 := hi (by
        rw [map_zero, RingHom.comp_apply, ← ht, map_sum]
        exact Finset.sum_eq_zero fun g _ => H g _ (Ideal.Quotient.eq_zero_iff_mem.2 (m.mul_mem_left _ hx)))
      rw [ht, this, map_zero]
    have h1 : ∑ j, (1 : K) ⊗ₜ[E] c j * ∑ g : L ≃ₐ[E] L, T K g (1 ⊗ₜ b j * x) = x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [map_mul, T_tmul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← Finset.sum_mul,
        one_mul, ← TensorProduct.tmul_sum, h]
      rw [Finset.sum_eq_single 1]
      · simp [T_one, ← Algebra.TensorProduct.one_def]
      · simp +contextual
      · simp
    rw [← h1]; simp only [h0, mul_zero, Finset.sum_const_zero]
  · right
    push Not at H
    obtain ⟨g₀, x₀, h0, h1⟩ := H
    have : Fact (Module.finrank E L).Prime := ⟨hp⟩
    have he : ∀ g : L ≃ₐ[E] L, ∃ e, π e = 1 ∧ (g ≠ 1 → π (T K g e) = 0) := fun g => by
      by_cases hg : g = 1
      · exact ⟨1, map_one _, fun h => (h hg).elim⟩
      obtain ⟨x, a, b⟩ : ∃ x, π x = 0 ∧ π (T K g⁻¹ x) ≠ 0 := by
        by_contra! H
        obtain ⟨k, rfl⟩ := mem_powers_of_prime_card (IsGalois.card_aut_eq_finrank E L)
          (inv_ne_one.2 hg) (g' := g₀)
        apply h1
        clear h1
        induction k with
        | zero => simpa [T_one] using h0
        | succ k ih => simpa only [pow_succ', ← T_T] using H _ ih
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (π (T K g⁻¹ x))⁻¹
      refine ⟨r * T K g⁻¹ x, by rw [map_mul, hr, inv_mul_cancel₀ b], fun _ => ?_⟩
      rw [map_mul, map_mul, T_T, mul_inv_cancel, T_one, a, mul_zero]
    choose e e1 e2 using he
    intro a
    refine ⟨1 + algebraMap K _ (a - 1) * ∏ g, e g, hi ?_⟩
    rw [RingHom.comp_apply, norm_eq, map_prod, Finset.prod_eq_single 1]
    · simp only [T_one, map_add, map_mul, map_prod, e1, map_sub, map_one]; simp
    · intro g _ hg
      rw [map_add, map_mul, map_prod, map_add, map_mul, map_prod,
        Finset.prod_eq_zero (Finset.mem_univ g) (e2 g hg)]
      simp
    · simp

theorem onto_emb (hp : (Module.finrank E L).Prime) {σ : L ≃ₐ[E] L} {θ : L} (h : σ θ ≠ θ)
    (j : L →ₐ[E] K) (a : K) : ∃ y : K ⊗[E] L, Algebra.norm K y = a := by
  refine (isField_tensor_or_norm_surjective hp).resolve_left (fun hF => ?_) a
  let π : K ⊗[E] L →ₐ[K] K := Algebra.TensorProduct.lift (AlgHom.id _ _) j fun _ _ => Commute.all _ _
  obtain ⟨y, hy⟩ := hF.mul_inv_cancel (a := 1 ⊗ₜ θ - algebraMap K _ (j θ))
    (sub_ne_zero.2 fun e => not_range h ⟨_, e.symm⟩)
  simpa [π] using congrArg π hy

theorem norm_tensorProduct_map {K' : Type} [Field K'] [Algebra E K'] (φ : K →ₐ[E] K') (y : K ⊗[E] L) :
    Algebra.norm K' (Algebra.TensorProduct.map φ (AlgHom.id E L) y) = φ (Algebra.norm K y) := by
  classical
  have : Nontrivial (K' ⊗[E] L) := Module.nontrivial_of_finrank_pos (R := K')
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  apply (algebraMap K' (K' ⊗[E] L)).injective
  have h : ∀ g x, T K' g (Algebra.TensorProduct.map φ (AlgHom.id E L) x) =
      Algebra.TensorProduct.map φ (AlgHom.id E L) (T K g x) := fun g x => by
    induction x with
    | add x y a b => simp only [map_add, a, b]
    | tmul k x => rfl
  rw [norm_eq]
  simp only [h]
  rw [← map_prod, ← norm_eq]
  simp
end

section
variable {k M : Type} [Field k] [Field M] [Algebra k M] [FiniteDimensional k M]

theorem min_deg (hp : (Module.finrank k M).Prime) {θ : M} (h : θ ∉ (algebraMap k M).range) :
    (minpoly k θ).natDegree = Module.finrank k M :=
  ((Nat.dvd_prime hp).1 (minpoly.degree_dvd (.of_finite k θ))).resolve_left
    (mt minpoly.natDegree_eq_one_iff.1 h)

theorem gen_lift (hp : (Module.finrank k M).Prime) {θ : M} (h : θ ∉ (algebraMap k M).range) {f : k[X]}
    (hm : f.Monic) (hd : f.natDegree = Module.finrank k M) (h0 : aeval θ f = 0) : Irreducible f ∧
    ∀ (N : Type) [Field N] [Algebra k N] (ρ : N), aeval ρ f = 0 → Nonempty (M →ₐ[k] N) := by
  have hi : IsIntegral k θ := .of_finite k θ
  obtain rfl : f = minpoly k θ := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
    (minpoly.dvd k θ h0) (by rw [hd, min_deg hp h])
  refine ⟨minpoly.irreducible hi, fun N _ _ ρ hρ => ?_⟩
  have ht : IntermediateField.adjoin k {θ} = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq k θ).2 hd
  exact ⟨((IntermediateField.adjoin.powerBasis hi).lift ρ (by
    rwa [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen])).comp
    ((IntermediateField.equivOfEq ht).trans IntermediateField.topEquiv).symm.toAlgHom⟩
end

theorem near_root {E k M : Type} [Field E] [NontriviallyNormedField k] [IsUltrametricDist k]
    [CompleteSpace k] [Field M] [Algebra k M] [FiniteDimensional k M] [Algebra E M] {θ : M}
    (h : θ ∉ (algebraMap k M).range) (g : E[X]) (h0 : aeval θ g = 0) (h1 : aeval θ g.derivative ≠ 0) :
    ∀ᶠ c in 𝓝 (0 : k), ∃ ρ ∉ (algebraMap k M).range, aeval ρ g + algebraMap k M c = 0 := by
  let _ := spectralNorm.nontriviallyNormedField k M
  let _ : NormedAlgebra k M := spectralNorm.normedAlgebra k M
  have : CompleteSpace M := FiniteDimensional.complete k M
  have hc : IsClosed ((algebraMap k M).range : Set M) :=
    (Algebra.linearMap k M).range.closed_of_finiteDimensional
  have H := Filter.image_mem_map (m := fun x => aeval x g) (hc.isOpen_compl.mem_nhds h)
  rw [(g.hasStrictDerivAt_aeval θ).map_nhds_eq h1, h0] at H
  have ht : Filter.Tendsto (fun c => -algebraMap k M c) (𝓝 0) (𝓝 0) :=
    (continuous_algebraMap k M).neg.tendsto' 0 0 (by simp)
  filter_upwards [ht H] with c ⟨ρ, a, b⟩
  exact ⟨ρ, a, by rw [show aeval ρ g = _ from b, neg_add_cancel]⟩

end DefiniteUnitaryGroup.HasseNormPrinciple
end
