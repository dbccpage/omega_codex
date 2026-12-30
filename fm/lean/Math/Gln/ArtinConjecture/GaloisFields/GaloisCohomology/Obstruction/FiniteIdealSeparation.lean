import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.ObstructionVanishingLift
variable {n : ℕ} {A : Type} [CommRing A]

theorem coe_adjointAction₂ (J : Ideal A) (δ : Qb) (σ : Rep n A) (g : G) (x : Matrix (Fin n) (Fin n) J) :
    (adM δ σ g x).map (fun a => (a : A)) = (σ g).val *
      (if g δ = δ then x.map (fun a => (a : A)) else -(x.map (fun a => (a : A)))ᵀ) * (σ g)⁻¹.val := by
  ext i j
  simp only [adM, Matrix.map_apply, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp <;> ring

theorem coe_mul_coe {J : Ideal A} (hJ : J * J = ⊥) (x y : Matrix (Fin n) (Fin n) J) :
    x.map (fun a => (a : A)) * y.map (fun a => (a : A)) = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : (x i k : A) * (y k j : A) ∈ J * J := Ideal.mul_mem_mul (x i k).2 (y k j).2
  rw [hJ] at h
  simpa using h

theorem coe_add (J : Ideal A) (x y : Matrix (Fin n) (Fin n) J) :
    (x + y).map (fun a => (a : A)) = x.map (fun a => (a : A)) + y.map (fun a => (a : A)) := by
  ext i j; simp

theorem op_add {J : Ideal A} (hJ : J * J = ⊥) (x y : Matrix (Fin n) (Fin n) J) :
    op J x * op J y = op J (x + y) := by
  simp only [op, coe_add, add_mul, mul_add, one_mul, mul_one, coe_mul_coe hJ]
  abel

theorem op_zero (J : Ideal A) : op J (0 : Matrix (Fin n) (Fin n) J) = 1 := by
  ext i j; simp [op]

theorem op_inj (J : Ideal A) {x y : Matrix (Fin n) (Fin n) J} (h : op J x = op J y) : x = y := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa [op] using this

def opU {J : Ideal A} (hJ : J * J = ⊥) (x : Matrix (Fin n) (Fin n) J) : GL (Fin n) A :=
  ⟨op J x, op J (-x), by rw [op_add hJ, add_neg_cancel, op_zero], by rw [op_add hJ, neg_add_cancel, op_zero]⟩

theorem oneAddUnit_mul {J : Ideal A} (hJ : J * J = ⊥) (x y : Matrix (Fin n) (Fin n) J) :
    opU hJ x * opU hJ y = opU hJ (x + y) := Units.ext (op_add hJ x y)

theorem oneAddUnit_zero₂ {J : Ideal A} (hJ : J * J = ⊥) : opU hJ (0 : Matrix (Fin n) (Fin n) J) = 1 :=
  Units.ext (op_zero J)

theorem oneAddUnit_injective {J : Ideal A} (hJ : J * J = ⊥) {x y : Matrix (Fin n) (Fin n) J} (h : opU hJ x = opU hJ y) : x = y :=
  op_inj J (congrArg Units.val h)

theorem th_one (u : ℤˣ) : th u (1 : GL (Fin n) A) = 1 := by
  unfold th; split_ifs
  · rfl
  · ext i j; simp [inverseTranspose₆]

theorem th_mul (u : ℤˣ) (X Y : GL (Fin n) A) : th u (X * Y) = th u X * th u Y := by
  unfold th; split_ifs
  · rfl
  · apply Units.ext; simp [inverseTranspose₆, Matrix.transpose_mul]

theorem th_chi {J : Ideal A} (hJ : J * J = ⊥) (δ : Qb) (g : G) (x : Matrix (Fin n) (Fin n) J) :
    (th (chi δ g) (opU hJ x)).val =
      1 + (if g δ = δ then x.map (fun a => (a : A)) else -(x.map (fun a => (a : A)))ᵀ) := by
  by_cases h : g δ = δ
  · simp [th, chi, h, opU, op]
  · simp only [th, chi, h, if_false]
    rw [if_neg (show ¬((-1 : ℤˣ) = 1) by decide)]
    show (op J (-x))ᵀ = _
    ext i j; simp [op, Matrix.one_apply, eq_comm]

theorem move {J : Ideal A} (hJ : J * J = ⊥) (δ : Qb) (σ : Rep n A) (g : G) (x : Matrix (Fin n) (Fin n) J) :
    σ g * th (chi δ g) (opU hJ x) = opU hJ (adM δ σ g x) * σ g := by
  apply Units.ext
  simp only [Units.val_mul, th_chi]
  show _ = op J _ * _
  rw [op, coe_adjointAction₂]
  simp [mul_add, add_mul, mul_assoc]

theorem adjointAction_one₃ {J : Ideal A} (δ : Qb) (σ : Rep n A) (h1 : σ 1 = 1) (x : Matrix (Fin n) (Fin n) J) :
    adM δ σ 1 x = x := by
  apply Matrix.map_injective (f := fun a : J => (a : A)) Subtype.val_injective
  simp [coe_adjointAction₂, h1]

theorem adjointAction_ideal_zero {J : Ideal A} (δ : Qb) (σ : Rep n A) (g : G) :
    adM δ σ g (0 : Matrix (Fin n) (Fin n) J) = 0 := by
  ext i j; simp [adM]

theorem adjointAction_ideal_neg {J : Ideal A} (δ : Qb) (σ : Rep n A) (g : G) (x : Matrix (Fin n) (Fin n) J) :
    adM δ σ g (-x) = -adM δ σ g x := by
  ext i j
  simp only [adM, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  simp only [Submodule.coe_sum, NegMemClass.coe_neg]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem twist_mul {J : Ideal A} (hJ : J * J = ⊥) (δ : Qb) (σ : Rep n A) (a b : G)
    (x y : Matrix (Fin n) (Fin n) J) :
    opU hJ x * σ a * th (chi δ a) (opU hJ y * σ b) =
      opU hJ (x + adM δ σ a y) * (σ a * th (chi δ a) (σ b)) := by
  rw [th_mul, ← mul_assoc, mul_assoc (opU hJ x) (σ a), move hJ, ← mul_assoc, oneAddUnit_mul hJ, mul_assoc]

theorem chi_one (δ : Qb) : chi δ (1 : G) = 1 := by simp [chi]

theorem twistedHom_quadratic_map_one {δ : Qb} {H : Subgroup G} {σ : Rep n A} (h : IsTwistedGroupHom (chi δ) H σ) : σ 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one, chi_one, th, if_pos rfl] at this
  exact mul_eq_left.mp this.symm

theorem map_mk_oneAddUnit {J : Ideal A} (hJ : J * J = ⊥) (x : Matrix (Fin n) (Fin n) J) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) (opU hJ x) = 1 := by
  ext i j
  have : Ideal.Quotient.mk J (x i j : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (x i j).2
  simp [Matrix.GeneralLinearGroup.map, opU, op, Matrix.one_apply, this]

theorem push_eq_one {I : Ideal A} {X : GL (Fin n) A} :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) X = 1 ↔ ∀ i j, (X.val - 1) i j ∈ I := by
  constructor
  · intro h i j
    have := congrArg (fun Y : GL (Fin n) (A ⧸ I) => Y.val i j) h
    rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero]
    simpa [Matrix.GeneralLinearGroup.map, Matrix.one_apply, apply_ite] using this
  · intro h
    ext i j
    have := h i j
    rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simpa [Matrix.GeneralLinearGroup.map, Matrix.one_apply, apply_ite] using this

theorem eq_zero_of_forall_mem_jacobson_pow {p : ℕ} (h : IsCompleteNoetherianLocal₅ p A) {a : A} (ha : ∀ N : ℕ, a ∈ Ring.jacobson A ^ N) : a = 0 := by
  haveI := h.isAdicComplete₂
  exact IsHausdorff.haus (I := Ring.jacobson A) (M := A) inferInstance a fun N => by
    rw [SModEq.zero]; simpa using ha N

theorem finite_sep {p : ℕ} (h : IsCompleteNoetherianLocal₅ p A) (J : Ideal A) [Finite J] :
    ∃ N : ℕ, ∀ a ∈ J, a ∈ Ring.jacobson A ^ N → a = 0 := by
  classical
  haveI := Fintype.ofFinite J
  have h' : ∀ a : J, ∃ N : ℕ, (a : A) ∈ Ring.jacobson A ^ N → (a : A) = 0 := fun a => by
    by_cases h0 : ∀ N : ℕ, (a : A) ∈ Ring.jacobson A ^ N
    · exact ⟨0, fun _ => eq_zero_of_forall_mem_jacobson_pow h h0⟩
    · push Not at h0
      obtain ⟨N, hN⟩ := h0
      exact ⟨N, fun hh => absurd hh hN⟩
  choose f hf using h'
  refine ⟨Finset.univ.sup f, fun a ha hN => hf ⟨a, ha⟩ ?_⟩
  exact Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ _)) hN

end ArtinGaloisProofs.ObstructionVanishingLift
