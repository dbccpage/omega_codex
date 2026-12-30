import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Defs
noncomputable section
namespace ArtinAllFields.ComplexKTheory.KTheoryExactness
open Matrix
open scoped Kronecker TensorProduct

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable (R) in
structure IdempotentMatrix where
  {ι : Type}
  [fin : Fintype ι]
  e : Matrix ι ι R
  idem : e * e = e

attribute [instance] IdempotentMatrix.fin

namespace IdempotentMatrix
def Sim (P Q : IdempotentMatrix R) : Prop := ∃ (a : Matrix P.ι Q.ι R) (b : Matrix Q.ι P.ι R), a * b = P.e ∧ b * a = Q.e
abbrev add (P Q : IdempotentMatrix R) : IdempotentMatrix R := ⟨fromBlocks P.e 0 0 Q.e, by simp [fromBlocks_multiply, P.idem, Q.idem]⟩
abbrev mul (P Q : IdempotentMatrix R) : IdempotentMatrix R := ⟨P.e ⊗ₖ Q.e, by rw [← mul_kronecker_mul, P.idem, Q.idem]⟩
variable (R) in
abbrev free (ι : Type) [Fintype ι] [DecidableEq ι] : IdempotentMatrix R := ⟨(1 : Matrix ι ι R), mul_one 1⟩
abbrev map (φ : R →+* S) (P : IdempotentMatrix R) : IdempotentMatrix S := ⟨P.e.map φ, by rw [← Matrix.map_mul, P.idem]⟩
abbrev of (P : Idem R) : IdempotentMatrix R := ⟨P.e, P.idem⟩
abbrev idm (P : IdempotentMatrix R) : Idem R := ⟨_, P.e.submatrix (Fintype.equivFin P.ι).symm (Fintype.equivFin P.ι).symm, by simp [P.idem]⟩

variable {P Q P' Q' : IdempotentMatrix R}

theorem Sim.refl (P : IdempotentMatrix R) : P.Sim P := ⟨P.e, P.e, P.idem, P.idem⟩
theorem Sim.symm : P.Sim Q → Q.Sim P := fun ⟨a, b, h, h'⟩ => ⟨b, a, h', h⟩
theorem Sim.trans : P.Sim Q → Q.Sim P' → P.Sim P' := by
  rintro ⟨a, b, h, h'⟩ ⟨c, d, k, k'⟩
  refine ⟨a * c, d * b, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c, k, ← h', ← P.idem, ← h]; simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, h', ← k, ← P'.idem, ← k']; simp only [Matrix.mul_assoc]

theorem Sim.of_equiv (ε : P.ι ≃ Q.ι) (h : ∀ i j, P.e i j = Q.e (ε i) (ε j)) : P.Sim Q := by
  refine ⟨Q.e.submatrix ε (Equiv.refl _), Q.e.submatrix (Equiv.refl _) ε, ?_, ?_⟩ <;> rw [submatrix_mul_equiv, Q.idem] <;> ext <;> simp [h]

theorem Sim.add : P.Sim P' → Q.Sim Q' → (P.add Q).Sim (P'.add Q') := by
  rintro ⟨a, b, h, h'⟩ ⟨c, d, k, k'⟩
  exact ⟨fromBlocks a 0 0 c, fromBlocks b 0 0 d, by simp [fromBlocks_multiply, *], by simp [fromBlocks_multiply, *]⟩

theorem Sim.mul : P.Sim P' → Q.Sim Q' → (P.mul Q).Sim (P'.mul Q') := by
  rintro ⟨a, b, h, h'⟩ ⟨c, d, k, k'⟩
  exact ⟨a ⊗ₖ c, b ⊗ₖ d, by simp [← mul_kronecker_mul, *], by simp [← mul_kronecker_mul, *]⟩

theorem Sim.map (φ : R →+* S) : P.Sim Q → (P.map φ).Sim (Q.map φ) := by
  rintro ⟨a, b, h, h'⟩
  exact ⟨a.map φ, b.map φ, by simp [← h], by simp [← h']⟩

instance setoid : Setoid (IdempotentMatrix R) := ⟨Sim, .refl, .symm, .trans⟩
end IdempotentMatrix

variable (R) in
def V := Quotient (IdempotentMatrix.setoid (R := R))

def IdempotentMatrix.v (P : IdempotentMatrix R) : V R := ⟦P⟧

theorem v_eq {P Q : IdempotentMatrix R} : P.v = Q.v ↔ P.Sim Q := Quotient.eq
theorem v_surj (a : V R) : ∃ P : IdempotentMatrix R, P.v = a := Quotient.exists_rep a
theorem v_equiv (P Q : IdempotentMatrix R) (ε : P.ι ≃ Q.ι) (h : ∀ i j, P.e i j = Q.e (ε i) (ε j)) : P.v = Q.v := v_eq.2 (.of_equiv ε h)

instance : Zero (V R) := ⟨(IdempotentMatrix.free R Empty).v⟩
instance : One (V R) := ⟨(IdempotentMatrix.free R Unit).v⟩
instance : Add (V R) := ⟨Quotient.map₂ IdempotentMatrix.add fun _ _ h _ _ k => IdempotentMatrix.Sim.add h k⟩
instance : Mul (V R) := ⟨Quotient.map₂ IdempotentMatrix.mul fun _ _ h _ _ k => IdempotentMatrix.Sim.mul h k⟩

instance : CommSemiring (V R) where
  add_assoc := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨T⟩
    exact v_equiv ((P.add Q).add T) (P.add (Q.add T)) (Equiv.sumAssoc _ _ _) (by rintro ((i | i) | i) ((j | j) | j) <;> rfl)
  zero_add := by rintro ⟨P⟩; exact (v_equiv P ((IdempotentMatrix.free R Empty).add P) (Equiv.emptySum _ _).symm fun _ _ => rfl).symm
  add_zero := by rintro ⟨P⟩; exact (v_equiv P (P.add (IdempotentMatrix.free R Empty)) (Equiv.sumEmpty _ _).symm fun _ _ => rfl).symm
  nsmul := nsmulRec
  add_comm := by rintro ⟨P⟩ ⟨Q⟩; exact v_equiv (P.add Q) (Q.add P) (Equiv.sumComm _ _) (by rintro (i | i) (j | j) <;> rfl)
  left_distrib := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨T⟩
    exact v_equiv (P.mul (Q.add T)) ((P.mul Q).add (P.mul T)) (Equiv.prodSumDistrib _ _ _) (by rintro ⟨_, i | i⟩ ⟨_, j | j⟩ <;> simp)
  right_distrib := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨T⟩
    exact v_equiv ((P.add Q).mul T) ((P.mul T).add (Q.mul T)) (Equiv.sumProdDistrib _ _ _) (by rintro ⟨i | i, _⟩ ⟨j | j, _⟩ <;> simp)
  zero_mul := by rintro ⟨P⟩; exact v_equiv ((IdempotentMatrix.free R Empty).mul P) (IdempotentMatrix.free R Empty) (Equiv.emptyProd _) fun i => i.1.elim
  mul_zero := by rintro ⟨P⟩; exact v_equiv (P.mul (IdempotentMatrix.free R Empty)) (IdempotentMatrix.free R Empty) (Equiv.prodEmpty _) fun i => i.2.elim
  mul_assoc := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨T⟩
    exact v_equiv ((P.mul Q).mul T) (P.mul (Q.mul T)) (Equiv.prodAssoc _ _ _) fun _ _ => mul_assoc _ _ _
  one_mul := by rintro ⟨P⟩; exact v_equiv ((IdempotentMatrix.free R Unit).mul P) P (Equiv.punitProd _) (by simp)
  mul_one := by rintro ⟨P⟩; exact v_equiv (P.mul (IdempotentMatrix.free R Unit)) P (Equiv.prodPUnit _) (by simp)
  mul_comm := by rintro ⟨P⟩ ⟨Q⟩; exact v_equiv (P.mul Q) (Q.mul P) (Equiv.prodComm _ _) fun _ _ => mul_comm _ _

theorem v_add (P Q : IdempotentMatrix R) : (P.add Q).v = P.v + Q.v := rfl
theorem v_mul (P Q : IdempotentMatrix R) : (P.mul Q).v = P.v * Q.v := rfl

theorem v_free (ι : Type) [Fintype ι] [DecidableEq ι] : (IdempotentMatrix.free R ι).v = Fintype.card ι := by
  induction h : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 h
    exact v_equiv (IdempotentMatrix.free R ι) (IdempotentMatrix.free R Empty) (Equiv.equivEmpty ι) (by simp)
  | succ n ih =>
    rw [Nat.cast_succ, ← ih (Fin n) (by simp)]
    exact v_equiv (IdempotentMatrix.free R ι) ((IdempotentMatrix.free R (Fin n)).add (IdempotentMatrix.free R Unit)) (Fintype.equivOfCardEq (by simpa using h)) (by simp [one_apply])

theorem v_fin (n : ℕ) : (IdempotentMatrix.free R (Fin n)).v = n := by simp [v_free]

theorem v_orth {ι : Type} [Fintype ι] {e f : Matrix ι ι R} (he hf h) (h₁ : e * f = 0) (h₂ : f * e = 0) :
    (IdempotentMatrix.mk (e + f) h).v = (IdempotentMatrix.mk e he).v + (IdempotentMatrix.mk f hf).v := by
  rw [← v_add, v_eq]
  exact ⟨fromCols e f, fromRows e f, by simp [fromCols_mul_fromRows, he, hf], by
    show fromRows e f * fromCols e f = fromBlocks e 0 0 f
    rw [fromRows_mul_fromCols, he, hf, h₁, h₂]⟩

theorem exists_compl (a : V R) : ∃ (b : V R) (n : ℕ), a + b = n := by
  classical
  obtain ⟨⟨e, he⟩, rfl⟩ := v_surj a
  rename_i ι _
  refine ⟨(IdempotentMatrix.mk (1 - e) (by simp [mul_sub, sub_mul, he])).v, Fintype.card ι, ?_⟩
  rw [← v_orth _ _ (by simp) (by simp [mul_sub, he]) (by simp [sub_mul, he]), ← v_free]
  simp

def V.map (φ : R →+* S) : V R →+* V S where
  toFun := Quotient.map (IdempotentMatrix.map φ) fun _ _ h => IdempotentMatrix.Sim.map φ h
  map_one' := v_equiv ((IdempotentMatrix.free R Unit).map φ) (IdempotentMatrix.free S Unit) (.refl _) (by simp)
  map_zero' := v_equiv ((IdempotentMatrix.free R Empty).map φ) (IdempotentMatrix.free S Empty) (.refl _) (by simp)
  map_add' := by rintro ⟨P⟩ ⟨Q⟩; exact v_equiv ((P.add Q).map φ) ((P.map φ).add (Q.map φ)) (.refl _) (by simp)
  map_mul' := by rintro ⟨P⟩ ⟨Q⟩; exact v_equiv ((P.mul Q).map φ) ((P.map φ).mul (Q.map φ)) (.refl _) (by simp)

theorem map_v (φ : R →+* S) (P : IdempotentMatrix R) : V.map φ P.v = (P.map φ).v := rfl

def mkK : FreeCommRing (Idem R) →+* K0 R := Ideal.Quotient.mk _

theorem mkK_eq_of_rel {x y} (h : Rel R (x - y)) : mkK x = mkK y := Ideal.Quotient.eq.2 (Ideal.subset_span h)

theorem of_idm_sim_self (P : IdempotentMatrix R) : (IdempotentMatrix.of P.idm).Sim P := .of_equiv (Fintype.equivFin P.ι).symm fun _ _ => rfl

theorem mkK_eq_of_sim {P Q : Idem R} : (IdempotentMatrix.of P).Sim (.of Q) → mkK (.of P) = mkK (.of Q) := fun ⟨a, b, h, h'⟩ => mkK_eq_of_rel (.iso P Q a b h h')

def semiringToK0Fun : V R → K0 R := Quotient.lift (fun P => mkK (.of P.idm)) fun P Q h => mkK_eq_of_sim (((of_idm_sim_self P).trans h).trans (of_idm_sim_self Q).symm)

theorem toK'_of (P : Idem R) : semiringToK0Fun (IdempotentMatrix.of P).v = mkK (.of P) := mkK_eq_of_sim (of_idm_sim_self _)

theorem of_surj (a : V R) : ∃ P : Idem R, (IdempotentMatrix.of P).v = a := by
  obtain ⟨P, rfl⟩ := v_surj a
  exact ⟨P.idm, v_eq.2 (of_idm_sim_self P)⟩

def toK : V R →+* K0 R := RingHom.mk'
  { toFun := semiringToK0Fun
    map_one' := by
      rw [← Nat.cast_one (R := V R), ← v_fin, ← _root_.map_one mkK]
      exact (toK'_of ⟨1, 1, mul_one 1⟩).trans (mkK_eq_of_rel (.one _ rfl rfl))
    map_mul' a b := by
      obtain ⟨P, rfl⟩ := of_surj a
      obtain ⟨Q, rfl⟩ := of_surj b
      rw [toK'_of, toK'_of, ← _root_.map_mul]
      exact mkK_eq_of_rel (.mul P Q ((IdempotentMatrix.of P).mul (.of Q)).idm _ rfl) } fun a b => by
  obtain ⟨P, rfl⟩ := of_surj a
  obtain ⟨Q, rfl⟩ := of_surj b
  show semiringToK0Fun ((IdempotentMatrix.of P).v + (IdempotentMatrix.of Q).v) = semiringToK0Fun (IdempotentMatrix.of P).v + semiringToK0Fun (IdempotentMatrix.of Q).v
  rw [toK'_of, toK'_of, ← _root_.map_add]
  exact mkK_eq_of_rel (.add P Q ((IdempotentMatrix.of P).add (.of Q)).idm _ rfl)

theorem toK_v (P : IdempotentMatrix R) : toK P.v = cls P.e P.idem := rfl
theorem toK_of (P : Idem R) : toK (IdempotentMatrix.of P).v = mkK (.of P) := toK'_of P

theorem exists_eq_toK_sub_natCast (x : K0 R) : ∃ (a : V R) (n : ℕ), x = toK a - n := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = toK a - toK b := by
    obtain ⟨x, rfl⟩ : ∃ y, mkK y = x := Ideal.Quotient.mk_surjective x
    induction x with
    | neg_one => exact ⟨0, 1, by simp⟩
    | of P => exact ⟨(IdempotentMatrix.of P).v, 0, by simp [toK_of]⟩
    | add x y hx hy =>
      obtain ⟨a, b, h⟩ := hx; obtain ⟨c, d, k⟩ := hy
      exact ⟨a + c, b + d, by simp only [_root_.map_add, h, k]; ring⟩
    | mul x y hx hy =>
      obtain ⟨a, b, h⟩ := hx; obtain ⟨c, d, k⟩ := hy
      exact ⟨a * c + b * d, a * d + b * c, by simp only [_root_.map_add, _root_.map_mul, h, k]; ring⟩
  obtain ⟨c, n, h⟩ := exists_compl b
  exact ⟨a + c, n, by rw [← _root_.map_natCast toK, ← h]; simp⟩

theorem map_toK (φ : R →+* S) (a : V R) : K0.map φ (toK a) = toK (V.map φ a) := by
  obtain ⟨P, rfl⟩ := v_surj a
  exact congrArg mkK (FreeCommRing.map_of (Idem.map φ) P.idm)

theorem K0_map_id (x : K0 R) : K0.map (.id R) x = x := by
  obtain ⟨a, n, rfl⟩ := exists_eq_toK_sub_natCast x
  obtain ⟨P, rfl⟩ := v_surj a
  simp only [_root_.map_sub, _root_.map_natCast, map_toK]; rfl

theorem K0_map_map (φ : R →+* S) (ψ : S →+* T) (x : K0 R) : K0.map ψ (K0.map φ x) = K0.map (ψ.comp φ) x := by
  obtain ⟨a, n, rfl⟩ := exists_eq_toK_sub_natCast x
  obtain ⟨P, rfl⟩ := v_surj a
  simp only [_root_.map_sub, _root_.map_natCast, map_toK]; rfl

theorem exists_lift {A : Type*} [CommRing A] (φ : V R →+* A) : ∃ ψ : K0 R →+* A, ∀ a, ψ (toK a) = φ a := by
  have h : Ideal.span {x | Rel R x} ≤ RingHom.ker (FreeCommRing.lift fun P => φ (IdempotentMatrix.of P).v) := by
    refine Ideal.span_le.2 fun x (h : Rel R x) => RingHom.mem_ker.2 ?_
    cases h with simp only [_root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_one, FreeCommRing.lift_of, sub_eq_zero]
    | iso P Q a b h h' => exact congrArg φ (v_eq.2 ⟨a, b, h, h'⟩)
    | add P Q T ε h => rw [← _root_.map_add, ← v_add]; exact congrArg φ (v_equiv _ _ ε (congrFun₂ h))
    | mul P Q T ε h => rw [← _root_.map_mul, ← v_mul]; exact congrArg φ (v_equiv _ _ ε (congrFun₂ h))
    | one P h h' => rw [v_equiv (.of P) (.free R (Fin P.n)) (.refl _) (congrFun₂ h'), v_fin, h]; simp
  refine ⟨Ideal.Quotient.lift _ _ fun x hx => RingHom.mem_ker.1 (h hx), fun a => ?_⟩
  obtain ⟨P, rfl⟩ := of_surj a
  rw [toK_of]
  exact FreeCommRing.lift_of _ P

theorem stable {a b : V R} (h : toK a = toK b) : ∃ n : ℕ, a + n = b + n := by
  obtain ⟨ψ, hψ⟩ := exists_lift (Algebra.TensorProduct.includeRight (R := ℕ) (A := ℤ) (B := V R)).toRingHom
  have h1 : (1 : ℤ) ⊗ₜ[ℕ] a = 1 ⊗ₜ b := (hψ a).symm.trans ((congrArg ψ h).trans (hψ b))
  have h2 := congrArg (LinearMap.liftBaseChange ℤ (Algebra.GrothendieckAddGroup.of (M := V R)).toNatLinearMap) h1
  simp only [LinearMap.liftBaseChange_tmul, one_smul] at h2
  obtain ⟨c, hc⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (V R))).eq_iff_exists.1 h2
  obtain ⟨d, n, hd⟩ := exists_compl c.1
  exact ⟨n, by rw [← hd, ← add_assoc, add_comm a, hc]; ring⟩

end ArtinAllFields.ComplexKTheory.KTheoryExactness
