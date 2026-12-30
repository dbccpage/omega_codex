import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitInequalityStatements

open Matrix Fintype
noncomputable section
namespace HeightLimitLattices.Stg

@[ext] structure Aff (R K S : Type) [Fintype R] [DecidableEq R] [CommRing S] where
  A : (Matrix R R S)ˣ
  B : Matrix R K S

section Grp
variable {R K S : Type} [Fintype R] [DecidableEq R] [CommRing S]
instance : Mul (Aff R K S) := ⟨fun g h => ⟨g.A * h.A, g.A.1 * h.B + g.B⟩⟩
instance : One (Aff R K S) := ⟨⟨1, 0⟩⟩
instance : Inv (Aff R K S) := ⟨fun g => ⟨g.A⁻¹, -((g.A⁻¹).1 * g.B)⟩⟩
@[simp] theorem mul_A (g h : Aff R K S) : (g * h).A = g.A * h.A := rfl
@[simp] theorem mul_B (g h : Aff R K S) : (g * h).B = g.A.1 * h.B + g.B := rfl
@[simp] theorem one_A : (1 : Aff R K S).A = 1 := rfl
@[simp] theorem one_B : (1 : Aff R K S).B = 0 := rfl
@[simp] theorem inv_A (g : Aff R K S) : (g⁻¹).A = g.A⁻¹ := rfl
@[simp] theorem inv_B (g : Aff R K S) : (g⁻¹).B = -((g.A⁻¹).1 * g.B) := rfl
instance : Group (Aff R K S) := Group.ofLeftAxioms
  (fun a b c => Aff.ext (mul_assoc _ _ _) (by simp [Matrix.mul_add, Matrix.mul_assoc, add_assoc]))
  (fun a => Aff.ext (one_mul _) (by simp))
  (fun a => Aff.ext (inv_mul_cancel _) (by simp))
def lin (A : (Matrix R R S)ˣ) : Aff R K S := ⟨A, 0⟩
def tr (B : Matrix R K S) : Aff R K S := ⟨1, B⟩
theorem lin_mul (A A' : (Matrix R R S)ˣ) : (lin (A * A') : Aff R K S) = lin A * lin A' :=
  Aff.ext rfl (by simp [lin])
theorem lin_inv (A : (Matrix R R S)ˣ) : (lin A : Aff R K S)⁻¹ = lin A⁻¹ := Aff.ext rfl (by simp [lin])
theorem tr_add (B B' : Matrix R K S) : tr (B + B') = tr B * tr B' :=
  Aff.ext (by simp [tr]) (by simp [tr, add_comm])
theorem tr_inv (B : Matrix R K S) : (tr B)⁻¹ = tr (-B) := Aff.ext (by simp [tr]) (by simp [tr])
theorem lin_tr (A : (Matrix R R S)ˣ) (B : Matrix R K S) : lin A * tr B = tr (A.1 * B) * lin A :=
  Aff.ext (by simp [tr, lin]) (by simp [tr, lin])
theorem comm_tr (A : (Matrix R R S)ˣ) (B : Matrix R K S) :
    lin A * tr B * (lin A)⁻¹ * (tr B)⁻¹ = tr (A.1 * B - B) := by
  rw [lin_tr, mul_inv_cancel_right, tr_inv, ← tr_add, sub_eq_add_neg]
theorem aff_inj : Function.Injective fun g : Aff R K S => (g.A.1, g.B) := fun _ _ e =>
  Aff.ext (Units.ext (congrArg Prod.fst e)) (congrArg Prod.snd e)
instance [Finite K] [Finite S] : Finite (Aff R K S) := Finite.of_injective _ aff_inj
theorem card_aff [Fintype K] [Fintype S] [Fintype (Aff R K S)] :
    card (Aff R K S) ≤ card S ^ (card R * card R + card K * card R) := by
  classical
  refine (Fintype.card_le_of_injective _ aff_inj).trans_eq ?_
  rw [card_prod, pow_add, pow_mul, pow_mul]
  simp only [← Nat.card_eq_fintype_card]
  rw [← Nat.card_fun, ← Nat.card_fun, ← Nat.card_fun, ← Nat.card_fun]; rfl
variable [Fintype K] {X : Type}
def affinePermOnPairs (ev : X → K → S) : Aff R K S →* Equiv.Perm ((R → S) × X) :=
  letI : MulAction (Aff R K S) ((R → S) × X) :=
    { smul := fun g ω => (g.A.1 *ᵥ ω.1 + g.B *ᵥ ev ω.2, ω.2)
      one_smul := fun ω => Prod.ext (show (1 : Aff R K S).A.1 *ᵥ ω.1 + (1 : Aff R K S).B *ᵥ ev ω.2 = ω.1 by simp) rfl
      mul_smul := fun g h ω => Prod.ext (show (g * h).A.1 *ᵥ ω.1 + (g * h).B *ᵥ ev ω.2 =
        g.A.1 *ᵥ (h.A.1 *ᵥ ω.1 + h.B *ᵥ ev ω.2) + g.B *ᵥ ev ω.2 by
          simp [Matrix.mulVec_add, Matrix.add_mulVec, add_assoc]) rfl }
  MulAction.toPermHom _ _
theorem comap_ker {Γ : Type} (ev : X → K → S) (g : Aff R K S) (f : (R → S) → Γ) :
    Setoid.comap (affinePermOnPairs ev g).symm (Setoid.ker fun ω => f ω.1) =
      Setoid.ker fun ω => f ((g⁻¹).A.1 *ᵥ ω.1 + (g⁻¹).B *ᵥ ev ω.2) := rfl
theorem comap_lin {Γ : Type} (ev : X → K → S) (A : (Matrix R R S)ˣ) (f : (R → S) → Γ) :
    Setoid.comap (affinePermOnPairs ev (lin A)).symm (Setoid.ker fun ω => f ω.1) = Setoid.ker fun ω => f ((A⁻¹).1 *ᵥ ω.1) := by
  rw [comap_ker, lin_inv]; simp [lin]
theorem comap_tr {Γ : Type} (ev : X → K → S) (B : Matrix R K S) (f : (R → S) → Γ) :
    Setoid.comap (affinePermOnPairs ev (tr B)).symm (Setoid.ker fun ω => f ω.1) = Setoid.ker fun ω => f (ω.1 - B *ᵥ ev ω.2) := by
  rw [comap_ker, tr_inv]; simp [tr, sub_eq_add_neg, Matrix.neg_mulVec]
end Grp

section Blocks
variable {Pp S : Type} {W : Pp → Type} [Fintype Pp] [DecidableEq Pp] [∀ p, Fintype (W p)] [∀ p, DecidableEq (W p)]
  [CommRing S]
def inc (S : Type) [CommRing S] (W : Pp → Type) [∀ p, DecidableEq (W p)] (p : Pp) : Matrix (Σ p, W p) (W p) S :=
  fun ρ w => if ρ = ⟨p, w⟩ then 1 else 0
theorem inclusion_transpose_mulVec (p : Pp) (Z : (Σ p, W p) → S) : (inc S W p)ᵀ *ᵥ Z = fun w => Z ⟨p, w⟩ := by
  ext w; simp [inc, mulVec, dotProduct]
omit [Fintype Pp] in
theorem inc_mulVec_same (p : Pp) (v : W p → S) (w : W p) : (inc S W p *ᵥ v) ⟨p, w⟩ = v w := by
  simp [inc, mulVec, dotProduct]
omit [Fintype Pp] in
theorem inc_mulVec_ne {p p' : Pp} (h : p' ≠ p) (v : W p → S) (w : W p') : (inc S W p *ᵥ v) ⟨p', w⟩ = 0 := by
  simp [inc, mulVec, dotProduct, h]
def nil {p p' : Pp} (D : Matrix (W p) (W p') S) : Matrix (Σ p, W p) (Σ p, W p) S := inc S W p * D * (inc S W p')ᵀ
theorem nil_mulVec {p p' : Pp} (D : Matrix (W p) (W p') S) (Z) :
    nil D *ᵥ Z = inc S W p *ᵥ (D *ᵥ fun w => Z ⟨p', w⟩) := by
  rw [nil, ← mulVec_mulVec, ← mulVec_mulVec, inclusion_transpose_mulVec]
theorem ext_mv {a b : Type} [Fintype b] [DecidableEq b] {M M' : Matrix a b S} (h : ∀ v, M *ᵥ v = M' *ᵥ v) : M = M' := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i
theorem nil_nil {p p' : Pp} (h : p' ≠ p) (D D' : Matrix (W p) (W p') S) : nil D * nil D' = 0 := ext_mv fun v => by
  rw [← mulVec_mulVec, nil_mulVec, nil_mulVec]
  simp only [inc_mulVec_ne h]
  simp [show (fun _ : W p' => (0 : S)) = 0 from rfl]
omit [Fintype Pp] in
theorem nil_add {p p' : Pp} (D D' : Matrix (W p) (W p') S) : nil (D + D') = nil D + nil D' := by
  simp [nil, Matrix.mul_add, Matrix.add_mul]
def sh {p p' : Pp} (h : p' ≠ p) (D : Matrix (W p) (W p') S) : (Matrix (Σ p, W p) (Σ p, W p) S)ˣ :=
  ⟨1 + nil D, 1 - nil D, by simp [mul_sub, add_mul, nil_nil h], by simp [sub_mul, mul_add, nil_nil h]⟩
theorem sh_add {p p' : Pp} (h : p' ≠ p) (D D' : Matrix (W p) (W p') S) : sh h (D + D') = sh h D * sh h D' :=
  Units.ext (by simp [sh, mul_add, add_mul, nil_nil h, nil_add, add_assoc])
theorem sh_mulVec {p p' : Pp} (h : p' ≠ p) (D : Matrix (W p) (W p') S) (Z) :
    (sh h D).1 *ᵥ Z = Z + inc S W p *ᵥ (D *ᵥ fun w => Z ⟨p', w⟩) := by
  rw [← nil_mulVec]; simp [sh, add_mulVec]
theorem sh_inv_mulVec {p p' : Pp} (h : p' ≠ p) (D : Matrix (W p) (W p') S) (Z) :
    ((sh h D)⁻¹).1 *ᵥ Z = Z - inc S W p *ᵥ (D *ᵥ fun w => Z ⟨p', w⟩) := by
  rw [← nil_mulVec]
  show (1 - nil D) *ᵥ Z = _
  simp [sub_mulVec]
omit [∀ p, DecidableEq (W p)] in
theorem bd_mulVec (T : ∀ p, Matrix (W p) (W p) S) (Z : (Σ p, W p) → S) (p : Pp) (w : W p) :
    (blockDiagonal' T *ᵥ Z) ⟨p, w⟩ = (T p *ᵥ fun w => Z ⟨p, w⟩) w := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single p (fun q _ hq => by simp [blockDiagonal'_apply_ne _ _ _ hq.symm]) (by simp)]
  simp
theorem bd_inc (T : ∀ p, Matrix (W p) (W p) S) (p : Pp) (v : W p → S) :
    blockDiagonal' T *ᵥ (inc S W p *ᵥ v) = inc S W p *ᵥ (T p *ᵥ v) := by
  ext ⟨q, w⟩
  rw [bd_mulVec]
  by_cases h : q = p
  · subst h; simp only [inc_mulVec_same]
  · simp only [inc_mulVec_ne h]
    simp [mulVec, dotProduct]
theorem bd_sh (T : ∀ p, Matrix (W p) (W p) S) {p p' : Pp} (h : p' ≠ p) {D D' : Matrix (W p) (W p') S}
    (e : T p * D = D' * T p') : blockDiagonal' T * (sh h D).1 = (sh h D').1 * blockDiagonal' T := ext_mv fun v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, sh_mulVec, sh_mulVec, mulVec_add, bd_inc, mulVec_mulVec _ (T p), e,
    ← mulVec_mulVec]
  simp only [bd_mulVec]
end Blocks

section Tens
variable {S : Type} [CommRing S] {n : ℕ}
theorem tens_mul (i : ℕ) (g h : Matrix (Fin n) (Fin n) S) : tens i (g * h) = tens i g * tens i h := by
  ext w w'
  simp only [tens, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]; simp
theorem tens_one (i : ℕ) : tens i (1 : Matrix (Fin n) (Fin n) S) = 1 := by
  ext w w'
  simp [tens, one_apply, Finset.prod_ite_zero, funext_iff]
def tensorLeftMatrix (i : ℕ) (a : Fin n → S) : Matrix (Fin (i + 1) → Fin n) (Fin i → Fin n) S :=
  fun w w' => if Fin.tail w = w' then a (w 0) else 0
theorem tensorLeftMatrix_mulVec (i : ℕ) (a : Fin n → S) (Z w) : (tensorLeftMatrix i a *ᵥ Z) w = a (w 0) * Z (Fin.tail w) := by
  simp [tensorLeftMatrix, mulVec, dotProduct]
theorem tensorLeftMatrix_add (i : ℕ) (a b : Fin n → S) : tensorLeftMatrix i (a + b) = tensorLeftMatrix i a + tensorLeftMatrix i b := by
  ext w w'; rw [Matrix.add_apply]; simp only [tensorLeftMatrix, Pi.add_apply]; split_ifs <;> simp
theorem tensorPower_mul_tensorLeftMatrix (i : ℕ) (g : Matrix (Fin n) (Fin n) S) (a : Fin n → S) :
    tens (i + 1) g * tensorLeftMatrix i a = tensorLeftMatrix i (g *ᵥ a) * tens i g := ext_mv fun v => by
  ext w
  rw [← mulVec_mulVec, ← mulVec_mulVec, tensorLeftMatrix_mulVec]
  change ∑ w', tens (i + 1) g w w' * (tensorLeftMatrix i a *ᵥ v) w' =
    (∑ x, g (w 0) x * a x) * ∑ y, tens i g (Fin.tail w) y * v y
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [tensorLeftMatrix_mulVec, tens, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]
  ring
end Tens
end HeightLimitLattices.Stg
