import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Factorisation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

def dg (ϖ : x.Kˣ) (p : Fin n → Prop) : GL (Fin n) x.K := diagonalGL₂ fun a => if p a then ϖ else 1
def dv (ϖ : x.Kˣ) (p : Fin n → Prop) (a : Fin n) : x.K := if p a then (ϖ : x.K) else 1

def IsBlockPositivePredicate (i : ℕ) (p : Fin n → Prop) : Prop := ∀ a b : Fin n, a.val < i → i ≤ b.val → p b → p a

theorem uniformizerDiagonal_val₂ (ϖ : x.Kˣ) (p : Fin n → Prop) : (dg ϖ p).val = Matrix.diagonal (dv ϖ p) := by
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  simp only [dv]; split_ifs <;> simp

theorem diagonalElement_inv_val (ϖ : x.Kˣ) (p : Fin n → Prop) : ((dg ϖ p)⁻¹).val = Matrix.diagonal fun a => (dv ϖ p a)⁻¹ := by
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  simp only [dv]; split_ifs <;> simp

theorem uniformizerDiagonal_conj_apply (ϖ : x.Kˣ) (p : Fin n → Prop) (M : Matrix (Fin n) (Fin n) x.K) (a b : Fin n) :
    ((dg ϖ p).val * M * ((dg ϖ p)⁻¹).val) a b = dv ϖ p a * M a b * (dv ϖ p b)⁻¹ := by
  rw [uniformizerDiagonal_val₂, diagonalElement_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem inv_dg_mul_mul_dg_apply (ϖ : x.Kˣ) (p : Fin n → Prop) (M : Matrix (Fin n) (Fin n) x.K) (a b : Fin n) :
    (((dg ϖ p)⁻¹).val * M * (dg ϖ p).val) a b = (dv ϖ p a)⁻¹ * M a b * dv ϖ p b := by
  rw [uniformizerDiagonal_val₂, diagonalElement_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem uniformizerDiagonalEntry_ne_zero (ϖ : x.Kˣ) (p : Fin n → Prop) (a : Fin n) : dv ϖ p a ≠ 0 := by
  simp only [dv]; split_ifs <;> simp

theorem isLev_dg (i : ℕ) (ϖ : x.Kˣ) (p : Fin n → Prop) : IsLev i (dg ϖ p) := fun a b h => by
  rw [uniformizerDiagonal_val₂, Matrix.diagonal_apply_ne _ (fun e => by subst e; tauto)]

theorem valuation_dv_le_of_imp {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop} {a b : Fin n} (h : p b → p a) :
    Valued.v (dv ϖ p a) ≤ Valued.v (dv ϖ p b) := by
  simp only [dv]
  split_ifs with ha hb hb <;> simp_all
  exact (v_unif hu).le

theorem v_ratio {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop} {a b : Fin n} (h : p b → p a) :
    Valued.v (dv ϖ p a * (dv ϖ p b)⁻¹) ≤ 1 := by
  rw [map_mul, map_inv₀]
  exact mul_inv_le_one_of_le₀ (valuation_dv_le_of_imp hu h) zero_le

theorem low_conj {i : ℕ} {ε : WithZero (Multiplicative ℤ)} {g L : GL (Fin n) x.K} (hg : g ∈ IntegralLeviSubgroup i)
    (hL : Low i ε L) : Low i ε (g * L * g⁻¹) := by
  obtain ⟨hl, hk⟩ := mem_integralLevi_iff.1 hg
  have c1 := lev_iff.1 hl
  have c2 := c1.units_inv_right
  have c3 : Commute (SecondBlockProjection i) g.val := by
    rw [show SecondBlockProjection i = (1 : Matrix (Fin n) (Fin n) x.K) - FirstBlockProjection i by rw [eq_sub_iff_add_eq, add_comm, firstBlockProjection_add_secondBlockProjection]]
    exact (Commute.one_left _).sub_left c1
  have e : (g * L * g⁻¹).val - 1 = g.val * (L.val - 1) * (g⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  refine ⟨?_, fun a b => ?_⟩
  · rw [e]
    calc SecondBlockProjection i * (g.val * (L.val - 1) * (g⁻¹).val) * FirstBlockProjection i
        = g.val * (SecondBlockProjection i * (L.val - 1) * FirstBlockProjection i) * (g⁻¹).val := by
          simp only [mul_assoc]; rw [← mul_assoc (SecondBlockProjection i), c3.eq, mul_assoc, ← c2.eq]
      _ = _ := by rw [hL.1]
  · rw [e]
    exact (valuation_mul_entry_le (fun a b => (valuation_mul_entry_le hL.2 (mem_integralGL_iff_hasIntegralEntries.1 hk).1 a b).2) (mem_integralGL_iff_hasIntegralEntries.1 hk).2 a b).1

theorem lower_conj_uniformizerDiagonal {i : ℕ} {ε : WithZero (Multiplicative ℤ)} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop}
    (hp : IsBlockPositivePredicate i p) {L : GL (Fin n) x.K} (hL : Low i ε L) : Low i ε ((dg ϖ p)⁻¹ * L * dg ϖ p) := by
  have e : ((dg ϖ p)⁻¹ * L * dg ϖ p).val - 1 = ((dg ϖ p)⁻¹).val * (L.val - 1) * (dg ϖ p).val := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
  refine ⟨?_, fun a b => ?_⟩
  · rw [e]
    refine Matrix.ext fun a b => ?_
    rw [mul_firstBlockProjection_apply, secondBlockProjection_mul_apply, inv_dg_mul_mul_dg_apply]
    split_ifs with hb ha <;> first | rfl | (rw [low_apply hL (by omega)]; simp)
  · rw [e, inv_dg_mul_mul_dg_apply]
    by_cases hab : i ≤ a.val ∧ b.val < i
    · rw [mul_comm, ← mul_assoc, map_mul]
      exact le_trans (mul_le_of_le_one_left' (v_ratio hu (hp b a hab.2 hab.1))) (hL.2 a b)
    · rw [low_apply hL hab]; simp

theorem mem_gen {i : ℕ} {ϖ : x.Kˣ} {g : GL (Fin n) x.K} (h : Low i 1 g) : g ∈ NmO i 0 ϖ := by
  refine Subgroup.subset_closure ⟨fun a b hab hn => ?_, fun a => ?_, fun a b ha hb => ?_⟩
  · have := low_apply h hn
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero] at this
  · have := low_apply h (a := a) (b := a) (by omega)
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at this
  · have := h.2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne (fun e => by subst e; omega), sub_zero] at this
    simpa using this

theorem gen_low {i : ℕ} {ϖ : x.Kˣ} {g : GL (Fin n) x.K}
    (h : (∀ a b : Fin n, a ≠ b → ¬ (i ≤ a.val ∧ b.val < i) → g.val a b = 0) ∧ (∀ a : Fin n, g.val a a = 1) ∧
      ∀ a b : Fin n, i ≤ a.val → b.val < i → Valued.v (g.val a b) ≤ Valued.v ((ϖ : x.K) ^ 0)) : Low i 1 g := by
  have key : ∀ a b : Fin n, ¬ (i ≤ a.val ∧ b.val < i) → (g.val - 1) a b = 0 := fun a b hab => by
    rw [Matrix.sub_apply]
    by_cases e : a = b
    · subst e; rw [h.2.1, Matrix.one_apply_eq, sub_self]
    · rw [h.1 a b e hab, Matrix.one_apply_ne e, sub_self]
  refine ⟨Matrix.ext fun a b => ?_, fun a b => ?_⟩
  · rw [mul_firstBlockProjection_apply, secondBlockProjection_mul_apply]
    split_ifs with hb ha <;> first | rfl | exact (key a b (by omega)).symm
  · by_cases hab : i ≤ a.val ∧ b.val < i
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (fun e => by subst e; omega), sub_zero]
      simpa using h.2.2 a b hab.1 hab.2
    · rw [key a b hab]; simp

theorem integralLowerUnipotent_conj_mem {i : ℕ} {ϖ : x.Kˣ} {g u : GL (Fin n) x.K}
    (hg : ∀ L, Low i 1 L → Low i 1 (g * L * g⁻¹)) (hu : u ∈ NmO i 0 ϖ) : g * u * g⁻¹ ∈ NmO i 0 ϖ := by
  have : NmO (x := x) (n := n) i 0 ϖ ≤ (NmO i 0 ϖ).comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).2 fun L hL => mem_gen (hg L (gen_low hL))
  exact this hu

theorem positive_uniformizerDiagonal {i : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p) : Pos i ϖ (dg ϖ p) := by
  refine ⟨isLev_dg i ϖ p, fun u hu' => ?_, fun u hu' => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_integralUnipotent_iff_exists.1 hu'
    rw [conj_uni (isLev_dg i ϖ p)]
    refine mem_integralUnipotent_iff_exists.2 ⟨_, fun q => ?_, rfl⟩
    rw [cj, uniformizerDiagonal_conj_apply, mul_right_comm, map_mul]
    exact mul_le_one' (v_ratio hu (hp _ _ q.2.1 q.2.2)) (blk_int hw _ _)
  · have := integralLowerUnipotent_conj_mem (g := (dg ϖ p)⁻¹) (fun L hL => by rw [inv_inv]; exact lower_conj_uniformizerDiagonal hu hp hL) hu'
    rwa [inv_inv] at this

theorem positive_integralLevi_mul {i : ℕ} {ϖ : x.Kˣ} {k k' l : GL (Fin n) x.K} (hk : k ∈ IntegralLeviSubgroup i) (hk' : k' ∈ IntegralLeviSubgroup i)
    (h : Pos i ϖ l) : Pos i ϖ (k * l * k') := by
  refine ⟨(TwoBlockLeviSubgroup i).mul_mem ((TwoBlockLeviSubgroup i).mul_mem (mem_integralLevi_iff.1 hk).1 h.1) (mem_integralLevi_iff.1 hk').1, fun u hu => ?_, fun u hu => ?_⟩
  · have := integralUnipotent_conj_mem hk (h.2.1 _ (integralUnipotent_conj_mem hk' hu))
    rw [show k * l * k' * u * (k * l * k')⁻¹ = k * (l * (k' * u * k'⁻¹) * l⁻¹) * k⁻¹ by group]
    exact this
  · rw [show (k * l * k')⁻¹ * u * (k * l * k') = k'⁻¹ * (l⁻¹ * (k⁻¹ * u * k⁻¹⁻¹) * l) * k'⁻¹⁻¹ by group]
    exact integralLowerUnipotent_conj_mem (fun L hL => low_conj (inv_mem hk') hL)
      (h.2.2 _ (integralLowerUnipotent_conj_mem (fun L hL => low_conj (inv_mem hk) hL) hu))

theorem character_secondBlockDet_doubleCoset_mul {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {p : Fin n → Prop}
    (hp : IsBlockPositivePredicate i p) {g h : GL (Fin n) x.K} (hg : g ∈ ParahoricCongruenceSubgroup i c ϖ) (hh : h ∈ ParahoricCongruenceSubgroup i c ϖ) :
    χ (secondBlockDet i (g * dg ϖ p * h)) = χ (secondBlockDet i g) * χ (secondBlockDet i (dg ϖ p)) * χ (secondBlockDet i h) := by
  obtain ⟨u, m, L, hu, hm, hL, rfl⟩ := factor hχ.1 hc hg
  have hL' := lower_conj_uniformizerDiagonal hχ.1 hp hL
  have e1 : RamanujanSelberg.uni u * m * L * dg ϖ p * h = RamanujanSelberg.uni u * (m * (dg ϖ p * (((dg ϖ p)⁻¹ * L * dg ϖ p) * h))) := by group
  rw [e1, secondBlockDet_blockUnipotent_mul, secondBlockDet_levi_mul (mem_integralLevi_iff.1 hm).1, secondBlockDet_levi_mul (isLev_dg i ϖ p), mul_assoc (RamanujanSelberg.uni u), secondBlockDet_blockUnipotent_mul,
    secondBlockDet_levi_mul (mem_integralLevi_iff.1 hm).1, secondBlockDet_of_lower hL, mul_one, map_mul, map_mul, chi_mul hχ hc (mem_parahoricCongruence_of_lower hχ.1 hL') hh,
    secondBlockDet_of_lower hL', map_one, one_mul, mul_assoc]

theorem secondBlockDet_uniformizerDiagonal_ne_zero {i : ℕ} (ϖ : x.Kˣ) (p : Fin n → Prop) : secondBlockDet i (dg ϖ p) ≠ 0 := by
  intro h
  have := secondBlockDet_levi_mul (isLev_dg i ϖ p) (dg ϖ p)⁻¹
  rw [mul_inv_cancel, secondBlockDet_one, h, zero_mul] at this
  exact one_ne_zero this
