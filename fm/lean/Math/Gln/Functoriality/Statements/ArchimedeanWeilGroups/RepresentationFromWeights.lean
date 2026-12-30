import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open NumberField Matrix Complex
open scoped Quaternion
noncomputable section
namespace ArchimedeanWeilGroup.MonomialWeilRep
open ArchimedeanLanglandsParameter (W)
open ArchimedeanWeilGroup.WeilGroupStructure
structure Dat (ι : Type) where
  l : ι → ℤ
  u : ι → ℂ
  s : ι → ℂ
  p : ι → ι
  pp : ∀ i, p (p i) = i
  lp : ∀ i, l (p i) = - l i
  up : ∀ i, u (p i) = u i
  sp : ∀ i, s i * s (p i) = (-1) ^ l i
def zC (x : ℍˣ) : ℂ := ⟨x.val.re, x.val.imI⟩
def zJ (x : ℍˣ) : ℂ := ⟨x.val.imJ, x.val.imK⟩
variable {ι : Type} (D : Dat ι)
open Classical in
def Dat.c (x : ℍˣ) (i : ι) : ℂ :=
  if InC x then AutomorphicRepresentationsGL.chC (D.l i) (D.u i) (zC x) else D.s (D.p i) * AutomorphicRepresentationsGL.chC (D.l i) (D.u i) (zJ x)
open Classical in
def Dat.q (x : ℍˣ) (i : ι) : ι := if InC x then i else D.p i
theorem zC_unitC_eq (z : ℂˣ) : zC (complexUnitToQuat z) = z := by
  apply Complex.ext <;> simp [zC]
theorem zJ_unitC_mul_unitJ (z : ℂˣ) : zJ (complexUnitToQuat z * quatJUnit) = z := by
  apply Complex.ext <;> simp [zJ, quatJUnit]
theorem not_inC_mul_quatJUnit (z : ℂˣ) : ¬ InC (complexUnitToQuat z * quatJUnit) := fun h => not_both h (inJ_complexUnitToQuat_mul_quatJUnit z)
theorem c_C (z : ℂˣ) (i : ι) : D.c (complexUnitToQuat z) i = AutomorphicRepresentationsGL.chC (D.l i) (D.u i) z := by
  rw [Dat.c, if_pos (inC_complexUnitToQuat z), zC_unitC_eq]
theorem c_J (z : ℂˣ) (i : ι) : D.c (complexUnitToQuat z * quatJUnit) i = D.s (D.p i) * AutomorphicRepresentationsGL.chC (D.l i) (D.u i) z := by
  rw [Dat.c, if_neg (not_inC_mul_quatJUnit z), zJ_unitC_mul_unitJ]
theorem q_C (z : ℂˣ) (i : ι) : D.q (complexUnitToQuat z) i = i := by
  rw [Dat.q, if_pos (inC_complexUnitToQuat z)]
theorem q_J (z : ℂˣ) (i : ι) : D.q (complexUnitToQuat z * quatJUnit) i = D.p i := by
  rw [Dat.q, if_neg (not_inC_mul_quatJUnit z)]
theorem complexChar_apply_mul (k : ℤ) (v x y : ℂ) : AutomorphicRepresentationsGL.chC k v (x * y) = AutomorphicRepresentationsGL.chC k v x * AutomorphicRepresentationsGL.chC k v y :=
  map_mul (AutomorphicRepresentationsGL.Loc.complexCharHom k v) x y
theorem complexChar_neg_one₂ (k : ℤ) (v : ℂ) : AutomorphicRepresentationsGL.chC k v (-1) = (-1) ^ k := by
  simp [AutomorphicRepresentationsGL.chC]
theorem complexUnit_mul_complexUnit_mul_j (z w : ℂˣ) : complexUnitToQuat z * (complexUnitToQuat w * quatJUnit) = complexUnitToQuat (z * w) * quatJUnit := by
  rw [map_mul, mul_assoc]
theorem complexUnit_mul_j_mul_complexUnit (z w : ℂˣ) : complexUnitToQuat z * quatJUnit * complexUnitToQuat w = complexUnitToQuat (z * star w) * quatJUnit := by
  rw [map_mul, mul_assoc, j_mul, mul_assoc]
theorem complexUnit_mul_j_mul_complexUnit_mul_j (z w : ℂˣ) : complexUnitToQuat z * quatJUnit * (complexUnitToQuat w * quatJUnit) = complexUnitToQuat (z * star w * (-1)) := by
  rw [← mul_assoc, complexUnit_mul_j_mul_complexUnit, mul_assoc, j_sq, ← map_mul]
theorem coe_star (w : ℂˣ) : ((star w : ℂˣ) : ℂ) = (starRingEnd ℂ) (w : ℂ) := rfl
theorem mul_rule {x y : ℍˣ} (hx : InC x ∨ InJ x) (hy : InC y ∨ InJ y) (i : ι) :
    D.c (x * y) i = D.c x i * D.c y (D.q x i) ∧ D.q (x * y) i = D.q y (D.q x i) := by
  have hx' : ∃ z, x = complexUnitToQuat z ∨ x = complexUnitToQuat z * quatJUnit := by
    rcases hx with h | h
    · obtain ⟨z, e, -⟩ := exists_eq_complexUnitToQuat_of_inC h; exact ⟨z, .inl e⟩
    · obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ h; exact ⟨z, .inr e⟩
  have hy' : ∃ z, y = complexUnitToQuat z ∨ y = complexUnitToQuat z * quatJUnit := by
    rcases hy with h | h
    · obtain ⟨z, e, -⟩ := exists_eq_complexUnitToQuat_of_inC h; exact ⟨z, .inl e⟩
    · obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ h; exact ⟨z, .inr e⟩
  obtain ⟨z, rfl | rfl⟩ := hx' <;> obtain ⟨w, rfl | rfl⟩ := hy'
  · rw [← map_mul, c_C, q_C, q_C, c_C, c_C, q_C]
    exact ⟨by rw [Units.val_mul, complexChar_apply_mul], rfl⟩
  · rw [complexUnit_mul_complexUnit_mul_j, c_J, q_C, q_J, c_C, c_J, q_J]
    exact ⟨by rw [Units.val_mul, complexChar_apply_mul]; ring, rfl⟩
  · rw [complexUnit_mul_j_mul_complexUnit, c_J, q_J, q_C, c_J, c_C, q_J]
    refine ⟨?_, rfl⟩
    rw [Units.val_mul, complexChar_apply_mul, coe_star, AutomorphicRepresentationsGL.Loc.chC_conj _ _ w.ne_zero, D.lp, D.up]
    ring
  · rw [complexUnit_mul_j_mul_complexUnit_mul_j, c_C, q_C, q_J, c_J, c_J, q_J, D.pp]
    refine ⟨?_, rfl⟩
    rw [Units.val_mul, Units.val_mul, complexChar_apply_mul, complexChar_apply_mul, coe_star, AutomorphicRepresentationsGL.Loc.chC_conj _ _ w.ne_zero, D.lp, D.up]
    have := D.sp i
    simp only [Units.val_neg, Units.val_one, complexChar_neg_one₂]
    rw [← this]; ring
def Dat.rep {F : Type} [Field F] (τ : F →+* ℂ) : Representation ℂ (W τ) (ι → ℂ) where
  toFun x :=
    { toFun := fun v i => D.c x.1 i * v (D.q x.1 i)
      map_add' := fun v w => by funext i; simp [mul_add]
      map_smul' := fun a v => by funext i; simp; ring }
  map_one' := by
    ext v i
    have e : ((1 : W τ) : ℍˣ) = complexUnitToQuat 1 := by simp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, c_C, q_C]
    simp [AutomorphicRepresentationsGL.chC]
  map_mul' x y := by
    ext v i
    have h := mul_rule D (cases τ x) (cases τ y) i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Subgroup.coe_mul, h.1, h.2, Module.End.mul_apply]
    ring
theorem rep_apply {F : Type} [Field F] (τ : F →+* ℂ) (x : W τ) (v : ι → ℂ) (i : ι) :
    D.rep τ x v i = D.c x.1 i * v (D.q x.1 i) := rfl
theorem rep_C {F : Type} [Field F] [Fintype ι] [DecidableEq ι] (τ : F →+* ℂ) (x : W τ) (z : ℂ) (h : x.1.val = z) (a : ι) :
    D.rep τ x (Pi.basisFun ℂ ι a) = AutomorphicRepresentationsGL.chC (D.l a) (D.u a) z • Pi.basisFun ℂ ι a := by
  have hC : InC x.1 := (inC_iff_exists_eq_coe _).2 ⟨z, h⟩
  have hz : zC x.1 = z := by
    rw [zC]; apply Complex.ext <;> simp [h]
  funext i
  rw [rep_apply, Dat.c, Dat.q, if_pos hC, if_pos hC, hz]
  by_cases e : i = a
  · subst e; simp
  · simp [Pi.single_apply, e]
theorem rep_j {F : Type} [Field F] [Fintype ι] [DecidableEq ι] (τ : F →+* ℂ) (x : W τ) (h : x.1.val = ⟨0, 0, 1, 0⟩) (a : ι) :
    D.rep τ x (Pi.basisFun ℂ ι a) = D.s a • Pi.basisFun ℂ ι (D.p a) := by
  have e : x.1 = complexUnitToQuat 1 * quatJUnit := by
    ext1; rw [h]; ext <;> simp [quatJUnit]
  funext i
  rw [rep_apply, e, c_J, q_J]
  have c1 : AutomorphicRepresentationsGL.chC (D.l i) (D.u i) ((1 : ℂˣ) : ℂ) = 1 := by simp [AutomorphicRepresentationsGL.chC]
  rw [c1]
  by_cases e : i = D.p a
  · subst e; simp [D.pp]
  · have : D.p i ≠ a := fun h => e (by rw [← h, D.pp])
    simp [Pi.single_apply, e, this]
theorem rep_trace {F : Type} [Field F] [Fintype ι] [DecidableEq ι] (τ : F →+* ℂ) (x : W τ) :
    LinearMap.trace ℂ (ι → ℂ) (D.rep τ x) = ∑ i, if D.q x.1 i = i then D.c x.1 i else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, rep_apply]
  by_cases e : D.q x.1 i = i
  · simp [e]
  · simp [Pi.single_apply, e]
end ArchimedeanWeilGroup.MonomialWeilRep
end
end
section
open NumberField Matrix Complex
open scoped Quaternion
noncomputable section
namespace ArchimedeanWeilGroup.MonomialWeilRepCharacter
open ArchimedeanLanglandsParameter (W)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.MonomialWeilRep SymmetricPowerDeduction
variable {n : ℕ} (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ)
def first (i : Fin n) : Prop := ∃ b, i < b ∧ β.blk b = β.blk i
open Classical in
def pt (i : Fin n) : Fin n := if h : ∃ b, b ≠ i ∧ β.blk b = β.blk i then h.choose else i
open Classical in
def lw (i : Fin n) : ℤ := match a (β.blk i) with
  | (.inl _, _) => 0
  | (.inr c, _) => if first β i then ((c.1 : ℕ) : ℤ) else -((c.1 : ℕ) : ℤ)
def uw (i : Fin n) : ℂ := match a (β.blk i) with
  | (.inl c, x) => (x : ℂ) + c.2 * I
  | (.inr c, x) => (x : ℂ) + c.2 * I
open Classical in
def ew (i : Fin n) : ℕ := match a (β.blk i) with
  | (.inl c, _) => c.1.toNat
  | (.inr c, _) => if first β i then (c.1 : ℕ) + 1 + ε (β.blk i) else ε (β.blk i)
open Classical in
def monomialSign (i : Fin n) : ℂ := match a (β.blk i) with
  | (.inl c, _) => (-1) ^ c.1.toNat
  | (.inr c, _) => if first β i then 1 else (-1) ^ (c.1 : ℕ)
variable {β a}
theorem shape (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (b : Fin β.r) :
    (∃ c x i, a b = (.inl c, x) ∧ ∀ t, β.blk t = b ↔ t = i) ∨
    ∃ c x i i', a b = (.inr c, x) ∧ i < i' ∧ i'.val = i.val + 1 ∧ ∀ t, β.blk t = b ↔ t = i ∨ t = i' := by
  have h : (Finset.univ.filter fun i => β.blk i = b).card = (a b).1.dim := by
    rw [← hc b, Fintype.card_subtype]
  rcases hab : a b with ⟨c | c, x⟩
  · rw [hab] at h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
    exact .inl ⟨c, x, i, rfl, fun t => by simpa using Finset.ext_iff.1 hi t⟩
  · rw [hab] at h
    obtain ⟨i, i', ne, hi⟩ := Finset.card_eq_two.1 h
    have mem : ∀ t, β.blk t = b ↔ t = i ∨ t = i' := fun t => by simpa using Finset.ext_iff.1 hi t
    wlog lt : i < i' generalizing i i'
    · exact this i' i ne.symm (by rw [hi, Finset.pair_comm]) (fun t => (mem t).trans or_comm)
        (lt_of_le_of_ne (not_lt.1 lt) ne.symm)
    refine .inr ⟨c, x, i, i', rfl, lt, ?_, mem⟩
    by_contra hne
    have l1 : i.val < i'.val := lt
    have hm : i.val + 1 < n := by have := i'.2; omega
    have m1 : i < (⟨i.val + 1, hm⟩ : Fin n) := Fin.lt_def.2 (by simp)
    have m2 : (⟨i.val + 1, hm⟩ : Fin n) < i' := Fin.lt_def.2 (by simp; omega)
    have b1 := (mem i).2 (.inl rfl)
    have b2 := (mem i').2 (.inr rfl)
    have : β.blk ⟨i.val + 1, hm⟩ = b := le_antisymm (b2 ▸ β.mono m2.le) (b1 ▸ β.mono m1.le)
    rcases (mem _).1 this with e | e
    · have := congrArg Fin.val e; simp at this
    · exact hne (congrArg Fin.val e).symm
theorem sing {b : Fin β.r} {c x} {i : Fin n} (hb : a b = (.inl c, x)) (hi : ∀ t, β.blk t = b ↔ t = i) :
    pt β i = i ∧ lw β a i = 0 ∧ uw β a i = (x : ℂ) + c.2 * I ∧ ew β a ε i = c.1.toNat ∧ monomialSign β a i = (-1) ^ c.1.toNat := by
  have ib : β.blk i = b := (hi i).2 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pt, dif_neg]
    rintro ⟨t, ne, e⟩
    exact ne ((hi t).1 (e.trans ib))
  · rw [lw, ib, hb]
  · rw [uw, ib, hb]
  · rw [ew, ib, hb]
  · rw [monomialSign, ib, hb]
def IsTwoBlockDatum (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) (b : Fin β.r) (i j : Fin n) (c : ℕ+ × ℝ) (x : ℝ) : Prop :=
  pt β i = j ∧ pt β j = i ∧ lw β a i = ((c.1 : ℕ) : ℤ) ∧ lw β a j = -((c.1 : ℕ) : ℤ) ∧
  uw β a i = (x : ℂ) + c.2 * I ∧ uw β a j = (x : ℂ) + c.2 * I ∧ monomialSign β a i = 1 ∧ monomialSign β a j = (-1) ^ (c.1 : ℕ) ∧
  ew β a ε i = (c.1 : ℕ) + 1 + ε b ∧ ew β a ε j = ε b ∧ first β i ∧ ¬ first β j
theorem pair {b : Fin β.r} {c x} {i i' : Fin n} (hb : a b = (.inr c, x)) (lt : i < i')
    (hi : ∀ t, β.blk t = b ↔ t = i ∨ t = i') : IsTwoBlockDatum β a ε b i i' c x := by
  have b1 := (hi i).2 (.inl rfl)
  have b2 := (hi i').2 (.inr rfl)
  have f1 : first β i := ⟨i', lt, b2.trans b1.symm⟩
  have f2 : ¬ first β i' := by
    rintro ⟨t, ht, e⟩
    rcases (hi t).1 (e.trans b2) with e | e
    · exact absurd (lt.trans ht) (by rw [e]; exact lt_irrefl _)
    · exact absurd ht (by rw [e]; exact lt_irrefl _)
  have p1 : pt β i = i' := by
    have h : ∃ t, t ≠ i ∧ β.blk t = β.blk i := ⟨i', lt.ne', b2.trans b1.symm⟩
    rw [pt, dif_pos h]
    exact ((hi _).1 (h.choose_spec.2.trans b1)).resolve_left h.choose_spec.1
  have p2 : pt β i' = i := by
    have h : ∃ t, t ≠ i' ∧ β.blk t = β.blk i' := ⟨i, lt.ne, b1.trans b2.symm⟩
    rw [pt, dif_pos h]
    exact ((hi _).1 (h.choose_spec.2.trans b2)).resolve_right h.choose_spec.1
  refine ⟨p1, p2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, f1, f2⟩
  · rw [lw, b1, hb]; simp only; rw [if_pos f1]
  · rw [lw, b2, hb]; simp only; rw [if_neg f2]
  · rw [uw, b1, hb]
  · rw [uw, b2, hb]
  · rw [monomialSign, b1, hb]; simp only; rw [if_pos f1]
  · rw [monomialSign, b2, hb]; simp only; rw [if_neg f2]
  · rw [ew, b1, hb]; simp only; rw [if_pos f1]
  · rw [ew, b2, hb]; simp only; rw [if_neg f2]
theorem idx (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (i : Fin n) :
    (∃ c x, a (β.blk i) = (.inl c, x) ∧ pt β i = i ∧ lw β a i = 0 ∧ uw β a i = (x : ℂ) + c.2 * I ∧
      ew β a ε i = c.1.toNat ∧ monomialSign β a i = (-1) ^ c.1.toNat) ∨
    (∃ c x j, a (β.blk i) = (.inr c, x) ∧ i < j ∧ j.val = i.val + 1 ∧ β.blk j = β.blk i ∧ IsTwoBlockDatum β a ε (β.blk i) i j c x) ∨
    ∃ c x j, a (β.blk i) = (.inr c, x) ∧ j < i ∧ i.val = j.val + 1 ∧ β.blk j = β.blk i ∧ IsTwoBlockDatum β a ε (β.blk i) j i c x := by
  rcases shape hc (β.blk i) with ⟨c, x, j, hb, hj⟩ | ⟨c, x, j, j', hb, lt, v, hj⟩
  · obtain rfl := (hj i).1 rfl
    exact .inl ⟨c, x, hb, sing ε hb hj⟩
  · rcases (hj i).1 rfl with rfl | rfl
    · exact .inr (.inl ⟨c, x, j', hb, lt, v, ((hj j').2 (.inr rfl)), pair ε hb lt hj⟩)
    · exact .inr (.inr ⟨c, x, j, hb, lt, v, ((hj j).2 (.inl rfl)), pair ε hb lt hj⟩)
theorem neg_one_zpow_neg_natCast (m : ℕ) : (-1 : ℂ) ^ (-(m : ℤ)) = (-1) ^ m := by
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]; norm_num
def dat (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim) : Dat (Fin n) where
  l := lw β a
  u := uw β a
  s := monomialSign β a
  p := pt β
  pp i := by
    rcases idx 0 hc i with ⟨c, x, -, h, -⟩ | ⟨c, x, j, -, -, -, -, h⟩ | ⟨c, x, j, -, -, -, -, h⟩
    · rw [h, h]
    · rw [h.1, h.2.1]
    · rw [h.2.1, h.1]
  lp i := by
    rcases idx 0 hc i with ⟨c, x, -, h, h2, -⟩ | ⟨c, x, j, -, -, -, -, h⟩ | ⟨c, x, j, -, -, -, -, h⟩
    · rw [h, h2]; rfl
    · rw [h.1, h.2.2.1, h.2.2.2.1]
    · rw [h.2.1, h.2.2.1, h.2.2.2.1, neg_neg]
  up i := by
    rcases idx 0 hc i with ⟨c, x, -, h, -⟩ | ⟨c, x, j, -, -, -, -, h⟩ | ⟨c, x, j, -, -, -, -, h⟩
    · rw [h]
    · rw [h.1, h.2.2.2.2.1, h.2.2.2.2.2.1]
    · rw [h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]
  sp i := by
    rcases idx 0 hc i with ⟨c, x, -, h, h2, -, -, h5⟩ | ⟨c, x, j, -, -, -, -, h⟩ | ⟨c, x, j, -, -, -, -, h⟩
    · rw [h, h2, h5, ← mul_pow]; simp
    · obtain ⟨h1, -, h3, -, -, -, h7, h8, -⟩ := h
      rw [h1, h3, h7, h8, one_mul, zpow_natCast]
    · obtain ⟨-, h1, -, h3, -, -, h7, h8, -⟩ := h
      rw [h1, h3, h7, h8, mul_one, neg_one_zpow_neg_natCast]
theorem sum_blk (g : Fin n → ℂ) : ∑ i, g i = ∑ b, ∑ i with β.blk i = b, g i :=
  (Finset.sum_fiberwise _ _ _).symm
theorem filter_block_eq_singleton {b : Fin β.r} {i : Fin n} (hi : ∀ t, β.blk t = b ↔ t = i) :
    (Finset.univ.filter fun t => β.blk t = b) = {i} := by
  ext t; simp [hi]
theorem filter_block_eq_pair {b : Fin β.r} {i i' : Fin n} (hi : ∀ t, β.blk t = b ↔ t = i ∨ t = i') :
    (Finset.univ.filter fun t => β.blk t = b) = {i, i'} := by
  ext t; simp [hi]
theorem tr_C (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (G : ℤ × ℂ → ℂ) :
    ((AutomorphicRepresentationsGL.restrictRealParameterToComplex (Finset.univ.val.map a)).map G).sum = ∑ i, G (lw β a i, uw β a i) := by
  rw [sum_blk (β := β)]
  simp only [AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases shape hc b with ⟨c, x, i, hb, hi⟩ | ⟨c, x, i, i', hb, lt, -, hi⟩
  · obtain ⟨-, h2, h3, -⟩ := sing 0 hb hi
    rw [filter_block_eq_singleton hi, Finset.sum_singleton, h2, h3]
    simp [hb]
  · obtain ⟨-, -, h3, h4, h5, h6, -⟩ := pair 0 hb lt hi
    rw [filter_block_eq_pair hi, Finset.sum_pair lt.ne, h3, h4, h5, h6]
    simp [hb]
theorem tr_J (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (z : ℂ) :
    ∑ i, (if pt β i = i then monomialSign β a (pt β i) * AutomorphicRepresentationsGL.chC (lw β a i) (uw β a i) z else 0) =
    ((Finset.univ.val.map a).map fun a => Sum.elim (fun c : Bool × ℝ => (-1 : ℂ) ^ c.1.toNat * (‖z‖ : ℂ) ^ (2 * (a.2 + c.2 * I))) (fun _ => 0) a.1).sum := by
  rw [sum_blk (β := β)]
  simp only [Multiset.map_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases shape hc b with ⟨c, x, i, hb, hi⟩ | ⟨c, x, i, i', hb, lt, -, hi⟩
  · obtain ⟨h1, h2, h3, -, h5⟩ := sing 0 hb hi
    rw [filter_block_eq_singleton hi, Finset.sum_singleton, if_pos h1, h1, h2, h3, h5]
    simp [hb, AutomorphicRepresentationsGL.chC]
  · obtain ⟨h1, h2, -⟩ := pair 0 hb lt hi
    rw [filter_block_eq_pair hi, Finset.sum_pair lt.ne, if_neg (by rw [h1]; exact lt.ne'), if_neg (by rw [h2]; exact lt.ne)]
    simp [hb]
theorem re_uw_eq_snd (i : Fin n) : (uw β a i).re = (a (β.blk i)).2 := by
  rw [uw]
  rcases a (β.blk i) with ⟨c | c, x⟩ <;> simp
theorem realChar_eq_realInducingCharacter (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    (fun i => ArchimedeanLanglandsParameter.realQuasiCharacter (ew β a ε i) (uw β a i + (lw β a i : ℂ) / 2)) = AutomorphicRepresentationsGL.realInducingCharacter β a ε := by
  funext i
  rcases idx ε hc i with ⟨c, x, hb, -, h2, h3, h4, -⟩ | ⟨c, x, j, hb, lt, -, e, h⟩ | ⟨c, x, j, hb, lt, -, e, h⟩
  · rw [h2, h3, h4, AutomorphicRepresentationsGL.realInducingCharacter, hb]
    simp only
    simp; rfl
  · obtain ⟨-, -, h3, -, h5, -, -, -, h9, -, -⟩ := h
    rw [h3, h5, h9, AutomorphicRepresentationsGL.realInducingCharacter, hb]
    simp only
    rw [if_pos ⟨j, lt, e⟩]
    simp; rfl
  · obtain ⟨-, -, -, h3, -, h5, -, -, -, h9, -, f⟩ := h
    rw [h3, h5, h9, AutomorphicRepresentationsGL.realInducingCharacter, hb]
    simp only
    rw [if_neg (show ¬ ∃ b, i < b ∧ β.blk b = β.blk i from f)]
    simp [sub_eq_add_neg, neg_div]; rfl
end ArchimedeanWeilGroup.MonomialWeilRepCharacter
end
end
section
open NumberField Matrix Complex
open scoped Quaternion
noncomputable section
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.MonomialWeilRep ArchimedeanWeilGroup.MonomialWeilRepCharacter SymmetricPowerDeduction
theorem w3b (h : ArchimedeanWeilGroup.L1) : ArchimedeanWeilGroup.W3b := by
  intro F _ τ hτ n β a ε hc ha
  refine ⟨(dat hc).rep τ, ⟨⟨Fin n, inferInstance, Pi.basisFun ℂ _, (dat hc).l, (dat hc).u, fun x z i e => rep_C _ τ x z e i⟩, fun x => ?_⟩, fun R hR => ?_⟩
  · rw [rep_trace]
    by_cases hC : InC x.1
    · rw [trR, if_pos hC, trC, tr_C hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Dat.q, Dat.c, if_pos hC, if_true]
      rfl
    · obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ ((cases τ x).resolve_left hC)
      have nz : ‖x.1.val‖ = ‖(z : ℂ)‖ := by rw [e, Units.val_mul, norm_mul, norm_complexUnitToQuat, norm_j, mul_one]
      rw [trR, if_neg hC, nz, ← tr_J hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e, q_J, c_J]
      rfl
  · have kp : ∀ c : ℕ+ × ℝ, (0 : ℤ) < ((c.1 : ℕ) : ℤ) := fun c => by exact_mod_cast c.1.pos
    refine ⟨Pi.basisFun ℂ _, (dat hc).l, (dat hc).u, ew β a ε, ⟨quatJUnit, j_mem τ hτ⟩, rfl,
      ⟨fun x z i e => rep_C _ τ x z e i, ?_⟩, fun i => ?_, ?_⟩
    · intro i j hij
      show (uw β a j).re ≤ (uw β a i).re
      rw [re_uw_eq_snd, re_uw_eq_snd]
      exact ha (β.mono hij)
    · have rj := rep_j (dat hc) τ ⟨quatJUnit, j_mem τ hτ⟩ rfl i
      have rj' : (dat hc).rep τ ⟨quatJUnit, j_mem τ hτ⟩ (Pi.basisFun ℂ _ i) = monomialSign β a i • Pi.basisFun ℂ _ (pt β i) := rj
      show (lw β a i = 0 → _) ∧ (0 < lw β a i → _) ∧ (lw β a i < 0 → _)
      rcases idx ε hc i with ⟨c, x, hb, h1, h2, h3, h4, h5⟩ | ⟨c, x, j, hb, lt, v, e, h⟩ | ⟨c, x, j, hb, lt, v, e, h⟩
      · refine ⟨fun _ => ?_, fun p => absurd p (by rw [h2]; exact lt_irrefl _), fun p => absurd p (by rw [h2]; exact lt_irrefl _)⟩
        rw [rj', h1, h5, h4]
      · obtain ⟨p1, -, l1, -, -, -, s1, -, e1, e2, -⟩ := h
        refine ⟨fun p => absurd p (by rw [l1]; exact (kp c).ne'), fun _ => ⟨j, v, ?_, ?_⟩, fun p => absurd p (by rw [l1]; exact not_lt.2 (kp c).le)⟩
        · rw [rj', p1, s1, one_smul]
        · change Odd (((ew β a ε i : ℕ) : ℤ) + ((ew β a ε j : ℕ) : ℤ) + lw β a i)
          rw [e1, e2, l1]
          exact ⟨((c.1 : ℕ) : ℤ) + ε (β.blk i), by push_cast; ring⟩
      · obtain ⟨-, -, l1, l2, -⟩ := h
        refine ⟨fun p => absurd p (by rw [l2]; simp), fun p => absurd p (by rw [l2]; simp), fun _ => ⟨j, v, ?_⟩⟩
        show 0 < lw β a j
        rw [l1]; exact kp c
    · have hχ : (fun i => ArchimedeanLanglandsParameter.realQuasiCharacter (ew β a ε i) ((dat hc).u i + ((dat hc).l i : ℂ) / 2)) = AutomorphicRepresentationsGL.realInducingCharacter β a ε := realChar_eq_realInducingCharacter ε hc
      convert hR using 1
      rw [h.2.1 n β a ε]
      ext f
      rw [realStandardModuleGenerators, Set.mem_ofPred, Set.mem_ofPred, hχ, (h.1 ℝ n _).1]
      refine and_congr_right fun _ => ⟨fun hd i j c x hij e hb r hr m g hm => ?_, fun hd i j v pos => ?_⟩
      · rcases shape hc (β.blk i) with ⟨c', x', t, hb', hi⟩ | ⟨c', x', t, t', hb', lt, v, hi⟩
        · rw [hb] at hb'; simp at hb'
        · rw [hb] at hb'
          obtain ⟨rfl, rfl⟩ : c = c' ∧ x = x' := by simpa using hb'
          have ij : i = t ∧ j = t' := by
            rcases (hi i).1 rfl with rfl | rfl <;> rcases (hi j).1 e.symm with rfl | rfl
            · exact absurd hij (lt_irrefl _)
            · exact ⟨rfl, rfl⟩
            · exact absurd (hij.trans lt) (lt_irrefl _)
            · exact absurd hij (lt_irrefl _)
          obtain ⟨rfl, rfl⟩ := ij
          obtain ⟨-, -, l1, -⟩ := pair ε hb lt hi
          have hdisc := hd i j v (by show 0 < lw β a i; rw [l1]; exact kp c)
          exact (h.2.2 n i j _ f lt.ne).1 hdisc r hr m g (by show |m| ≤ lw β a i; rw [l1]; exact hm)
      · change 0 < lw β a i at pos
        change ArchimedeanLanglandsParameter.DiscreteSeriesBlockCondition i j (lw β a i) f
        rcases idx ε hc i with ⟨c, x, hb, h1, h2, -⟩ | ⟨c, x, j', hb, lt, v', e, hh⟩ | ⟨c, x, j', hb, lt, v', e, hh⟩
        · rw [h2] at pos; exact absurd pos (lt_irrefl _)
        · obtain rfl : j = j' := Fin.ext (v.trans v'.symm)
          obtain ⟨-, -, l1, -⟩ := hh
          rw [l1]
          exact (h.2.2 n i j _ f lt.ne).2 fun r hr m g hm => hd i j c x lt e.symm hb r hr m g hm
        · obtain ⟨-, -, -, l2, -⟩ := hh
          rw [l2] at pos
          exact absurd pos (not_lt.2 (by simp))
end ArchimedeanWeilGroup
end
end
