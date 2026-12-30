import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalLevelHeckeOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} (D : Datum B)

def IsPlaceOutsideP (w : RamanujanSelberg.Pl D.K) : Prop := D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w

theorem liesOver_unique₃ {w : RamanujanSelberg.Pl D.K} {v v' : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) (h' : PlaceLiesAbove w v') : v = v' := by
  obtain ⟨P, -, hPK, hPF⟩ := h
  obtain ⟨P', -, hPK', hyp248⟩ := h'
  apply HeightOneSpectrum.ext
  rw [← hPF, ← hyp248]
  ext x
  let y : 𝓞 D.K := RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom x
  have hy : algebraMap (𝓞 D.K) Zb y = algebraMap (𝓞 D.F) Zb x := RingOfIntegers.ext rfl
  have key : ∀ Q : Ideal Zb, x ∈ Q.under (𝓞 D.F) ↔ y ∈ Q.under (𝓞 D.K) := fun Q => by
    simp only [Ideal.under, Ideal.mem_comap, hy]
  rw [key, key, hPK, hPK']

theorem not_in_P_of_isPlaceOutsideP {w : RamanujanSelberg.Pl D.K} (h1 : IsPlaceOutsideP D w) (h2 : D.LiesAbovePlaceSet₂ D.P w) : False := by
  obtain ⟨v, hv, hov⟩ := h1
  obtain ⟨v', hv', hov'⟩ := h2
  rw [liesOver_unique₃ D hov hov'] at hv
  exact hv.2 hv'

theorem not_in_auxiliary_of_isPlaceOutsideP {w : RamanujanSelberg.Pl D.K} {n : ℕ} (h1 : IsPlaceOutsideP D w) (h2 : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : False := by
  obtain ⟨v, hv, hov⟩ := h1
  obtain ⟨v', hv', hov'⟩ := h2
  rw [liesOver_unique₃ D hov hov'] at hv
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split_ifs at hv' with hn
  · exact hv'
  · obtain ⟨i, rfl⟩ := hv'
    exact D.qS i n hv.1

section ucg
variable {D}
def IsLevelIdealSmall (w : RamanujanSelberg.Pl D.K) (a : w.adicCompletion D.K) : Prop :=
  ∃ x ∈ D.nn, Valued.v a ≤ Valued.v (baseToCompletion (D := D) w (x : D.F))

variable {w : RamanujanSelberg.Pl D.K}

theorem valuationSmall_zero : IsLevelIdealSmall w (0 : w.adicCompletion D.K) := ⟨0, D.nn.zero_mem, by simp⟩

theorem valuationSmall_add {a b : w.adicCompletion D.K} (ha : IsLevelIdealSmall w a) (hb : IsLevelIdealSmall w b) : IsLevelIdealSmall w (a + b) := by
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, hby⟩ := hb
  rcases le_total (Valued.v (baseToCompletion (D := D) w (x : D.F))) (Valued.v (baseToCompletion (D := D) w (y : D.F))) with h | h
  · exact ⟨y, hy, (Valuation.map_add _ _ _).trans (max_le (hax.trans h) hby)⟩
  · exact ⟨x, hx, (Valuation.map_add _ _ _).trans (max_le hax (hby.trans h))⟩

theorem valuationSmall_mul_left {a b : w.adicCompletion D.K} (hb : Valued.v b ≤ 1) (ha : IsLevelIdealSmall w a) : IsLevelIdealSmall w (b * a) := by
  obtain ⟨x, hx, hax⟩ := ha
  exact ⟨x, hx, by rw [map_mul]; exact (mul_le_of_le_one_left' hb).trans hax⟩

theorem valuationSmall_neg {a : w.adicCompletion D.K} (ha : IsLevelIdealSmall w a) : IsLevelIdealSmall w (-a) := by
  obtain ⟨x, hx, hax⟩ := ha
  exact ⟨x, hx, by rw [Valuation.map_neg]; exact hax⟩

theorem valuationSmall_sum {ι : Type} (s : Finset ι) (f : ι → w.adicCompletion D.K) (h : ∀ l ∈ s, IsLevelIdealSmall w (f l)) :
    IsLevelIdealSmall w (∑ l ∈ s, f l) :=
  Finset.sum_induction _ (IsLevelIdealSmall w) (fun _ _ => valuationSmall_add) valuationSmall_zero h

theorem valued_sum_le_one {ι : Type} (s : Finset ι) (f : ι → w.adicCompletion D.K) (h : ∀ l ∈ s, Valued.v (f l) ≤ 1) :
    Valued.v (∑ l ∈ s, f l) ≤ 1 :=
  Finset.sum_induction _ (fun a => Valued.v a ≤ 1)
    (fun _ _ ha hb => (Valuation.map_add _ _ _).trans (max_le ha hb)) (by simp) h

theorem valued_mul_le_one {a b : w.adicCompletion D.K} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem congruenceSubgroup_mul_mem₂ {k k' : GL (Fin D.N) (w.adicCompletion D.K)} (hk : k ∈ Ucg (D := D) w) (hk' : k' ∈ Ucg (D := D) w) :
    k * k' ∈ Ucg (D := D) w := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply]
    exact valued_sum_le_one _ _ fun l _ => valued_mul_le_one (hk.1 i l) (hk'.1 l j)
  · rw [mul_inv_rev, Units.val_mul, Matrix.mul_apply]
    exact valued_sum_le_one _ _ fun l _ => valued_mul_le_one (hk'.2.1 i l) (hk.2.1 l j)
  · have e : (k * k').val i j - (if i = j then 1 else 0) =
        ∑ l, (k.val i l - if i = l then 1 else 0) * k'.val l j + (k'.val i j - if i = j then 1 else 0) := by
      simp only [Units.val_mul, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [e]
    exact valuationSmall_add (valuationSmall_sum _ _ fun l _ => by rw [mul_comm]; exact valuationSmall_mul_left (hk'.1 l j) (hk.2.2 i l)) (hk'.2.2 i j)

theorem congruenceSubgroup_inv_mem₂ {k : GL (Fin D.N) (w.adicCompletion D.K)} (hk : k ∈ Ucg (D := D) w) : k⁻¹ ∈ Ucg (D := D) w := by
  refine ⟨fun i j => hk.2.1 i j, fun i j => by rw [inv_inv]; exact hk.1 i j, fun i j => ?_⟩
  have hm : ∑ l, k⁻¹.val i l * k.val l j = if i = j then 1 else 0 := by
    rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
  have e : k⁻¹.val i j - (if i = j then 1 else 0) = -(∑ l, k⁻¹.val i l * (k.val l j - if l = j then 1 else 0)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, hm]
    ring
  rw [e]
  exact valuationSmall_neg (valuationSmall_sum _ _ fun l _ => valuationSmall_mul_left (hk.2.1 i l) (hk.2.2 l j))

theorem valued_one_matrix_apply_le_one (i j : Fin D.N) : Valued.v ((1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) i j) ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem one_mem_congruenceSubgroup : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ Ucg (D := D) w := by
  refine ⟨fun i j => by rw [Units.val_one]; exact valued_one_matrix_apply_le_one i j, fun i j => by rw [inv_one, Units.val_one]; exact valued_one_matrix_apply_le_one i j,
    fun i j => ?_⟩
  rw [Units.val_one, Matrix.one_apply, sub_self]
  exact valuationSmall_zero

theorem one_mem_integralPoints : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ IntegralGeneralLinear₃ D w :=
  ⟨fun i j => by rw [Units.val_one]; exact valued_one_matrix_apply_le_one i j, fun i j => by rw [inv_one, Units.val_one]; exact valued_one_matrix_apply_le_one i j⟩

theorem one_mem_parahoric₂ (k c : ℕ) : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ BlockCongruenceSubgroup D w k c := by
  refine ⟨one_mem_integralPoints, fun i j hij => ?_⟩
  have hne : i ≠ j := by
    intro h; subst h; split_ifs at hij <;> omega
  rw [Units.val_one, Matrix.one_apply, if_neg hne]
  simp
end ucg

def TameLocalLevelSubgroup : Subgroup (FiniteAdelicGL₁₁ D) where
  carrier := LocalLevelProductSet D
  mul_mem' {a b} ha hb w := ⟨fun hw => by rw [map_mul]; exact congruenceSubgroup_mul_mem₂ ((ha w).1 hw) ((hb w).1 hw),
    fun hw => by rw [map_mul, (ha w).2 hw, (hb w).2 hw, one_mul]⟩
  one_mem' w := ⟨fun _ => by rw [map_one]; exact one_mem_congruenceSubgroup, fun _ => map_one _⟩
  inv_mem' {a} ha w := ⟨fun hw => by rw [map_inv]; exact congruenceSubgroup_inv_mem₂ ((ha w).1 hw),
    fun hw => by rw [map_inv, (ha w).2 hw, inv_one]⟩

theorem mem_tameLocalLevelSubgroup {u : FiniteAdelicGL₁₁ D} : u ∈ TameLocalLevelSubgroup D ↔ u ∈ LocalLevelProductSet D := Iff.rfl

theorem mem_levelSubgroup_of_mem_tameLevelSet {n cc : ℕ} {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LocalLevelProductSet D) : u ∈ LevelSubgroup D n cc := by
  apply Subgroup.subset_closure
  intro w
  refine ⟨fun hw => (hu w).1 hw, fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · rw [(hu w).2 (fun h => not_in_P_of_isPlaceOutsideP D h hw)]; exact one_mem_parahoric₂ _ _
  · rw [(hu w).2 (fun h => not_in_auxiliary_of_isPlaceOutsideP D h hw)]; exact one_mem_parahoric₂ _ _
  · by_cases hc : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w
    · exact ⟨((hu w).1 hc).1, ((hu w).1 hc).2.1⟩
    · rw [(hu w).2 hc]; exact one_mem_integralPoints

theorem localComponent_mem_congruenceSubgroup_outsideP {n cc : ℕ} {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) (w : RamanujanSelberg.Pl D.K) (hw : IsPlaceOutsideP D w) :
    atW D w u ∈ Ucg (D := D) w := by
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact (hx w).1 hw
  | one => rw [map_one]; exact one_mem_congruenceSubgroup
  | mul x y _ _ hx hy => rw [map_mul]; exact congruenceSubgroup_mul_mem₂ hx hy
  | inv x _ hx => rw [map_inv]; exact congruenceSubgroup_inv_mem₂ hx

section mask
abbrev ev (w : RamanujanSelberg.Pl D.K) : FiniteAdeleRing (𝓞 D.K) D.K →+* w.adicCompletion D.K := RestrictedProduct.evalRingHom _ w

theorem localComponent_val_eq_map_eval (w : RamanujanSelberg.Pl D.K) (g : FiniteAdelicGL₁₁ D) : (atW D w g).val = g.val.map (ev D w) := rfl

def idempotentAdele (C : RamanujanSelberg.Pl D.K → Prop) : FiniteAdeleRing (𝓞 D.K) D.K :=
  ⟨fun w => if C w then 1 else 0, Filter.Eventually.of_forall fun w => by
    dsimp only
    split_ifs
    · exact (w.adicCompletionIntegers D.K).one_mem
    · exact (w.adicCompletionIntegers D.K).zero_mem⟩

theorem ev_idempotentAdele (C : RamanujanSelberg.Pl D.K → Prop) (w : RamanujanSelberg.Pl D.K) : ev D w (idempotentAdele D C) = if C w then 1 else 0 := rfl

def matrixRestrictToPlaces (C : RamanujanSelberg.Pl D.K → Prop) (A : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) :
    Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) :=
  idempotentAdele D C • A + (1 - idempotentAdele D C) • (1 : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K))

theorem matrixRestrictToPlaces_map_eval (C : RamanujanSelberg.Pl D.K → Prop) (A : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K))
    (w : RamanujanSelberg.Pl D.K) : (matrixRestrictToPlaces D C A).map (ev D w) = if C w then A.map (ev D w) else 1 := by
  ext i j
  by_cases hC : C w
  · simp only [if_pos hC]
    simp [matrixRestrictToPlaces, ev_idempotentAdele, hC]
  · simp only [if_neg hC]
    simp [matrixRestrictToPlaces, ev_idempotentAdele, hC, Matrix.one_apply, apply_ite (ev D w)]

theorem mat_ext {M M' : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)}
    (h : ∀ w, M.map (ev D w) = M'.map (ev D w)) : M = M' := by
  refine Matrix.ext fun i j => RestrictedProduct.ext _ _ fun w => ?_
  exact congrFun (congrFun (h w) i) j

theorem adelicGroup_eq_of_localComponent_eq {a b : FiniteAdelicGL₁₁ D} (h : ∀ w, atW D w a = atW D w b) : a = b :=
  Units.ext (mat_ext D fun w => by rw [← localComponent_val_eq_map_eval, ← localComponent_val_eq_map_eval, h w])

theorem matrixRestrictToPlaces_mul_inv (C : RamanujanSelberg.Pl D.K → Prop) (u : FiniteAdelicGL₁₁ D) : matrixRestrictToPlaces D C u.val * matrixRestrictToPlaces D C u⁻¹.val = 1 := by
  apply mat_ext
  intro w
  rw [Matrix.map_mul, matrixRestrictToPlaces_map_eval, matrixRestrictToPlaces_map_eval]
  split_ifs
  · rw [← Matrix.map_mul, Units.mul_inv]
  · simp

def adelicRestrictToPlaces (C : RamanujanSelberg.Pl D.K → Prop) (u : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D :=
  ⟨matrixRestrictToPlaces D C u.val, matrixRestrictToPlaces D C u⁻¹.val, matrixRestrictToPlaces_mul_inv D C u, by
    have := matrixRestrictToPlaces_mul_inv D C u⁻¹
    rwa [inv_inv] at this⟩

theorem localComponent_adelicRestrictToPlaces (C : RamanujanSelberg.Pl D.K → Prop) (u : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) :
    atW D w (adelicRestrictToPlaces D C u) = if C w then atW D w u else 1 := by
  split_ifs with hC
  · apply Units.ext
    rw [localComponent_val_eq_map_eval, localComponent_val_eq_map_eval]
    show (matrixRestrictToPlaces D C u.val).map (ev D w) = _
    rw [matrixRestrictToPlaces_map_eval, if_pos hC]
  · apply Units.ext
    rw [localComponent_val_eq_map_eval, Units.val_one]
    show (matrixRestrictToPlaces D C u.val).map (ev D w) = _
    rw [matrixRestrictToPlaces_map_eval, if_neg hC]
end mask

end ArtinGaloisProofs.LocalLevelHeckeOperator
