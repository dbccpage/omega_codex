import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.IwasawaTailSums
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RankinSelbergTheory (G)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG AdelicMaximalCompact₂ ideleToAdele φK)
open UnitaryWhittaker (ht)
section alg
variable {r : ℕ} {m : Fin r → ℕ}
abbrev LowerBlockIndex (m : Fin r → ℕ) (i : Fin r) := Σ l : {l : Fin r // i < l}, Fin (m l.1)
def bCard (m : Fin r → ℕ) (i : Fin r) : ℕ := Fintype.card (LowerBlockIndex m i)
def bEquiv (m : Fin r → ℕ) (i : Fin r) : LowerBlockIndex m i ≃ Fin (bCard m i) := Fintype.equivFin _
def bIn {i : Fin r} (x : LowerBlockIndex m i) : Fin (∑ l, m l) := finSigmaFinEquiv ⟨x.1.1, x.2⟩
def bEmb (m : Fin r → ℕ) (i : Fin r) (a : Fin (bCard m i)) : Fin (∑ l, m l) := bIn ((bEquiv m i).symm a)
theorem blk_bIn {i : Fin r} (x : LowerBlockIndex m i) : (finSigmaFinEquiv.symm (bIn x)).1 = x.1.1 := by simp [bIn]
theorem bIn_inj {i : Fin r} : Function.Injective (bIn : LowerBlockIndex m i → _) := by
  rintro ⟨⟨l, hl⟩, a⟩ ⟨⟨l', hl'⟩, b⟩ h
  have h' := finSigmaFinEquiv.injective h
  simp only [Sigma.mk.injEq] at h'
  obtain ⟨rfl, h2⟩ := h'
  obtain rfl := eq_of_heq h2
  rfl
theorem bEmb_inj (i : Fin r) : Function.Injective (bEmb m i) := fun a b h =>
  (bEquiv m i).symm.injective (bIn_inj h)
theorem bCard_le (i : Fin r) : bCard m i ≤ ∑ l, m l := by
  simpa using Fintype.card_le_of_injective _ (bEmb_inj (m := m) i)
theorem bEmb_range {i : Fin r} {x : Fin (∑ l, m l)} (h : i < (finSigmaFinEquiv.symm x).1) :
    ∃ a, bEmb m i a = x :=
  ⟨bEquiv m i ⟨⟨_, h⟩, (finSigmaFinEquiv.symm x).2⟩, by rw [bEmb, Equiv.symm_apply_apply]; simp [bIn]⟩
theorem blk_bEmb (i : Fin r) (a : Fin (bCard m i)) : i < (finSigmaFinEquiv.symm (bEmb m i a)).1 := by
  rw [bEmb, blk_bIn]
  exact ((bEquiv m i).symm a).1.2
variable {A : Type} [CommRing A] {p : GL (Fin (∑ l, m l)) A} {y : ∀ l, GL (Fin (m l)) A}
theorem det_bot (h : HasLeviBlocks p y) (i : Fin r) :
    (p.val.submatrix (bEmb m i) (bEmb m i)).det = ∏ l with i < l, (y l).val.det := by
  have e1 : p.val.submatrix (bEmb m i) (bEmb m i) =
      (p.val.submatrix (bIn (i := i)) bIn).submatrix (bEquiv m i).symm (bEquiv m i).symm := rfl
  rw [e1, det_submatrix_equiv_self]
  have bt : (p.val.submatrix (bIn (i := i)) bIn).BlockTriangular (fun x : LowerBlockIndex m i => x.1) := by
    intro x x' hlt
    refine h.1 ?_
    show (finSigmaFinEquiv.symm (bIn x')).1 < (finSigmaFinEquiv.symm (bIn x)).1
    rw [blk_bIn, blk_bIn]
    exact hlt
  rw [bt.det_fintype, Finset.prod_subtype (Finset.univ.filter fun l => i < l) (p := fun l => i < l) (by simp)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype k).symm]
  congr 1
  ext a b
  exact h.2 k.1 a b
theorem sub_mul {κ : Type} (h : HasLeviBlocks p y) (i : Fin r) (M : Matrix (Fin (∑ l, m l)) κ A) {j : ℕ} (f : Fin j → κ) :
    (p.val * M).submatrix (bEmb m i) f = p.val.submatrix (bEmb m i) (bEmb m i) * M.submatrix (bEmb m i) f := by
  ext a c
  rw [submatrix_apply, mul_apply, mul_apply]
  refine (Fintype.sum_of_injective (bEmb m i) (bEmb_inj i) _ _ (fun x hx => ?_) (fun _ => rfl)).symm
  have hle : (finSigmaFinEquiv.symm x).1 ≤ i := by
    by_contra hc
    obtain ⟨a', ha'⟩ := bEmb_range (not_le.1 hc)
    exact hx ⟨a', ha'⟩
  rw [h.1 (lt_of_le_of_lt hle (blk_bEmb i a)), zero_mul]
end alg
section ana
variable {K : Type} [Field K] [NumberField K]
theorem log_minor (n : ℕ) : ∃ a e : ℝ, 0 ≤ a ∧ 0 ≤ e ∧ ∀ (M : GL (Fin n) (AdeleRingProduct K)) {j : ℕ}, j ≤ n → ∀ (u v : Fin j → Fin n)
    (z : IdeleGroup₃ K), ideleToAdele z = (M.val.submatrix u v).det → Real.log (abI z) ≤ a + e * Real.log (ht M) := by
  set c := Fintype.card (RP K) + 2 * Fintype.card (CP K) with hc
  have m1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨c * Real.log n.factorial, ((n * c + n : ℕ) : ℝ), by have := Real.log_nonneg m1; positivity, by positivity, ?_⟩
  intro M j hj u v z hz
  have hb := UnitaryWhittaker.B1.minor_bd M hj u v z hz
  have h1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht M
  have a1 := Real.log_le_log (ideleNorm_pos₂ z) hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at a1
  exact a1
variable {r : ℕ} {m : Fin r → ℕ}
theorem det_levi {p : G K (∑ l, m l)} {y : ∀ l, G K (m l)} (h : HasLeviBlocks (jG p) fun l => jG (y l)) (i : Fin r) :
    ((jG p).val.submatrix (bEmb m i) (bEmb m i)).det = ideleToAdele (∏ l with i < l, adelicDet (y l)) := by
  rw [det_bot h, map_prod]
  exact Finset.prod_congr rfl fun l _ => LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA _
theorem log_prod (s : Finset (Fin r)) (y : ∀ l, G K (m l)) :
    Real.log (abI (∏ l ∈ s, adelicDet (y l))) = ∑ l ∈ s, LogAbsDet (y l) :=
  UnitaryWhittaker.B1.log_ideleNorm_prod s _
theorem tail_move (Ck : ℝ) (c1 : 1 ≤ Ck) (hK : ∀ k ∈ StandardMaximalCompactAdelic K (∑ l, m l), ht (jG k) ≤ Ck ∧ ht (jG k)⁻¹ ≤ Ck)
    (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hm : ∀ (M : GL (Fin (∑ l, m l)) (AdeleRingProduct K)) {j : ℕ}, j ≤ ∑ l, m l → ∀ (u v : Fin j → Fin (∑ l, m l)) (z : IdeleGroup₃ K),
      ideleToAdele z = (M.val.submatrix u v).det → Real.log (abI z) ≤ a + e * Real.log (ht M))
    {p p' : G K (∑ l, m l)} {k k' g x : G K (∑ l, m l)} {y y' : ∀ l, G K (m l)}
    (hk : k ∈ StandardMaximalCompactAdelic K _) (hk' : k' ∈ StandardMaximalCompactAdelic K _) (hg : g = p' * k') (hgx : g * x = p * k)
    (hL : HasLeviBlocks (jG (p⁻¹ * p')) fun l => jG ((y⁻¹ * y') l)) (i : Fin r) :
    ∑ l with i < l, LogAbsDet ((y⁻¹ * y') l) ≤ a + e * (2 * Real.log Ck + Real.log (Hgt x)) := by
  have hb : p⁻¹ * p' = k * x⁻¹ * k'⁻¹ := by
    have e1 : p = g * x * k⁻¹ := by rw [hgx, mul_inv_cancel_right]
    have e2 : p' = g * k'⁻¹ := by rw [hg, mul_inv_cancel_right]
    rw [e1, e2]
    group
  have hz := det_levi hL i
  have h1 := hm _ (bCard_le i) _ _ _ hz.symm
  rw [log_prod] at h1
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ he))
  have hj : jG (p⁻¹ * p') = jG k * (jG x)⁻¹ * (jG k')⁻¹ := by rw [hb, map_mul, map_mul, map_inv, map_inv]
  rw [hj]
  have b1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG x)⁻¹
  have b2 : ht (jG k * (jG x)⁻¹ * (jG k')⁻¹) ≤ Ck * ht (jG x)⁻¹ * Ck :=
    (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul _ _).trans (mul_le_mul ((UnitaryWhittaker.AdelicUnitaryHeight.ht_mul _ _).trans (mul_le_mul_of_nonneg_right (hK k hk).1 (by linarith)))
      (hK k' hk').2 (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG k')⁻¹]) (by positivity))
  have b3 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG k * (jG x)⁻¹ * (jG k')⁻¹)
  have b4 := Real.log_le_log (by linarith) b2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at b4
  have b5 := UnitaryWhittaker.B1.log_ht_inv_le (jG x)
  have : Hgt x = UnitaryWhittaker.B1.Hh (jG x) := rfl
  rw [this]
  linarith
theorem tail_rat (Ck : ℝ) (c1 : 1 ≤ Ck) (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hm : ∀ (M : GL (Fin (∑ l, m l)) (AdeleRingProduct K)) {j : ℕ}, j ≤ ∑ l, m l → ∀ (u v : Fin j → Fin (∑ l, m l)) (z : IdeleGroup₃ K),
      ideleToAdele z = (M.val.submatrix u v).det → Real.log (abI z) ≤ a + e * Real.log (ht M))
    {p k : G K (∑ l, m l)} {y : ∀ l, G K (m l)} (hkC : ht (jG k) ≤ Ck)
    (hL : HasLeviBlocks (jG p) fun l => jG (y l)) (γ : GL (Fin (∑ l, m l)) K) (hγ : rationalToAdelicGL₄ K _ γ = p * k) (i : Fin r) :
    -(a + e * Real.log Ck) ≤ ∑ l with i < l, LogAbsDet (y l) := by
  obtain ⟨f, hf⟩ := UnitaryWhittaker.B1.exists_minor (bEmb m i) (bEmb_inj i) γ
  set q := (γ.val.submatrix (bEmb m i) f).det with hq
  have hφ : (GeneralLinearGroup.map (φK K) γ).val = (jG p).val * (jG k).val := by
    rw [← LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, hγ, map_mul]; rfl
  have lhs : ((GeneralLinearGroup.map (φK K) γ).val.submatrix (bEmb m i) f).det = φK K q :=
    (RingHom.map_det (φK K) (γ.val.submatrix (bEmb m i) f)).symm
  set z := ∏ l with i < l, adelicDet (y l) with hz
  set w := ((jG k).val.submatrix (bEmb m i) f).det with hw
  have main : φK K q = ideleToAdele z * w := by
    rw [← lhs, hφ, sub_mul hL, det_mul, det_levi hL]
  have uq : IsUnit (φK K q) := (IsUnit.mk0 _ hf).map _
  have ux : IsUnit w := isUnit_of_mul_isUnit_right (main ▸ uq)
  obtain ⟨t, ht'⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_vI_eq_of_isUnit ux
  have hb := hm (jG k) (bCard_le i) _ _ t ht'
  have pr : z * t = principalIdele₂ K (Units.mk0 q hf) := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
    rw [map_mul, ht', ← main, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; rfl)
  have l1 : Real.log (abI z) + Real.log (abI t) = 0 := by
    rw [← Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne', ← ideleNorm_mul₃, pr, ideleNorm_principal_eq_one, Real.log_one]
  have l2 : Real.log (ht (jG k)) ≤ Real.log Ck :=
    Real.log_le_log (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG k)]) hkC
  have l3 := mul_le_mul_of_nonneg_left l2 he
  rw [← log_prod]
  linarith
end ana
end IsobaricSumTheory.IwasawaTailSums
namespace IsobaricSumTheory
open LocalHarmonicAnalysis.FlathNumberField (jG AdelicMaximalCompact₂)
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RankinSelbergTheory (G)
theorem tl1_main : IwasawaTailSums := by
  intro hB hL K _ _ r m hm Hf hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hKK, -⟩ := hB K (∑ l, m l)
  have hmul : ∀ l (a b : G K (m l)), LogAbsDet (a * b) = LogAbsDet a + LogAbsDet b := fun l => (hB K (m l)).2.1
  obtain ⟨-, -, -, -, hLm, hLi, -, -, hIw, -⟩ := hL hB K r m hm
  have hinv : ∀ l (a : G K (m l)), LogAbsDet a⁻¹ = -LogAbsDet a := fun l a => by
    have h1 := hmul l 1 1
    have h2 := hmul l a⁻¹ a
    rw [mul_one] at h1
    rw [inv_mul_cancel] at h2
    linarith
  obtain ⟨Ck, c1, hC⟩ := UnitaryWhittaker.B1.ht_K (K := K) (m := ∑ l, m l)
  obtain ⟨a, e, ha, he, hmn⟩ := IwasawaTailSums.log_minor (K := K) (∑ l, m l)
  have hK : ∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K (∑ l, m l), UnitaryWhittaker.ht (jG k) ≤ Ck ∧ UnitaryWhittaker.ht (jG k)⁻¹ ≤ Ck := fun k hk =>
    ⟨hC _ ((hKK k).1 hk), hC _ (inv_mem ((hKK k).1 hk))⟩
  have tl : ∀ {p k : G K (∑ l, m l)} {y : ∀ l, G K (m l)}, k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K _ → HasAdelicLeviComponent p y → ∀ i,
      tail (Hf (p * k)) i = ∑ l with i < l, LogAbsDet (y l) := fun {p k y} hk hp i => by
    rw [hH.2 p y k hk hp]; rfl
  refine ⟨a + 2 * e * Real.log Ck + (a + e * Real.log Ck), e, he, fun g x i => ?_, fun γ i => ?_⟩
  · obtain ⟨p', y', k', hk', hp', hg⟩ := hIw g
    obtain ⟨p, y, k, hk, hp, hgx⟩ := hIw (g * x)
    have hl := hLm _ _ _ _ (hLi p y hp).1 hp'
    have h := IwasawaTailSums.tail_move Ck c1 hK a e ha he hmn hk hk' hg hgx (hLi _ _ hl).2.2.2 i
    have e1 : ∑ l with i < l, LogAbsDet ((y⁻¹ * y') l) = tail (Hf g) i - tail (Hf (g * x)) i := by
      rw [hgx, tl hk hp, hg, tl hk' hp', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Pi.mul_apply, Pi.inv_apply, hmul, hinv]
      ring
    have := Real.log_nonneg c1
    have : 0 ≤ e * Real.log Ck := by positivity
    rw [e1] at h
    nlinarith
  · obtain ⟨p, y, k, hk, hp, hg⟩ := hIw (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ)
    have h := IwasawaTailSums.tail_rat Ck c1 a e ha he hmn (hK k hk).1 (hLi p y hp).2.2.2 γ hg i
    rw [hg, tl hk hp]
    have := Real.log_nonneg c1
    have : 0 ≤ e * Real.log Ck := by positivity
    nlinarith
end IsobaricSumTheory
end
