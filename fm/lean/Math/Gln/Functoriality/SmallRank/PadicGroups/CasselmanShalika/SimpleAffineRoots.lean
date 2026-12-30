import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.IwahoriSubgroup
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a b : SymplecticIndex₂ n} {m : ℤ}
def IsSimpleAffineRoot₂ (a b : SymplecticIndex₂ n) (m : ℤ) : Prop :=
  m = 0 ∧ wtB n a = wtB n b + 1 ∨ m = 0 ∧ b = a.swap ∧ wtB n a = 1 ∨ m = 1 ∧ b = a.swap ∧ wtB n a = -n
theorem borelWeight_swap_eq_neg (a : SymplecticIndex₂ n) : wtB n a.swap = -wtB n a := by rcases a with a | a <;> simp [wtB]
theorem borelWeight_bounds (a : SymplecticIndex₂ n) : -(n : ℤ) ≤ wtB n a ∧ wtB n a ≤ n ∧ wtB n a ≠ 0 := by
  rcases a with a | a <;> simp [wtB] <;> omega
theorem eq_iff_borelWeight_eq {a b : SymplecticIndex₂ n} : a = b ↔ wtB n a = wtB n b := by
  rw [← position_isotropic_eq_weight, ← position_isotropic_eq_weight, ← eq_iff_position_eq]; exact ⟨congrArg _, fun e => Sum.inl_injective e⟩
theorem IsSimpleAffineRoot₂.ne (r : IsSimpleAffineRoot₂ a b m) : a ≠ b := fun e => by
  subst e; have := borelWeight_swap_eq_neg a; have := borelWeight_bounds a
  rcases r with ⟨-, r⟩ | ⟨-, r, -⟩ | ⟨-, r, -⟩
  · omega
  · exact swap_ne a r.symm
  · exact swap_ne a r.symm
theorem IsSimpleAffineRoot₂.A (r : IsSimpleAffineRoot₂ a b 0) (e : b ≠ a.swap) : wtB n a = wtB n b + 1 := by
  rcases r with ⟨-, r⟩ | ⟨-, r, -⟩ | ⟨h, -⟩; exacts [r, absurd r e, absurd h (by norm_num)]
theorem nsw (h : wtB n a = wtB n b + 1) : b ≠ a.swap := fun e => by
  subst e; have := borelWeight_swap_eq_neg a; omega
def τG (h : a ≠ b) : Equiv.Perm (OddUnitaryIndex n) := Equiv.sumCongr (τ h) (Equiv.refl _)
def εG (a b : SymplecticIndex₂ n) : OddUnitaryIndex n → ℤ := Sum.elim (ε a b) 0
theorem τG_l (h : a ≠ b) (c : SymplecticIndex₂ n) : τG h (l c) = l (τ h c) := rfl
theorem τG_o (h : a ≠ b) : τG h (o : OddUnitaryIndex n) = o := rfl
theorem indexTransposition_swap (h : a ≠ b) (i : OddUnitaryIndex n) : τG h (sw i) = sw (τG h i) := by
  rcases i with c | c
  · exact congrArg Sum.inl (τ_swap h c)
  · rfl
theorem indexSign_swap (h : a ≠ b) (i : OddUnitaryIndex n) : εG a b (sw i) = -εG a b i := by
  rcases i with c | c
  · exact ε_swap h c
  · rfl
theorem P_τG (h : a ≠ b) {P : OddUnitaryIndex n → ℤ} (hP : ∀ i, P (sw i) = -P i) (i) :
    P (τG h i) = P i - (P (l a) - P (l b)) * εG a b i := by
  rcases i with c | c
  · exact P_τ h (P := fun c => P (l c)) (C := 0) (fun c => by rw [zero_sub]; exact hP (l c)) c
  · simp [τG, εG]
theorem εG_eq (h : a ≠ b) (i : OddUnitaryIndex n) : εG a b i = if pp i = wtB n a ∨ pp i = -wtB n b then 1 else
    if pp i = wtB n b ∨ pp i = -wtB n a then -1 else 0 := by
  rcases i with c | c
  · simp only [εG, Sum.elim_inl, ε, position_isotropic_eq_weight, ← borelWeight_swap_eq_neg, ← eq_iff_borelWeight_eq]
  · have := borelWeight_bounds a; have := borelWeight_bounds b
    simp only [εG, Sum.elim_inr, Pi.zero_apply, pp]; simp [wG]; omega
theorem IsSimpleAffineRoot₂.reflection_action_point (r : IsSimpleAffineRoot₂ a b m) : Pg (τG r.ne) (fun i => m * εG a b i) =
    fun i => pp i - (wtB n a - wtB n b + (2 * n + 1) * m) * εG a b i := funext fun i => by
  rw [UnitaryCasselmanShalika₂.Pg, P_τG r.ne pp_sw]; simp only [position_isotropic_eq_weight]; ring
theorem twin {g : OddUnitaryAtPlace n v} (h : g ∈ UnitaryIwahori n v) {i j : OddUnitaryIndex n} (e : pp i = pp j + 1) (h0 : ‖mat g i j‖ ≤ (qv v)⁻¹) :
    ‖mat g (sw j) (sw i)‖ ≤ (qv v)⁻¹ := by
  have h1 := mem_I.1 h; have h2 := mem_I.1 (inv_mem h)
  have ij : i ≠ j := fun z => by rw [z] at e; omega
  have E : (mat g⁻¹ * mat g) i j = 0 := by rw [← mat_mul, inv_mul_cancel, mat_one, one_apply_ne ij]
  rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at E
  rw [← norm_inv, ← mul_one ‖_‖, ← I_diag h j, ← norm_mul, E, norm_neg]
  have q := (inv_pos.2 (residueCard_pos₃ v)).le
  refine norm_sum_le_of_le_local _ _ q fun c hc => ?_
  have y := eq_iff_position_eq.not.1 (Finset.ne_of_mem_erase hc)
  rw [norm_mul]
  by_cases x : c = i
  · rw [x, mul_comm]; exact ml1 h0 (h2.1 _ _) (norm_nonneg _)
  have x := eq_iff_position_eq.not.1 x
  by_cases z : pp i < pp c
  · exact ml1 (h2.2 _ _ z) (h1.1 _ _) (norm_nonneg _)
  · rw [mul_comm]; exact ml1 (h1.2 _ _ (by omega)) (h2.1 _ _) (norm_nonneg _)
theorem iso (g : OddUnitaryAtPlace n v) (i : OddUnitaryIndex n) (hi : i ≠ sw i) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h : ∀ c, c ≠ i → c ≠ sw i → ‖mat g i c‖ * ‖mat g i (sw c)‖ ≤ ρ) :
    ‖mat g i i * star (mat g i (sw i)) + mat g i (sw i) * star (mat g i i)‖ ≤ ρ := by
  have E := orth g i i
  rw [if_neg hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hi, Finset.mem_univ (sw i)⟩), indexSwap_indexSwap, ← add_assoc,
    add_eq_zero_iff_eq_neg] at E
  rw [E, norm_neg]
  exact norm_sum_le_of_le_local _ _ h0 fun c hc => by
    rw [norm_mul, norm_star]
    exact h c (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)
section gen
variable {k : Type} [Field k] [StarRing k]
theorem heisenbergMatrix_mul (x b x' b' : k) : XBm x b * XBm x' b' = XBm (x + x') (b + b' - star x * x') := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [XBm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
theorem heisenbergMatrix_zero : XBm (0 : k) 0 = 1 := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [XBm]
theorem Mam_mul {u : k} (h : u ≠ 0) : Mam u * Mam (star u) = 1 := by
  have : star u ≠ 0 := by simpa using h
  ext p q; fin_cases p <;> fin_cases q <;> simp [Mam, Matrix.mul_apply, Fin.sum_univ_three, h, this]
set_option maxHeartbeats 1000000 in
theorem adjacentRootMatrix_mul (c c' : k) : XAm c * XAm c' = XAm (c + c') := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [XAm, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
theorem adjacentRootMatrix_zero : XAm (0 : k) = 1 := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [XAm]
set_option maxHeartbeats 1000000 in
theorem adjacentReflectionMatrix_mul_self : SAm * SAm = (1 : Matrix (Fin 4) (Fin 4) k) := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [SAm, Matrix.mul_apply, Fin.sum_univ_four]
end gen
theorem oddUnitaryAtPlace_ext {g h : OddUnitaryAtPlace n v} (e : mat g = mat h) : g = h := Subtype.ext (Units.ext e)
theorem heisenberg_relation_add {x b x' b' : Fv F v} (h : b + star b + star x * x = 0) (h' : b' + star b' + star x' * x' = 0) :
    (b + b' - star x * x') + star (b + b' - star x * x') + star (x + x') * (x + x') = 0 := by
  simp only [star_add, star_sub, star_mul', star_star]; linear_combination h + h'
theorem heisenbergElement_mul (a : SymplecticIndex₂ n) {x b x' b' : Fv F v} (h h') :
    rankOneRootElement a x b h * rankOneRootElement a x' b' h' = rankOneRootElement a (x + x') (b + b' - star x * x') (heisenberg_relation_add h h') := oddUnitaryAtPlace_ext (by
  rw [mat_mul]; show Φ (f3 a) (XBm x b) * Φ (f3 a) (XBm x' b') = Φ (f3 a) (XBm _ _)
  rw [← Φ_mul (f3_inj a), heisenbergMatrix_mul])
theorem xB_inv_eq_xB_neg_star (a : SymplecticIndex₂ n) {x b : Fv F v} (h) : (rankOneRootElement a x b h)⁻¹ = rankOneRootElement a (-x) (star b) (by
    simp only [star_star, star_neg]; linear_combination h) := by
  rw [inv_eq_iff_mul_eq_one, heisenbergElement_mul]
  exact oddUnitaryAtPlace_ext (by
    rw [mat_one]; show Φ (f3 a) (XBm _ _) = 1
    rw [show x + -x = 0 by ring, show b + star b - star x * -x = 0 by linear_combination h, heisenbergMatrix_zero, Φ_one])
theorem xA_mul {a b : SymplecticIndex₂ n} (h : a ≠ b) (e : b ≠ a.swap) (c c' : Fv F v) : xA h e c * xA h e c' = xA h e (c + c') :=
  oddUnitaryAtPlace_ext (by
    rw [mat_mul]; show Φ (f4 a b) (XAm c) * Φ (f4 a b) (XAm c') = Φ (f4 a b) (XAm _)
    rw [← Φ_mul (quadrupleIndex_injective h e), adjacentRootMatrix_mul])
theorem xA_inv {a b : SymplecticIndex₂ n} (h : a ≠ b) (e : b ≠ a.swap) (c : Fv F v) : (xA h e c)⁻¹ = xA h e (-c) := by
  rw [inv_eq_iff_mul_eq_one, xA_mul, add_neg_cancel]
  exact oddUnitaryAtPlace_ext (by rw [mat_one]; show Φ (f4 a b) (XAm 0) = 1; rw [adjacentRootMatrix_zero, Φ_one])
theorem monomialElement_inv (a : SymplecticIndex₂ n) {u : Fv F v} (h : u ≠ 0) : (mA a u h)⁻¹ = mA a (star u) (by simpa using h) := by
  rw [inv_eq_iff_mul_eq_one]
  exact oddUnitaryAtPlace_ext (by
    rw [mat_mul, mat_one]; show Φ (f3 a) (Mam u) * Φ (f3 a) (Mam (star u)) = 1
    rw [← Φ_mul (f3_inj a), Mam_mul h, Φ_one])
theorem sA_inv {a b : SymplecticIndex₂ n} (h : a ≠ b) (e : b ≠ a.swap) : (sA h e : OddUnitaryAtPlace n v)⁻¹ = sA h e := by
  rw [inv_eq_iff_mul_eq_one]
  exact oddUnitaryAtPlace_ext (by
    rw [mat_mul, mat_one]; show Φ (f4 a b) SAm * Φ (f4 a b) SAm = 1
    rw [← Φ_mul (quadrupleIndex_injective h e), adjacentReflectionMatrix_mul_self, Φ_one])
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a b : SymplecticIndex₂ n} {m : ℤ}
theorem τa (h : a ≠ b) : τ h a = b := by simp [τ_apply, τf]
theorem τb (h : a ≠ b) : τ h b = a := by
  have := τ_τ h a; rwa [τa] at this
theorem τ_off (h : a ≠ b) {c : SymplecticIndex₂ n} (h1 : c ≠ a) (h2 : c ≠ b) (h3 : c ≠ b.swap) (h4 : c ≠ a.swap) : τ h c = c := by
  simp [τ_apply, τf, h1, h2, h3, h4]
theorem mon_sA (h : a ≠ b) (e : b ≠ a.swap) : Mon (sA h e : OddUnitaryAtPlace n v) (τG h) (fun _ => 0) := by
  have H := ns h e
  refine mon_Φ (quadrupleIndex_injective h e) (indexSwap_quadrupleIndex a b) reflectionMatrixFour_preserves_form (σ0 := ![1, 0, 3, 2]) (d0 := fun _ => 0) (fun p q => ?_) (fun p => ?_)
    (fun i hi => ?_) (fun _ => rfl) (fun _ _ => rfl) (indexTransposition_swap h) (fun _ => by simp)
  · fin_cases p <;> fin_cases q <;> simp [SAm]
  · fin_cases p <;> simp [f4, τG_l, τa, τb, τ_swap]
  · rcases i with c | c
    · have h0 : c ≠ a := fun z => hi 0 (by simp [f4, z])
      have h1 : c ≠ b := fun z => hi 1 (by simp [f4, z])
      have h2 : c ≠ b.swap := fun z => hi 2 (by simp [f4, z])
      have h3 : c ≠ a.swap := fun z => hi 3 (by simp [f4, z])
      exact congrArg Sum.inl (τ_off h h0 h1 h2 h3)
    · rfl
theorem index_ne_swap (a : SymplecticIndex₂ n) : a ≠ a.swap := (swap_ne a).symm
theorem monomial_monomialElement (a : SymplecticIndex₂ n) {u : Fv F v} (hu : u ≠ 0) {k : ℤ} (hk : ‖u‖ = qv v ^ (-k)) :
    Mon (mA a u hu) (τG (index_ne_swap a)) (fun i => k * εG a a.swap i) := by
  have H := index_ne_swap a
  refine mon_Φ (f3_inj a) (indexSwap_tripleIndex a) (Mam_u hu) (σ0 := ![2, 1, 0]) (d0 := ![k, 0, -k]) (fun p q => ?_) (fun p => ?_)
    (fun i hi => ?_) (fun p => ?_) (fun i hi => ?_) (indexTransposition_swap _) (fun i => by rw [indexSign_swap (index_ne_swap a)]; ring)
  · fin_cases p <;> fin_cases q <;> simp [Mam, hk, norm_inv]
  · fin_cases p <;> simp [f3, τG_l, τa, τb, τG_o]
  · rcases i with c | c
    · have h0 : c ≠ a := fun z => hi 0 (by simp [f3, z])
      have h2 : c ≠ a.swap := fun z => hi 2 (by simp [f3, z])
      exact congrArg Sum.inl (τ_off H h0 h2 (by simpa using h0) h2)
    · exact absurd rfl (hi 1)
  · fin_cases p <;> simp [f3, εG, ε, H.symm, Ne.symm H]
  · rcases i with c | c
    · have h0 : c ≠ a := fun z => hi 0 (by simp [f3, z])
      have h2 : c ≠ a.swap := fun z => hi 2 (by simp [f3, z])
      simp [εG, ε, h0, h2]
    · exact absurd rfl (hi 1)
theorem blockEmbedding_mem_unitaryIwahori {r : ℕ} {f : Fin r → OddUnitaryIndex n} (hf : Function.Injective f) (hs) {M : Matrix (Fin r) (Fin r) (Fv F v)} (hM)
    (h1 : ∀ p q, ‖M p q‖ ≤ 1) (h2 : ∀ p q, pp (f p) < pp (f q) → ‖M p q‖ ≤ (qv v)⁻¹) :
    (mkU oddFormMatrix_mul_self (Φ f M) (Φ_unit hf hs hM) : OddUnitaryAtPlace n v) ∈ UnitaryIwahori n v := by
  refine mem_I.2 ⟨fun i j => ?_, fun i j l => ?_⟩ <;> show ‖Φ f M i j‖ ≤ _
  · by_cases hi : ∃ p, i = f p
    · by_cases hj : ∃ q, j = f q
      · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj; rw [blockEmbedding_apply_apply hf]; exact h1 p q
      · push Not at hj; rw [Φ_off _ (.inr hj), one_apply]; split_ifs <;> simp
    · push Not at hi; rw [Φ_off _ (.inl hi), one_apply]; split_ifs <;> simp
  · have ij : i ≠ j := fun z => by rw [z] at l; exact l.false
    by_cases hi : ∃ p, i = f p
    · by_cases hj : ∃ q, j = f q
      · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj; rw [blockEmbedding_apply_apply hf]; exact h2 p q l
      · push Not at hj; rw [Φ_off _ (.inr hj), one_apply_ne ij, norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le
    · push Not at hi; rw [Φ_off _ (.inl hi), one_apply_ne ij, norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le
theorem bd_root (r : IsSimpleAffineRoot₂ a b m) {g : OddUnitaryAtPlace n v} (hg : g ∈ UnitaryIwahori n v)
    (E : ∀ i j, pp j ≤ pp i → (wtB n a - wtB n b + (2 * n + 1) * m) * (εG a b i - εG a b j) > pp i - pp j →
      ‖mat g i j‖ ≤ (qv v)⁻¹)
    (E2 : ∀ i j, pp i < pp j → pp i - pp j - (wtB n a - wtB n b + (2 * n + 1) * m) * (εG a b i - εG a b j) <
      -(2 * n + 1) → ‖mat g i j‖ ≤ (qv v)⁻¹ ^ 2) :
    Bd (fun i => pp i - (wtB n a - wtB n b + (2 * n + 1) * m) * εG a b i) g := bd_of fun i j => by
  have e1 := εG_eq r.ne i; have e2 := εG_eq r.ne j; have := neg_le_position_and_le i; have := neg_le_position_and_le j
  have := borelWeight_bounds a; have := borelWeight_bounds b; have s := borelWeight_swap_eq_neg a
  have g1 := (mem_I.1 hg).1 i j; have g2 := (mem_I.1 hg).2 i j
  generalize hK : wtB n a - wtB n b + (2 * n + 1) * m = K at E E2 ⊢
  right
  by_cases l : pp j ≤ pp i
  · by_cases x : K * (εG a b i - εG a b j) > pp i - pp j
    · refine ⟨-1, by simpa using E i j l x, ?_⟩
      rcases r with ⟨rfl, r⟩ | ⟨rfl, rfl, r⟩ | ⟨rfl, rfl, r⟩
      · obtain rfl : K = 1 := by omega
        split_ifs at e1 e2 <;> omega
      · obtain rfl : K = 2 := by omega
        split_ifs at e1 e2 <;> omega
      · obtain rfl : K = 1 := by omega
        split_ifs at e1 e2 <;> omega
    · exact ⟨0, by simpa using g1, by push Not at x; linarith [mul_sub K (εG a b i) (εG a b j)]⟩
  · push Not at l
    by_cases x : pp i - pp j - K * (εG a b i - εG a b j) < -(2 * n + 1)
    · refine ⟨-2, by simpa [_root_.zpow_neg, inv_pow] using E2 i j l x, ?_⟩
      rcases r with ⟨rfl, r⟩ | ⟨rfl, rfl, r⟩ | ⟨rfl, rfl, r⟩
      · obtain rfl : K = 1 := by omega
        split_ifs at e1 e2 <;> omega
      · obtain rfl : K = 2 := by omega
        split_ifs at e1 e2 <;> omega
      · obtain rfl : K = 1 := by omega
        split_ifs at e1 e2 <;> omega
    · exact ⟨-1, by simpa using g2 l, by push Not at x; linarith [mul_sub K (εG a b i) (εG a b j)]⟩
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
