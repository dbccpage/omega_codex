import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {a b : SymplecticIndex₂ n}
def SymplecticRootElement (h : a ≠ b) (c : Fv F v) : Sp n (Fv F v) := rtE h (if b = a.swap then c / 2 else c)
theorem indexSwap_inj {i j : SymplecticIndex₂ n} : i.swap = j.swap ↔ i = j := Sum.swap_leftInverse.injective.eq_iff
theorem rootElement_Xr_val_apply (h : a ≠ b) (c : Fv F v) (i j) : (SymplecticRootElement h c).val i j = (1 : Matrix _ _ (Fv F v)) i j +
    if i = a ∧ j = b then c else if i = b.swap ∧ j = a.swap then -(sg _ a * sg _ b * c) else 0 := by
  rw [SymplecticRootElement, rootElement_val₂, add_assoc]
  congr 1
  by_cases e : b = a.swap
  · subst e
    have := symplecticSign_mul_self₂ (v := v) a
    simp only [Sum.swap_swap, if_true, GelfandKazhdan.symplecticSign_swap₂]; split_ifs
    · linear_combination (c / 2) * this
    · simp
  · rw [if_neg e]; split_ifs with x y
    · exact absurd (x.2.symm.trans y.2) e
    all_goals simp
theorem cas (a b i : SymplecticIndex₂ n) : i = a ∨ i = b ∨ i = b.swap ∨ i = a.swap ∨
    (i ≠ a ∧ a ≠ i ∧ i ≠ b ∧ b ≠ i ∧ i ≠ b.swap ∧ b.swap ≠ i ∧ i ≠ a.swap ∧ a.swap ≠ i) := by tauto
theorem index_eq_or_eq_swap_or_ne (a i : SymplecticIndex₂ n) : i = a ∨ i = a.swap ∨ (i ≠ a ∧ a ≠ i ∧ i ≠ a.swap ∧ a.swap ≠ i) := by tauto
theorem nl (a : SymplecticIndex₂ n) : a ≠ a.swap ∧ a.swap ≠ a := ⟨(swap_ne a).symm, swap_ne a⟩
theorem ns (h : a ≠ b) (e : b ≠ a.swap) : a ≠ b ∧ b ≠ a ∧ a ≠ a.swap ∧ a.swap ≠ a ∧ b ≠ b.swap ∧ b.swap ≠ b ∧
    b ≠ a.swap ∧ a.swap ≠ b ∧ a ≠ b.swap ∧ b.swap ≠ a ∧ a.swap ≠ b.swap ∧ b.swap ≠ a.swap :=
  have : a ≠ b.swap := fun z => e (by simp [z])
  ⟨h, h.symm, (nl a).1, (nl a).2, (nl b).1, (nl b).2, e, e.symm, this, this.symm, indexSwap_inj.not.2 h, indexSwap_inj.not.2 h.symm⟩
section gen
variable {k : Type} [Field k]
theorem sg2 (a : SymplecticIndex₂ n) : sg k a * sg k a = 1 := by cases a <;> simp [sg]
def PP (k : Type) [Field k] (a b : SymplecticIndex₂ n) : Matrix (SymplecticIndex₂ n) (Fin 2) k := of fun i l => if l = 0 then (if i = a then 1 else 0) else if i = b then 1 else 0
def SwappedPairInclusionMatrix (k : Type) [Field k] (a b : SymplecticIndex₂ n) : Matrix (SymplecticIndex₂ n) (Fin 2) k := of fun i l => if b = a.swap then 0 else
  if l = 0 then (if i = b.swap then 1 else 0) else if i = a.swap then -(sg _ a * sg _ b) else 0
def Φ (a b : SymplecticIndex₂ n) (M : Matrix (Fin 2) (Fin 2) k) : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) k :=
  1 + PP k a b * (M - 1) * (PP k a b)ᵀ + SwappedPairInclusionMatrix k a b * (M - 1) * (SwappedPairInclusionMatrix k a b)ᵀ
theorem Φ_one : Φ a b (1 : Matrix _ _ k) = 1 := by simp [Φ]
theorem Φ_mul (h : a ≠ b) (M N : Matrix (Fin 2) (Fin 2) k) : Φ a b (M * N) = Φ a b M * Φ a b N := by
  have h1 : (PP k a b)ᵀ * PP k a b = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PP, mul_apply, h, h.symm]
  have h2 : (PP k a b)ᵀ * SwappedPairInclusionMatrix k a b = 0 := by
    ext i j; by_cases e : b = a.swap
    · simp [SwappedPairInclusionMatrix, mul_apply, e]
    · fin_cases i <;> fin_cases j <;> simp [PP, SwappedPairInclusionMatrix, mul_apply, ns h e]
  have h3 : (SwappedPairInclusionMatrix k a b)ᵀ * PP k a b = 0 := by simpa using congrArg transpose h2
  have h4 : SwappedPairInclusionMatrix k a b * (M - 1) * ((SwappedPairInclusionMatrix k a b)ᵀ * SwappedPairInclusionMatrix k a b) = SwappedPairInclusionMatrix k a b * (M - 1) := by
    by_cases e : b = a.swap
    · rw [show SwappedPairInclusionMatrix k a b = 0 by ext i j; simp [SwappedPairInclusionMatrix, e]]; simp
    · rw [show (SwappedPairInclusionMatrix k a b)ᵀ * SwappedPairInclusionMatrix k a b = 1 by
        have p := sg2 (k := k) a; have q := sg2 (k := k) b
        ext i j; fin_cases i <;> fin_cases j <;> simp [SwappedPairInclusionMatrix, mul_apply, ns h e]
        linear_combination (sg k b * sg _ b) * p + q, Matrix.mul_one]
  have e : M * N - 1 = (M - 1) + (N - 1) + (M - 1) * (N - 1) := by noncomm_ring
  simp only [Φ, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, e]
  have l : ∀ (A B : Matrix (SymplecticIndex₂ n) (Fin 2) k), A * (M - 1) * Aᵀ * (B * (N - 1) * Bᵀ) =
    A * (M - 1) * (Aᵀ * B) * (N - 1) * Bᵀ := fun A B => by simp only [Matrix.mul_assoc]
  rw [l, l, l, l, h1, h2, h3, h4]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc]
  abel
theorem Φ_val (h : a ≠ b) (M : Matrix (Fin 2) (Fin 2) k) (i j) : Φ a b M i j =
    if i = a then (if j = a then M 0 0 else if j = b then M 0 1 else 0) else
    if i = b then (if j = a then M 1 0 else if j = b then M 1 1 else 0) else
    if i = b.swap then (if j = b.swap then M 0 0 else if j = a.swap then -(sg _ a * sg _ b) * M 0 1 else 0) else
    if i = a.swap then (if j = b.swap then -(sg _ a * sg _ b) * M 1 0 else if j = a.swap then M 1 1 else 0) else
    (1 : Matrix _ _ k) i j := by
  have p := sg2 (k := k) a; have q := sg2 (k := k) b
  simp only [Φ, PP, SwappedPairInclusionMatrix, Matrix.add_apply, mul_apply, Fin.sum_univ_two, transpose_apply, of_apply, Matrix.sub_apply]
  · by_cases e : b = a.swap
    · subst e
      have H := nl a
      rcases index_eq_or_eq_swap_or_ne a i with x | x | x <;> rcases index_eq_or_eq_swap_or_ne a j with y | y | y <;> simp [x, y, H, one_apply] <;> grind
    · have H := ns h e
      rcases cas a b i with x | x | x | x | x <;> rcases cas a b j with y | y | y | y | y <;> simp [x, y, H, one_apply] <;> grind
theorem Φ_X (h : a ≠ b) (c : k) (i j) : Φ a b !![1, c; 0, 1] i j = (1 : Matrix _ _ k) i j +
    if i = a ∧ j = b then c else if i = b.swap ∧ j = a.swap then -(sg _ a * sg _ b * c) else 0 := by
  rw [Φ_val h]
  · by_cases e : b = a.swap
    · subst e
      have H := nl a
      rcases index_eq_or_eq_swap_or_ne a i with x | x | x <;> rcases index_eq_or_eq_swap_or_ne a j with y | y | y <;> simp [x, y, H, one_apply]
    · have H := ns h e
      rcases cas a b i with x | x | x | x | x <;> rcases cas a b j with y | y | y | y | y <;> simp [x, y, H, one_apply]
theorem Φ_Y (h : a ≠ b) (c : k) (i j) : Φ a b !![1, 0; c, 1] i j = (1 : Matrix _ _ k) i j +
    if i = b ∧ j = a then c else if i = a.swap ∧ j = b.swap then -(sg _ b * sg _ a * c) else 0 := by
  rw [Φ_val h]
  · by_cases e : b = a.swap
    · subst e
      have H := nl a
      rcases index_eq_or_eq_swap_or_ne a i with x | x | x <;> rcases index_eq_or_eq_swap_or_ne a j with y | y | y <;> simp [x, y, H, one_apply, mul_comm (sg k a)]
    · have H := ns h e
      rcases cas a b i with x | x | x | x | x <;> rcases cas a b j with y | y | y | y | y <;> simp [x, y, H, one_apply, mul_comm (sg k a)]
end gen
def Rep (a b : SymplecticIndex₂ n) (g : Sp n (Fv F v)) (M : Matrix (Fin 2) (Fin 2) (Fv F v)) : Prop := g.val = Φ a b M
theorem Rep.mul (h : a ≠ b) {g g' : Sp n (Fv F v)} {M M'} (x : Rep a b g M) (y : Rep a b g' M') :
    Rep a b (g * g') (M * M') := by rw [Rep, mul_val, x, y, Φ_mul h]
theorem Rep.ext {g g' : Sp n (Fv F v)} {M M'} (x : Rep a b g M) (y : Rep a b g' M') (e : M = M') : g = g' :=
  Subtype.ext (by rw [x, y, e])
theorem Rep.of {g : Sp n (Fv F v)} {M M'} (x : Rep a b g M) (e : M = M') : Rep a b g M' := e ▸ x
theorem Rep.inv (h : a ≠ b) {g : Sp n (Fv F v)} {M M'} (x : Rep a b g M) (e : M * M' = 1) : Rep a b g⁻¹ M' := by
  have : (g⁻¹).val * (g.val * Φ a b M') = (g⁻¹).val := by rw [x, ← Φ_mul h, e, Φ_one, Matrix.mul_one]
  rw [Rep, ← this, ← Matrix.mul_assoc, ← mul_val, inv_mul_cancel]; simp
theorem rep_X (h : a ≠ b) (c : Fv F v) : Rep a b (SymplecticRootElement h c) !![1, c; 0, 1] := Matrix.ext fun i j => by
  rw [rootElement_Xr_val_apply, Φ_X h]
theorem rep_Y (h : a ≠ b) (c : Fv F v) : Rep a b (SymplecticRootElement h.symm c) !![1, 0; c, 1] := Matrix.ext fun i j => by
  rw [rootElement_Xr_val_apply, Φ_Y h]
theorem rootElement_Xr_map_add (h : a ≠ b) (c c' : Fv F v) : SymplecticRootElement h (c + c') = SymplecticRootElement h c * SymplecticRootElement h c' :=
  (rep_X h _).ext ((rep_X h _).mul h (rep_X h _)) (by simp [add_comm])
theorem continuous_rootElement_Xr (h : a ≠ b) : Continuous (SymplecticRootElement (v := v) h) := continuous_induced_rng.2 (continuous_matrix fun i j => by
  simp only [Function.comp, rootElement_Xr_val_apply]; split_ifs <;> fun_prop)
def τf (a b i : SymplecticIndex₂ n) : SymplecticIndex₂ n :=
  if i = a then b else if i = b then a else if i = b.swap then a.swap else if i = a.swap then b.swap else i
theorem τ_inv (h : a ≠ b) : Function.Involutive (τf a b) := fun i => by
  have sa := swap_ne a; have sb := swap_ne b; have : a.swap ≠ b.swap := indexSwap_inj.not.2 h
  have := @swap_eq n a b; have := @swap_eq n b a
  unfold τf; grind
def τ (h : a ≠ b) : Equiv.Perm (SymplecticIndex₂ n) := (τ_inv h).toPerm
theorem τ_apply (h : a ≠ b) (i) : τ h i = τf a b i := rfl
theorem τ_τ (h : a ≠ b) (i) : τ h (τ h i) = i := τ_inv h i
def ε (a b i : SymplecticIndex₂ n) : ℤ := if i = a ∨ i = b.swap then 1 else if i = b ∨ i = a.swap then -1 else 0
theorem τ_swap (h : a ≠ b) (i) : τ h i.swap = (τ h i).swap := by
  have sa := swap_ne a; have sb := swap_ne b; have : a.swap ≠ b.swap := indexSwap_inj.not.2 h
  have := @swap_eq n a b; have := @swap_eq n b a; have := @swap_eq n i a; have := @swap_eq n i b
  have := @indexSwap_inj n i a; have := @indexSwap_inj n i b; have := Sum.swap_swap a; have := Sum.swap_swap b
  simp only [τ_apply, τf]; grind
theorem ε_swap (h : a ≠ b) (i) : ε a b i.swap = -ε a b i := by
  have sa := swap_ne a; have sb := swap_ne b; have : a.swap ≠ b.swap := indexSwap_inj.not.2 h
  have := @swap_eq n a b; have := @swap_eq n b a; have := @swap_eq n i a; have := @swap_eq n i b
  have := @indexSwap_inj n i a; have := @indexSwap_inj n i b
  simp only [ε]; grind
theorem P_τ (h : a ≠ b) {P : SymplecticIndex₂ n → ℤ} {C} (hP : ∀ i, P i.swap = C - P i) (i) :
    P (τ h i) = P i - (P a - P b) * ε a b i := by
  have sa := swap_ne a; have sb := swap_ne b; have : a.swap ≠ b.swap := indexSwap_inj.not.2 h
  have := @swap_eq n a b; have := @swap_eq n b a; have := hP a; have := hP b
  simp only [τ_apply, τf, ε]; grind
def Mon (g : Sp n (Fv F v)) (σ : Equiv.Perm (SymplecticIndex₂ n)) (d : SymplecticIndex₂ n → ℤ) : Prop :=
  (∀ i j, ‖g.val i j‖ = if j = σ i then qv v ^ (-d i) else 0) ∧ (∀ i, σ i.swap = (σ i).swap) ∧ ∀ i, d i.swap = -d i
theorem Mon.row {g : Sp n (Fv F v)} {σ d} (h : Mon g σ d) (k : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) (Fv F v)) (i j) :
    ‖(g.val * k) i j‖ = qv v ^ (-d i) * ‖k (σ i) j‖ := by
  rw [mul_apply, Finset.sum_eq_single (σ i) (fun c _ e => by
    rw [norm_eq_zero.1 ((h.1 i c).trans (if_neg e)), zero_mul]) (by simp), norm_mul, h.1, if_pos rfl]
theorem Mon.mul {g g' : Sp n (Fv F v)} {σ σ' d d'} (h : Mon g σ d) (h' : Mon g' σ' d') :
    Mon (g * g') (σ' * σ) fun i => d i + d' (σ i) :=
  ⟨fun i j => by
    rw [mul_val, h.row, h'.1, Equiv.Perm.mul_apply]; split_ifs
    · rw [← zpow_add₀ (residueCard_ne_zero₄ v), neg_add]
    · simp, fun i => by simp [h.2.1, h'.2.1], fun i => by simp [h.2.1, h.2.2, h'.2.2, add_comm]⟩
theorem norm_sign_eq_one (i : SymplecticIndex₂ n) : ‖sg (Fv F v) i‖ = 1 := norm_symplecticSign i
theorem norm_inv_val (g : Sp n (Fv F v)) (i j) : ‖(g⁻¹).val i j‖ = ‖g.val j.swap i.swap‖ := by
  rw [symplectic_inv_apply, norm_mul, norm_mul, norm_sign_eq_one, norm_sign_eq_one, one_mul, one_mul]
theorem Mon.conj {g : Sp n (Fv F v)} {σ d} (h : Mon g σ d) (k : Sp n (Fv F v)) (i j) :
    ‖(g * k * g⁻¹).val i j‖ = qv v ^ (d j - d i) * ‖k.val (σ i) (σ j)‖ := by
  rw [mul_assoc, mul_val, h.row, show k * g⁻¹ = (g * k⁻¹)⁻¹ by group, norm_inv_val, mul_val, h.row, norm_inv_val,
    h.2.1, h.2.2, Sum.swap_swap, Sum.swap_swap, ← mul_assoc, ← zpow_add₀ (residueCard_ne_zero₄ v)]
  congr 2; ring
theorem mon_t (μ : Fin n → ℤ) : Mon (mS (tμ n v μ)) 1 (wtL μ) :=
  ⟨fun i j => by
    rw [torusElement_val_eq_diagonal_unif_zpow, diagonal_apply]; by_cases e : i = j
    · simp only [e, if_true, Equiv.Perm.one_apply, norm_unif_zpow]
    · simp [e, Ne.symm e], fun _ => rfl, doubledWeight_swap μ⟩
theorem Rep.mon_d (h : a ≠ b) {g : Sp n (Fv F v)} {p q : Fv F v} {k : ℤ} (r : Rep a b g !![p, 0; 0, q])
    (hx : ‖p‖ = qv v ^ (-k)) (hy : ‖q‖ = qv v ^ k) : Mon g 1 fun i => k * ε a b i :=
  ⟨fun i j => by
    rw [r, Φ_val h]
    by_cases e : b = a.swap
    · subst e
      have H := nl a
      rcases index_eq_or_eq_swap_or_ne a i with x | x | x <;> rcases index_eq_or_eq_swap_or_ne a j with y | y | y <;> simp [x, y, H, one_apply, ε, hx, hy, apply_ite norm, @eq_comm _ j]
    · have H := ns h e
      rcases cas a b i with x | x | x | x | x <;> rcases cas a b j with y | y | y | y | y <;> simp [x, y, H, one_apply, ε, hx, hy, apply_ite norm, @eq_comm _ j], fun _ => rfl, fun i => by simp only [ε_swap h, mul_neg]⟩
theorem Rep.mon_s (h : a ≠ b) {g : Sp n (Fv F v)} {p q : Fv F v} {k : ℤ} (r : Rep a b g !![0, p; q, 0])
    (hx : ‖p‖ = qv v ^ (-k)) (hy : ‖q‖ = qv v ^ k) : Mon g (τ h) fun i => k * ε a b i :=
  ⟨fun i j => by
    rw [r, Φ_val h]
    by_cases e : b = a.swap
    · subst e
      have H := nl a
      rcases index_eq_or_eq_swap_or_ne a i with x | x | x <;> rcases index_eq_or_eq_swap_or_ne a j with y | y | y <;> simp [x, y, H, one_apply, ε, hx, hy, apply_ite norm, @eq_comm _ j, τ_apply, τf, norm_sign_eq_one]
    · have H := ns h e
      rcases cas a b i with x | x | x | x | x <;> rcases cas a b j with y | y | y | y | y <;> simp [x, y, H, one_apply, ε, hx, hy, apply_ite norm, @eq_comm _ j, τ_apply, τf, norm_sign_eq_one], τ_swap h, fun i => by simp only [ε_swap h, mul_neg]⟩
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {m : ℤ}
def cq (v : Pl F) (n : ℕ) : ℝ := qv v ^ ((2 * n : ℕ) : ℝ)⁻¹
theorem npos : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
theorem one_lt_residueCardRoot : 1 < cq v n := Real.one_lt_rpow (one_lt_residueCard₇ v) (by have := NeZero.pos n; positivity)
theorem residueCardRoot_zpow (m : ℤ) : cq v n ^ (2 * n * m) = qv v ^ m := by
  rw [_root_.zpow_mul, show (2 * n : ℤ) = (2 * n : ℕ) by simp, zpow_natCast, cq,
    Real.rpow_inv_natCast_pow (residueCard_pos₃ v).le (by have := NeZero.pos n; omega)]
theorem le_c {x : ℝ} {e : ℤ} (h : x ≤ qv v ^ m) (l : 2 * n * m ≤ e) : x ≤ cq v n ^ e :=
  h.trans (residueCardRoot_zpow (n := n) (v := v) m ▸ zpow_le_zpow_right₀ one_lt_residueCardRoot.le l)
theorem of_c {x : Fv F v} {e : ℤ} (h : ‖x‖ ≤ cq v n ^ e) (l : e < 2 * n * (m + 1)) : ‖x‖ ≤ qv v ^ m :=
  (norm_lt_zpow_iff x m).1 (h.trans_lt (residueCardRoot_zpow (n := n) (v := v) (m + 1) ▸ zpow_lt_zpow_right₀ one_lt_residueCardRoot l))
def pp (i : SymplecticIndex₂ n) : ℤ := -((ρ n i : ℕ) : ℤ)
theorem indexPosition_swap (i : SymplecticIndex₂ n) : pp i.swap = 1 - 2 * n - pp i := by
  have := (ρ n i).2; simp only [pp, ρ_swap, Fin.val_rev]; omega
theorem indexPosition_bounds (i : SymplecticIndex₂ n) : -(2 * n : ℤ) < pp i ∧ pp i ≤ 0 := by have := (ρ n i).2; simp only [pp]; omega
theorem eq_iff_indexPosition_eq {i j : SymplecticIndex₂ n} : i = j ↔ pp i = pp j :=
  ⟨congrArg _, fun e => (ρ n).injective (Fin.ext (by simp only [pp] at e; omega))⟩
theorem indexPosition_lt_iff_borelWeight_lt {i j : SymplecticIndex₂ n} : pp i < pp j ↔ wtB n i < wtB n j := by rw [← ρ_lt, Fin.lt_def, pp, pp]; omega
def Bd (P : SymplecticIndex₂ n → ℤ) (k : Sp n (Fv F v)) : Prop := ∀ i j, ‖k.val i j‖ ≤ cq v n ^ (P i - P j)
variable (v n) in
def IwahoriSubgroupSp : Subgroup (Sp n (Fv F v)) where
  carrier := {k | Bd pp k}
  one_mem' i j := by
    by_cases e : i = j
    · simp [e]
    · rw [show (1 : Sp n (Fv F v)).val i j = 0 from one_apply_ne e, norm_zero]; exact (zpow_pos (one_pos.trans one_lt_residueCardRoot) _).le
  mul_mem' {x y} hx hy i j := by
    have := one_pos.trans (one_lt_residueCardRoot (v := v) (n := n))
    rw [mul_val, mul_apply]
    refine norm_sum_le_of_le_local _ _ (zpow_pos this _).le fun c _ => ?_
    rw [norm_mul, show pp i - pp j = (pp i - pp c) + (pp c - pp j) by ring, zpow_add₀ this.ne']
    exact mul_le_mul (hx _ _) (hy _ _) (norm_nonneg _) (zpow_pos this _).le
  inv_mem' {x} hx i j := by
    rw [norm_inv_val]; convert hx _ _ using 2; simp only [indexPosition_swap]; ring
theorem mem_I {k : Sp n (Fv F v)} : k ∈ IwahoriSubgroupSp v n ↔ (∀ i j, ‖k.val i j‖ ≤ 1) ∧ ∀ i j, pp i < pp j → ‖k.val i j‖ ≤ (qv v)⁻¹ := by
  refine ⟨fun h => ⟨fun i j => ?_, fun i j l => ?_⟩, fun h i j => ?_⟩ <;> have := indexPosition_bounds i <;> have := indexPosition_bounds j
  · simpa using of_c (m := 0) (h i j) (by omega)
  · simpa using of_c (m := -1) (h i j) (by omega)
  · by_cases l : pp i < pp j
    · exact le_c (m := -1) (by simpa using h.2 i j l) (by omega)
    · exact le_c (m := 0) (by simpa using h.1 i j) (by omega)
theorem I_le : IwahoriSubgroupSp v n ≤ Kv n v := fun _ h => mem_integralSp_iff.2 (mem_I.1 h).1
theorem J_le : Kvc n v 1 ≤ IwahoriSubgroupSp v n := fun k h => mem_I.2 ⟨mem_integralSp_iff.1 (Kvc_le 1 h), fun i j l => by
  simpa [one_apply_ne (eq_iff_indexPosition_eq.not.2 l.ne)] using h i j⟩
theorem I_open : IsOpen (IwahoriSubgroupSp v n : Set (Sp n (Fv F v))) := Subgroup.isOpen_mono J_le (Kvc_open 1)
theorem I_cpt : IsCompact (IwahoriSubgroupSp v n : Set (Sp n (Fv F v))) :=
  isCompact_integralSp.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ I_open) I_le
theorem ml1 {x y c : ℝ} (h : x ≤ c) (h' : y ≤ 1) (h0 : 0 ≤ x) : x * y ≤ c := (mul_le_of_le_one_right h0 h').trans h
theorem qInv_lt : (qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)
theorem I_diag {k : Sp n (Fv F v)} (h : k ∈ IwahoriSubgroupSp v n) (i) : ‖k.val i i‖ = 1 := by
  have h1 := mem_I.1 h; have h2 := mem_I.1 (inv_mem h)
  refine (h1.1 i i).eq_or_lt.resolve_right fun l => (qInv_lt (v := v)).not_ge ?_
  have e : (k.val * (k⁻¹).val) i i = 1 := by rw [← mul_val, mul_inv_cancel]; exact one_apply_eq i
  have q := (inv_pos.2 (residueCard_pos₃ v)).le
  rw [← norm_one (α := Fv F v), ← e, mul_apply]
  refine norm_sum_le_of_le_local _ _ q fun c _ => ?_
  rw [norm_mul]
  rcases lt_trichotomy (pp i) (pp c) with x | x | x
  · exact ml1 (h1.2 _ _ x) (h2.1 _ _) (norm_nonneg _)
  · obtain rfl := eq_iff_indexPosition_eq.2 x
    exact ml1 ((norm_lt_one_iff _).1 l) (h2.1 _ _) (norm_nonneg _)
  · rw [mul_comm]; exact ml1 (h2.2 _ _ x) (h1.1 _ _) (norm_nonneg _)
def Pg (σ : Equiv.Perm (SymplecticIndex₂ n)) (d : SymplecticIndex₂ n → ℤ) (i : SymplecticIndex₂ n) : ℤ := pp (σ i) - 2 * n * d i
theorem Mon.sym {g : Sp n (Fv F v)} {σ d} (h : Mon g σ d) (i) : Pg σ d i.swap = 1 - 2 * n - Pg σ d i := by
  simp only [Pg, h.2.1, h.2.2, indexPosition_swap]; ring
theorem Mon.bd {g k : Sp n (Fv F v)} {σ d} (h : Mon g σ d) (H : Bd (Pg σ d) k) : g⁻¹ * k * g ∈ IwahoriSubgroupSp v n := fun i j => by
  obtain ⟨i, rfl⟩ := σ.surjective i; obtain ⟨j, rfl⟩ := σ.surjective j
  have c := one_pos.trans (one_lt_residueCardRoot (v := v) (n := n))
  have := h.conj (g⁻¹ * k * g) i j
  rw [show g * (g⁻¹ * k * g) * g⁻¹ = k by group, ← residueCardRoot_zpow (n := n)] at this
  refine le_of_mul_le_mul_left ((this ▸ H i j).trans_eq ?_) (zpow_pos c (2 * n * (d j - d i)))
  rw [← zpow_add₀ c.ne', Pg, Pg]; congr 1; ring
theorem bd_of {P : SymplecticIndex₂ n → ℤ} {k : Sp n (Fv F v)}
    (H : ∀ i j, k.val i j = 0 ∨ ∃ m, ‖k.val i j‖ ≤ qv v ^ m ∧ 2 * n * m ≤ P i - P j) : Bd P k := fun i j =>
  (H i j).elim (fun e => by rw [e, norm_zero]; exact (zpow_pos (one_pos.trans one_lt_residueCardRoot) _).le) fun ⟨m, x, y⟩ => le_c x y
theorem Mon.bd0 {k : Sp n (Fv F v)} {d} (h : Mon k 1 d) (h0 : ∀ i, d i = 0) (P) : Bd P k := bd_of fun i j => by
  by_cases e : j = i
  · exact .inr ⟨0, by simp [h.1, e, h0], by simp [e]⟩
  · exact .inl (norm_eq_zero.1 ((h.1 i j).trans (if_neg e)))
theorem bd_X (h : a ≠ b) {P : SymplecticIndex₂ n → ℤ} {C} (hP : ∀ i, P i.swap = C - P i) {c : Fv F v} (x : ‖c‖ ≤ qv v ^ m)
    (y : 2 * n * m ≤ P a - P b) : Bd P (SymplecticRootElement h c) := bd_of fun i j => by
  rw [rootElement_Xr_val_apply]; split_ifs with e e
  · exact .inr ⟨m, by rw [e.1, e.2, one_apply_ne h, zero_add]; exact x, by simpa [e] using y⟩
  · exact .inr ⟨m, by rw [e.1, e.2, one_apply_ne (indexSwap_inj.not.2 h.symm), zero_add]; simpa [norm_sign_eq_one] using x, by rw [e.1, e.2, hP, hP]; omega⟩
  · by_cases e : i = j
    · exact .inr ⟨0, by rw [e, one_apply_eq]; simp, by simp [e]⟩
    · exact .inl (by rw [one_apply_ne e, add_zero])
theorem X_col (h : a ≠ b) (g : Sp n (Fv F v)) (c) (i) : (g * SymplecticRootElement h c).val i b = g.val i b + g.val i a * c := by
  simp only [mul_val, mul_apply, rootElement_Xr_val_apply, mul_add, Finset.sum_add_distrib]
  rw [← mul_apply, Matrix.mul_one, Finset.sum_eq_single a (fun x _ e => by
    rw [if_neg (fun z => e z.1), if_neg (fun z => e (by rw [z.1, z.2, Sum.swap_swap])), mul_zero]) (by simp)]
  simp
def IsSimpleAffineRoot (a b : SymplecticIndex₂ n) (m : ℤ) : Prop := m = 0 ∧ pp a = pp b + 1 ∨ m = 1 ∧ pp a - pp b = 1 - 2 * n
theorem IsSimpleAffineRoot.ne (r : IsSimpleAffineRoot a b m) : a ≠ b := fun e => by have := npos (n := n); subst e; unfold IsSimpleAffineRoot at r; omega
theorem IsSimpleAffineRoot.eq (r : IsSimpleAffineRoot a b m) : pp a - pp b = 1 - 2 * n * m := by rcases r with ⟨rfl, r⟩ | ⟨rfl, r⟩ <;> omega
theorem IsSimpleAffineRoot.exc (r : IsSimpleAffineRoot a b m) (i j : SymplecticIndex₂ n) : i = a ∧ j = b ∨ i = b.swap ∧ j = a.swap ∨
    (pp j ≤ pp i → 0 ≤ pp i - ε a b i - (pp j - ε a b j)) ∧ -(2 * n : ℤ) ≤ pp i - ε a b i - (pp j - ε a b j) ∧
    (pp i < pp j → pp i - ε a b i < pp j - ε a b j ∨ i = b ∧ j = a ∨ i = a.swap ∧ j = b.swap) := by
  have := indexPosition_bounds i; have := indexPosition_bounds j; have := indexPosition_bounds a; have := indexPosition_bounds b
  simp only [ε, eq_iff_indexPosition_eq (i := i), eq_iff_indexPosition_eq (i := j), indexPosition_swap, IsSimpleAffineRoot] at r ⊢
  split_ifs <;> omega
def ϖ (v : Pl F) (m : ℤ) : Fv F v := (unif v ^ m).val
theorem ϖ_ne (m : ℤ) : ϖ v m ≠ 0 := Units.ne_zero _
theorem nϖ (m : ℤ) : ‖ϖ v m‖ = qv v ^ (-m) := norm_unif_zpow v m
theorem ϖ_add (m m' : ℤ) : ϖ v (m + m') = ϖ v m * ϖ v m' := by simp [ϖ, zpow_add₀]
theorem ϖ_neg (m : ℤ) : ϖ v (-m) = (ϖ v m)⁻¹ := by simp [ϖ]
theorem ϖ_zero : ϖ v 0 = 1 := by simp [ϖ]
def Sw (h : a ≠ b) (u : Fv F v) : Sp n (Fv F v) := SymplecticRootElement h u * SymplecticRootElement h.symm (-u⁻¹) * SymplecticRootElement h u
theorem rep_S (h : a ≠ b) {u : Fv F v} (hu : u ≠ 0) : Rep a b (Sw h u) !![0, u; -u⁻¹, 0] :=
  (((rep_X h _).mul h (rep_Y h _)).mul h (rep_X h _)).of (by simp [hu])
theorem rep_S' (h : a ≠ b) {u : Fv F v} (hu : u ≠ 0) : Rep a b (Sw h u)⁻¹ !![0, -u; u⁻¹, 0] :=
  (rep_S h hu).inv h (by simp [hu, one_fin_two])
def CorootTorusElement (h : a ≠ b) (u : Fv F v) : Sp n (Fv F v) := Sw h u * (Sw h 1)⁻¹
theorem rep_H (h : a ≠ b) {u : Fv F v} (hu : u ≠ 0) : Rep a b (CorootTorusElement h u) !![u, 0; 0, u⁻¹] :=
  ((rep_S h hu).mul h (rep_S' h one_ne_zero)).of (by simp)
theorem mon_H (h : a ≠ b) {u : Fv F v} (hu : ‖u‖ = 1) : Mon (CorootTorusElement h u) 1 fun i => 0 * ε a b i :=
  (rep_H h fun z => by simp [z] at hu).mon_d h (by simp [hu]) (by simp [hu])
theorem mon_S (h : a ≠ b) (m) : Mon (Sw h (ϖ v m)) (τ h) fun i => m * ε a b i :=
  (rep_S h (ϖ_ne m)).mon_s h (nϖ m) (by simp [nϖ])
theorem mon_S' (h : a ≠ b) (m) : Mon (Sw h (ϖ v m))⁻¹ (τ h) fun i => m * ε a b i :=
  (rep_S' h (ϖ_ne m)).mon_s h (by simp [nϖ]) (by simp [nϖ])
theorem IsSimpleAffineRoot.alcovePoint_simpleReflection (r : IsSimpleAffineRoot a b m) : Pg (τ r.ne) (fun i => m * ε a b i) = fun i => pp i - ε a b i := funext fun i => by
  rw [CasselmanShalikaSymplectic.Pg, P_τ r.ne indexPosition_swap, r.eq]; ring
theorem reflection_conj_rootElement (h : a ≠ b) {w : Fv F v} (hw : w ≠ 0) (c) : Sw h w * SymplecticRootElement h c * (Sw h w)⁻¹ = SymplecticRootElement h.symm (-(c / w ^ 2)) :=
  (((rep_S h hw).mul h (rep_X h _)).mul h (rep_S' h hw)).ext (rep_Y h _) (by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp <;> field_simp)
theorem IsSimpleAffineRoot.twin (r : IsSimpleAffineRoot a b m) {k : Sp n (Fv F v)} (h : k ∈ IwahoriSubgroupSp v n) (h0 : k.val a b = 0) :
    ‖k.val b.swap a.swap‖ ≤ qv v ^ (-m - 1) := by
  have h1 := mem_I.1 h; have h2 := mem_I.1 (inv_mem h)
  have e : ((k⁻¹).val * k.val) a b = 0 := by rw [← mul_val, inv_mul_cancel]; exact one_apply_ne r.ne
  rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), add_eq_zero_iff_eq_neg] at e
  rw [← norm_inv_val, ← mul_one ‖_‖, ← I_diag h b, ← norm_mul, e, norm_neg]
  have q := (inv_pos.2 (residueCard_pos₃ v)).le
  refine norm_sum_le_of_le_local _ _ (zpow_pos (residueCard_pos₃ v) _).le fun c hc => ?_
  by_cases x : c = a
  · rw [x, h0]; simp [(zpow_pos (residueCard_pos₃ v) _).le]
  have y := eq_iff_indexPosition_eq.not.1 (Finset.ne_of_mem_erase hc); have x := eq_iff_indexPosition_eq.not.1 x
  have := indexPosition_bounds a; have := indexPosition_bounds b; have := indexPosition_bounds c
  rw [norm_mul]
  rcases r with ⟨rfl, r⟩ | ⟨rfl, r⟩
  · rw [neg_zero, zero_sub, _root_.zpow_neg_one]
    by_cases z : pp a < pp c
    · exact ml1 (h2.2 _ _ z) (h1.1 _ _) (norm_nonneg _)
    · rw [mul_comm]; exact ml1 (h1.2 _ _ (by omega)) (h2.1 _ _) (norm_nonneg _)
  · rw [sub_eq_add_neg, zpow_add₀ (residueCard_ne_zero₄ v), _root_.zpow_neg_one]
    exact mul_le_mul (h2.2 _ _ (by omega)) (h1.2 _ _ (by omega)) (norm_nonneg _) q
theorem IsSimpleAffineRoot.xI (r : IsSimpleAffineRoot a b m) {u : Fv F v} (l : ‖u‖ ≤ 1) : SymplecticRootElement r.ne (ϖ v m * u) ∈ IwahoriSubgroupSp v n :=
  bd_X (m := -m) _ indexPosition_swap (by rw [norm_mul, nϖ]; exact mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ v) _).le l)
    (by rw [r.eq]; linarith)
theorem IsSimpleAffineRoot.cj (r : IsSimpleAffineRoot a b m) {k : Sp n (Fv F v)} (h : Bd (fun i => pp i - ε a b i) k) :
    Sw r.ne (ϖ v m) * k * (Sw r.ne (ϖ v m))⁻¹ ∈ IwahoriSubgroupSp v n := by
  simpa using (mon_S' r.ne m).bd (r.alcovePoint_simpleReflection ▸ h)
variable (v) in
def IsSimpleAffineRoot.R (r : IsSimpleAffineRoot a b m) : R1 v (IwahoriSubgroupSp v n) where
  x u := SymplecticRootElement r.ne (ϖ v m * u)
  s := Sw r.ne (ϖ v m)
  add _ _ := by rw [mul_add, rootElement_Xr_map_add]
  ct := (continuous_rootElement_Xr _).comp (continuous_const_mul _)
  xI _ := r.xI
  sm u l := by
    rw [reflection_conj_rootElement _ (ϖ_ne m)]
    refine bd_X (m := m - 1) _ indexPosition_swap ?_ (by have := r.eq; have := npos (n := n); linarith)
    rw [show -(ϖ v m * u / ϖ v m ^ 2) = -(ϖ v (-m) * u) by have := ϖ_ne (v := v) m; rw [ϖ_neg]; field_simp, norm_neg,
      norm_mul, nϖ, neg_neg, zpow_sub₀ (residueCard_ne_zero₄ v), zpow_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((norm_lt_one_iff _).1 l) (zpow_pos (residueCard_pos₃ v) _).le
  dec j hj := by
    have d := I_diag hj a
    have d0 : j.val a a ≠ 0 := fun z => by simp [z] at d
    have w := ϖ_ne (v := v) m
    have l : ‖j.val a b / j.val a a / ϖ v m‖ ≤ 1 := by
      rw [norm_div, norm_div, d, div_one, nϖ, div_le_one (zpow_pos (residueCard_pos₃ v) _)]
      exact of_c (hj a b) (by have := r.eq; have := npos (n := n); linarith)
    have hh := mul_mem hj (r.xI (u := -_) (by rwa [norm_neg]))
    refine ⟨_, _, l, r.cj (k := j * SymplecticRootElement r.ne (ϖ v m * -(j.val a b / j.val a a / ϖ v m))) (bd_of fun x y => ?_), by
      rw [mul_assoc, ← rootElement_Xr_map_add, ← mul_add, neg_add_cancel, mul_zero, show SymplecticRootElement r.ne (0 : Fv F v) = 1 by
        simpa using rootElement_Xr_map_add r.ne (0 : Fv F v) 0, mul_one]⟩
    have z : (j * SymplecticRootElement r.ne (ϖ v m * -(j.val a b / j.val a a / ϖ v m))).val a b = 0 := by rw [X_col]; field_simp; ring
    rcases r.exc x y with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | e
    · exact .inl z
    · refine .inr ⟨_, r.twin hh z, ?_⟩
      have := r.eq; have := npos (n := n); have := ε_swap r.ne a; have := ε_swap r.ne b
      have : ε a b a ≤ 1 := by unfold ε; split_ifs <;> omega
      have : -1 ≤ ε a b b := by unfold ε; split_ifs <;> omega
      simp only [indexPosition_swap]; linarith
    · by_cases p : pp x < pp y
      · exact .inr ⟨-1, by simpa using (mem_I.1 hh).2 x y p, by linarith [e.2.1]⟩
      · exact .inr ⟨0, by simpa using (mem_I.1 hh).1 x y, by linarith [e.1 (not_lt.1 p)]⟩
  ss := ((((rep_S r.ne (ϖ_ne m)).mul r.ne (rep_S r.ne (ϖ_ne m))).of (M' := !![-1, 0; 0, -1])
    (by simp [ϖ_ne])).mon_d r.ne (k := 0) (by simp) (by simp)).bd0 (by simp) _
  un u e := by
    have u0 : u ≠ 0 := fun z => by simp [z] at e
    have w := ϖ_ne (v := v) m
    have M := mon_H r.ne (u := -u⁻¹) (by simp [e])
    refine ⟨_, M.bd0 (by simp) _, r.cj (M.bd0 (by simp) _), ?_⟩
    rw [reflection_conj_rootElement _ w]
    exact ((rep_S r.ne w).mul r.ne (rep_X r.ne _)).ext (((rep_X r.ne _).mul r.ne (rep_H r.ne (by simpa using u0))).mul
      r.ne (rep_Y r.ne _)) (by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring)
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {m : ℤ}
abbrev BorelUnipotentRadicalSp (v : Pl F) (n : ℕ) := unipotentRadicalSp (wtB n) (Fv F v)
theorem borelWeight_mem_cocharacters : wtB n ∈ (spD v n).Λ := borelWeight_swap
theorem indexPosition_le_iff_borelWeight_le {i j : SymplecticIndex₂ n} : pp i ≤ pp j ↔ wtB n i ≤ wtB n j := by rw [← not_lt, indexPosition_lt_iff_borelWeight_lt, not_lt]
theorem N_I {u : Sp n (Fv F v)} (h : u ∈ BorelUnipotentRadicalSp v n) (k : u ∈ Kv n v) : u ∈ IwahoriSubgroupSp v n :=
  mem_I.2 ⟨mem_integralSp_iff.1 k, fun i j l => by
    rw [mem_unipotentRadicalSp.1 h i j (indexPosition_le_iff_borelWeight_le.1 l.le), one_apply_ne (eq_iff_indexPosition_eq.not.2 l.ne), norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le⟩
def Low (k : Sp n (Fv F v)) : Prop := ∀ i j, pp j < pp i → k.val i j = 0
theorem fact {k : Sp n (Fv F v)} (h : k ∈ IwahoriSubgroupSp v n) : ∃ u ∈ BorelUnipotentRadicalSp v n, u ∈ IwahoriSubgroupSp v n ∧ ∃ l ∈ IwahoriSubgroupSp v n, Low l ∧ k = u * l := by
  let B : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) (Fv F v) := of fun i j => if pp i < pp j then 0 else k.val i j
  have h1 := mem_I.1 h
  have d : ‖B.det‖ = 1 := by
    rw [← det_submatrix_equiv_self (ρ n).symm, det_of_isUpperTriangular fun i j l => by
      simp only [B, submatrix_apply, of_apply]; exact if_pos (by simpa [pp] using l), norm_prod]
    exact Finset.prod_eq_one fun i _ => by simpa [B] using I_diag h _
  let b : GL (SymplecticIndex₂ n) (Fv F v) := Matrix.GeneralLinearGroup.mkOfDetNeZero B fun z => by simp [z] at d
  have bK : b ∈ IntegralGLSubgroup v (SymplecticIndex₂ n) := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
    show ‖B i j‖ ≤ 1; simp only [B, of_apply]; split_ifs; simp; exact h1.1 i j, d⟩
  have bP : b ∈ weightParabolicGL v (wtB n) := fun i j l => if_pos (indexPosition_lt_iff_borelWeight_lt.2 l)
  have hj : b⁻¹ * symplecticToGL k ∈ PrincipalCongruenceSubgroupGL v (SymplecticIndex₂ n) 1 := (mem_principalCongruenceSubgroupGL_pos one_pos).2 fun i j => by
    rw [show (b⁻¹ * symplecticToGL k).val - 1 = (b⁻¹).val * (k.val - B) by
      rw [Matrix.mul_sub, Units.val_mul]; congr 1; exact b.inv_mul.symm, ← one_mul (_ ^ 1)]
    refine norm_mul_entry_le_nonarchimedean zero_le_one (by simpa using (residueCard_pos₃ v).le) (mem_integralGLSubgroup.1 bK).2 (fun i j => ?_) i j
    simp only [B, Matrix.sub_apply, of_apply]; split_ifs with l
    · simpa using h1.2 i j l
    · simpa using (residueCard_pos₃ v).le
  obtain ⟨u, u1, u2, u3⟩ := iwahori one_pos (wtB n) hj
  obtain ⟨x, x1, l, l1, e, -, l2⟩ := (glD v (SymplecticIndex₂ n)).dec (μ := wtB n) trivial (p := b * u⁻¹)
    (mul_mem bP (inv_mem (rad_le_par u1)))
  have pK : b * u⁻¹ ∈ IntegralGLSubgroup v (SymplecticIndex₂ n) := mul_mem bK (inv_mem (principalCongruenceSubgroupGL_le₄ 1 u2))
  have lK : l ∈ IntegralGLSubgroup v (SymplecticIndex₂ n) := principalCongruenceSubgroupGL_le₄ 0 (l2 0 (show _ ∈ PrincipalCongruenceSubgroupGL v _ 0 from principalCongruenceSubgroupGL_zero (v := v) (ι := SymplecticIndex₂ n) ▸ pK))
  have e2 : symplecticToGL k = x * (l * (u * (b⁻¹ * symplecticToGL k))) := by rw [← mul_assoc x, ← e]; group
  obtain ⟨y, rfl⟩ := (spD v n).cell _ borelWeight_mem_cocharacters x x1 _ (mul_mem l1.2 u3) ⟨k, e2⟩
  have yN : y ∈ BorelUnipotentRadicalSp v n := mem_unipotentRadicalSp.2 (mem_unipotentRadicalGL.1 x1)
  have yI := N_I yN (symplecticToGL_K.1 (by
    rw [show symplecticToGL y = b * u⁻¹ * l⁻¹ from eq_mul_inv_of_mul_eq e.symm]; exact mul_mem pK (inv_mem lK)))
  refine ⟨y, yN, yI, y⁻¹ * k, mul_mem (inv_mem yI) h, fun i j z => ?_, by group⟩
  have : symplecticToGL (y⁻¹ * k) = l * (u * (b⁻¹ * symplecticToGL k)) := by rw [map_mul, map_inv]; exact inv_mul_eq_of_eq_mul e2
  exact (this ▸ mul_mem l1.2 u3 : symplecticToGL (y⁻¹ * k) ∈ weightParabolicGL v (-wtB n)) i j (by simpa using indexPosition_lt_iff_borelWeight_lt.1 z)
theorem exists_indexPosition_eq {z : ℤ} (h : -(2 * n : ℤ) < z) (h' : z ≤ 0) : ∃ i : SymplecticIndex₂ n, pp i = z :=
  ⟨(ρ n).symm ⟨(-z).toNat, by omega⟩, by simp [pp]; omega⟩
theorem ε_a : ε a b a = 1 := if_pos (.inl rfl)
theorem ε_b (h : a ≠ b) : ε a b b = -1 := by simp [ε, h.symm, nl b]
theorem ε_τ (h : a ≠ b) (i) : ε a b (τ h i) = -ε a b i := by
  rw [P_τ h (P := ε a b) (C := 0) (fun i => by rw [ε_swap h, zero_sub]), ε_a, ε_b h]; ring
theorem monomial_induction_on_alcove (φ : Prop) (Q : Sp n (Fv F v) → Prop) (h0 : ∀ g, Mon g 1 (fun _ => 0) → Q g)
    (hs : ∀ (a b : SymplecticIndex₂ n) m (r : IsSimpleAffineRoot a b m), (φ → m = 0) → ∀ g σ d, Mon g σ d → 0 < Pg σ d a - Pg σ d b + 2 * n * m →
      Q g → Q (Sw r.ne (ϖ v m) * g)) {g σ d} (M : Mon g σ d) (hφ : φ → ∀ i, d i = 0) : Q g := by
  generalize hk : (∑ i, (Pg σ d i - pp i) ^ 2).toNat = k
  induction k using Nat.strong_induction_on generalizing g σ d with | _ k ih => ?_
  have N := npos (n := n)
  have sy : ∀ i, Pg σ d i.swap - pp i.swap = 0 - (Pg σ d i - pp i) := fun i => by rw [M.sym, indexPosition_swap]; ring
  by_cases H : ∃ a b m, IsSimpleAffineRoot a b m ∧ Pg σ d a - Pg σ d b + 2 * n * m ≤ 0
  · obtain ⟨a, b, m, r, l⟩ := H
    generalize hδ : Pg σ d a - Pg σ d b + 2 * n * m = δ at l
    have := indexPosition_bounds (σ a); have := indexPosition_bounds (σ b)
    have l : δ < 0 := l.lt_of_ne fun z => by
      have e : pp (σ a) - pp (σ b) = 2 * n * (d a - d b - m) := by simp only [Pg] at hδ; linarith
      have : d a - d b - m = 0 := by
        by_contra y; rcases lt_or_gt_of_ne y with y | y <;> nlinarith
      exact r.ne (σ.injective (eq_iff_indexPosition_eq.2 (by rw [this] at e; omega)))
    have hm : φ → m = 0 := fun p => by
      rcases r with r | ⟨rfl, r⟩; exact r.1
      simp only [Pg, hφ p] at hδ; omega
    have M' := (mon_S' r.ne m).mul M
    have e : ∀ i, Pg (σ * τ r.ne) (fun i => m * ε a b i + d (τ r.ne i)) i = Pg σ d i - δ * ε a b i := fun i => by
      have := P_τ r.ne M.sym i
      simp only [Pg, Equiv.Perm.mul_apply] at this hδ ⊢; rw [← hδ]; linarith
    have := hs a b m r hm _ _ _ M' (by rw [e, e, ε_a, ε_b r.ne]; linarith) (ih _ ?_ M' (fun p i => by simp [hm p, hφ p]) rfl)
    · rwa [mul_inv_cancel_left] at this
    rw [← hk, Int.toNat_lt_toNat, ← sub_neg, ← Finset.sum_sub_distrib]
    · let f := fun i => (Pg σ d i - δ * ε a b i - pp i) ^ 2 - (Pg σ d i - pp i) ^ 2
      have s : ∀ i, f i + f (τ r.ne i) = 2 * δ * ε a b i ^ 2 := fun i => by
        have := P_τ r.ne (P := fun i => Pg σ d i - pp i) sy i
        have q : Pg σ d a - pp a - (Pg σ d b - pp b) = δ - 1 := by have := r.eq; linarith
        simp only [q] at this
        simp only [f, ε_τ, show Pg σ d (τ r.ne i) = _ from eq_add_of_sub_eq this]; ring
      have t : ∑ i, (f i + f (τ r.ne i)) < 0 := by
        simp only [s]
        refine (Finset.sum_lt_sum (g := fun _ => 0) (fun i _ => by nlinarith [sq_nonneg (ε a b i)])
          ⟨a, Finset.mem_univ _, by rw [ε_a]; linarith⟩).trans_eq (by simp)
      rw [Finset.sum_add_distrib, Equiv.sum_comp (τ r.ne) f] at t
      simp only [e]; linarith
    · refine Finset.sum_pos' (fun i _ => sq_nonneg _) (by_contra fun z => ?_)
      push Not at z
      have z : ∀ i, Pg σ d i = pp i := fun i => by nlinarith [z i (Finset.mem_univ i), sq_nonneg (Pg σ d i - pp i)]
      rw [z, z, r.eq] at hδ; linarith
  · push Not at H
    have mono : ∀ (k : ℕ) i j, pp i = pp j + k → Pg σ d j - pp j ≤ Pg σ d i - pp i := fun k => by
      induction k with
      | zero => intro i j e; rw [eq_iff_indexPosition_eq.2 (by simpa using e : pp i = pp j)]
      | succ k ih =>
        intro i j e
        have := indexPosition_bounds i; have := indexPosition_bounds j
        obtain ⟨c, hc⟩ := exists_indexPosition_eq (n := n) (z := pp j + 1) (by omega) (by omega)
        have := ih i c (by push_cast at e; omega); have := H c j 0 (.inl ⟨rfl, hc⟩); omega
    obtain ⟨f, hf⟩ := exists_indexPosition_eq (n := n) (z := 0) (by omega) le_rfl
    have hl := indexPosition_swap f
    have := H f.swap f 1 (.inr ⟨rfl, by omega⟩)
    have z : ∀ i, d i = 0 ∧ σ i = i := fun i => by
      have := indexPosition_bounds i; have := indexPosition_bounds (σ i); have := sy f
      have := mono (-pp i).toNat f i (by omega); have := mono (pp i - pp f.swap).toNat i f.swap (by omega)
      have := mono (-pp f.swap).toNat f f.swap (by omega)
      have e : pp (σ i) - 2 * n * d i = pp i := by show Pg σ d i = _; omega
      have : d i = 0 := by by_contra y; rcases lt_or_gt_of_ne y with y | y <;> nlinarith
      exact ⟨this, eq_iff_indexPosition_eq.2 (by simpa [this] using e)⟩
    obtain rfl : σ = 1 := Equiv.ext fun i => (z i).2
    obtain rfl : d = fun _ => 0 := funext fun i => (z i).1
    exact h0 g M
theorem Mon.inj {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
    {g : Sp n (Fv F v)} {σ d} (M : Mon g σ d) : ∀ y ∈ fx π (IwahoriSubgroupSp v n), ej hs I_cpt (π g y) = 0 → y = 0 := by
  refine monomial_induction_on_alcove False (fun g => ∀ y ∈ fx π (IwahoriSubgroupSp v n), ej hs I_cpt (π g y) = 0 → y = 0) (fun g M y hy e => ?_)
    (fun a b m r _ g σ d M l ih y hy e => ih y hy ((r.R v).inj hs I_cpt (ej_mem_fx _ _ _) ?_)) M False.elim
  · rwa [hy _ (M.bd0 (fun _ => rfl) _), ej_eq_self_of_mem_fx _ _ hy] at e
  · rw [R1.step, ← pi_mul]; exact e
    intro u hu
    have := M.bd (bd_X (m := -m) r.ne M.sym (c := ϖ v m * u) (by
      rw [norm_mul, nϖ]; exact mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ v) _).le hu) (by linarith))
    rw [← pi_mul, show (r.R v).x u * g = g * (g⁻¹ * SymplecticRootElement r.ne (ϖ v m * u) * g) by rw [IsSimpleAffineRoot.R]; group, pi_mul, hy _ this]
theorem mem_B {g : Sp n (Fv F v)} : g ∈ parabolicSp v (lB n) ↔ ∀ i j, pp i < pp j → g.val i j = 0 := by
  simp only [mem_parabolicSp, weight_borelCocharacter, indexPosition_lt_iff_borelWeight_lt]
theorem Mon.B {g : Sp n (Fv F v)} {d} (M : Mon g 1 d) : g ∈ parabolicSp v (lB n) := mem_B.2 fun i j l =>
  norm_eq_zero.1 ((M.1 i j).trans (if_neg (eq_iff_indexPosition_eq.not.2 l.ne')))
theorem B_sum {g h : Sp n (Fv F v)} (x : g ∈ parabolicSp v (lB n)) (y : h ∈ parabolicSp v (lB n)) (e : pp a ≤ pp b + 1)
    (z : a ≠ b → h.val a b = 0) : (g * h).val a b = g.val a b * h.val b b := by
  rw [mul_val, mul_apply, Finset.sum_eq_single b (fun c _ hc => ?_) (by simp)]
  by_cases p : c = a
  · rw [p, z (p ▸ hc), mul_zero]
  have := eq_iff_indexPosition_eq.not.1 hc; have := eq_iff_indexPosition_eq.not.1 p
  by_cases q : pp a < pp c
  · rw [mem_B.1 x _ _ q, zero_mul]
  · rw [mem_B.1 y _ _ (by omega), mul_zero]
theorem B_diag {g : Sp n (Fv F v)} (x : g ∈ parabolicSp v (lB n)) (a) : g.val a a ≠ 0 := fun z => by
  have := B_sum (a := a) (b := a) (inv_mem x) x (by omega) (absurd rfl)
  rw [z, inv_mul_cancel, mul_zero] at this
  exact one_ne_zero ((one_apply_eq a).symm.trans this)
theorem weylElement_mul_rootElement (h : a ≠ b) {u : Fv F v} (u0 : u ≠ 0) :
    Sw h 1 * SymplecticRootElement h u = SymplecticRootElement h (-u⁻¹) * CorootTorusElement h (-u⁻¹) * (Sw h 1 * SymplecticRootElement h (-u⁻¹) * (Sw h 1)⁻¹) := by
  rw [reflection_conj_rootElement _ one_ne_zero]
  exact ((rep_S h one_ne_zero).mul h (rep_X h _)).ext (((rep_X h _).mul h (rep_H h (by simpa using u0))).mul
      h (rep_Y h _)) (by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring)
theorem X_zero (h : a ≠ b) : SymplecticRootElement h (0 : Fv F v) = 1 := by simpa using rootElement_Xr_map_add h (0 : Fv F v) 0
theorem maximalCompact_le_of_iwahori_of_simpleReflections {Γ : Subgroup (Sp n (Fv F v))} (hI : IwahoriSubgroupSp v n ≤ Γ) (hK : Γ ≤ Kv n v)
    (hS : ∀ (a b : SymplecticIndex₂ n) (r : IsSimpleAffineRoot a b 0), Sw r.ne 1 ∈ Γ) : Kv n v ≤ Γ := by
  let E : Sp n (Fv F v) → Prop := fun z => ∃ b ∈ parabolicSp v (lB n), ∃ γ ∈ Γ, z = b * γ
  have EB : ∀ g ∈ parabolicSp v (lB n), ∀ z, E z → E (g * z) := by
    rintro g hg _ ⟨b, hb, γ, hγ, rfl⟩; exact ⟨_, mul_mem hg hb, γ, hγ, by group⟩
  have ES : ∀ (a b : SymplecticIndex₂ n) (r : IsSimpleAffineRoot a b 0) z, E z → E (Sw r.ne 1 * z) := by
    rintro a b r _ ⟨g, hg, γ, hγ, rfl⟩
    have ab : pp a = pp b + 1 := by have := r.eq; omega
    have XB : ∀ u, SymplecticRootElement r.ne u ∈ parabolicSp v (lB n) := fun u => mem_B.2 fun i j l => by
      rw [show (SymplecticRootElement r.ne u).val i j = _ from mem_unipotentRadicalSp.1 (rootElement_mem_unipotentRadicalSp r.ne (indexPosition_lt_iff_borelWeight_lt.1 (by omega)) _) i j (indexPosition_le_iff_borelWeight_le.1 l.le),
        one_apply_ne (eq_iff_indexPosition_eq.not.2 l.ne)]
    have XI : ∀ u, ‖u‖ ≤ 1 → SymplecticRootElement r.ne u ∈ Γ := fun u l => hI (by simpa [ϖ_zero] using r.xI l)
    generalize hu : g.val a b / g.val a a = u
    have hh := mul_mem hg (XB (-u))
    have z : (g * SymplecticRootElement r.ne (-u)).val a b = 0 := by have := B_diag hg a; rw [X_col, ← hu]; field_simp; ring
    have z' : (g * SymplecticRootElement r.ne (-u)).val b.swap a.swap = 0 := by
      have := B_sum (inv_mem hh) hh ab.le fun _ => z
      rw [inv_mul_cancel, show (1 : Sp n (Fv F v)).val a b = 0 from one_apply_ne r.ne, eq_comm,
        mul_eq_zero_iff_right (B_diag hh b)] at this
      rw [← norm_eq_zero, ← norm_inv_val, this, norm_zero]
    rw [show Sw r.ne 1 * (g * γ) = Sw r.ne 1 * (g * SymplecticRootElement r.ne (-u)) * (Sw r.ne 1)⁻¹ * (Sw r.ne 1 * SymplecticRootElement r.ne u * γ) by
      simp only [mul_assoc, inv_mul_cancel_left]; rw [← mul_assoc (SymplecticRootElement _ _), ← rootElement_Xr_map_add, neg_add_cancel, X_zero, one_mul]]
    refine EB _ (mem_B.2 fun i j l => ?_) _ ?_
    · have t : ∀ i, pp (τ r.ne i) = pp i - ε a b i := fun i => by simpa [Pg] using congrFun r.alcovePoint_simpleReflection i
      rw [← norm_eq_zero, ← ϖ_zero, (mon_S r.ne 0).conj, mul_eq_zero, norm_eq_zero]; right
      rcases r.exc i j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, e⟩
      · omega
      · simp only [indexPosition_swap] at l; omega
      rcases e l with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_B.1 hh _ _ (by rwa [t, t])
      · simpa [τ_apply, τf, r.ne.symm] using z
      · simpa [τ_swap, τ_apply (i := a), τ_apply (i := b), τf, r.ne.symm] using z'
    by_cases l : ‖u‖ ≤ 1
    · exact ⟨1, one_mem _, _, mul_mem (mul_mem (hS a b r) (XI u l)) hγ, (one_mul _).symm⟩
    · have u0 : u ≠ 0 := fun z => l (by simp [z])
      obtain ⟨k, hk⟩ := exists_norm_zpow u0
      exact ⟨_, mul_mem (XB _) ((rep_H r.ne (u := -u⁻¹) (by simpa using u0)).mon_d r.ne (k := k) (by simp [hk])
        (by simp [hk])).B, _, mul_mem (mul_mem (mul_mem (hS a b r) (XI (-u⁻¹) (by
          rw [norm_neg, norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 l).le))) (inv_mem (hS a b r))) hγ,
        by rw [weylElement_mul_rootElement _ u0, mul_assoc]⟩
  intro k hk
  obtain ⟨w, ⟨σ, hw⟩, p, hp, q, hq, e⟩ := exists_bruhat_decomposition_leviSp 0 (lB n) (lB n) ⟨k, mem_leviSp.2 fun a b e => by
    cases a <;> cases b <;> simp [wtL] at e⟩
  have M : Mon w.1 σ fun _ => 0 := ⟨fun i j => by
    split_ifs with x
    · rcases (hw i).1 with y | y <;> simp [x, y]
    · simp [(hw i).2 j x], fun i => by
      obtain ⟨c, hc⟩ := σ.surjective (σ i).swap
      have := Sg.col (g := w.1) (hw i).2 (c := c) (by rw [← hc]; rcases (hw c).1 with y | y <;> simp [y])
      rw [← this, hc], by simp⟩
  obtain ⟨b, hb, γ, hγ, e'⟩ : E k := by
    rw [show k = p.1 * (w.1 * (q.1 * 1)) by simpa [mul_assoc] using congrArg Subtype.val e]
    refine EB _ hp _ (monomial_induction_on_alcove True (fun g => ∀ z, E z → E (g * z)) (fun g M => EB g M.B)
      (fun a b m r hm g _ _ _ _ ih z hz => ?_) M (fun _ _ => rfl) _ (EB _ hq _ ⟨1, one_mem _, 1, one_mem _, by simp⟩))
    obtain rfl := hm trivial
    rw [mul_assoc, ϖ_zero]; exact ES a b r _ (ih z hz)
  have : b ∈ Kv n v := by rw [eq_mul_inv_of_mul_eq e'.symm]; exact mul_mem hk (inv_mem (hK hγ))
  exact e' ▸ mul_mem (hI (mem_I.2 ⟨mem_integralSp_iff.1 this, fun i j l => by
    rw [mem_B.1 hb i j l, norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le⟩)) hγ
theorem S_K (h : a ≠ b) : Sw h 1 ∈ Kv n v := mem_integralSp_iff.2 fun i j => by
  rw [← ϖ_zero, (mon_S h 0).1]; split_ifs <;> simp
theorem K_gen {Γ : Subgroup (Sp n (Fv F v))} (hI : IwahoriSubgroupSp v n ≤ Γ)
    (hS : ∀ (a b : SymplecticIndex₂ n) (r : IsSimpleAffineRoot a b 0), Sw r.ne 1 ∈ Γ) : Kv n v ≤ Γ :=
  (maximalCompact_le_of_iwahori_of_simpleReflections (le_inf hI I_le) inf_le_right fun a b r => ⟨hS a b r, S_K _⟩).trans inf_le_left
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
end
end
