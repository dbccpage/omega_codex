import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.FlatSections
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem hI_lt {μ ν : Fin n → ℤ} (T : ∀ c, ∑ x ∈ Ici c, μ x ≤ ∑ x ∈ Ici c, ν x) (s : ∑ a, ν a = ∑ a, μ a) :
    ν = μ ∨ hI ν < hI μ := by
  by_cases h : ∀ c, ∑ x ∈ Ici c, μ x = ∑ x ∈ Ici c, ν x
  · refine .inl (funext fun c => ?_)
    induction c using WellFoundedGT.induction with | _ c ih => ?_
    have := h c
    rw [← Ioi_insert, sum_insert (by simp), sum_insert (by simp), sum_congr rfl fun x hx => ih x (mem_Ioi.1 hx)] at this
    exact (add_right_cancel this).symm
  · push Not at h
    obtain ⟨c, hc⟩ := h
    rw [hI_eq, hI_eq, s]
    have m0 : (0 : ℤ) < n := by exact_mod_cast c.pos
    exact .inr (sum_lt_sum (fun x _ => sub_le_sub_left (mul_le_mul_of_nonneg_left (T x) m0.le) _)
      ⟨c, mem_univ _, sub_lt_sub_left (mul_lt_mul_of_pos_left ((T c).lt_of_ne hc) m0) _⟩)
theorem hI_add (μ ν : Fin n → ℤ) : hI (μ + ν) = hI μ + hI ν := by
  simp only [hI, ← sum_add_distrib, Pi.add_apply, add_sub_add_comm]
theorem ind_anti (c : Fin n) : Antitone (ind (Iio c)) := fun a b l => by
  simp only [ind, mem_Iio]; split_ifs with x y <;> first | omega | exact (y (l.trans_lt x)).elim
theorem ind_perm {S T : Finset (Fin n)} (h : S.card = T.card) : ∃ σ : Equiv.Perm (Fin n), ind T ∘ σ = ind S :=
  let ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S T h
  ⟨σ, funext fun i => by simp [ind, ← hσ]⟩
theorem rec_uniq {f : (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ} (hl : lam n ≠ 0) {w : Finset (Fin n) → ℝ} (hw : ∀ S, 0 < w S)
    (rc : ∀ ν, Antitone ν → ∀ r ≤ n, lam r * f ν = ∑ S ∈ powersetCard r univ, w S * f (ν + ind S))
    (sy : ∀ μ, f μ = 0 ∨ ∃ σ : Equiv.Perm (Fin n), Antitone (μ ∘ σ) ∧ f μ = f (μ ∘ σ)) (h0 : f 0 = 0) (μ)
    (hμ : Antitone μ) : f μ = 0 := by
  have cst : ∀ m : ℤ, f (fun _ => m) = 0 := fun m => by
    have st : ∀ m : ℤ, lam n * f (fun _ => m) = w univ * f fun _ => m + 1 := fun m => by
      have := rc (fun _ => m) antitone_const n le_rfl
      rwa [show powersetCard n (univ : Finset (Fin n)) = {univ} by simpa using powersetCard_self (univ : Finset (Fin n)),
        sum_singleton, show (fun _ => m) + ind univ = fun _ : Fin n => m + 1 from funext fun _ => by simp [ind]] at this
    induction m using Int.induction_on with
    | zero => exact h0
    | succ k ih => simpa [ih, (hw _).ne'] using st k
    | pred k ih => simpa [ih, hl] using st (-k - 1)
  induction e : (hI μ).toNat using Nat.strong_induction_on generalizing μ with | _ m ih => ?_
  subst e
  replace ih : ∀ ν, Antitone ν → hI ν < hI μ → f ν = 0 := fun ν a b => ih _ (by have := hI_nonneg a; omega) ν a rfl
  by_cases c : Antitone (-μ)
  · rcases isEmpty_or_nonempty (Fin n) with x | ⟨⟨i⟩⟩
    · rw [Subsingleton.elim μ 0, h0]
    · rw [show μ = fun _ => μ i from funext fun j => by
        rcases le_total i j with l | l <;> have := hμ l <;> have := c l <;> simp only [Pi.neg_apply] at * <;> omega, cst]
  obtain ⟨a, c, e, l⟩ := not_anti c
  simp only [Pi.neg_apply, neg_lt_neg_iff] at l
  have hν : Antitone (μ - ind (Iio c)) := fun x y z => by
    have := hμ z
    simp only [ind, mem_Iio, Pi.sub_apply]
    split_ifs with p q q
    · omega
    · exact (q (z.trans_lt p)).elim
    · have := hμ (show x ≤ a by show (x : ℕ) ≤ a; have : (x : ℕ) < c := q; omega)
      have := hμ (not_lt.1 p); omega
    · omega
  have ac : a < c := by show (a : ℕ) < c; omega
  have pos : 0 < hI (ind (Iio c)) := by
    have nn : ∀ d, ∀ x ∈ Ici d, ∀ y ∈ (Ici d)ᶜ, 0 ≤ ind (Iio c) y - ind (Iio c) x := fun d x hx y hy => sub_nonneg.2
      (ind_anti c ((le_of_not_ge fun z => mem_compl.1 hy (mem_Ici.2 z)).trans (mem_Ici.1 hx)))
    exact sum_pos' (fun d _ => sum_nonneg fun x hx => sum_nonneg (nn d x hx)) ⟨c, mem_univ _, sum_pos'
      (fun x hx => sum_nonneg (nn c x hx)) ⟨c, by simp, sum_pos' (nn c c (by simp)) ⟨a, by simpa, by simp [ind, ac]⟩⟩⟩
  have r := rc _ hν (Iio c).card (by simpa using card_le_univ (Iio c))
  rw [ih _ hν (by have := hI_add (μ - ind (Iio c)) (ind (Iio c)); rw [sub_add_cancel] at this; omega), mul_zero] at r
  have : ∀ S ∈ powersetCard (Iio c).card univ, f (μ - ind (Iio c) + ind S) = 0 ∨ f (μ - ind (Iio c) + ind S) = f μ :=
    fun S hS => (sy _).elim .inl fun ⟨σ, p, q⟩ => by
      obtain ⟨τ, hτ⟩ := ind_perm (mem_powersetCard.1 hS).2
      rw [q]
      refine (hI_lt (μ := μ) (fun d => ?_) ?_).elim (fun z => .inr (by rw [z])) fun z => .inl (ih _ p z)
      · have a1 := tail_le hν d (fun x => σ x) (σ.injective.comp Subtype.val_injective)
        have a2 := tail_le (ind_anti c) d (fun x => τ (σ x)) (τ.injective.comp (σ.injective.comp Subtype.val_injective))
        rw [← sum_coe_sort, ← sum_coe_sort (Ici d), ← hτ]
        simp only [Pi.sub_apply, Pi.add_apply, Function.comp, sum_sub_distrib, sum_add_distrib] at a1 a2 ⊢
        omega
      · refine (Equiv.sum_comp σ (μ - ind (Iio c) + ind S)).trans ?_
        simp [sum_add_distrib, sum_sub_distrib, ind_sum, (mem_powersetCard.1 hS).2]
  by_contra k
  classical
  rw [sum_congr rfl (g := fun S => ((if f (μ - ind (Iio c) + ind S) = 0 then 0 else w S : ℝ) : ℂ) * f μ)
    fun S hS => by rcases this S hS with z | z <;> simp [z, k], ← sum_mul, eq_comm, mul_eq_zero, or_iff_left k,
    ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at r
  exact (sum_pos' (fun S _ => by split_ifs; exacts [le_rfl, (hw S).le]) ⟨Iio c, by simp, by simp [k, hw]⟩).ne' r
def es (r : ℕ) (y : Fin n → ℂ) : ℂ := ∑ S ∈ powersetCard r univ, ∏ i ∈ S, y i
def dominantSchur (μ : Fin n → ℤ) (y : Fin n → ℂ) : ℂ := if Antitone μ then schur μ y else 0
theorem mon_ind (S : Finset (Fin n)) (y : Fin n → ℂ) : ∏ i, y i ^ ind S i = ∏ i ∈ S, y i := by
  simp [ind, prod_ite_mem]
theorem alt_pieri (e : Fin n → ℤ) {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) (r) :
    es r y * alt e y = ∑ S ∈ powersetCard r univ, alt (e + ind S) y := by
  simp only [alt, det_apply', of_apply, Pi.add_apply, zpow_add₀ (h0 _), prod_mul_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [← mul_assoc, ← mul_sum]
  rw [mul_assoc, mul_comm (es r y), es]
  refine congrArg _ (sum_equiv (s := powersetCard r univ) (t := powersetCard r univ) σ.finsetCongr (by simp)
    fun S _ => ?_)
  rw [← mon_ind]
  simp [ind]
theorem pieri {ν : Fin n → ℤ} (hν : Antitone ν) {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) (r) :
    es r y * dominantSchur ν y = ∑ S ∈ powersetCard r univ, dominantSchur (ν + ind S) y := by
  have c : ∀ μ, ContinuousAt (dominantSchur μ) y := fun μ => by
    unfold dominantSchur; split_ifs
    exacts [schur_cont μ h0, continuousAt_const]
  refine by_generic h0 (f := fun y => es r y * dominantSchur ν y) (g := fun y => ∑ S ∈ powersetCard r univ, dominantSchur (ν + ind S) y)
    ((Continuous.continuousAt (by unfold es; fun_prop)).mul (c ν)) (tendsto_finsetSum _ fun S _ => c _) fun y hy h0 => ?_
  obtain ⟨a, b⟩ := schur_alt hy h0
  refine mul_right_cancel₀ a ?_
  rw [mul_assoc, dominantSchur, if_pos hν, b ν hν, alt_pieri _ h0, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [dominantSchur]; split_ifs with x
  · rw [b _ x]; congr 1; funext i; simp only [Pi.add_apply]; ring
  · obtain ⟨i, j, e, l⟩ := not_anti x
    rw [zero_mul]
    refine det_zero_of_row_eq (i := i) (j := j) (by rintro rfl; omega) (funext fun k => ?_)
    have := hν (show i ≤ j by show (i : ℕ) ≤ j; omega)
    simp only [of_apply, Pi.add_apply, ind] at l ⊢
    congr 1; split_ifs at l ⊢ <;> omega
def IsΦ (y : Fin n → ℂ) (Φ : GL (Fin n) (Fv F v) → ℂ) : Prop := ∀ u μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), UniT u →
  Φ (u * tμ n v μ * k) = δnh v μ * ∏ i, y i ^ μ i
theorem IsΦ.right {y} {Φ : GL (Fin n) (Fv F v) → ℂ} (h : IsΦ y Φ) (k) (hk : k ∈ IntegralGLSubgroup v (Fin n)) (g) :
    Φ (g * k) = Φ g := by
  obtain ⟨u, μ, k', a, b, rfl⟩ := iwasawa_GL g
  rw [mul_assoc, h _ _ _ (mul_mem a hk) b, h _ _ _ a b]
theorem IsΦ.ut {y} {Φ : GL (Fin n) (Fv F v) → ℂ} (h : IsΦ y Φ) {u} (hu : UniT u) (μ) :
    Φ (u * tμ n v μ) = δnh v μ * ∏ i, y i ^ μ i := by simpa using h u μ 1 (one_mem _) hu
def HeckeFormulaConstant (v : Pl F) (T : Finset (Fin n)) : ℝ := (hecke (v := v) T).choose
theorem zero_lt_CT (T : Finset (Fin n)) : 0 < HeckeFormulaConstant v T := (hecke T).choose_spec.1
theorem integral_eq_CT_mul_sum_powersetCard (T : Finset (Fin n)) (φ : GL (Fin n) (Fv F v) → ℂ) (h1 : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, φ (g * k) = φ g)
    (h2 : ∀ u ∈ SphericalWhittakerSubgroup n v, ∀ S, φ (u * tμ n v (ind S)) = φ (tμ n v (ind S))) :
    ∫ k : IntegralGLSubgroup v (Fin n), φ (k * tμ n v (ind T)) ∂normalizedHaar _ Set.univ =
      HeckeFormulaConstant v T * ∑ S ∈ powersetCard T.card univ, ((δnh v (ind S))⁻¹ : ℝ) * φ (tμ n v (ind S)) :=
  (hecke T).choose_spec.2 φ h1 h2
theorem IsΦ.hecke {y} {Φ : GL (Fin n) (Fv F v) → ℂ} (h : IsΦ y Φ) (T) :
    ∫ k : IntegralGLSubgroup v (Fin n), Φ (k * tμ n v (ind T)) ∂normalizedHaar _ Set.univ = HeckeFormulaConstant v T * es T.card y := by
  have e : ∀ μ, Φ (tμ n v μ) = δnh v μ * ∏ i, y i ^ μ i := fun μ => by simpa using h.ut UniT.one μ
  rw [integral_eq_CT_mul_sum_powersetCard T Φ h.right fun u hu S => by rw [h.ut hu.1, e], es]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [e, mon_ind, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (δnh_pos _).ne']; simp
theorem conj_mem_sphericalWhittakerSubgroup {μ : Fin n → ℤ} (hμ : Antitone μ) {u} (hu : u ∈ SphericalWhittakerSubgroup n v) : tμ n v μ * u * (tμ n v μ)⁻¹ ∈ SphericalWhittakerSubgroup n v :=
  mem_sphericalWhittakerSubgroup (UniT.conj_diagonalGL hu.1 _) fun a b => by
    rcases le_or_gt b a with l | l
    · rw [tμ, UniT.conj_diagonalGL hu.1 _ a b l]; exact IsIntegralMatrix₃.one a b
    · rw [norm_tμ_conj]
      exact mul_le_one₀ ((zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)).2 (sub_nonpos.2 (hμ l.le))) (norm_nonneg _)
        ((mem_integralGLSubgroup.1 hu.2).1 a b)
theorem addChar_supA_eq_one_of_unram (hψ : Unram v ψ) {u} (hu : u ∈ SphericalWhittakerSubgroup n v) : ψ (supA u.val) = 1 :=
  hψ.1 _ (norm_superdiagonalSum_le_one fun a b _ => (mem_integralGLSubgroup.1 hu.2).1 a b)
theorem exT (r : ℕ) (h : r ≤ n) : ∃ T : Finset (Fin n), T.card = r :=
  let ⟨T, _, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r) (by simpa); ⟨T, e⟩
theorem shintani (hψ : Unram v ψ) {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) {W : GL (Fin n) (Fv F v) → ℂ}
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, W (g * k) = W g) (hW : ∀ u, UniT u → ∀ g, W (u * g) = ψ (supA u.val) * W g)
    (he : ∀ T g, ∫ k : IntegralGLSubgroup v (Fin n), W (g * (k * tμ n v (ind T))) ∂normalizedHaar _ Set.univ = HeckeFormulaConstant v T * es T.card y * W g)
    (μ) : W (tμ n v μ) = W 1 * (δnh v μ * dominantSchur μ y) := by
  have d0 : ∀ μ : Fin n → ℤ, (δnh v μ : ℂ) ≠ 0 := fun μ => by exact_mod_cast (δnh_pos μ).ne'
  have nd : ∀ μ, ¬ Antitone μ → W (tμ n v μ) = 0 := fun μ hμ => by
    obtain ⟨a, b, e, l⟩ := not_anti hμ
    obtain ⟨x, hx, h1⟩ := hψ.2
    have ab : a < b := by show (a : ℕ) < b; omega
    have := hW _ (unitriangular_transvection ab x) (tμ n v μ)
    rw [tv_mul_torus_eq_torus_mul_tv, hK _ (tv_mem_NO ab (small_c hx (by omega))).2, supA_tv_eq_ite_mul, if_pos e, one_mul] at this
    by_contra c
    exact h1 (Circle.ext (mul_right_cancel₀ c (this.symm.trans (one_mul _).symm)))
  by_cases hμ : Antitone μ
  swap; · simp [nd μ hμ, dominantSchur, hμ]
  have := rec_uniq (f := fun μ => (δnh v μ : ℂ)⁻¹ * W (tμ n v μ) - W 1 * dominantSchur μ y) (lam := fun r => es r y)
    (by rw [es, show powersetCard n (univ : Finset (Fin n)) = {univ} by
      simpa using powersetCard_self (univ : Finset (Fin n))]; simp [prod_ne_zero_iff, h0])
    (w := fun _ => 1) (fun _ => one_pos) (fun ν hν r hr => by
      obtain ⟨T, rfl⟩ := exT r hr
      have := integral_eq_CT_mul_sum_powersetCard T (fun x => W (tμ n v ν * x)) (fun k hk g => by rw [← mul_assoc, hK k hk]) fun u hu S => by
        rw [show tμ n v ν * (u * tμ n v (ind S)) = tμ n v ν * u * (tμ n v ν)⁻¹ * (tμ n v ν * tμ n v (ind S)) by group,
          hW _ (conj_mem_sphericalWhittakerSubgroup hν hu).1, addChar_supA_eq_one_of_unram hψ (conj_mem_sphericalWhittakerSubgroup hν hu)]; simp
      rw [he, mul_assoc] at this
      replace this := mul_left_cancel₀ (by exact_mod_cast (zero_lt_CT T).ne') this
      simp only [Complex.ofReal_one, one_mul, sum_sub_distrib, ← mul_sum, ← pieri hν h0, mul_sub]
      rw [mul_left_comm, this, mul_left_comm, mul_sum]
      simp [δnh_add, tμ_add, mul_assoc, mul_left_comm])
    (fun μ => by
      by_cases x : Antitone μ
      · exact .inr ⟨1, x, rfl⟩
      · simp [nd μ x, dominantSchur, x])
    (by simp [δnh_zero, dominantSchur, antitone_const, show schur (0 : Fin n → ℤ) y = 1 from schur_zero y,
      show Antitone (0 : Fin n → ℤ) from antitone_const]) μ hμ
  rw [sub_eq_zero, inv_mul_eq_iff_eq_mul₀ (d0 μ)] at this
  rw [this]; ring
theorem cartan_dom (g : GL (Fin n) (Fv F v)) : ∃ k ∈ IntegralGLSubgroup v (Fin n), ∃ μ, ∃ k' ∈ IntegralGLSubgroup v (Fin n), g = k * tμ n v μ * k' := by
  obtain ⟨k, a, t, k', b, rfl⟩ := cartan_GL g
  obtain ⟨μ, k0, c, e⟩ := exists_diagonal_eq_uniformizerPow_mul_integral t
  exact ⟨k, a, μ, _, mul_mem c b, by rw [e]; group⟩
theorem spherical_eigenfunction_eq_zero {lam : ℕ → ℂ} (hl : lam n ≠ 0) {ω : GL (Fin n) (Fv F v) → ℂ}
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, ω (g * k) = ω g ∧ ω (k * g) = ω g)
    (he : ∀ T g, ∫ k : IntegralGLSubgroup v (Fin n), ω (g * (k * tμ n v (ind T))) ∂normalizedHaar _ Set.univ = HeckeFormulaConstant v T * lam T.card * ω g)
    (h1 : ω 1 = 0) (g) : ω g = 0 := by
  have sy : ∀ μ : Fin n → ℤ, ∃ σ : Equiv.Perm (Fin n), Antitone (μ ∘ σ) ∧ ω (tμ n v μ) = ω (tμ n v (μ ∘ σ)) := fun μ =>
    ⟨Tuple.sort (-μ), fun a b l => neg_le_neg_iff.1 (Tuple.monotone_sort (-μ) l), by
      rw [← tμ_perm, (hK _ (permGL_mem _) _).1, (hK _ (inv_mem (permGL_mem _)) _).2]⟩
  have := rec_uniq (f := fun μ => ω (tμ n v μ)) hl (w := fun S => (δnh v (ind S))⁻¹) (fun S => inv_pos.2 (δnh_pos _))
    (fun ν hν r hr => by
      obtain ⟨T, rfl⟩ := exT r hr
      have := integral_eq_CT_mul_sum_powersetCard T (fun x => ω (tμ n v ν * x)) (fun k hk g => by rw [← mul_assoc, (hK k hk _).1]) fun u hu S => by
        rw [show tμ n v ν * (u * tμ n v (ind S)) = tμ n v ν * u * (tμ n v ν)⁻¹ * (tμ n v ν * tμ n v (ind S)) by group,
          (hK _ (conj_mem_sphericalWhittakerSubgroup hν hu).2 _).2]
      rw [he, mul_assoc] at this
      simpa only [tμ_add] using mul_left_cancel₀ (by exact_mod_cast (zero_lt_CT T).ne') this)
    (fun μ => .inr (sy μ)) (by simpa using h1)
  obtain ⟨k, a, μ, k', b, rfl⟩ := cartan_dom g
  obtain ⟨σ, p, q⟩ := sy μ
  rw [(hK _ b _).1, (hK _ a _).2, q, this _ p]
end LocalHarmonicAnalysis.Sph
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def LowerBorel (n : ℕ) (v : Pl F) : Subgroup (GL (Fin n) (Fv F v)) where
  carrier := {g | g.val.BlockTriangular OrderDual.toDual}
  one_mem' := blockTriangular_one
  mul_mem' := fun a b => a.mul b
  inv_mem' := fun {g} h => by
    have := g.invertible
    simpa using blockTriangular_inv_of_blockTriangular h
theorem mem_lowerBorel_iff {g : GL (Fin n) (Fv F v)} : g ∈ LowerBorel n v ↔ ∀ a b, a < b → g.val a b = 0 :=
  ⟨fun h _ _ l => h l, fun h _ _ l => h _ _ l⟩
theorem torus_mem_lowerBorel (μ) : tμ n v μ ∈ LowerBorel n v := mem_lowerBorel_iff.2 fun _ _ l => diagonal_apply_ne _ l.ne
def PartialIwahori (n : ℕ) (v : Pl F) (c : ℕ) : Subgroup (GL (Fin n) (Fv F v)) := IntegralGLSubgroup v (Fin n) ⊓
  ⨅ (i : Fin n) (_ : (i : ℕ) < c), (IntegralGLSubgroup v (Fin n)).comap (MulAut.conj (tμ n v (ind (Iic i)))).toMonoidHom
theorem mem_partialIwahori_iff {c : ℕ} {k : GL (Fin n) (Fv F v)} :
    k ∈ PartialIwahori n v c ↔ k ∈ IntegralGLSubgroup v (Fin n) ∧ ∀ a b : Fin n, (b : ℕ) < c → b < a → ‖k.val a b‖ < 1 := by
  simp only [PartialIwahori, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine and_congr_right fun hk => ⟨fun h a b x y => ?_, fun h i x => mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, by
    simp [norm_det_K hk, (tμ n v _).det_ne_zero]⟩⟩
  · have := (mem_integralGLSubgroup.1 (h b x)).1 a b
    rw [show ‖_‖ = _ from norm_tμ_conj _ k a b] at this
    rw [norm_lt_one_iff, ← one_div, le_div_iff₀' (residueCard_pos₃ v)]
    simpa [ind, y.not_ge] using this
  · rw [show ‖_‖ = _ from norm_tμ_conj _ k a b]
    by_cases e : b ≤ i ∧ i < a
    · have := (norm_lt_one_iff _).1 (h a b (lt_of_le_of_lt e.1 x) (e.1.trans_lt e.2))
      rw [← one_div, le_div_iff₀' (residueCard_pos₃ v)] at this
      simpa [ind, e.1, e.2.not_ge] using this
    · refine mul_le_one₀ ((zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)).2 ?_) (norm_nonneg _) ((mem_integralGLSubgroup.1 hk).1 a b)
      simp only [ind, mem_Iic]; split_ifs with p q <;> first | omega | exact (e ⟨p, not_le.1 q⟩).elim
theorem PC_le_integralGL (c) : PartialIwahori n v c ≤ IntegralGLSubgroup v (Fin n) := inf_le_left
theorem PC_le_PC_of_le {c c'} (h : c ≤ c') : PartialIwahori n v c' ≤ PartialIwahori n v c := fun _ x =>
  mem_partialIwahori_iff.2 ⟨x.1, fun a b y => (mem_partialIwahori_iff.1 x).2 a b (y.trans_le h)⟩
theorem principalCongruence_le_partialIwahori (c) {m} (hm : 0 < m) : PrincipalCongruenceSubgroupGL v (Fin n) m ≤ PartialIwahori n v c := fun k h => mem_partialIwahori_iff.2 ⟨principalCongruenceSubgroupGL_le₄ _ h, fun a b _ y => by
  have := (principalCongruenceSubgroupGL_anti hm h).1 a b
  rw [Matrix.sub_apply, one_apply_ne y.ne', sub_zero, pow_one] at this
  exact (norm_lt_one_iff _).2 this⟩
theorem isOpen_PC (c) : IsOpen (PartialIwahori n v c : Set (GL (Fin n) (Fv F v))) :=
  Subgroup.isOpen_mono (principalCongruence_le_partialIwahori c one_pos) (principalCongruenceSubgroupGL_open 1)
theorem isCompact_PC (c) : IsCompact (PartialIwahori n v c : Set (GL (Fin n) (Fv F v))) :=
  integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_PC c)) (PC_le_integralGL c)
theorem sphericalWhittaker_le_partialIwahori (c) : SphericalWhittakerSubgroup n v ≤ PartialIwahori n v c := fun k h => mem_partialIwahori_iff.2 ⟨h.2, fun a b _ y => by
  rw [h.1 a b y.le, one_apply_ne y.ne']; simp⟩
theorem sum_lt {ι : Type} {s : Finset ι} {f : ι → Fv F v} {M : ℝ} (h0 : 0 < M) (h : ∀ i ∈ s, ‖f i‖ < M) :
    ‖∑ i ∈ s, f i‖ < M := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simpa
  · obtain ⟨i, a, b⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ne f
    exact b.trans_lt (h i a)
theorem norm_mul_lt_one₂ {x y : Fv F v} (h : ‖x‖ ≤ 1 ∧ ‖y‖ < 1 ∨ ‖x‖ < 1 ∧ ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; have := norm_nonneg x; have := norm_nonneg y
  rcases h with h | h <;> nlinarith [h.1, h.2]
def w0 (n : ℕ) (v : Pl F) : GL (Fin n) (Fv F v) := permGL _ Fin.revPerm
theorem perm_sq {σ : Equiv.Perm (Fin n)} (h : ∀ i, σ (σ i) = i) : (permGL (Fv F v) σ)⁻¹ = permGL _ σ :=
  inv_eq_of_mul_eq_one_right (Units.ext (Matrix.ext fun i j => by
    rw [mul_permGL, ← one_mul (permGL _ σ), mul_permGL, h]))
theorem w0_inv : (w0 n v)⁻¹ = w0 n v := perm_sq Fin.rev_rev
theorem w0_K : w0 n v ∈ IntegralGLSubgroup v (Fin n) := permGL_mem _
theorem w0_conj (g : GL (Fin n) (Fv F v)) (a b) : (w0 n v * g * w0 n v).val a b = g.val a.rev b.rev := by
  nth_rw 1 [← w0_inv]; rw [w0, mul_permGL, permGL_inv_mul]; rfl
theorem exists_lowerBorel_iwasawa_decomposition (g : GL (Fin n) (Fv F v)) : ∃ b ∈ LowerBorel n v, ∃ k ∈ IntegralGLSubgroup v (Fin n), g = b * k := by
  obtain ⟨u, μ, k, a, b, e⟩ := iwasawa_GL (w0 n v * g)
  refine ⟨w0 n v * (u * tμ n v μ) * w0 n v, mem_lowerBorel_iff.2 fun i j l => ?_, _, mul_mem (inv_mem w0_K) a, by
    rw [mul_assoc, mul_inv_cancel_left, mul_assoc, ← e]; nth_rw 1 [← w0_inv]; simp⟩
  have := Fin.rev_lt_rev.2 l
  rw [w0_conj, mul_t, b _ _ this.le, one_apply_ne this.ne', zero_mul]
def r1 (x y : Fin n → Fv F v) (h : y ⬝ᵥ x = 0) : GL (Fin n) (Fv F v) :=
  ⟨1 + vecMulVec x y, 1 - vecMulVec x y, by simp [mul_sub, add_mul, vecMulVec_mul_vecMulVec, h],
    by simp [mul_add, sub_mul, vecMulVec_mul_vecMulVec, h]⟩
theorem r1_mul (x y : Fin n → Fv F v) (h) (g : GL (Fin n) (Fv F v)) (a b) :
    (r1 x y h * g).val a b = g.val a b + x a * (y ᵥ* g.val) b := by
  simp [r1, add_mul, vecMulVec_mul, vecMulVec_apply]
theorem r1_K {x y : Fin n → Fv F v} (h) (hx : ∀ a, ‖x a‖ ≤ 1) (hy : ∀ a, ‖y a‖ ≤ 1) : r1 x y h ∈ IntegralGLSubgroup v (Fin n) := by
  have : ∀ a b, ‖vecMulVec x y a b‖ ≤ 1 := fun a b => by
    rw [vecMulVec_apply, norm_mul]; exact mul_le_one₀ (hx a) (norm_nonneg _) (hy b)
  exact mem_integralGLSubgroup.2 ⟨fun a b => norm_add_le_of_le_local (IsIntegralMatrix₃.one a b) (this a b), fun a b => norm_sub_le_of_le_local (IsIntegralMatrix₃.one a b) (this a b)⟩
theorem r1_mem_lowerBorel {x y : Fin n → Fv F v} (h) (H : ∀ a b, a < b → x a * y b = 0) : r1 x y h ∈ LowerBorel n v :=
  mem_lowerBorel_iff.2 fun a b l => by simp [r1, vecMulVec_apply, H a b l, one_apply_ne l.ne]
theorem clr {k : GL (Fin n) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin n)) {j c : Fin n} (h : ‖k.val j c‖ = 1) :
    ∃ u ∈ LowerBorel n v, u ∈ IntegralGLSubgroup v (Fin n) ∧ ∃ r : Fin n → Fv F v, (∀ a, ‖r a‖ ≤ 1) ∧ (∀ a ≤ j, r a = 0) ∧
      (∀ a b, (u * k).val a b = k.val a b + r a * k.val j b) ∧ ∀ a, j < a → (u * k).val a c = 0 := by
  have n0 : k.val j c ≠ 0 := fun z => by simp [z] at h
  let r : Fin n → Fv F v := fun a => if j < a then -(k.val a c / k.val j c) else 0
  have r1' : ∀ a, ‖r a‖ ≤ 1 := fun a => by
    simp only [r]; split_ifs
    exacts [by simpa [h] using (mem_integralGLSubgroup.1 hk).1 a c, by simp]
  have e : ∀ a b, (r1 r (Pi.single j 1) (by simp [r]) * k).val a b = k.val a b + r a * k.val j b := fun a b => by
    simp [r1_mul]
  refine ⟨_, r1_mem_lowerBorel _ fun a b l => ?_, r1_K _ r1' fun a => ?_, r, r1', fun a l => if_neg l.not_gt, e, fun a l => by
    simp [e, r, l, n0]⟩
  · by_cases z : b = j
    · simp [r, z, (z ▸ l).not_gt]
    · simp [z]
  · rw [Pi.single_apply]; split_ifs <;> simp
def LowerBorelPartialIwahoriCell (c : ℕ) : Set (GL (Fin n) (Fv F v)) := {g | ∃ b ∈ LowerBorel n v, ∃ k ∈ PartialIwahori n v c, g = b * k}
def HasUnitEntryInColumn (c : Fin n) (l : ℕ) (k : GL (Fin n) (Fv F v)) : Prop := ∃ a : Fin n, c ≤ a ∧ (a : ℕ) < l ∧ ‖k.val a c‖ = 1
def E' (c : Fin n) (l : ℕ) : Set (GL (Fin n) (Fv F v)) := {g | ∃ b ∈ LowerBorel n v, ∃ k ∈ PartialIwahori n v c, g = b * k ∧ HasUnitEntryInColumn c l k}
theorem n1 {k : GL (Fin n) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin n)) {a b} (h : ‖k.val a b‖ ≠ 1) : ‖k.val a b‖ < 1 :=
  lt_of_le_of_ne ((mem_integralGLSubgroup.1 hk).1 a b) h
theorem HasUnitEntryInColumn.of_mul {c : Fin n} {l} {x k : GL (Fin n) (Fv F v)} (hx : x ∈ PartialIwahori n v c) (hk : k ∈ IntegralGLSubgroup v (Fin n))
    (t : ∀ a b : Fin n, (a : ℕ) < l → l ≤ b → x.val a b = 0) (h : HasUnitEntryInColumn c l (x * k)) : HasUnitEntryInColumn c l k := by
  obtain ⟨a, p, q, r⟩ := h
  by_contra z
  refine (sum_lt one_pos fun b _ => ?_).ne r
  rcases lt_or_ge b c with y | y
  · exact norm_mul_lt_one₂ (.inr ⟨(mem_partialIwahori_iff.1 hx).2 a b y (y.trans_le p), (mem_integralGLSubgroup.1 hk).1 b c⟩)
  rcases lt_or_ge (b : ℕ) l with w | w
  · exact norm_mul_lt_one₂ (.inl ⟨(mem_integralGLSubgroup.1 hx.1).1 a b, n1 hk fun e => z ⟨b, y, w, e⟩⟩)
  · simp [t a b q w]
theorem HasUnitEntryInColumn.top (c : Fin n) {k : GL (Fin n) (Fv F v)} (hk : k ∈ PartialIwahori n v c) : HasUnitEntryInColumn c n k :=
  HasUnitEntryInColumn.of_mul (inv_mem hk) hk.1 (fun _ b _ y => (b.2.not_ge y).elim) ⟨c, le_rfl, c.2, by simp⟩
theorem mem_E' {c : Fin n} {l} {b k : GL (Fin n) (Fv F v)} (hb : b ∈ LowerBorel n v) (hk : k ∈ PartialIwahori n v c) :
    b * k ∈ E' c l ↔ HasUnitEntryInColumn c l k := by
  refine ⟨fun ⟨b', x, k', y, e, z⟩ => ?_, fun h => ⟨b, hb, k, hk, rfl, h⟩⟩
  have : k' * k⁻¹ = b'⁻¹ * b := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, e]; simp
  refine HasUnitEntryInColumn.of_mul (mul_mem y (inv_mem hk)) hk.1 (fun a a' p q => ?_) (by simpa using z)
  rw [this]; exact mem_lowerBorel_iff.1 (mul_mem (inv_mem x) hb) a a' (show (a : ℕ) < a' by omega)
theorem HasUnitEntryInColumn.right {c : Fin n} {l} {k p : GL (Fin n) (Fv F v)} (hk : k ∈ PartialIwahori n v c) (hp : p ∈ PartialIwahori n v (c + 1))
    (h : HasUnitEntryInColumn c l (k * p)) : HasUnitEntryInColumn c l k := by
  obtain ⟨a, x, y, r⟩ := h
  by_contra z
  refine (sum_lt one_pos fun b _ => ?_).ne r
  rcases lt_trichotomy b c with w | rfl | w
  · exact norm_mul_lt_one₂ (.inr ⟨(mem_partialIwahori_iff.1 hk).2 a b w (w.trans_le x), (mem_integralGLSubgroup.1 hp.1).1 b c⟩)
  · exact norm_mul_lt_one₂ (.inr ⟨n1 hk.1 fun e => z ⟨a, x, y, e⟩, (mem_integralGLSubgroup.1 hp.1).1 b b⟩)
  · exact norm_mul_lt_one₂ (.inl ⟨(mem_integralGLSubgroup.1 hk.1).1 a b, (mem_partialIwahori_iff.1 hp).2 b c (by omega) w⟩)
def sw (c j : Fin n) : GL (Fin n) (Fv F v) := (permGL _ (Equiv.swap c j))⁻¹
theorem sw_mul_apply (c j : Fin n) (g : GL (Fin n) (Fv F v)) (a b) : (sw c j * g).val a b = g.val (Equiv.swap c j a) b :=
  permGL_inv_mul _ _ _ _
theorem swapPermMatrixGL_mul_self (c j : Fin n) : (sw (v := v) c j)⁻¹ = sw c j := by rw [sw, inv_inv, perm_sq (by simp)]
theorem sw_PC_of_le {c j : Fin n} (h : c ≤ j) : sw (v := v) c j ∈ PartialIwahori n v c := mem_partialIwahori_iff.2 ⟨inv_mem (permGL_mem _), fun a b x y => by
  rw [← mul_one (sw c j), sw_mul_apply, Units.val_one, one_apply_ne]; · simp
  simp only [Equiv.swap_apply_def, ne_eq, Fin.ext_iff, Fin.le_def, Fin.lt_def] at *
  split_ifs <;> omega⟩
theorem cells {c : Fin n} {k : GL (Fin n) (Fv F v)} (hk : k ∈ PartialIwahori n v c) : ∃ j, c ≤ j ∧ ‖k.val j c‖ = 1 ∧
    (∀ a, c ≤ a → ‖k.val a c‖ = 1 → j ≤ a) ∧ ∃ u ∈ LowerBorel n v, ∃ p ∈ PartialIwahori n v (c + 1), k = u * sw c j * p := by
  classical
  obtain ⟨j, j1, j2⟩ := (univ.filter fun a => c ≤ a ∧ ‖k.val a c‖ = 1).exists_min_image id
    (let ⟨a, x, _, y⟩ := HasUnitEntryInColumn.top c hk; ⟨a, by simp [x, y]⟩)
  simp only [mem_filter, mem_univ, true_and, id] at j1 j2
  obtain ⟨u, u1, u2, r, r1, r2, e, z⟩ := clr hk.1 j1.2
  refine ⟨j, j1.1, j1.2, fun a x y => j2 a ⟨x, y⟩, u⁻¹, inv_mem u1, sw c j * (u * k), mem_partialIwahori_iff.2
    ⟨mul_mem (sw_PC_of_le j1.1).1 (mul_mem u2 hk.1), fun a b x y => ?_⟩, by
      rw [mul_assoc, ← mul_assoc (sw c j), ← swapPermMatrixGL_mul_self c j, swapPermMatrixGL_mul_self, show sw c j * sw c j = 1 by nth_rw 1 [← swapPermMatrixGL_mul_self]; simp]; simp⟩
  have cj : (c : ℕ) ≤ j := j1.1
  have y' : (b : ℕ) < a := y
  rw [sw_mul_apply]
  rcases (show (b : ℕ) < c ∨ b = c by simp only [Fin.ext_iff]; omega) with w | rfl
  · rw [e]
    refine norm_add_lt_of_lt_local ((mem_partialIwahori_iff.1 hk).2 _ b w ?_) (norm_mul_lt_one₂ (.inl ⟨r1 _, (mem_partialIwahori_iff.1 hk).2 j b w (by show (b : ℕ) < j; omega)⟩))
    simp only [Equiv.swap_apply_def, Fin.lt_def]; split_ifs <;> omega
  · have s : b ≤ Equiv.swap b j a ∧ Equiv.swap b j a ≠ j := by
      simp only [Equiv.swap_apply_def, Fin.le_def, ne_eq, Fin.ext_iff]; split_ifs <;> omega
    rcases lt_or_gt_of_ne s.2 with l | l
    · rw [e, r2 _ l.le, zero_mul, add_zero]; exact n1 hk.1 fun q => (j2 _ ⟨s.1, q⟩).not_gt l
    · simp [z _ l]
theorem E'_top (c : Fin n) : E' (v := v) c n = LowerBorelPartialIwahoriCell c :=
  Set.ext fun _ => ⟨fun ⟨b, x, k, y, e, _⟩ => ⟨b, x, k, y, e⟩, fun ⟨b, x, k, y, e⟩ => ⟨b, x, k, y, e, HasUnitEntryInColumn.top c y⟩⟩
theorem E'_bot (c : Fin n) : E' (v := v) c (c + 1) = LowerBorelPartialIwahoriCell (c + 1) := Set.ext fun _ => by
  constructor
  · rintro ⟨b, x, k, y, rfl, a, p, q, r⟩
    obtain ⟨j, j1, -, j2, u, u1, p', p1, rfl⟩ := cells y
    obtain rfl : j = c := le_antisymm ((j2 a p r).trans (by show (a : ℕ) ≤ c; omega)) j1
    refine ⟨_, mul_mem x u1, p', p1, ?_⟩
    rw [show sw (v := v) j j = 1 from Units.ext (Matrix.ext fun a b => by rw [← mul_one (sw j j), sw_mul_apply]; simp)]; group
  · rintro ⟨b, x, k, y, rfl⟩
    obtain ⟨a, p, -, r⟩ := HasUnitEntryInColumn.top c (PC_le_PC_of_le (Nat.le_succ _) y)
    exact ⟨b, x, k, PC_le_PC_of_le (Nat.le_succ _) y, rfl, a, p, Nat.lt_succ_of_le (not_lt.1 fun z =>
      ((mem_partialIwahori_iff.1 y).2 a c (by omega) z).ne r), r⟩
def Crit (c : ℕ) (g : GL (Fin n) (Fv F v)) : Prop := ∀ i : Fin n, (i : ℕ) < c → ∀ x : Fin n → Fv F v,
  (∀ a, i < a → x a = 0) → ∀ M, (∀ b ≤ i, ‖(x ᵥ* g.val) b‖ ≤ M) → ∀ b, ‖(x ᵥ* g.val) b‖ ≤ M
theorem Crit.left {c} {b g : GL (Fin n) (Fv F v)} (hb : b ∈ LowerBorel n v) (h : Crit c g) : Crit c (b * g) := fun i hi x hx => by
  rw [Units.val_mul, ← vecMul_vecMul]
  refine h i hi _ fun a l => (sum_eq_zero fun j _ => ?_ : ∑ j, x j * b.val j a = 0)
  rcases lt_or_ge i j with y | y
  · rw [hx j y, zero_mul]
  · rw [mem_lowerBorel_iff.1 hb j a (y.trans_lt l), mul_zero]
theorem crit_of_mem_partialIwahori {c} {p : GL (Fin n) (Fv F v)} (hp : p ∈ PartialIwahori n v c) : Crit c p := fun i hi x hx M hM b => by
  by_contra k
  have l : M < ‖x ᵥ* p.val‖ := (not_le.1 k).trans_le (norm_le_pi_norm _ b)
  have l0 : 0 < ‖x ᵥ* p.val‖ := ((norm_nonneg _).trans (hM i le_rfl)).trans_lt l
  refine ((pi_norm_lt_iff l0).2 fun a => ?_).not_ge (norm_vecMul_le (mem_integralGLSubgroup.1 hp.1).1 x)
  rcases lt_or_ge i a with y | y
  · simpa [hx a y] using l0
  rw [show x a = ((x ᵥ* p.val) ᵥ* (p⁻¹).val) a by simp]
  refine sum_lt l0 fun j _ => ?_
  rw [norm_mul]
  rcases le_or_gt j i with z | z
  · exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 hp.1).2 j a)).trans_lt ((hM j z).trans_lt l)
  · exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ j) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_right l0
      ((mem_partialIwahori_iff.1 (inv_mem hp)).2 j a (lt_of_le_of_lt y hi) (y.trans_lt z)))
theorem mem_EE_iff_crit {c} (hc : c ≤ n) {g : GL (Fin n) (Fv F v)} : g ∈ LowerBorelPartialIwahoriCell c ↔ Crit c g := by
  refine ⟨by rintro ⟨b, x, k, y, rfl⟩; exact (crit_of_mem_partialIwahori y).left x, fun h => ?_⟩
  induction c with
  | zero => exact let ⟨b, x, k, y, e⟩ := exists_lowerBorel_iwasawa_decomposition g; ⟨b, x, k, mem_partialIwahori_iff.2 ⟨y, by simp⟩, e⟩
  | succ c ih =>
    obtain ⟨b, x, k, y, rfl⟩ := ih (by omega) fun i hi => h i (by omega)
    rw [← E'_bot ⟨c, hc⟩]
    refine ⟨b, x, k, y, rfl, ⟨c, hc⟩, le_rfl, by simp, not_not.1 fun z => ?_⟩
    have h' := h.left (inv_mem x) ⟨c, hc⟩ (by simp) (Pi.single ⟨c, hc⟩ 1) (fun a l => Pi.single_eq_of_ne l.ne' _)
      (qv v)⁻¹
    have e : ∀ b, (Pi.single (⟨c, hc⟩ : Fin n) 1 ᵥ* k.val) b = k.val ⟨c, hc⟩ b := fun b => by simp
    rw [inv_mul_cancel_left] at h'
    simp only [e, ← norm_lt_one_iff] at h'
    replace h' := h' fun b l => l.lt_or_eq.elim (fun w => (mem_partialIwahori_iff.1 y).2 _ b w w) fun e => by
      rw [e]; exact n1 y.1 z
    have := sum_lt (s := univ) one_pos fun j _ => norm_mul_lt_one₂ (.inr ⟨h' j, (mem_integralGLSubgroup.1 y.1).2 j ⟨c, hc⟩⟩)
    rw [← mul_apply, k.mul_inv] at this
    simp at this
theorem Crit.of_t {c} {g : GL (Fin n) (Fv F v)} {μ : Fin n → ℤ} (hμ : Antitone μ) (h : Crit c (g * tμ n v μ)) :
    Crit c g := fun i hi x hx M hM b => by
  rcases le_or_gt b i with l | l
  · exact hM b l
  have e : ∀ b, ‖(x ᵥ* (g * tμ n v μ).val) b‖ = ‖(x ᵥ* g.val) b‖ * qv v ^ (-μ b) := fun b => by
    rw [Units.val_mul, ← vecMul_vecMul, tμ, diagonalGL_val, vecMul_diagonal, norm_mul, norm_unif_zpow]
  have q := one_lt_residueCard₇ v
  have M0 := (norm_nonneg _).trans (hM i le_rfl)
  have := h i hi x hx (M * qv v ^ (-μ i)) (fun j z => by
    rw [e]; exact mul_le_mul (hM j z) (zpow_le_zpow_right₀ q.le (neg_le_neg (hμ z))) (by positivity) M0) b
  rw [e] at this
  exact le_of_mul_le_mul_right (this.trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ q.le (neg_le_neg (hμ l.le))) M0)) (by positivity)
end LocalHarmonicAnalysis.Sph
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem norm_unif_lt_one : ‖(unif v).val‖ < 1 := by rw [norm_unif]; exact inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)
theorem div_u {x : Fv F v} (h : ‖x‖ < 1) : ‖(unif v ^ (-1 : ℤ)).val * x‖ ≤ 1 := by
  rw [norm_mul, norm_unif_zpow, neg_neg, zpow_one]
  exact (mul_le_mul_of_nonneg_left ((norm_lt_one_iff _).1 h) (residueCard_pos₃ v).le).trans_eq (mul_inv_cancel₀ (residueCard_ne_zero₄ v))
theorem row_reduction {h : GL (Fin n) (Fv F v)} (hi : IsIntegralMatrix₃ v h.val) (hd : ‖h.val.det‖ = (qv v)⁻¹) (i : Fin n)
    {η : Fin n → Fv F v} (h1 : ∀ a, i ≤ a → η a = 0) (h2 : ∀ a, ‖η a‖ ≤ 1)
    (h3 : ∀ b, ‖h.val i b + (η ᵥ* h.val) b‖ < 1) : ∃ u ∈ LowerBorel n v, u ∈ IntegralGLSubgroup v (Fin n) ∧ ∃ k ∈ IntegralGLSubgroup v (Fin n),
      h = u * tμ n v (Pi.single i 1) * k ∧ (∀ a ≠ i, ∀ b, k.val a b = h.val a b) ∧
      ∀ b, k.val i b = (unif v ^ (-1 : ℤ)).val * (h.val i b + (η ᵥ* h.val) b) := by
  have z : η ⬝ᵥ Pi.single i 1 = 0 := by simp [h1 i le_rfl]
  have uK := r1_K z (fun a => by rw [Pi.single_apply]; split_ifs <;> simp) h2
  have e : ∀ a b, (tμ n v (-Pi.single i 1) * (r1 _ η z * h)).val a b = (unif v ^ (-Pi.single i 1 : Fin n → ℤ) a).val *
      (h.val a b + (Pi.single i 1 : Fin n → Fv F v) a * (η ᵥ* h.val) b) := fun a b => by rw [t_mul, r1_mul]
  have e1 : ∀ a ≠ i, ∀ b, (tμ n v (-Pi.single i 1) * (r1 _ η z * h)).val a b = h.val a b := fun a x b => by simp [e, x]
  have e2 : ∀ b, (tμ n v (-Pi.single i 1) * (r1 _ η z * h)).val i b =
      (unif v ^ (-1 : ℤ)).val * (h.val i b + (η ᵥ* h.val) b) := fun b => by rw [e]; simp
  refine ⟨_, inv_mem (r1_mem_lowerBorel z fun a b l => ?_), inv_mem uK, _, mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩, by
    rw [tμ_neg]; group, e1, e2⟩
  · by_cases x : a = i
    · rw [h1 b (x ▸ l.le), mul_zero]
    · simp [x]
  · by_cases x : a = i
    · rw [x, e2]; exact div_u (h3 b)
    · rw [e1 a x]; exact hi a b
  · simp only [Units.val_mul, det_mul, norm_mul, norm_det_K uK, hd, norm_det_tμ]; simp [residueCard_ne_zero₄]
theorem pt_type {c j i : Fin n} (cj : c ≤ j) (ji : j ≤ i) {ξ : Fin n → Fv F v} (x0 : ∀ b ≤ c, ξ b = 0)
    (x1 : ∀ b, ‖ξ b‖ ≤ 1) (x2 : ∀ b, i < b → ‖ξ b‖ < 1) (x3 : j < i → ‖ξ i‖ = 1) (z : ξ ⬝ᵥ Pi.single c 1 = 0) :
    ∃ u ∈ LowerBorel n v, u ∈ IntegralGLSubgroup v (Fin n) ∧ ∃ k ∈ PartialIwahori n v c, sw c j * r1 _ ξ z * tμ n v (Pi.single c 1) =
      u * tμ n v (Pi.single i 1) * k ∧ ∀ l, HasUnitEntryInColumn c l k ↔ (i : ℕ) < l := by
  have rK := r1_K z (fun a => by rw [Pi.single_apply]; split_ifs <;> simp) x1
  have hK := mul_mem (sw_PC_of_le (v := v) cj).1 rK
  generalize hh : sw c j * r1 _ ξ z * tμ n v (Pi.single c 1) = h
  have hi : IsIntegralMatrix₃ v h.val := hh ▸ (mem_integralGLSubgroup.1 hK).1.mul (t_int fun a => by rw [Pi.single_apply]; split_ifs <;> simp)
  have hd : ‖h.val.det‖ = (qv v)⁻¹ := by
    rw [← hh, Units.val_mul, det_mul, norm_mul, norm_det_K hK, norm_det_tμ]; simp
  have sc : ∀ a, Equiv.swap c j a = c ↔ a = j := fun a => by rw [Equiv.swap_apply_eq_iff]; simp
  have e1 : ∀ b, h.val j b = if b = c then (unif v).val else ξ b := fun b => by
    rw [← hh, mul_t, sw_mul_apply]; split_ifs with y
    · simp [r1, y, vecMulVec_apply, x0]
    · simp [r1, y, vecMulVec_apply, one_apply_ne (Ne.symm y)]
  have e2 : ∀ a ≠ j, ∀ b, h.val a b = if a = Equiv.swap c j b then 1 else 0 := fun a x b => by
    have := mt (sc a).1 x
    rw [← hh, mul_t, sw_mul_apply]
    simp only [r1, Matrix.add_apply, vecMulVec_apply, Pi.single_eq_of_ne this, zero_mul, add_zero, one_apply,
      Equiv.swap_apply_eq_iff]
    split_ifs with y
    · rw [Pi.single_eq_of_ne (by rintro rfl; exact x (by simpa using y))]; simp
    · simp
  have hv : ∀ (η : Fin n → Fv F v) b, (η ᵥ* h.val) b = η j * h.val j b + if b = c then 0 else η (Equiv.swap c j b) :=
    fun η b => by
      rw [vecMul, dotProduct, ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun a x => by rw [e2 a (ne_of_mem_erase x)]]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_erase, mem_univ, and_true, ne_eq,
        Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, ite_not]
  have sb : ∀ b, b ≠ c → j ≤ Equiv.swap c j b → Equiv.swap c j b = b ∧ j < b := fun b x y => by
    simp only [Equiv.swap_apply_def, Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff] at *
    split_ifs at * <;> omega
  obtain ⟨η, p1, p2, p3, p4⟩ : ∃ η : Fin n → Fv F v, (∀ a, i ≤ a → η a = 0) ∧ (∀ a, ‖η a‖ ≤ 1) ∧
      ‖h.val i c + (η ᵥ* h.val) c‖ = (qv v)⁻¹ ∧ ∀ b ≠ c, h.val i b + (η ᵥ* h.val) b = 0 ∨
        i < b ∧ ‖h.val i b + (η ᵥ* h.val) b‖ < 1 := by
    rcases ji.eq_or_lt with rfl | ji
    · refine ⟨fun a => if a < j then -ξ (Equiv.swap c j a) else 0, fun a l => if_neg l.not_gt, fun a => by
        beta_reduce; split_ifs <;> simp [x1], by simp [hv, e1, norm_unif], fun b y => ?_⟩
      simp only [hv, e1, if_neg y, lt_irrefl, if_false, zero_mul, zero_add, Equiv.swap_apply_self]
      split_ifs with w
      exacts [.inl (by simp), .inr ⟨(sb b y (not_lt.1 w)).2, by simpa using x2 b (sb b y (not_lt.1 w)).2⟩]
    · have n0 : ξ i ≠ 0 := fun w => by simpa [w] using x3 ji
      refine ⟨fun a => if a = j then -(ξ i)⁻¹ else if a < i then (ξ i)⁻¹ * ξ (Equiv.swap c j a) else 0,
        fun a l => by beta_reduce; rw [if_neg (ji.trans_le l).ne', if_neg l.not_gt], fun a => by
          beta_reduce; split_ifs <;> simp [x1, x3 ji], by simp [hv, e1, e2 i ji.ne', ji.ne', norm_unif, x3 ji], fun b y => ?_⟩
      have si : Equiv.swap c j i = i := Equiv.swap_apply_of_ne_of_ne (cj.trans_lt ji).ne' ji.ne'
      have : Equiv.swap c j b ≠ j := by rw [Ne, Equiv.swap_apply_eq_iff]; simpa using y
      simp only [hv, e1, e2 i ji.ne', if_neg y, if_true, if_neg this, Equiv.swap_apply_self]
      by_cases w : Equiv.swap c j b < i
      · rw [if_neg w.ne', if_pos w]; simp
      · obtain ⟨s1, -⟩ := sb b y (ji.le.trans (not_lt.1 w))
        rw [s1] at w ⊢
        rw [if_neg w]
        rcases (not_lt.1 w).eq_or_lt with rfl | l
        · simp [n0]
        · exact .inr ⟨l, by simpa [l.ne, x3 ji] using x2 b l⟩
  obtain ⟨u, u1, u2, k, k1, e, k2, k3⟩ := row_reduction hi hd i p1 p2 fun b => by
    by_cases y : b = c
    · rw [y, p3]; exact inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)
    · exact (p4 b y).elim (fun w => by simp [w]) (·.2)
  have kc : ∀ a, ‖k.val a c‖ = 1 ↔ a = i := fun a => by
    refine ⟨fun w => not_not.1 fun y => ?_, by rintro rfl; rw [k3, norm_mul, p3, norm_unif_zpow]; simp [residueCard_ne_zero₄]⟩
    rw [k2 a y] at w
    by_cases x : a = j
    · rw [x, e1, if_pos rfl] at w; exact norm_unif_lt_one.ne w
    · simp [e2 a x, x] at w
  refine ⟨u, u1, u2, k, mem_partialIwahori_iff.2 ⟨k1, fun a b x y => ?_⟩, e, fun l =>
    ⟨fun ⟨a, _, q, r⟩ => (kc a).1 r ▸ q, fun q => ⟨i, cj.trans ji, q, (kc i).2 rfl⟩⟩⟩
  have bc : b < c := x
  by_cases w : a = i
  · rw [w, k3, (p4 b bc.ne).resolve_right fun q => (q.1.trans bc).not_ge (cj.trans ji)]; simp
  · rw [k2 a w]
    by_cases w' : a = j
    · simp [w', e1, bc.ne, x0 b bc.le]
    · rw [e2 a w', Equiv.swap_apply_of_ne_of_ne bc.ne (bc.trans_le cj).ne, if_neg y.ne']; simp
abbrev κ (c : Fin n) := {p : Fin n × Fin n // p.1 ≤ c ∧ c < p.2}
def UpperRightBlockMatrix₂ {c : Fin n} (A : κ c → Fv F v) : Matrix (Fin n) (Fin n) (Fv F v) :=
  of fun a b => if h : a ≤ c ∧ c < b then A ⟨(a, b), h⟩ else 0
variable {c : Fin n}
theorem MA_mul_MA (A A' : κ c → Fv F v) : UpperRightBlockMatrix₂ A * UpperRightBlockMatrix₂ A' = 0 := Matrix.ext fun a b => by
  rw [mul_apply]
  refine sum_eq_zero fun x _ => ?_
  rcases le_or_gt x c with l | l
  exacts [by simp [UpperRightBlockMatrix₂, l.not_gt], by simp [UpperRightBlockMatrix₂, l.not_ge]]
theorem upperRightBlockMatrix_add (A A' : κ c → Fv F v) : UpperRightBlockMatrix₂ (A + A') = UpperRightBlockMatrix₂ A + UpperRightBlockMatrix₂ A' := Matrix.ext fun a b => by
  simp only [UpperRightBlockMatrix₂, of_apply, Matrix.add_apply]; split_ifs <;> simp
def xA (A : κ c → Fv F v) : GL (Fin n) (Fv F v) :=
  ⟨1 + UpperRightBlockMatrix₂ A, 1 - UpperRightBlockMatrix₂ A, by simp [mul_sub, add_mul, MA_mul_MA], by simp [mul_add, sub_mul, MA_mul_MA]⟩
theorem xA_add (A A' : κ c → Fv F v) : xA (A + A') = xA A * xA A' :=
  Units.ext (by simp [xA, mul_add, add_mul, MA_mul_MA, upperRightBlockMatrix_add, add_assoc])
theorem xA_mem_sphericalWhittakerSubgroup {A : κ c → Fv F v} (h : ∀ p, ‖A p‖ ≤ 1) : xA A ∈ SphericalWhittakerSubgroup n v := mem_sphericalWhittakerSubgroup (fun a b l => by
    simp [xA, UpperRightBlockMatrix₂, show ¬ (a ≤ c ∧ c < b) from fun x => (x.1.trans_lt x.2).not_ge l]) fun a b =>
  norm_add_le_of_le_local (IsIntegralMatrix₃.one a b) (by simp only [UpperRightBlockMatrix₂, of_apply]; split_ifs; exacts [h _, by simp])
theorem xA_cont : Continuous (xA (v := v) (c := c)) := by
  have : ∀ a b, Continuous fun A : κ c → Fv F v => UpperRightBlockMatrix₂ A a b := fun a b => by
    simp only [UpperRightBlockMatrix₂, of_apply]; split_ifs <;> fun_prop
  exact cont_gl (fun a b => continuous_const.add (this a b)) fun a b => continuous_const.sub (this a b)
theorem xA_t (A : κ c → Fv F v) : xA A * tμ n v (ind (Iic c)) =
    tμ n v (ind (Iic c)) * xA ((unif v ^ (-1 : ℤ)).val • A) := Units.ext (Matrix.ext fun a b => by
  rw [mul_t, t_mul]
  simp only [xA, UpperRightBlockMatrix₂, Matrix.add_apply, of_apply, add_mul, mul_add]
  congr 1
  · by_cases z : a = b
    · subst z; simp
    · simp [one_apply_ne z]
  · split_ifs with h
    · simp [ind, h.1, h.2.not_ge]
    · simp)
theorem t_comm {g : GL (Fin n) (Fv F v)} {μ : Fin n → ℤ} (h : ∀ a b, μ a ≠ μ b → g.val a b = 0) :
    g * tμ n v μ = tμ n v μ * g := Units.ext (Matrix.ext fun a b => by
  rw [mul_t, t_mul]
  by_cases e : μ a = μ b
  · rw [e, mul_comm]
  · simp [h a b e])
theorem pt_bad {j} (cj : c ≤ j) {A : κ c → Fv F v} {p : κ c} (h1 : p.1.1 < c) (h2 : ¬ ‖A p‖ < 1) :
    sw c j * xA A * tμ n v (ind (Iic c)) ∉ LowerBorelPartialIwahoriCell c := fun h => by
  have e : ∀ b, (Pi.single p.1.1 1 ᵥ* (sw c j * xA A * tμ n v (ind (Iic c))).val) b =
      (xA A).val p.1.1 b * (unif v ^ ind (Iic c) b).val := fun b => by
    rw [single_one_vecMul, row_apply, mul_t, sw_mul_apply, Equiv.swap_apply_of_ne_of_ne h1.ne (h1.trans_le cj).ne]
  have := (mem_EE_iff_crit c.2.le).1 h p.1.1 h1 (Pi.single p.1.1 1) (fun a l => Pi.single_eq_of_ne l.ne' _) (qv v)⁻¹
    (fun b l => by
      have := (l.trans_lt h1).le
      rw [e, norm_mul, show ind (Iic c) b = 1 by simp [ind, this], zpow_one, norm_unif]
      exact mul_le_of_le_one_left (inv_residueCard_pos₂ v).le (by simpa [xA, UpperRightBlockMatrix₂, this.not_gt] using IsIntegralMatrix₃.one (v := v) p.1.1 b)) p.1.2
  rw [e] at this
  exact h2 ((norm_lt_one_iff _).2 (by
    simpa [xA, UpperRightBlockMatrix₂, p.2, ind, p.2.2.not_ge, one_apply_ne (h1.trans p.2.2).ne] using this))
theorem pt_good {j i} (cj : c ≤ j) (ji : j ≤ i) {A : κ c → Fv F v} (h0 : ∀ p, ‖A p‖ ≤ 1)
    (h1 : ∀ p : κ c, p.1.1 < c ∨ i < p.1.2 → ‖A p‖ < 1) (h2 : j < i → ‖UpperRightBlockMatrix₂ A c i‖ = 1) :
    ∃ u ∈ LowerBorel n v, u ∈ IntegralGLSubgroup v (Fin n) ∧ ∃ k ∈ PartialIwahori n v c, (∀ l, HasUnitEntryInColumn c l k ↔ (i : ℕ) < l) ∧ ∃ p ∈ PartialIwahori n v (c + 1),
      sw c j * xA A * tμ n v (ind (Iic c)) = tμ n v (ind (Iio c)) * (u * (tμ n v (Pi.single i 1) * (k * p))) := by
  have x0 : ∀ b ≤ c, UpperRightBlockMatrix₂ A c b = 0 := fun b l => by simp [UpperRightBlockMatrix₂, l.not_gt]
  have z : UpperRightBlockMatrix₂ A c ⬝ᵥ Pi.single c 1 = 0 := by simp [x0]
  obtain ⟨u, u1, u2, k, k1, e, k2⟩ := pt_type cj ji x0 (fun b => by
    simp only [UpperRightBlockMatrix₂, of_apply]; split_ifs; exacts [h0 _, by simp]) (fun b l => by
    simp only [UpperRightBlockMatrix₂, of_apply]; split_ifs; exacts [h1 _ (.inr l), by simp]) h2 z
  let A' : κ c → Fv F v := fun p => if p.1.1 < c then A p else 0
  have e1 : xA A = r1 _ _ z * xA A' := Units.ext (Matrix.ext fun a b => by
    have : UpperRightBlockMatrix₂ A c ᵥ* UpperRightBlockMatrix₂ A' = 0 := funext fun b => congrFun (congrFun (MA_mul_MA A A') c) b
    rw [r1_mul]
    simp only [xA, vecMul_add, this, vecMul_one, add_zero, Matrix.add_apply, add_assoc, Pi.single_apply]
    congr 1
    by_cases w : a = c
    · subst w; simp [UpperRightBlockMatrix₂, A']
    · simp only [UpperRightBlockMatrix₂, of_apply, A', if_neg w, zero_mul, add_zero]; split_ifs with x y
      exacts [rfl, (y (lt_of_le_of_ne x.1 w)).elim, rfl])
  refine ⟨u, u1, u2, k, k1, k2, _, sphericalWhittaker_le_partialIwahori _ (xA_mem_sphericalWhittakerSubgroup (A := (unif v ^ (-1 : ℤ)).val • A') fun p => ?_), ?_⟩
  · simp only [A', Pi.smul_apply, smul_eq_mul]; split_ifs with x
    exacts [div_u (h1 p (.inl x)), by simp]
  · have e2 : ind (Iic c) = ind (Iio c) + Pi.single c 1 := funext fun a => by
      rcases lt_trichotomy a c with l | rfl | l <;> simp [ind, *, le_of_lt, ne_of_lt, ne_of_gt, not_lt_of_gt, not_le_of_gt]
    have e3 := t_comm (g := sw c j * r1 _ _ z) (μ := ind (Iio c)) fun a b ne => by
      have : Equiv.swap c j a ≠ b ∧ (Equiv.swap c j a = c → b ≤ c) := by
        simp only [ind, mem_Iio, Equiv.swap_apply_def, Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff] at *
        split_ifs at * <;> omega
      rw [sw_mul_apply]
      by_cases w : Equiv.swap c j a = c
      · simp [r1, vecMulVec_apply, one_apply_ne this.1, x0 b (this.2 w)]
      · simp [r1, vecMulVec_apply, one_apply_ne this.1, w]
    rw [e1, mul_assoc, mul_assoc, xA_t, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    nth_rw 1 [e2]
    rw [tμ_add, ← mul_assoc, e3, mul_assoc _ _ (tμ n v (Pi.single c 1)), e]; group
theorem iwahori {p : GL (Fin n) (Fv F v)} (hp : p ∈ PartialIwahori n v (c + 1)) : ∃ A : κ c → Fv F v, (∀ x, ‖A x‖ ≤ 1) ∧
    ∃ h ∈ PartialIwahori n v (c + 1), p * tμ n v (ind (Iic c)) = xA A * tμ n v (ind (Iic c)) * h := by
  let E : Matrix (Fin n) (Fin n) (Fv F v) := diagonal fun b => if c < b then 1 else 0
  have iE : IsIntegralMatrix₃ v E := fun a b => by simp only [E, diagonal_apply]; split_ifs <;> simp
  have i1 := mem_integralGLSubgroup.1 hp.1
  let A : κ c → Fv F v := fun x => (p.val * E * (p⁻¹).val) x.1.1 x.1.2
  have iA : ∀ x, ‖A x‖ ≤ 1 := fun x => (i1.1.mul iE).mul i1.2 _ _
  have m := mul_mem (inv_mem (sphericalWhittaker_le_partialIwahori (c + 1) (xA_mem_sphericalWhittakerSubgroup iA))) hp
  have key : ∀ a b, a ≤ c → c < b → ‖((xA A)⁻¹ * p).val a b‖ < 1 := fun a b x y => by
    have : ((xA A)⁻¹ * p).val a b = (p.val * (E * (p⁻¹).val * (1 - E)) * p.val) a b := by
      have e1 : (UpperRightBlockMatrix₂ A * p.val) a b = (p.val * E * (p⁻¹).val * E * p.val) a b := by
        rw [mul_apply, mul_apply]
        refine sum_congr rfl fun y _ => ?_
        simp only [UpperRightBlockMatrix₂, of_apply, E, mul_diagonal, x, true_and]; split_ifs <;> simp [A, E]
      have e2 : p.val * (E * (p⁻¹).val * (1 - E)) * p.val = p.val * E - p.val * E * (p⁻¹).val * E * p.val := by
        simp only [mul_sub, sub_mul, mul_one, Matrix.mul_assoc, Units.inv_mul]
      rw [e2, Matrix.sub_apply, ← e1, show ((xA A)⁻¹ * p).val = (1 - UpperRightBlockMatrix₂ A) * p.val from rfl, sub_mul]
      simp [E, y]
    rw [this, mul_apply]
    refine sum_lt one_pos fun y _ => norm_mul_lt_one₂ (.inr ⟨?_, i1.1 _ _⟩)
    rw [mul_apply]
    refine sum_lt one_pos fun z _ => norm_mul_lt_one₂ (.inl ⟨i1.1 _ _, ?_⟩)
    rw [show 1 - E = diagonal fun b => if c < b then 0 else 1 from by
      rw [← diagonal_one, diagonal_sub]; congr 1; funext b; split_ifs <;> simp, mul_diagonal, diagonal_mul]
    split_ifs with s t <;> simp only [mul_zero, zero_mul, norm_zero, one_pos, one_mul, mul_one]
    exact (mem_partialIwahori_iff.1 (inv_mem hp)).2 z y (Nat.lt_succ_of_le (not_lt.1 t)) ((not_lt.1 t).trans_lt s)
  have nm : ∀ a b, ‖((tμ n v (ind (Iic c)))⁻¹ * ((xA A)⁻¹ * p) * tμ n v (ind (Iic c))).val a b‖ =
      qv v ^ (ind (Iic c) a - ind (Iic c) b) * ‖((xA A)⁻¹ * p).val a b‖ := fun a b => by
    have := norm_tμ_conj (-ind (Iic c)) ((xA A)⁻¹ * p) a b
    rwa [tμ_neg, inv_inv, Pi.neg_apply, Pi.neg_apply, neg_sub_neg] at this
  have le1 : ∀ a b, ¬ (a ≤ c ∧ c < b) → qv v ^ (ind (Iic c) a - ind (Iic c) b) ≤ 1 := fun a b e => by
    refine (zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)).2 ?_
    simp only [ind, mem_Iic]; split_ifs with p q <;> first | omega | exact (e ⟨p, not_le.1 q⟩).elim
  refine ⟨A, iA, (tμ n v (ind (Iic c)))⁻¹ * ((xA A)⁻¹ * p) * tμ n v (ind (Iic c)), mem_partialIwahori_iff.2 ⟨mem_integralGL_iff_norm_det.2
    ⟨fun a b => ?_, by
      rw [Units.val_mul, det_mul, Units.val_mul _ (_ * p), det_mul, norm_mul, norm_mul, norm_det_K m.1]
      simp [(tμ n v _).det_ne_zero]⟩, fun a b x y => ?_⟩, by group⟩
  · rw [nm]
    by_cases e : a ≤ c ∧ c < b
    · have := (norm_lt_one_iff _).1 (key a b e.1 e.2)
      replace this := (mul_le_mul_of_nonneg_left this (residueCard_pos₃ v).le).trans_eq (mul_inv_cancel₀ (residueCard_ne_zero₄ v))
      rwa [show ind (Iic c) a - ind (Iic c) b = 1 by simp [ind, e.1, e.2.not_ge], zpow_one]
    · exact mul_le_one₀ (le1 a b e) (norm_nonneg _) ((mem_integralGLSubgroup.1 m.1).1 a b)
  · rw [nm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (le1 a b fun e => e.2.not_ge (Nat.le_of_lt_succ x))).trans_lt
      ((mem_partialIwahori_iff.1 m).2 a b x y)
end LocalHarmonicAnalysis.Sph
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {Φ : GL (Fin n) (Fv F v) → ℂ}
structure LΦ (Φ : GL (Fin n) (Fv F v) → ℂ) : Prop where
  one : Φ 1 = 1
  rK : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, Φ (g * k) = Φ g
  lB : ∀ b ∈ LowerBorel n v, ∀ g, Φ (b * g) = Φ b * Φ g
theorem LΦ.K (h : LΦ Φ) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : Φ k = 1 := by rw [← one_mul k, h.rK k hk, h.one]
def LowerBorelInducedSpace (Φ : GL (Fin n) (Fv F v) → ℂ) : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ) where
  carrier := {f | FSmooth f ∧ ∀ b ∈ LowerBorel n v, ∀ g, f (b * g) = Φ b * f g}
  zero_mem' := ⟨FSmooth.zero, by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, fun x y g => by simp [a.2 x y, b.2 x y, mul_add]⟩
  smul_mem' := fun c _ a => ⟨a.1.smul c, fun x y g => by simp [a.2 x y, mul_left_comm]⟩
theorem rInv_LP : IsRightInvariantSpace (LowerBorelInducedSpace Φ) := fun g _ h => ⟨h.1.rt g, fun b x y => by simp [mul_assoc, h.2 b x]⟩
abbrev ρL (Φ : GL (Fin n) (Fv F v) → ℂ) : Representation ℂ (GL (Fin n) (Fv F v)) (LowerBorelInducedSpace Φ) := rInv_LP.rep
theorem ρL_smooth : Smooth (ρL Φ) := fun f => by
  convert f.2.1 using 1
  simp only [FSmooth, Subtype.ext_iff, IsRightInvariantSpace.rep_val]
def Fix (c : ℕ) (x : LowerBorelInducedSpace Φ) : Prop := ∀ p ∈ PartialIwahori n v c, ρL Φ p x = x
theorem Fix.app {c} {x : LowerBorelInducedSpace Φ} (h : Fix c x) {p} (hp : p ∈ PartialIwahori n v c) (g) : x.1 (g * p) = x.1 g :=
  congrFun (congrArg Subtype.val (h p hp)) g
theorem E'_left {c : Fin n} {l} {b g : GL (Fin n) (Fv F v)} (hb : b ∈ LowerBorel n v) : b * g ∈ E' c l ↔ g ∈ E' c l := by
  have : ∀ b ∈ LowerBorel n v, ∀ g ∈ E' c l, b * g ∈ E' c l := by
    rintro b hb _ ⟨b', x, k, y, rfl, z⟩; exact ⟨_, mul_mem hb x, k, y, by group, z⟩
  exact ⟨fun h => by simpa using this _ (inv_mem hb) _ h, this b hb g⟩
theorem E'_right {c : Fin n} {l} {p g : GL (Fin n) (Fv F v)} (hp : p ∈ PartialIwahori n v (c + 1)) :
    g * p ∈ E' c l ↔ g ∈ E' c l := by
  have : ∀ p ∈ PartialIwahori n v (c + 1), ∀ g ∈ E' c l, g * p ∈ E' c l := by
    rintro p hp _ ⟨b', x, k, y, rfl, z⟩
    have m := mul_mem y (PC_le_PC_of_le (Nat.le_succ _) hp)
    exact ⟨_, x, _, m, by group, HasUnitEntryInColumn.right m (inv_mem hp) (by simpa using z)⟩
  exact ⟨fun h => by simpa using this _ (inv_mem hp) _ h, this p hp g⟩
theorem ind_right (h : LΦ Φ) {c : Fin n} {l p} (hp : p ∈ PartialIwahori n v (c + 1)) (g) :
    (E' c l).indicator Φ (g * p) = (E' c l).indicator Φ g := by
  classical simp only [Set.indicator_apply, E'_right hp, h.rK p hp.1]
def CellIndicatorVector (h : LΦ Φ) (c : Fin n) (l : ℕ) : LowerBorelInducedSpace Φ := ⟨(E' c l).indicator Φ,
  smooth_iff_exists_open_subgroup.2 ⟨_, isOpen_PC (c + 1), fun p hp => funext (ind_right h hp)⟩, fun b x g => by
    classical simp only [Set.indicator_apply, E'_left x, h.lB b x, mul_ite, mul_zero]⟩
theorem fix_succ_FF (h : LΦ Φ) (c : Fin n) (l) : Fix (c + 1) (CellIndicatorVector h c l) := fun _ hp => Subtype.ext (funext (ind_right h hp))
theorem FF_apply_of_mem_PC (h : LΦ Φ) {c : Fin n} {l i : ℕ} {k} (hk : k ∈ PartialIwahori n v c) (e : HasUnitEntryInColumn c l k ↔ i < l) :
    (CellIndicatorVector h c l).1 k = if i < l then 1 else 0 := by
  have := mem_E' (l := l) (one_mem _) hk
  rw [one_mul, e] at this
  classical simp only [CellIndicatorVector, Set.indicator_apply, this, h.K hk.1]
theorem adU (Φ : GL (Fin n) (Fv F v) → ℂ) (c : ℕ) : AD (ρL Φ) (PartialIwahori n v c) fun _ => 1 := ⟨ρL_smooth, isCompact_PC c, chr_one _⟩
def AveragedTorusOperator (Φ : GL (Fin n) (Fv F v) → ℂ) (c : Fin n) : Module.End ℂ (LowerBorelInducedSpace Φ) :=
  av (adU Φ (c + 1)) ∘ₗ ρL Φ (tμ n v (ind (Iic c)))
variable {c : Fin n}
theorem fix_succ_UU (x : LowerBorelInducedSpace Φ) : Fix (c + 1) (AveragedTorusOperator Φ c x) := fun _ hp => by simpa [AveragedTorusOperator] using smul_action_average (adU Φ _) hp _
theorem linear_UU_of_invariant (l : LowerBorelInducedSpace Φ →ₗ[ℂ] ℂ) (hl : ∀ u ∈ SphericalWhittakerSubgroup n v, ∀ y, l (ρL Φ u y) = l y) {x} (hx : Fix (c + 1) x) :
    l (AveragedTorusOperator Φ c x) = l (ρL Φ (tμ n v (ind (Iic c))) x) := map_average_eq_of_forall (adU Φ _) l fun p hp => by
  obtain ⟨A, a, h, b, e⟩ := iwahori hp
  rw [one_smul, ← Module.End.mul_apply, ← map_mul, e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    hx h b, hl (xA A) (xA_mem_sphericalWhittakerSubgroup a)]
def kk (c : Fin n) (m : ℕ) (p : κ c) : ℤ := if p.1.1 < c ∨ m ≤ p.1.2 then -1 else 0
def ValuationBox (v : Pl F) (k : κ c → ℤ) : Set (κ c → Fv F v) := {A | ∀ p, ‖A p‖ ≤ qv v ^ k p}
theorem measurableSet_valuationBox (k : κ c → ℤ) : MeasurableSet (ValuationBox v k) := by
  simp only [ValuationBox, Set.ofPred_forall]
  exact MeasurableSet.iInter fun p => (meas_ball _).preimage (measurable_pi_apply p)
theorem measureReal_Bx (k : κ c → ℤ) : (Measure.pi fun _ => localFieldHaar v).real (ValuationBox v k) = qv v ^ ∑ p, k p := by
  rw [Measure.real, show Measure.pi _ (ValuationBox v k) = _ from pi_box k, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le]
theorem isCompact_valuationBox_zero : IsCompact (ValuationBox v (0 : κ c → ℤ)) := by
  convert vec_ball_compact (v := v) (ι := κ c) 1 using 1
  simp [ValuationBox, vec_ball_eq]
theorem UU_apply_eq_integral {x : LowerBorelInducedSpace Φ} (hx : Fix (c + 1) x) (g) : (AveragedTorusOperator Φ c x).1 g =
    ∫ A in ValuationBox v (0 : κ c → ℤ), x.1 (g * xA A * tμ n v (ind (Iic c))) ∂Measure.pi fun _ => localFieldHaar v := by
  have ct : ∀ y : LowerBorelInducedSpace Φ, IntegrableOn (fun A : κ c → Fv F v => y.1 (g * xA A)) (ValuationBox v 0) (Measure.pi fun _ => localFieldHaar v) :=
    fun y => (y.2.1.isLocallyConstant.continuous.comp (continuous_const.mul xA_cont)).continuousOn.integrableOn_compact isCompact_valuationBox_zero
  let D : LowerBorelInducedSpace Φ →ₗ[ℂ] ℂ :=
    { toFun := fun y => ∫ A in ValuationBox v (0 : κ c → ℤ), y.1 (g * xA A) ∂Measure.pi fun _ => localFieldHaar v
      map_add' := fun y y' => integral_add (ct y) (ct y')
      map_smul' := fun a y => integral_const_mul _ _ }
  have e1 : D (AveragedTorusOperator Φ c x) = (AveragedTorusOperator Φ c x).1 g := by
    change ∫ _ in _, _ ∂_ = _
    rw [setIntegral_congr_fun (measurableSet_valuationBox _) (g := fun _ => (AveragedTorusOperator Φ c x).1 g) fun A hA =>
      (fix_succ_UU x).app (sphericalWhittaker_le_partialIwahori _ (xA_mem_sphericalWhittakerSubgroup fun p => by simpa using hA p)) g]
    simp [measureReal_Bx]
  rw [← e1]
  refine map_average_eq_of_forall (adU Φ _) D fun p hp => ?_
  obtain ⟨A, a, h, b, e⟩ := iwahori hp
  have := (measurePreserving_add_right (Measure.pi fun _ => localFieldHaar v) A).setIntegral_preimage_emb
    (measurableEmbedding_addRight A) (fun B => x.1 (g * xA B * tμ n v (ind (Iic c)))) (ValuationBox v 0)
  rw [show (· + A) ⁻¹' ValuationBox v 0 = ValuationBox v 0 from Set.ext fun B => by
    simp only [ValuationBox, Set.mem_preimage, Set.mem_ofPred_eq, Pi.zero_apply, zpow_zero, Pi.add_apply]
    refine forall_congr' fun p => ⟨fun z => ?_, fun z => norm_add_le_of_le_local z (a p)⟩
    have := norm_sub_le_of_le_local z (a p)
    rwa [add_sub_cancel_right] at this] at this
  rw [← this]
  change ∫ _ in _, _ ∂_ = _
  congr 1; funext B
  simp only [one_smul, IsRightInvariantSpace.rep_val, rightTranslate_apply₂, mul_assoc, e, xA_add]
  simp only [← mul_assoc, hx.app b]
theorem sum_kk {m : ℕ} (h1 : c < m) (h2 : m ≤ n) : ∑ p, kk c m p = -(c * (n - c - 1) + (n - m)) := by
  have : ∑ p, kk c m p = ∑ a : Fin n, ∑ b : Fin n, if a ≤ c ∧ c < b then (if a < c ∨ m ≤ b then -1 else 0) else 0 := by
    rw [← sum_product', ← sum_filter]
    exact (sum_subtype _ (by simp) fun p : Fin n × Fin n => if p.1 < c ∨ m ≤ (p.2 : ℕ) then (-1 : ℤ) else 0).symm
  rw [this, sum_congr rfl (g := fun a => (if a ∈ Iio c then -((n : ℤ) - c - 1) else 0) + if a = c then -((n : ℤ) - m) else 0)]
  · rw [sum_add_distrib, sum_ite_mem]; simp; ring
  intro a _
  rcases lt_trichotomy a c with l | rfl | l
  · simp only [l.le, l, true_and, true_or, if_true, mem_Iio, l.ne, if_false, add_zero, ← mem_Ioi, sum_ite_mem]
    have := c.2
    simp; omega
  · rw [sum_congr rfl (g := fun b : Fin n => if b ∈ univ.filter (fun b : Fin n => m ≤ b) then (-1 : ℤ) else 0) fun b _ => by
      simp only [le_refl, true_and, lt_irrefl, false_or, mem_filter, mem_univ, Fin.lt_def]; split_ifs <;> omega]
    have : (univ.filter fun b : Fin n => m ≤ b).card = n - m := by
      rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]; congr 1; ext b
      simp only [Finset.mem_map, mem_filter, mem_univ, true_and, mem_Ico]
      exact ⟨by rintro ⟨x, y, rfl⟩; exact ⟨y, x.2⟩, fun y => ⟨⟨b, y.2⟩, y.1, rfl⟩⟩
    rw [sum_ite_mem, univ_inter]; simp [this, h2]
  · simp [l.not_ge, l.not_gt, l.ne']
def bb (Φ : GL (Fin n) (Fv F v) → ℂ) (c i : Fin n) : ℂ := Φ (tμ n v (ind (Iio c))) * Φ (tμ n v (Pi.single i 1)) *
  (qv v ^ (-(c * (n - c - 1) + (n - (i + 1))) : ℤ) : ℝ)
theorem UU_FF_apply_sw (h : LΦ Φ) {j} (cj : c ≤ j) (l : ℕ) : (AveragedTorusOperator Φ c (CellIndicatorVector h c l)).1 (sw c j) =
    ∑ i ∈ Ici j, if (i : ℕ) < l then (if j < i then 1 - (qv v : ℂ)⁻¹ else 1) * bb Φ c i else 0 := by
  classical
  have sub : ∀ m, ValuationBox v (kk c m) ⊆ ValuationBox v 0 := fun m A hA p => (hA p).trans
    (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by simp only [kk, Pi.zero_apply]; split_ifs <;> omega))
  have vol : ∀ m (z : ℂ), ∫ A in ValuationBox v (0 : κ c → ℤ), (ValuationBox v (kk c m)).indicator (fun _ => z) A
      ∂(Measure.pi fun _ => localFieldHaar v) = (qv v ^ ∑ p, kk c m p : ℝ) * z := fun m z => by
    rw [setIntegral_indicator (measurableSet_valuationBox _), Set.inter_eq_right.2 (sub m)]; simp [measureReal_Bx]
  have : IsFiniteMeasure ((Measure.pi fun _ => localFieldHaar v).restrict (ValuationBox v (0 : κ c → ℤ))) :=
    isFiniteMeasure_restrict.2 isCompact_valuationBox_zero.measure_lt_top.ne
  have it : ∀ m (z : ℂ), Integrable ((ValuationBox v (kk c m)).indicator fun _ => z)
    ((Measure.pi fun _ => localFieldHaar v).restrict (ValuationBox v (0 : κ c → ℤ))) := fun m z => (integrable_const _).indicator (measurableSet_valuationBox _)
  let z : Fin n → ℂ := fun i => if (i : ℕ) < l then Φ (tμ n v (ind (Iio c))) * Φ (tμ n v (Pi.single i 1)) else 0
  rw [UU_apply_eq_integral (fix_succ_FF h c l), setIntegral_congr_fun (measurableSet_valuationBox _) (g := fun A => ∑ i ∈ Ici j,
    ((ValuationBox v (kk c (i + 1))).indicator (fun _ => z i) A - (ValuationBox v (kk c i)).indicator (fun _ => if j < i then z i else 0) A)),
    integral_finsetSum _ fun i _ => by exact (it _ _).sub (it _ _)]
  · refine sum_congr rfl fun i hi => ?_
    have ci : (c : ℕ) ≤ i := cj.trans (mem_Ici.1 hi)
    rw [integral_sub (it _ _) (it _ _), vol, vol, sum_kk (by omega) i.2]
    by_cases x : j < i
    · have : (c : ℕ) < i := cj.trans_lt x
      rw [sum_kk this i.2.le, show (-(c * (n - c - 1) + (n - i)) : ℤ) = -(c * (n - c - 1) + (n - (i + 1))) + -1 by ring,
        zpow_add₀ (residueCard_ne_zero₄ v)]
      simp only [z, bb, x, if_true]; split_ifs <;> push_cast <;> simp <;> ring
    · simp only [z, bb, x, if_false]; split_ifs <;> push_cast <;> simp; ring
  intro A hA
  have h0 : ∀ p, ‖A p‖ ≤ 1 := fun p => by simpa using hA p
  have mB : ∀ m, A ∈ ValuationBox v (kk c m) ↔ ∀ p : κ c, p.1.1 < c ∨ m ≤ p.1.2 → ‖A p‖ < 1 := fun m => forall_congr' fun p => by
    simp only [kk]; split_ifs with x
    · rw [norm_lt_one_iff]; simp [x]
    · simp [x, h0]
  by_cases gd : ∀ p : κ c, p.1.1 < c → ‖A p‖ < 1
  · obtain ⟨i, i1, i2⟩ := (insert j (univ.filter fun b => j < b ∧ ‖UpperRightBlockMatrix₂ A c b‖ = 1)).exists_max_image id ⟨j, by simp⟩
    simp only [mem_insert, mem_filter, mem_univ, true_and, id, forall_eq_or_imp] at i1 i2
    have mB' : ∀ m : ℕ, j < m → (A ∈ ValuationBox v (kk c m) ↔ i < m) := fun m hm => by
      rw [mB]
      refine ⟨fun H => not_le.1 fun x => ?_, fun H p => ?_⟩
      · obtain ⟨y, y'⟩ := i1.resolve_left (by rintro rfl; omega)
        exact (H ⟨(c, i), le_rfl, cj.trans_lt y⟩ (.inr x)).ne (by simpa [UpperRightBlockMatrix₂, cj.trans_lt y] using y')
      · rintro (x | x)
        · exact gd p x
        rcases p.2.1.lt_or_eq with y | y
        · exact gd p y
        refine lt_of_le_of_ne (h0 p) fun e => (i2.2 p.1.2 ⟨by show (j : ℕ) < _; omega, ?_⟩).not_gt (by show (i : ℕ) < _; omega)
        obtain ⟨⟨a, b⟩, r⟩ := p
        obtain rfl : a = c := y
        simpa [UpperRightBlockMatrix₂, r.2] using e
    obtain ⟨u, u1, u2, k, k1, k2, p, p1, e⟩ := pt_good cj i2.1 h0
      (fun p x => (mB (i + 1)).1 ((mB' _ (Nat.lt_succ_of_le i2.1)).2 (Nat.lt_succ_self _)) p x)
      fun x => (i1.resolve_left x.ne').2
    beta_reduce
    rw [e, (CellIndicatorVector h c l).2.2 _ (torus_mem_lowerBorel _), (CellIndicatorVector h c l).2.2 _ u1, (CellIndicatorVector h c l).2.2 _ (torus_mem_lowerBorel _), (fix_succ_FF h c l).app p1,
      FF_apply_of_mem_PC h k1 (k2 l), h.K u2, sum_eq_single i (fun a x y => ?_) (fun x => (x (mem_Ici.2 i2.1)).elim)]
    · rw [Set.indicator_of_mem ((mB' _ (Nat.lt_succ_of_le i2.1)).2 (Nat.lt_succ_self _))]
      by_cases x : j < i
      · rw [Set.indicator_of_notMem fun y => ((mB' _ x).1 y).false]; simp [z]
      · simp [z, x]
    · have ja : (j : ℕ) ≤ a := (mem_Ici.1 x : j ≤ a)
      rcases lt_or_gt_of_ne y with w | w
      · rw [Set.indicator_of_notMem fun y => ((mB' _ (by omega)).1 y).not_ge w]
        by_cases x : j < a
        · rw [Set.indicator_of_notMem fun y => ((mB' _ x).1 y).not_gt w]; simp
        · simp [x]
      · rw [Set.indicator_of_mem ((mB' _ (by omega)).2 (Nat.lt_succ_of_lt w)),
          Set.indicator_of_mem ((mB' _ (i2.1.trans_lt w)).2 w), if_pos (i2.1.trans_lt w), sub_self]
  · push Not at gd
    obtain ⟨p, p1, p2⟩ := gd
    have nB : ∀ m, A ∉ ValuationBox v (kk c m) := fun m x => ((mB m).1 x p (.inl p1)).not_ge p2
    simp only [Set.indicator_of_notMem (nB _), sub_self, sum_const_zero]
    exact Set.indicator_of_notMem (fun (z : _ ∈ E' c l) => let ⟨b, x, k, y, e, _⟩ := z
      pt_bad cj p1 p2.not_gt ⟨b, x, k, y, e⟩) _
theorem LP_ext {x : LowerBorelInducedSpace Φ} (hx : Fix (c + 1) x) (h0 : ∀ g ∉ LowerBorelPartialIwahoriCell (v := v) (n := n) c, x.1 g = 0)
    (h1 : ∀ j, c ≤ j → x.1 (sw c j) = 0) : x = 0 := Subtype.ext (funext fun g => by
  by_cases e : g ∈ LowerBorelPartialIwahoriCell c
  · obtain ⟨b, y, k, z, rfl⟩ := e
    obtain ⟨j, j1, -, -, u, u1, p, p1, rfl⟩ := cells z
    rw [x.2.2 b y, hx.app p1, x.2.2 u u1, h1 j j1]; simp
  · exact h0 g e)
theorem UU_of_notMem_EE {x : LowerBorelInducedSpace Φ} (hx : Fix (c + 1) x) (h0 : ∀ g ∉ LowerBorelPartialIwahoriCell (v := v) (n := n) c, x.1 g = 0) (g) (hg : g ∉ LowerBorelPartialIwahoriCell c) :
    (AveragedTorusOperator Φ c x).1 g = 0 := by
  rw [UU_apply_eq_integral hx, setIntegral_congr_fun (measurableSet_valuationBox _) (g := fun _ => 0) fun A hA => h0 _ fun e => hg ?_, integral_zero]
  obtain ⟨b, y, k, z, e⟩ := (mem_EE_iff_crit c.2.le).2 (((mem_EE_iff_crit c.2.le).1 e).of_t fun a b l => by
    simp only [ind, mem_Iic]; split_ifs with x y <;> first | omega | exact (y (l.trans x)).elim)
  exact ⟨b, y, _, mul_mem z (inv_mem (sphericalWhittaker_le_partialIwahori _ (xA_mem_sphericalWhittakerSubgroup fun p => by simpa using hA p))), by rw [← mul_assoc, ← e]; simp⟩
theorem UU_FF_recursion (h : LΦ Φ) {l : Fin n} (cl : c ≤ l) : (AveragedTorusOperator Φ c - bb Φ c l • 1) (CellIndicatorVector h c (l + 1)) =
    (AveragedTorusOperator Φ c - (bb Φ c l / qv v) • 1) (CellIndicatorVector h c l) := by
  have o : ∀ m, ∀ g ∉ LowerBorelPartialIwahoriCell (v := v) (n := n) c, (CellIndicatorVector h c m).1 g = 0 := fun m g hg =>
    Set.indicator_of_notMem (fun (z : g ∈ E' c m) => let ⟨b, x, k, y, e, _⟩ := z; hg ⟨b, x, k, y, e⟩) _
  rw [← sub_eq_zero]
  refine LP_ext (c := c) (fun p hp => ?_) (fun g hg => ?_) fun j cj => ?_
  · simp [fix_succ_UU _ p hp, fix_succ_FF h c _ p hp]
  · simp [UU_of_notMem_EE (fix_succ_FF h c _) (o _) g hg, o _ g hg]
  have e : ∀ m, (CellIndicatorVector h c m).1 (sw c j) = if (j : ℕ) < m then 1 else 0 := fun m => FF_apply_of_mem_PC h (sw_PC_of_le cj) (by
    have : ∀ a, ‖(sw (v := v) c j).val a c‖ = 1 ↔ a = j := fun a => by
      rw [← mul_one (sw c j), sw_mul_apply, Units.val_one, one_apply]
      split_ifs with x <;> simpa [Equiv.swap_apply_eq_iff] using x
    exact ⟨fun ⟨a, _, q, r⟩ => (this a).1 r ▸ q, fun q => ⟨j, cj, q, (this j).2 rfl⟩⟩)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul,
    Pi.sub_apply, Pi.smul_apply, UU_FF_apply_sw h cj, e, smul_eq_mul]
  rw [sub_sub_sub_comm, ← sum_sub_distrib, sum_congr rfl (g := fun i => if i = l then
    (if j < i then 1 - (qv v : ℂ)⁻¹ else 1) * bb Φ c i else 0) fun a _ => by
      rcases lt_trichotomy a l with x | rfl | x
      · have : (a : ℕ) < l := x
        simp [x.ne, this, this.le, Nat.lt_succ_iff]
      · simp
      · have : (l : ℕ) < a := x
        simp [x.ne', this.not_gt, this.not_ge, Nat.lt_succ_iff], sum_ite_eq']
  rcases lt_trichotomy j l with x | rfl | x
  · have : (j : ℕ) < l := x
    simp [x, x.le, this.le, Nat.lt_succ_iff]; ring
  · simp
  · have : (l : ℕ) < j := x
    simp [x.not_ge, x.not_gt, this.not_ge, Nat.lt_succ_iff]
end LocalHarmonicAnalysis.Sph
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {Φ : GL (Fin n) (Fv F v) → ℂ}
theorem lowerBorel_mul_mem_cell_iff {c} {b g : GL (Fin n) (Fv F v)} (hb : b ∈ LowerBorel n v) : b * g ∈ LowerBorelPartialIwahoriCell c ↔ g ∈ LowerBorelPartialIwahoriCell c := by
  have : ∀ b ∈ LowerBorel n v, ∀ g ∈ LowerBorelPartialIwahoriCell c, b * g ∈ LowerBorelPartialIwahoriCell c := by
    rintro b hb _ ⟨b', x, k, y, rfl⟩; exact ⟨_, mul_mem hb x, k, y, by group⟩
  exact ⟨fun h => by simpa using this _ (inv_mem hb) _ h, this b hb g⟩
theorem mul_partialIwahori_mem_cell_iff {c} {p g : GL (Fin n) (Fv F v)} (hp : p ∈ PartialIwahori n v c) : g * p ∈ LowerBorelPartialIwahoriCell c ↔ g ∈ LowerBorelPartialIwahoriCell c := by
  have : ∀ p ∈ PartialIwahori n v c, ∀ g ∈ LowerBorelPartialIwahoriCell c, g * p ∈ LowerBorelPartialIwahoriCell c := by
    rintro p hp _ ⟨b', x, k, y, rfl⟩; exact ⟨_, x, _, mul_mem y hp, by group⟩
  exact ⟨fun h => by simpa using this _ (inv_mem hp) _ h, this p hp g⟩
theorem indicator_cell_mul_partialIwahori (h : LΦ Φ) {c p} (hp : p ∈ PartialIwahori n v c) (g) : (LowerBorelPartialIwahoriCell c).indicator Φ (g * p) = (LowerBorelPartialIwahoriCell c).indicator Φ g := by
  classical simp only [Set.indicator_apply, mul_partialIwahori_mem_cell_iff hp, h.rK p hp.1]
def fE (h : LΦ Φ) (c : ℕ) : LowerBorelInducedSpace Φ := ⟨(LowerBorelPartialIwahoriCell c).indicator Φ,
  smooth_iff_exists_open_subgroup.2 ⟨_, isOpen_PC c, fun p hp => funext (indicator_cell_mul_partialIwahori h hp)⟩, fun b x g => by
    classical simp only [Set.indicator_apply, lowerBorel_mul_mem_cell_iff x, h.lB b x, mul_ite, mul_zero]⟩
theorem fix_fE (h : LΦ Φ) (c) : Fix c (fE h c) := fun _ hp => Subtype.ext (funext (indicator_cell_mul_partialIwahori h hp))
theorem auxFamily_zero (h : LΦ Φ) : (fE h 0).1 = Φ := funext fun g =>
  Set.indicator_of_mem ((mem_EE_iff_crit (Nat.zero_le _)).2 fun _ h => by simp at h) _
def PP (Φ : GL (Fin n) (Fv F v) → ℂ) (c : Fin n) : ℂ[X] := ∏ l ∈ Ioi c, (X - C (bb Φ c l))
def ShintaniConstantProduct (Φ : GL (Fin n) (Fv F v) → ℂ) (c : Fin n) : ℂ := ∏ l ∈ Ioi c, (bb Φ c c - bb Φ c l / qv v)
theorem chain (h : LΦ Φ) (c : Fin n) : aeval (AveragedTorusOperator Φ c) (PP Φ c) (fE h c) = ShintaniConstantProduct Φ c • fE h (c + 1) := by
  have e0 : CellIndicatorVector h c n = fE h c := Subtype.ext (congrArg (Set.indicator · Φ) (E'_top c))
  have e1 : CellIndicatorVector h c (c + 1) = fE h (c + 1) := Subtype.ext (congrArg (Set.indicator · Φ) (E'_bot c))
  have e2 : CellIndicatorVector h c c = 0 := Subtype.ext (funext fun g => Set.indicator_of_notMem
    (fun (z : g ∈ E' c c) => let ⟨_, _, _, _, _, _, a, b, _⟩ := z; a.not_gt b) _)
  have key : ∀ l : Fin n, c ≤ l → aeval (AveragedTorusOperator Φ c) (∏ i ∈ Ioi l, (X - C (bb Φ c i))) (CellIndicatorVector h c n) =
      aeval (AveragedTorusOperator Φ c) (∏ i ∈ Ioi l, (X - C (bb Φ c i / qv v))) (CellIndicatorVector h c (l + 1)) := fun l => by
    induction l using WellFoundedGT.induction with | _ l ih => ?_
    intro cl
    by_cases x : (l : ℕ) + 1 < n
    · have e : Ioi l = insert ⟨l + 1, x⟩ (Ioi ⟨l + 1, x⟩) := by
        ext a; simp only [mem_Ioi, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
      have l1 : l < ⟨l + 1, x⟩ := Nat.lt_succ_self _
      have r := UU_FF_recursion h (cl.trans l1.le)
      rw [e, prod_insert (by simp), prod_insert (by simp), map_mul, Module.End.mul_apply, ih _ l1 (cl.trans l1.le),
        ← Module.End.mul_apply, ← map_mul, mul_comm, mul_comm (X - _), map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply]
      congr 1
      simpa [Algebra.algebraMap_eq_smul_one] using r
    · rw [show Ioi l = ∅ from by ext a; have := a.2; simp only [mem_Ioi, Fin.lt_def, notMem_empty, iff_false]; omega,
        show (l : ℕ) + 1 = n by have := l.2; omega]; simp
  have r := UU_FF_recursion h (le_refl c)
  rw [e2, map_zero, LinearMap.sub_apply, sub_eq_zero] at r
  rw [← e0, PP, key c le_rfl, Module.End.aeval_apply_of_mem_apply_eq_smul r, e1, ShintaniConstantProduct]
  simp [eval_prod]
theorem aeval_mem {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {A : Submodule ℂ V}
    (h : ∀ x ∈ A, T x ∈ A) (p : ℂ[X]) : ∀ x ∈ A, aeval T p x ∈ A := by
  induction p using Polynomial.induction_on with
  | C a => exact fun x hx => by simpa using A.smul_mem a hx
  | add p q a b => exact fun x hx => by simpa using A.add_mem (a x hx) (b x hx)
  | monomial k a ih => exact fun x hx => by simpa [pow_succ, ← mul_assoc] using ih _ (h x hx)
theorem exists_lower_upper_decomposition {p : GL (Fin n) (Fv F v)} (hp : p ∈ LowerBorelPartialIwahoriCell n) : ∃ b ∈ LowerBorel n v, ∃ u ∈ SphericalWhittakerSubgroup n v, p = b * u := by
  have : ∀ c ≤ n, ∃ b ∈ LowerBorel n v, ∃ k ∈ IntegralGLSubgroup v (Fin n), p = b * k ∧ ∀ j : Fin n, (j : ℕ) < c →
      ‖k.val j j‖ = 1 ∧ ∀ a, j < a → k.val a j = 0 := fun c => by
    induction c with
    | zero => exact fun _ => let ⟨b, x, k, y, e⟩ := exists_lowerBorel_iwasawa_decomposition p; ⟨b, x, k, y, e, by simp⟩
    | succ c ih =>
      intro hc
      obtain ⟨b, x, k, y, rfl, z⟩ := ih (by omega)
      have kc : k ∈ PartialIwahori n v (⟨c, hc⟩ : Fin n) := mem_partialIwahori_iff.2 ⟨y, fun a j l l' => by simp [(z j l).2 a l']⟩
      have : b * k ∈ LowerBorelPartialIwahoriCell ((⟨c, hc⟩ : Fin n) + 1) := let ⟨b, x, k, y, e⟩ := hp; ⟨b, x, k, PC_le_PC_of_le hc y, e⟩
      rw [← E'_bot] at this
      obtain ⟨a, a1, a2, a3⟩ := (mem_E' x kc).1 this
      obtain rfl : a = ⟨c, hc⟩ := le_antisymm (Nat.le_of_lt_succ a2) a1
      obtain ⟨u, u1, u2, r, -, r2, e, w⟩ := clr y a3
      refine ⟨_, mul_mem x (inv_mem u1), _, mul_mem u2 y, by group, fun j l => ?_⟩
      rcases (Nat.le_of_lt_succ l).lt_or_eq with l | l
      · exact ⟨by rw [e, r2 j l.le, zero_mul, add_zero, (z j l).1], fun a l' => by
          rw [e, (z j l).2 a l', (z j l).2 _ l]; simp⟩
      · obtain rfl : j = ⟨c, hc⟩ := Fin.ext l
        exact ⟨by rw [e, r2 _ le_rfl, zero_mul, add_zero, a3], w⟩
  obtain ⟨b, x, k, y, rfl, z⟩ := this n le_rfl
  have n0 : ∀ j, k.val j j ≠ 0 := fun j e => by simpa [e] using (z j j.2).1
  have d : dg (fun j => Units.mk0 _ (n0 j)) ∈ IntegralGLSubgroup v (Fin n) := diagonal_mem_integralGL_iff.2 fun j => (z j j.2).1
  refine ⟨b * dg fun j => Units.mk0 _ (n0 j), mul_mem x (mem_lowerBorel_iff.2 fun _ _ l => diagonal_apply_ne _ l.ne), _,
    Subgroup.mem_inf.2 ⟨fun i j l => ?_, mul_mem (inv_mem d) y⟩, by group⟩
  rw [← diagonalGL_inv₃, Units.val_mul, diagonalGL_val, diagonal_mul]
  rcases l.eq_or_lt with rfl | l
  · simp [n0]
  · simp [(z j j.2).2 i l, one_apply_ne l.ne']
theorem shrink (m : ℕ) : ∃ μ, ∀ u ∈ SphericalWhittakerSubgroup n v, tμ n v μ * u * (tμ n v μ)⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  have an : Antitone fun a : Fin n => -((m : ℤ) * a) := fun a b l => by
    have : (a : ℤ) ≤ b := by exact_mod_cast l
    simp only [neg_le_neg_iff]; gcongr
  refine ⟨_, fun u hu => mem_principalCongruenceSubgroupGL_iff.2 ⟨(conj_mem_sphericalWhittakerSubgroup an hu).2, fun a b => ?_⟩⟩
  rcases le_or_gt b a with l | l
  · rw [Matrix.sub_apply, (conj_mem_sphericalWhittakerSubgroup an hu).1 a b l]; simpa using (pow_pos (inv_residueCard_pos₂ v) m).le
  · rw [Matrix.sub_apply, one_apply_ne l.ne, sub_zero, norm_tμ_conj, inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
    refine (mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ v) _).le ((mem_integralGLSubgroup.1 hu.2).1 a b)).trans
      (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le ?_)
    have : (a : ℤ) + 1 ≤ b := by exact_mod_cast l
    nlinarith [Int.natCast_nonneg m]
theorem LΦ.ne (h : LΦ Φ) {b} (hb : b ∈ LowerBorel n v) : Φ b ≠ 0 := fun e => by
  have := h.lB b hb b⁻¹; rw [mul_inv_cancel, h.one, e] at this; simp at this
theorem gen_open (h : LΦ Φ) {A : Submodule ℂ (LowerBorelInducedSpace Φ)} (hA : ∀ g, ∀ x ∈ A, ρL Φ g x ∈ A) (hf : fE h n ∈ A) (ξ) :
    ξ ∈ A := by
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL ((ρL_smooth ξ).mem_nhds (by simp))
  obtain ⟨μ, hμ⟩ := shrink (v := v) (n := n) m
  let D : AD (ρL Φ) (PrincipalCongruenceSubgroupGL v (Fin n) m) fun _ => 1 := ⟨ρL_smooth, principalCongruenceSubgroupGL_compact m, chr_one _⟩
  have : CompactSpace (PrincipalCongruenceSubgroupGL v (Fin n) m) := isCompact_iff_compactSpace.1 D.c
  obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y ∈ A, (∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, ρL Φ j y = y) ∧ y.1 1 = 1 ∧
      ∀ g, y.1 g ≠ 0 → ∃ b ∈ LowerBorel n v, ∃ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, g = b * j := by
    let y := av D (ρL Φ (tμ n v μ) (fE h n))
    have y0 : y.1 1 ≠ 0 := by
      have oA : IsOpen {j : PrincipalCongruenceSubgroupGL v (Fin n) m | (fE h n).1 (j.1 * tμ n v μ) ≠ 0} := isOpen_ne.preimage
        ((fE h n).2.1.isLocallyConstant.continuous.comp (continuous_subtype_val.mul continuous_const))
      have t0 := h.ne (torus_mem_lowerBorel μ)
      rw [show y.1 1 = _ from linear_av_eq_integral D _ (LinearMap.proj 1 ∘ₗ (LowerBorelInducedSpace Φ).subtype),
        show (fun j : PrincipalCongruenceSubgroupGL v (Fin n) m => _) = {j : PrincipalCongruenceSubgroupGL v (Fin n) m | (fE h n).1 (j.1 * tμ n v μ) ≠ 0}.indicator
          fun _ => Φ (tμ n v μ) from funext fun j => by
        by_cases z : (fE h n).1 (j.1 * tμ n v μ) = 0
        · simpa [z] using z
        · have z' := Set.mem_of_indicator_ne_zero z
          obtain ⟨b, b1, u, u1, e⟩ := exists_lower_upper_decomposition z'
          have e1 := h.K (principalCongruenceSubgroupGL_le₄ m j.2)
          rw [show j.1 = b * (tμ n v μ)⁻¹ * (tμ n v μ * u * (tμ n v μ)⁻¹) by rw [← mul_inv_cancel_right j.1 (tμ n v μ), e]; group,
            h.rK _ (principalCongruenceSubgroupGL_le₄ m (hμ u u1))] at e1
          have e2 := h.lB _ (mul_mem b1 (inv_mem (torus_mem_lowerBorel μ))) (tμ n v μ)
          rw [inv_mul_cancel_right, e1, one_mul] at e2
          rw [Set.indicator_of_mem z, ← e2, ← h.rK u u1.2, ← e]
          simpa [fE] using Set.indicator_of_mem z' Φ, integral_indicator_const _ oA.measurableSet]
      refine smul_ne_zero (ENNReal.toReal_ne_zero.2 ⟨oA.measure_ne_zero _ ⟨1, ?_⟩, measure_ne_top _ _⟩) t0
      simpa [fE] using ⟨⟨_, torus_mem_lowerBorel μ, 1, one_mem _, by simp⟩, t0⟩
    refine ⟨(y.1 1)⁻¹ • y, A.smul_mem _ (average_mem_submodule D fun j _ => hA _ _ (hA _ _ hf)), fun j hj => by
      rw [map_smul]; congr 1; simpa using smul_action_average D hj _, by simp [y0], fun g hg => by_contra fun z => hg ?_⟩
    have : y ∈ LinearMap.ker (LinearMap.proj g ∘ₗ (LowerBorelInducedSpace Φ).subtype) := average_mem_submodule D fun j hj => by_contra fun w => by
      obtain ⟨b, b1, u, u1, e⟩ := exists_lower_upper_decomposition (Set.mem_of_indicator_ne_zero (show (fE h n).1 (g * j * tμ n v μ) ≠ 0 from w))
      exact z ⟨_, mul_mem b1 (inv_mem (torus_mem_lowerBorel μ)), _, mul_mem (hμ u u1) (inv_mem hj), by
        rw [show g = g * j * tμ n v μ * (tμ n v μ)⁻¹ * j⁻¹ by group, e]; group⟩
    simp [show y.1 g = 0 from this]
  have key : ∀ s : Finset (GL (Fin n) (Fv F v)), (∀ r ∈ s, r ∈ IntegralGLSubgroup v (Fin n)) → ∀ ξ : LowerBorelInducedSpace Φ,
      (∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, ∀ g, ξ.1 (g * j) = ξ.1 g) →
      (∀ k ∈ IntegralGLSubgroup v (Fin n), ξ.1 k ≠ 0 → ∃ r ∈ s, r⁻¹ * k ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) → ξ ∈ A := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _ ξ _ z
      rw [show ξ = 0 from Subtype.ext (funext fun g => by
        obtain ⟨b, x, k, w, rfl⟩ := exists_lowerBorel_iwasawa_decomposition g
        rw [ξ.2.2 b x, show ξ.1 k = 0 from by_contra fun e => by simpa using z k w e]; simp)]
      exact zero_mem _
    | insert r s _ ih =>
      intro hs ξ f z
      have rK := hs r (mem_insert_self _ _)
      have y2' : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, ∀ g, y.1 (g * j) = y.1 g := fun j hj g =>
        congrFun (congrArg Subtype.val (y2 j hj)) g
      have := ih (fun x w => hs x (mem_insert_of_mem w)) (ξ - ξ.1 r • ρL Φ r⁻¹ y) (fun j hj g => by
        have := y2' _ (principalCongruenceSubgroupGL_conj rK hj) (g * r⁻¹)
        simp only [mul_assoc, inv_mul_cancel_left] at this
        simp [f j hj, mul_assoc, this]) fun k hk w => by
          by_cases e : y.1 (k * r⁻¹) = 0
          · obtain ⟨r', p, q⟩ := z k hk (by simpa [e] using w)
            refine ⟨r', (mem_insert.1 p).resolve_left ?_, q⟩
            rintro rfl
            have := y2' _ (principalCongruenceSubgroupGL_conj rK q) 1
            simp [e, y3] at this
          · obtain ⟨b, b1, j, j1, e'⟩ := y4 _ e
            have e1 := f _ (principalCongruenceSubgroupGL_conj (inv_mem rK) j1) r
            rw [inv_inv, ← mul_assoc, mul_inv_cancel_left] at e1
            refine (w ?_).elim
            have := y2' j j1 1
            rw [one_mul, y3] at this
            simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, IsRightInvariantSpace.rep_val, rightTranslate_apply₂, e',
              y.2.2 b b1, this]
            rw [show k = b * (j * r) by rw [← mul_assoc, ← e']; simp, ξ.2.2 b b1, e1]; simp [mul_comm]
      simpa using A.add_mem this (A.smul_mem (ξ.1 r) (hA r⁻¹ y y1))
  obtain ⟨s, s1, s2⟩ := cover_cosets (principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) m) (integralGLSubgroup_compact (v := v) (ι := Fin n))
  exact key s s1 ξ (fun j hj g => congrFun (congrArg Subtype.val (hm j hj)) g) fun k hk _ => s2 k hk
theorem gen_sph (h : LΦ Φ) (hC : ∀ c, ShintaniConstantProduct Φ c ≠ 0) {A : Submodule ℂ (LowerBorelInducedSpace Φ)} (hA : ∀ g, ∀ x ∈ A, ρL Φ g x ∈ A)
    (hf : fE h 0 ∈ A) (ξ) : ξ ∈ A := by
  have : ∀ c ≤ n, fE h c ∈ A := fun c => by
    induction c with
    | zero => exact fun _ => hf
    | succ c ih =>
      intro hc
      have := aeval_mem (T := AveragedTorusOperator Φ ⟨c, hc⟩) (fun x hx => average_mem_submodule (adU Φ _) fun j _ => hA _ _ (hA _ _ hx))
        (PP Φ ⟨c, hc⟩) _ (ih (by omega))
      rw [show fE h c = fE h (⟨c, hc⟩ : Fin n) from rfl, chain] at this
      exact (A.smul_mem_iff (hC _)).1 this
  exact gen_open h hA (this n le_rfl) ξ
end LocalHarmonicAnalysis.Sph
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle} {y : Fin n → ℂ}
def iwasawaExponent₂ (g : GL (Fin n) (Fv F v)) : Fin n → ℤ := (iwasawa_GL g).choose_spec.choose
def iwasawaSphericalFunction (y : Fin n → ℂ) (g : GL (Fin n) (Fv F v)) : ℂ := δnh v (iwasawaExponent₂ g) * ∏ i, y i ^ iwasawaExponent₂ g i
theorem isPhi_iwasawaSphericalFunction (y : Fin n → ℂ) : IsΦ y (iwasawaSphericalFunction (v := v) y) := fun u μ k hk hu => by
  obtain ⟨k', a, b, e⟩ := (iwasawa_GL (u * tμ n v μ * k)).choose_spec.choose_spec
  rw [iwasawaSphericalFunction, show iwasawaExponent₂ (u * tμ n v μ * k) = μ from (iwasawa_unique hu b hk a e).symm]
def Up (p : GL (Fin n) (Fv F v)) : Prop := ∀ a b, b < a → p.val a b = 0
theorem Up.dec {p : GL (Fin n) (Fv F v)} (h : Up p) : ∃ u μ s, UniT u ∧ dg s ∈ IntegralGLSubgroup v (Fin n) ∧
    p = u * tμ n v μ * dg s ∧ ∀ a, p.val a a = (unif v ^ μ a).val * (s a).val := by
  have h2 : ∀ a, p.val a a ≠ 0 := by
    have := p.det_ne_zero
    rw [det_of_isUpperTriangular (M := p.val) fun a b c => h a b c, prod_ne_zero_iff] at this
    exact fun a => this a (mem_univ a)
  choose μ s hs e using fun i => exists_unif_zpow (Units.mk0 _ (h2 i))
  have e' : dg (fun i => Units.mk0 _ (h2 i)) = tμ n v μ * dg s := by rw [tμ, ← diagonalGL_mul₂]; congr 1; funext i; exact e i
  refine ⟨p * (dg fun i => Units.mk0 _ (h2 i))⁻¹, μ, s, fun a b c => ?_, diagonal_mem_integralGL_iff.2 hs, by
    rw [mul_assoc, ← e']; simp, fun a => congrArg Units.val (e a)⟩
  rw [← diagonalGL_inv₃, Units.val_mul, diagonalGL_val, mul_diagonal]
  rcases c.eq_or_lt with rfl | c
  · simp [h2]
  · simp [h a b c, one_apply_ne c.ne']
theorem iwasawaSphericalFunction_upper_mul (h0 : ∀ i, y i ≠ 0) {p : GL (Fin n) (Fv F v)} (h : Up p) (g) : iwasawaSphericalFunction y (p * g) = iwasawaSphericalFunction y p * iwasawaSphericalFunction y g := by
  obtain ⟨u, μ, s, a, b, rfl, -⟩ := h.dec
  obtain ⟨u', ν, k, c, d, rfl⟩ := iwasawa_GL g
  have := isPhi_iwasawaSphericalFunction y (u * (tμ n v μ * (dg s * u' * (dg s)⁻¹) * (tμ n v μ)⁻¹)) (μ + ν) _ (mul_mem b c)
    (a.mul ((d.conj_diagonalGL s).conj_diagonalGL _))
  have e : tμ n v ν * dg s = dg s * tμ n v ν := diagonalGL_comm₂ _ _
  rw [isPhi_iwasawaSphericalFunction y _ _ _ b a, isPhi_iwasawaSphericalFunction y _ _ _ c d, show u * tμ n v μ * dg s * (u' * tμ n v ν * k) =
    u * (tμ n v μ * (dg s * u' * (dg s)⁻¹) * (tμ n v μ)⁻¹) * tμ n v (μ + ν) * (dg s * k) by
      rw [tμ_add]; simp only [mul_assoc, inv_mul_cancel_left]; rw [← mul_assoc (tμ n v ν), e]; group, this]
  simp [δnh_add, zpow_add₀ (h0 _), prod_mul_distrib]; ring
def Φy (v : Pl F) (y : Fin n → ℂ) (g : GL (Fin n) (Fv F v)) : ℂ := iwasawaSphericalFunction y (w0 n v * g)
theorem w0_sq : w0 n v * w0 n v = 1 := by nth_rw 1 [← w0_inv]; simp
theorem mem_BL_iff_up {b : GL (Fin n) (Fv F v)} : b ∈ LowerBorel n v ↔ Up (w0 n v * b * w0 n v) :=
  ⟨fun h i j l => by rw [w0_conj]; exact mem_lowerBorel_iff.1 h _ _ (Fin.rev_lt_rev.2 l), fun h => mem_lowerBorel_iff.2 fun i j l => by
    simpa [w0_conj] using h _ _ (Fin.rev_lt_rev.2 l)⟩
theorem iwasawaSphericalFunction_of_integral {k : GL (Fin n) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : iwasawaSphericalFunction y k = 1 := by
  simpa [δnh_zero] using isPhi_iwasawaSphericalFunction y 1 0 k hk UniT.one
theorem Φy_L (h0 : ∀ i, y i ≠ 0) : LΦ (Φy v y) := ⟨by simp [Φy, iwasawaSphericalFunction_of_integral w0_K],
  fun k hk g => by rw [Φy, ← mul_assoc, (isPhi_iwasawaSphericalFunction y).right k hk, Φy], fun b hb g => by
    rw [Φy, Φy, Φy, ← (isPhi_iwasawaSphericalFunction y).right _ w0_K (_ * b), ← iwasawaSphericalFunction_upper_mul h0 (mem_BL_iff_up.1 hb)]
    simp only [mul_assoc, ← mul_assoc (w0 n v) (w0 n v), w0_sq, one_mul]⟩
theorem δnh_rev (μ : Fin n → ℤ) : δnh v (μ ∘ Fin.revPerm) = (δnh v μ)⁻¹ := by
  rw [δnh, δnh, ← prod_inv_distrib, ← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun i _ => ?_
  have := i.2
  rw [← Real.rpow_neg (residueCard_pos₃ v).le]
  simp only [Function.comp, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  rw [Nat.cast_sub (by omega)]; push_cast; ring_nf
theorem Φy_t (μ) : Φy v y (tμ n v μ) = ((δnh v μ)⁻¹ : ℝ) * ∏ i, y i.rev ^ μ i := by
  rw [Φy, ← (isPhi_iwasawaSphericalFunction y).right _ w0_K, ← w0_inv, mul_assoc, w0_inv, ← mul_assoc, ← w0_inv]
  nth_rw 2 [w0_inv]
  rw [w0, tμ_perm, ← one_mul (tμ n v _), (isPhi_iwasawaSphericalFunction y).ut UniT.one, δnh_rev, ← Equiv.prod_comp Fin.revPerm]
  simp
theorem modulus_om_eq_rpow (c : ℕ) (h : c ≤ n) : δnh v (om n c) = qv v ^ (-(c * ((n : ℝ) - 1) / 2 - c * (c - 1) / 2)) := by
  induction c with
  | zero => simp [show om n 0 = 0 from funext fun _ => by simp [om], δnh_zero]
  | succ c ih =>
    rw [show om n (c + 1) = om n c + Pi.single ⟨c, h⟩ 1 from funext fun a => by
      simp only [om, Pi.add_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega,
      δnh_add, ih (by omega), δnh_single, ← Real.rpow_add (residueCard_pos₃ v)]
    push_cast; ring_nf
def bx (v : Pl F) (x : Fin n → ℂ) (c : Fin n) : ℂ := δnh v (ind (Iic c)) * ∏ i ∈ Iio c, x i
theorem bb_eq_bx_mul (c l : Fin n) : bb (Φy v y) c l = bx v (fun i => y i.rev) c * y l.rev := by
  have : (δnh v (ind (Iio c)))⁻¹ * (δnh v (Pi.single l 1))⁻¹ * qv v ^ (-(c * (n - c - 1) + (n - (l + 1))) : ℤ) =
      δnh v (ind (Iic c)) := by
    rw [show ind (Iio c) = om n c from funext fun a => by simp [ind, om], show ind (Iic c) = om n (c + 1) from
      funext fun a => by simp [ind, om, Nat.lt_succ_iff], modulus_om_eq_rpow _ c.2.le, modulus_om_eq_rpow _ c.2, δnh_single,
      ← Real.rpow_intCast, ← Real.rpow_neg (residueCard_pos₃ v).le, ← Real.rpow_neg (residueCard_pos₃ v).le, ← Real.rpow_add (residueCard_pos₃ v),
      ← Real.rpow_add (residueCard_pos₃ v)]
    push_cast; ring_nf
  rw [bb, Φy_t, Φy_t, mon_ind, bx, ← this, prod_eq_single (s := univ) l (fun j _ h => by simp [h]) (by simp)]
  push_cast; simp; ring
abbrev Dm (n : ℕ) := {μ : Fin n → ℤ // Antitone μ}
theorem Iic_anti (c : Fin n) : Antitone (ind (Iic c)) := fun a b l => by
  simp only [ind, mem_Iic]; split_ifs with x y <;> first | omega | exact (y (l.trans x)).elim
def DominantShiftOperator (c : Fin n) : Module.End ℂ (Dm n → ℂ) := LinearMap.funLeft ℂ ℂ fun μ => ⟨μ.1 + ind (Iic c), μ.2.add (Iic_anti c)⟩
def DDm (b : Fin n → Fin n → ℂ) : ℕ → Module.End ℂ (Dm n → ℂ)
  | 0 => 1
  | c + 1 => (if h : c < n then aeval (DominantShiftOperator ⟨c, h⟩) (∏ l ∈ Ioi ⟨c, h⟩, (X - C (b ⟨c, h⟩ l))) else 1) * DDm b c
theorem DDm_eq_prod_smul_of_eigen (b : Fin n → Fin n → ℂ) {f : Dm n → ℂ} {e : Fin n → ℂ} (h : ∀ c, DominantShiftOperator c f = e c • f) (m) (hm : m ≤ n) :
    DDm b m f = (∏ c ∈ univ.filter fun c : Fin n => (c : ℕ) < m, ∏ l ∈ Ioi c, (e c - b c l)) • f := by
  induction m with
  | zero => simp [DDm]
  | succ m ih =>
    rw [DDm, dif_pos (show m < n from hm), Module.End.mul_apply, ih (by omega), map_smul,
      Module.End.aeval_apply_of_mem_apply_eq_smul (h _), smul_smul, show (univ.filter fun c : Fin n => (c : ℕ) < m + 1) =
        insert ⟨m, hm⟩ (univ.filter fun c : Fin n => (c : ℕ) < m) from by ext a; simp [Fin.ext_iff]; omega,
      prod_insert (by simp), mul_comm]
    simp [eval_prod]
theorem continuousAt_DDm {x0 : Fin n → ℂ} {b : (Fin n → ℂ) → Fin n → Fin n → ℂ} (hb : ∀ c l, ContinuousAt (b · c l) x0)
    {f : (Fin n → ℂ) → Dm n → ℂ} (hf : ∀ μ, ContinuousAt (f · μ) x0) (m) : ∀ μ, ContinuousAt (fun x => DDm (b x) m (f x) μ) x0 := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    simp only [DDm]
    split_ifs with h
    · simp only [Module.End.mul_apply]
      generalize Ioi (⟨m, h⟩ : Fin n) = s
      induction s using Finset.induction_on with
      | empty => simpa using ih
      | insert a s ha ih' =>
        intro μ
        simp only [prod_insert ha, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
          Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact (ih' _).sub ((hb _ a).mul (ih' μ))
    · simpa using ih
theorem alt_rho (x : Fin n → ℂ) : alt (fun i => (n : ℤ) - 1 - i) x = ∏ c, ∏ l ∈ Ioi c, (x c - x l) := by
  rw [alt, ← det_submatrix_equiv_self Fin.revPerm, ← det_transpose,
    show (submatrix _ _ _)ᵀ = vandermonde fun i => x i.rev from Matrix.ext fun i j => by
      have := j.2
      simp only [transpose_apply, submatrix_apply, of_apply, Fin.revPerm_apply, Fin.val_rev, vandermonde_apply]
      rw [← zpow_natCast]; congr 1; omega, det_vandermonde, prod_comm' (t' := univ) (s' := fun j => Iio j) (by simp),
    ← Equiv.prod_comp Fin.revPerm]
  exact prod_congr rfl fun c _ => prod_equiv Fin.revPerm (fun i => by simp [Fin.lt_rev_iff, Fin.rev_lt_iff]) (by simp)
theorem DDm_modulus_mul_schur_zero (h0 : ∀ i, y i ≠ 0) : DDm (fun c l => bx v (fun i => y i.rev) c * y l.rev) n
    (fun μ => δnh v μ.1 * schur μ.1 y) ⟨0, antitone_const⟩ =
    ∏ c, ∏ _l ∈ Ioi c, bx v (fun i => y i.rev) c * y c.rev := by
  refine by_generic h0 (g := fun y => ∏ c, ∏ _l ∈ Ioi c, bx v (fun i => y i.rev) c * y c.rev) (f := fun y => DDm (fun c l => bx v (fun i => y i.rev) c * y l.rev) n
    (fun μ => δnh v μ.1 * schur μ.1 y) ⟨0, antitone_const⟩) (continuousAt_DDm (fun c l => Continuous.continuousAt
      (by unfold bx; fun_prop)) (fun μ => continuousAt_const.mul (schur_cont _ h0)) _ _)
    (Continuous.continuousAt (by unfold bx; fun_prop)) fun y hy h0 => ?_
  obtain ⟨x, rfl⟩ : ∃ x : Fin n → ℂ, y = fun k => x (Fin.revPerm k) := ⟨fun k => y k.rev, by simp⟩
  have hx : Function.Injective x := (Equiv.injective_comp Fin.revPerm x).1 hy
  have x0 : ∀ i, x i ≠ 0 := fun i => by simpa using h0 i.rev
  obtain ⟨a, -⟩ := schur_alt hx x0
  obtain ⟨-, b⟩ := schur_alt hy h0
  simp only [alt_perm, mul_left_comm _ ((Equiv.Perm.sign _ : ℤ) : ℂ), mul_eq_mul_left_iff, Int.cast_eq_zero,
    Units.ne_zero, or_false] at b
  simp only [Fin.revPerm_apply, Fin.rev_rev] at b ⊢
  refine mul_left_cancel₀ a ?_
  have e : alt (fun i => (n : ℤ) - 1 - i) x • (fun μ : Dm n => (δnh v μ.1 : ℂ) * schur μ.1 fun k => x k.rev) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℂ) * ∏ i, x (σ i) ^ ((n : ℤ) - 1 - i)) •
        fun μ : Dm n => (δnh v μ.1 : ℂ) * ∏ i, x (σ i) ^ μ.1 i := funext fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_comm (alt _ _), b _ μ.2, alt, ← det_transpose, det_apply', mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply, of_apply, zpow_add₀ (x0 _), prod_mul_distrib]
    exact sum_congr rfl fun σ _ => by ring
  rw [← smul_eq_mul, ← Pi.smul_apply, ← map_smul, e, map_sum, Finset.sum_apply,
    sum_congr rfl fun σ _ => by
      rw [map_smul, DDm_eq_prod_smul_of_eigen _ (e := fun c => δnh v (ind (Iic c)) * ∏ i ∈ Iic c, x (σ i)) (fun c => funext fun μ => by
        simp only [DominantShiftOperator, LinearMap.funLeft_apply, δnh_add, Pi.add_apply, zpow_add₀ (x0 _), prod_mul_distrib,
          mon_ind (Iic c) fun i => x (σ i), Pi.smul_apply, smul_eq_mul]; push_cast; ring) n le_rfl],
    sum_eq_single 1 (fun σ _ ne => ?_) (by simp)]
  · have p : ∀ c, ∏ i ∈ Iic c, x i = (∏ i ∈ Iio c, x i) * x c := fun c => by
      rw [← Iio_insert, prod_insert (by simp), mul_comm]
    simp only [Fin.is_lt, filter_true, Equiv.Perm.coe_one, id, p, ← mul_assoc, alt_rho, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, zpow_zero, prod_const_one, mul_one, δnh_zero, show ∀ c, (δnh v (ind (Iic c)) : ℂ) *
        ∏ i ∈ Iio c, x i = bx v x c from fun _ => rfl, ← mul_sub, prod_mul_distrib]
    rw [show ∏ i : Fin n, x i ^ ((n : ℤ) - 1 - i) = ∏ c, ∏ _l ∈ Ioi c, x c from prod_congr rfl fun c _ => by
      have := c.2
      rw [prod_const, Fin.card_Ioi, ← zpow_natCast]; congr 1; omega]
    simp; ring
  · obtain ⟨c, c1, c2⟩ := (univ.filter fun c => σ c ≠ c).exists_min_image id (by
      by_contra z; exact ne (Equiv.ext fun c => not_not.1 fun w => z ⟨c, by simpa using w⟩))
    simp only [mem_filter, mem_univ, true_and, id] at c1 c2
    have fx : ∀ i, i < c → σ i = i := fun i l => not_not.1 fun z => (c2 i z).not_gt l
    have l : c < σ c := lt_of_le_of_ne (not_lt.1 fun z => c1 (σ.injective (fx _ z))) c1.symm
    have z : (δnh v (ind (Iic c)) : ℂ) * ∏ i ∈ Iic c, x (σ i) - bx v x c * x (σ c) = 0 := by
      rw [← Iio_insert, prod_insert (by simp), prod_congr rfl fun i hi => by rw [fx i (mem_Iio.1 hi)], bx, Iio_insert]
      ring
    rw [prod_eq_zero (s := filter _ _) (i := c) (by simp) (prod_eq_zero (mem_Ioi.2 l) z)]
    simp
variable (h0 : ∀ i, y i ≠ 0) (hψ : Unram v ψ) {Λ : LowerBorelInducedSpace (Φy v y) →ₗ[ℂ] ℂ}
  (hΛ : ∀ u, UniT u → ∀ x, Λ (ρL _ u x) = ψ (supA u.val) * Λ x)
theorem sph_fix (h0 : ∀ i, y i ≠ 0) {x : LowerBorelInducedSpace (Φy v y)} (h : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρL _ k x = x) :
    x = x.1 1 • fE (Φy_L h0) 0 := Subtype.ext (funext fun g => by
  obtain ⟨b, p, k, q, rfl⟩ := exists_lowerBorel_iwasawa_decomposition g
  have := congrFun (congrArg Subtype.val (h k q)) 1
  simp only [IsRightInvariantSpace.rep_val, rightTranslate_apply₂, one_mul] at this
  simp [auxFamily_zero, x.2.2 b p, this, (Φy_L h0).rK k q, mul_comm])
theorem sph_hecke (h0 : ∀ i, y i ≠ 0) (l : LowerBorelInducedSpace (Φy v y) →ₗ[ℂ] ℂ) (T) : ∫ k : IntegralGLSubgroup v (Fin n),
    l (ρL _ (k.1 * tμ n v (ind T)) (fE (Φy_L h0) 0)) ∂normalizedHaar _ Set.univ = HeckeFormulaConstant v T * es T.card y * l (fE (Φy_L h0) 0) := by
  let D : AD (ρL (Φy v y)) (IntegralGLSubgroup v (Fin n)) fun _ => 1 := ⟨ρL_smooth, integralGLSubgroup_compact, chr_one _⟩
  have e := sph_fix h0 (x := av D (ρL _ (tμ n v (ind T)) (fE (Φy_L h0) 0))) fun k hk => by simpa using smul_action_average D hk _
  rw [show (av D _).1 1 = _ from linear_av_eq_integral D _ (LinearMap.proj 1 ∘ₗ (LowerBorelInducedSpace _).subtype)] at e
  have := congrArg l e
  rw [linear_av_eq_integral, map_smul, smul_eq_mul] at this
  rw [← (isPhi_iwasawaSphericalFunction (v := v) y).hecke, ← integral_mul_left_eq_self
    (fun k : IntegralGLSubgroup v (Fin n) => iwasawaSphericalFunction y (k.1 * tμ n v (ind T))) ⟨_, w0_K⟩]
  simpa [auxFamily_zero, Φy, mul_assoc] using this
include hψ hΛ
theorem whittaker_torus_eq_mul_dominantSchur (μ) : Λ (ρL _ (tμ n v μ) (fE (Φy_L h0) 0)) = Λ (fE (Φy_L h0) 0) * (δnh v μ * dominantSchur μ y) := by
  simpa using shintani hψ h0 (W := fun g => Λ (ρL _ g (fE (Φy_L h0) 0))) (fun k hk g => by
    rw [map_mul, Module.End.mul_apply, fix_fE _ 0 k (mem_partialIwahori_iff.2 ⟨hk, by simp⟩)])
    (fun u hu g => by rw [map_mul, Module.End.mul_apply, hΛ u hu])
    (fun T g => by simpa using sph_hecke h0 (Λ ∘ₗ ρL _ g) T) μ
theorem whittaker_fE_zero_eq_mul_prod : Λ (fE (Φy_L h0) 0) =
    Λ (fE (Φy_L h0) n) * ∏ i, ∏ j ∈ Ioi i, (1 - y i / y j / (qv v : ℂ)) := by
  let w : LowerBorelInducedSpace (Φy v y) →ₗ[ℂ] Dm n → ℂ := LinearMap.pi fun μ => Λ ∘ₗ ρL _ (tμ n v μ.1)
  have w1 : ∀ (c : Fin n) x, Fix (c + 1) x → w (AveragedTorusOperator _ c x) = DominantShiftOperator c (w x) := fun c x hx => funext fun μ =>
    (linear_UU_of_invariant (Λ ∘ₗ ρL _ (tμ n v μ.1)) (fun u hu z => by
      have := hΛ _ (conj_mem_sphericalWhittakerSubgroup μ.2 hu).1 (ρL _ (tμ n v μ.1) z)
      rw [addChar_supA_eq_one_of_unram hψ (conj_mem_sphericalWhittakerSubgroup μ.2 hu), ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at this
      simpa using this) hx).trans (by simp [w, DominantShiftOperator, tμ_add])
  have w2 : ∀ (c : Fin n) (p : ℂ[X]) x, Fix (c + 1) x → w (aeval (AveragedTorusOperator _ c) p x) = aeval (DominantShiftOperator c) p (w x) := fun c p => by
    induction p using Polynomial.induction_on with
    | C a => simp
    | add p q a b => exact fun x hx => by simp [a x hx, b x hx]
    | monomial k a ih => exact fun x hx => by simpa [pow_succ, ← mul_assoc, w1 c x hx] using ih _ (fix_succ_UU x)
  have key : ∀ m ≤ n, DDm (bb (Φy v y)) m (w (fE (Φy_L h0) 0)) =
      (∏ c ∈ univ.filter fun c : Fin n => (c : ℕ) < m, ShintaniConstantProduct (Φy v y) c) • w (fE (Φy_L h0) m) := fun m => by
    induction m with
    | zero => simp [DDm]
    | succ m ih =>
      intro hm
      rw [DDm, dif_pos (show m < n from hm), Module.End.mul_apply, ih (by omega), map_smul, ← w2 ⟨m, hm⟩ _ _ fun p hp =>
        fix_fE _ m p (PC_le_PC_of_le m.le_succ hp), show aeval (AveragedTorusOperator (Φy v y) ⟨m, hm⟩) (∏ l ∈ _, _) (fE (Φy_L h0) m) = _ from chain (Φy_L h0) ⟨m, hm⟩, map_smul,
        smul_smul, show (univ.filter fun c : Fin n => (c : ℕ) < m + 1) =
        insert ⟨m, hm⟩ (univ.filter fun c : Fin n => (c : ℕ) < m) from by ext a; simp [Fin.ext_iff]; omega,
        prod_insert (by simp), mul_comm]
  have := congrFun (key n le_rfl) ⟨0, antitone_const⟩
  rw [show w (fE (Φy_L h0) 0) = Λ (fE (Φy_L h0) 0) • fun μ : Dm n => (δnh v μ.1 : ℂ) * schur μ.1 y from
    funext fun μ => (whittaker_torus_eq_mul_dominantSchur h0 hψ hΛ μ.1).trans (by simp [dominantSchur, μ.2]), map_smul,
    show bb (Φy v y) = _ from funext₂ bb_eq_bx_mul, Pi.smul_apply, DDm_modulus_mul_schur_zero h0] at this
  have nz : ∏ c, ∏ _l ∈ Ioi c, bx v (fun i => y i.rev) c * y c.rev ≠ 0 := prod_ne_zero_iff.2 fun c _ =>
    prod_ne_zero_iff.2 fun _ _ => mul_ne_zero (mul_ne_zero (by exact_mod_cast (δnh_pos _).ne')
      (prod_ne_zero_iff.2 fun _ _ => h0 _)) (h0 _)
  refine mul_right_cancel₀ nz (this.trans ?_)
  rw [prod_comm' (t' := univ) (s' := fun j => Iio j) (by simp), ← Equiv.prod_comp Fin.revPerm, mul_assoc,
    ← prod_mul_distrib]
  simp only [Fin.is_lt, filter_true, Pi.smul_apply, smul_eq_mul, mul_comm (Λ _)]
  congr 1
  · refine prod_congr rfl fun c _ => ?_
    rw [prod_equiv (s := Iio (Fin.revPerm c)) (t := Ioi c) (g := fun l => 1 - y l.rev / y c.rev / (qv v : ℂ))
      Fin.revPerm (fun i => by simp [Fin.lt_rev_iff, Fin.rev_lt_iff]) (by simp), ← prod_mul_distrib, ShintaniConstantProduct]
    exact prod_congr rfl fun l _ => by have := h0 c.rev; rw [bb_eq_bx_mul, bb_eq_bx_mul]; field_simp
  · simp [w]
end LocalHarmonicAnalysis.Sph
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
theorem eK_rt_eK_rt {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
    [CompactSpace K] {a b : G} (h : ∀ k ∈ K, ∃ k1 ∈ K, ∃ k2 ∈ K, a * k * b = k2 * (a * b) * k1) {f : G → ℂ}
    (hs : FSmooth f) (hf : ∀ k ∈ K, rt k f = f) : eK K (rt a (eK K (rt b f))) = eK K (rt (a * b) f) := funext fun x => by
  have c := hs.isLocallyConstant.continuous
  simp only [eK, rt]
  rw [integral_integral_swap_of_hasCompactSupport (by unfold Function.uncurry; fun_prop) (HasCompactSupport.of_compactSpace _),
    show (fun k' : K => _) = fun _ => ∫ k : K, f (x * k.1 * (a * b)) ∂normalizedHaar _ Set.univ from funext fun k' => by
      obtain ⟨k1, p, k2, q, e⟩ := h _ k'.2
      rw [← integral_mul_right_eq_self (fun k : K => f (x * k.1 * (a * b))) ⟨k2, q⟩]
      congr 1; funext k
      rw [← congrFun (hf k1 p) (x * _ * (a * b)), rightTranslate_apply₂]
      simp only [mul_assoc, Subgroup.coe_mul] at e ⊢
      rw [e]]
  simp
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n}
theorem exists_inQ_eq_levi {y : GL (Fin n) (Fv F v)} (h : ∀ a b, β.blk a ≠ β.blk b → y.val a b = 0) :
    ∃ l, β.HasLeviComponent l y ∧ y = β.levi l := by
  obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := y) fun a b c => h a b c.ne'
  refine ⟨l, hl, Units.ext (Matrix.ext fun a b => ?_)⟩
  rw [Blocks.levi_val, Blocks.leviMatrix]; split_ifs with e
  exacts [hl.2 _ ⟨a, rfl⟩ ⟨b, e⟩, h a b (Ne.symm e)]
theorem levi_off (l : ∀ i, GL (β.B i) (Fv F v)) (a b) (h : β.blk a ≠ β.blk b) : (β.levi l).val a b = 0 := by
  rw [Blocks.levi_val, Blocks.leviMatrix, dif_neg h.symm]
def LL (β : Blocks n) (v : Pl F) : Subgroup (GL (Fin n) (Fv F v)) := β.levi.range
theorem mem_LL_iff {y : GL (Fin n) (Fv F v)} : y ∈ LL β v ↔ ∀ a b, β.blk a ≠ β.blk b → y.val a b = 0 :=
  ⟨by rintro ⟨l, rfl⟩; exact levi_off l, fun h => let ⟨l, _, e⟩ := exists_inQ_eq_levi h; ⟨l, e.symm⟩⟩
theorem isClosed_LL : IsClosed (LL β v : Set (GL (Fin n) (Fv F v))) := by
  rw [show (LL β v : Set (GL (Fin n) (Fv F v))) = ⋂ a, ⋂ b, ⋂ _ : β.blk a ≠ β.blk b, {g | g.val a b = 0} from
    Set.ext fun g => by simp [mem_LL_iff]]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (gl_entry_cont a b) continuous_const
instance : LocallyCompactSpace (LL β v) := locallyCompactSpace_closed_subgroup isClosed_LL
theorem dg_mem_LL (t) : dg t ∈ LL β v := mem_LL_iff.2 fun _ _ h => diagonal_apply_ne _ fun e => h (by rw [e])
abbrev LeviIntegralPoints (β : Blocks n) (v : Pl F) : Subgroup (LL β v) := (IntegralGLSubgroup v (Fin n)).subgroupOf _
theorem KL_cpt : IsCompact (LeviIntegralPoints β v : Set (LL β v)) := isClosed_LL.isClosedEmbedding_subtypeVal.isCompact_preimage integralGLSubgroup_compact
instance : CompactSpace (LeviIntegralPoints β v) := isCompact_iff_compactSpace.1 KL_cpt
theorem levi_K {l : ∀ i, GL (β.B i) (Fv F v)} (h : ∀ i, l i ∈ IntegralGLSubgroup v _) : β.levi l ∈ IntegralGLSubgroup v (Fin n) := by
  have : ∀ l : ∀ i, GL (β.B i) (Fv F v), (∀ i, l i ∈ IntegralGLSubgroup v _) → IsIntegralMatrix₃ v (β.levi l).val := fun l h a b => by
    rw [Blocks.levi_val, Blocks.leviMatrix]; split_ifs
    exacts [(mem_integralGLSubgroup.1 (h _)).1 _ _, by simp]
  exact mem_integralGLSubgroup.2 ⟨this l h, by rw [← map_inv]; exact this _ fun i => inv_mem (h i)⟩
def trL (y : LL β v) : LL β v := ⟨trG y.1, mem_LL_iff.2 fun a b h => mem_LL_iff.1 y.2 b a h.symm⟩
theorem AI_trL : IsContinuousAntiInvolution (trL (β := β) (v := v)) := ⟨(isContinuousAntiInvolution_transpose.cont.comp continuous_subtype_val).subtype_mk _,
  fun _ _ => Subtype.ext (isContinuousAntiInvolution_transpose.mul _ _), fun _ => rfl⟩
theorem cartan_decomposition_LL {g} (hg : g ∈ LL β v) : ∃ k ∈ IntegralGLSubgroup v (Fin n) ⊓ LL β v, ∃ t, ∃ k' ∈ IntegralGLSubgroup v (Fin n) ⊓ LL β v,
    g = k * dg t * k' := by
  let ν : Fin n → ℤ := fun a => β.blk a + 1
  have a1 : ∀ y ∈ LL β v, mS y ∈ leviSp v ν := fun y hy => mem_leviSp.2 (by
    rintro (a | a) (b | b) e
    exacts [mem_LL_iff.1 hy a b fun z => e (by simp [wtL, ν, z]), rfl, rfl,
      mem_LL_iff.1 (inv_mem hy) b a fun z => e (by simp [wtL, ν, z])])
  have a2 : ∀ p ∈ leviSp v ν, ∃ y ∈ LL β v, mS y = p := fun p hp => by
    obtain ⟨y, rfl⟩ := (G2.mem_leviSp_one_iff_exists_mSH p).1 (mem_leviSp.2 fun a b e => mem_leviSp.1 hp a b (by
      rcases a with a | a <;> rcases b with b | b <;> simp [wtL, ν] at e ⊢ <;> omega))
    exact ⟨y, mem_LL_iff.2 fun a b e => mem_leviSp.1 hp (.inl a) (.inl b) (by simpa [wtL, ν, Fin.val_inj] using e), rfl⟩
  obtain ⟨p, p1, q, q1, H⟩ := exists_levi_mul_mul_monomial (ν := ν) _ ∅ (mS g) le_rfl (a1 _ hg) (by simp) (by simp)
  obtain ⟨t, π, ht⟩ := mono_dec H
  have w1 : mS (dg t) * (p * mS g * q) ∈ Kv n v := mem_integralSp_iff.2 fun a b => by
    by_cases e : b = π a
    · rcases (ht a).1 with x | x <;> simp [e, x]
    · simp [(ht a).2 b e]
  obtain ⟨p, p2, rfl⟩ := a2 p p1.2
  obtain ⟨q, q2, rfl⟩ := a2 q q1.2
  simp only [← siegelLevi_mul, siegelLevi_mem_Kv_iff] at w1
  exact ⟨p⁻¹, inv_mem (Subgroup.mem_inf.2 ⟨siegelLevi_mem_Kv_iff.1 p1.1, p2⟩), t⁻¹, _, mul_mem (Subgroup.mem_inf.2 ⟨w1,
    mul_mem (dg_mem_LL t) (mul_mem (mul_mem p2 hg) q2)⟩) (inv_mem (Subgroup.mem_inf.2 ⟨siegelLevi_mem_Kv_iff.1 q1.1, q2⟩)),
    by rw [diagonalGL_inv₃]; group⟩
theorem trL_mem_leviIntegralPoints (k) (h : k ∈ LeviIntegralPoints β v) : trL k ∈ LeviIntegralPoints β v := Subgroup.mem_subgroupOf.2 (transpose_mem_integralGL _ (Subgroup.mem_subgroupOf.1 h))
theorem exists_trL_eq_mul_mul (g : LL β v) : ∃ k ∈ LeviIntegralPoints β v, ∃ k' ∈ LeviIntegralPoints β v, trL g = k * g * k' := by
  obtain ⟨k, a, t, k', b, e⟩ := cartan_decomposition_LL g.2
  refine ⟨⟨trG k' * k⁻¹, mul_mem (trL ⟨k', b.2⟩).2 (inv_mem (show k ∈ LL β v from a.2))⟩,
    Subgroup.mem_subgroupOf.2 (mul_mem (transpose_mem_integralGL _ b.1) (inv_mem (show k ∈ IntegralGLSubgroup v _ from a.1))),
    ⟨k'⁻¹ * trG k, mul_mem (inv_mem (show k' ∈ LL β v from b.2)) (trL ⟨k, a.2⟩).2⟩,
    Subgroup.mem_subgroupOf.2 (mul_mem (inv_mem (show k' ∈ IntegralGLSubgroup v _ from b.1)) (transpose_mem_integralGL _ a.1)), Subtype.ext ?_⟩
  change trG g.1 = trG k' * k⁻¹ * g.1 * (k'⁻¹ * trG k)
  rw [e, isContinuousAntiInvolution_transpose.mul, isContinuousAntiInvolution_transpose.mul, show trG (dg t) = dg t from Units.ext (diagonal_transpose _)]; group
def LeviSphericalFunctions (β : Blocks n) (v : Pl F) : Submodule ℂ (LL β v → ℂ) where
  carrier := {f | ∀ k ∈ LeviIntegralPoints β v, rt k f = f}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun a b k h => by rw [rightTranslate_add, a k h, b k h]
  smul_mem' := fun c _ a k h => by rw [rightTranslate_smul, a k h]
theorem fSmooth_XL (f : LeviSphericalFunctions β v) : FSmooth f.1 := smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open.preimage continuous_subtype_val, f.2⟩
def tt (g : LL β v) : Module.End ℂ (LeviSphericalFunctions β v) where
  toFun f := ⟨eK (LeviIntegralPoints β v) (rt g f.1), fun _ h => translate_eK_of_mem _ h⟩
  map_add' x y := Subtype.ext (eK_add_of_fSmooth ((fSmooth_XL x).rt g) ((fSmooth_XL y).rt g))
  map_smul' c x := Subtype.ext (eK_map_smul c (rt g x.1))
theorem tt_comm (g h : LL β v) : tt g * tt h = tt h * tt g := LinearMap.ext fun f =>
  Subtype.ext (eK_rt_eK_rt_comm AI_trL trL_mem_leviIntegralPoints exists_trL_eq_mul_mul (fSmooth_XL f) f.2 g h)
theorem tt_cen {z : LL β v} (hz : ∀ g, g * z = z * g) (f : LeviSphericalFunctions β v) : (tt z f).1 = rt z f.1 :=
  eK_eq_self_of_invariant fun k hk => by rw [← rightTranslate_mul₂, hz, rightTranslate_mul₂, f.2 k hk]
theorem tt_mul {a b : LL β v} (h : ∀ k ∈ LeviIntegralPoints β v, ∃ k1 ∈ LeviIntegralPoints β v, ∃ k2 ∈ LeviIntegralPoints β v, a * k * b = k2 * (a * b) * k1) :
    tt a * tt b = tt (a * b) := LinearMap.ext fun f => Subtype.ext (eK_rt_eK_rt h (fSmooth_XL f) f.2)
def leviTorusElement (β : Blocks n) (v : Pl F) (μ : Fin n → ℤ) : LL β v := ⟨tμ n v μ, dg_mem_LL _⟩
theorem leviTorusElement_add (μ ν) : leviTorusElement β v (μ + ν) = leviTorusElement β v μ * leviTorusElement β v ν := Subtype.ext (tμ_add _ _)
theorem t_comm' {g : GL (Fin n) (Fv F v)} {μ : Fin n → ℤ} (h : ∀ a b, μ a ≠ μ b → g.val a b = 0) :
    g * tμ n v μ = tμ n v μ * g := Units.ext (Matrix.ext fun a b => by
  rw [mul_t, t_mul]
  by_cases e : μ a = μ b
  · rw [e, mul_comm]
  · simp [h a b e])
theorem mul_tL_comm {μ : Fin n → ℤ} (h : ∀ a b, β.blk a = β.blk b → μ a = μ b) (g : LL β v) : g * leviTorusElement β v μ = leviTorusElement β v μ * g :=
  Subtype.ext (t_comm' fun a b e => mem_LL_iff.1 g.2 a b (mt (h a b) e))
theorem tt_blk (i : Fin β.r) {μ ν : Fin n → ℤ} (h1 : ∀ a, β.blk a ≠ i → μ a = 0) (h2 : ∀ a, β.blk a = i → ν a = 0) :
    tt (leviTorusElement β v μ) * tt (leviTorusElement β v ν) = tt (leviTorusElement β v (μ + ν)) := by
  rw [leviTorusElement_add]
  refine tt_mul fun k hk => ?_
  obtain ⟨l, hl, e⟩ := exists_inQ_eq_levi (mem_LL_iff.1 k.2)
  have lK := LA.levi_mem_integralGL_of_mem hl hk
  have off : ∀ (l : ∀ i, GL (β.B i) (Fv F v)) (μ : Fin n → ℤ), (∀ a b, β.blk a = β.blk b → μ a = μ b ∨ l (β.blk a) = 1) →
      β.levi l * tμ n v μ = tμ n v μ * β.levi l := fun l μ h => t_comm' fun a b ne => by
    rw [Blocks.levi_val, Blocks.leviMatrix]; split_ifs with x
    · rw [(h a b x.symm).resolve_left ne, Units.val_one, one_apply_ne fun z => ne (by rw [Subtype.mk.inj z])]
    · rfl
  refine ⟨⟨β.levi (Pi.mulSingle i (l i)), _, rfl⟩, levi_K fun j => ?_, ⟨β.levi (Function.update l i 1), _, rfl⟩,
    levi_K fun j => ?_, Subtype.ext ?_⟩
  · by_cases x : j = i
    · subst x; simpa using lK j
    · simp [x, one_mem]
  · by_cases x : j = i
    · subst x; simp [one_mem]
    · simpa [x] using lK j
  have e1 := off (Pi.mulSingle i (l i)) ν fun a b x => by
    by_cases y : β.blk a = i
    exacts [.inl (by rw [h2 a y, h2 b (x ▸ y)]), .inr (by simp [y])]
  have e2 := off (Function.update l i 1) μ fun a b x => by
    by_cases y : β.blk a = i
    exacts [.inr (by subst y; simp), .inl (by rw [h1 a y, h1 b (x ▸ y)])]
  have e3 : l = Function.update l i 1 * Pi.mulSingle i (l i) := funext fun j => by
    by_cases x : j = i
    · subst x; simp
    · simp [x]
  simp only [Subgroup.coe_mul, leviTorusElement]
  rw [e]; nth_rw 1 [e3]
  rw [map_mul, ← mul_assoc, ← e2, mul_assoc, e1]; group
end LocalHarmonicAnalysis.Sph
end
end
