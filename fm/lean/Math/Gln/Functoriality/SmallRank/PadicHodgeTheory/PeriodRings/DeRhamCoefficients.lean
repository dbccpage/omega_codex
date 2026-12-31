import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
section

open Ideal
namespace PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem jD_xB_eq_xiD : jD p A (xiBdRPlus p) = xiD p A := jD_aD_eq_rD_iR _
theorem jσ (g : Γ p) (b) : gD A g (jD p A b) = jD p A (σDp g b) := by
  have e : ∀ z, (mσ A g).P (iP p A z) = iP p A (extP (σA g) z) := fun z =>
    RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
      (j := (mσ A g).P.comp (iP p A)) (k := (iP p A).comp (extP (σA g))) (RingHom.ext fun y => by
        simp only [RingHom.comp_apply, iP_algebraMap, ainfExtension_algebraMap, Mor.P_alg, Mor.morphism_map_ainf]; rfl)) z
  have hk : kerP p ≤ (ThetaKernelIdeal p A).comap ((iP p A).comp (extP (σA g))) := fun x hx => kerP_le p A (ker_σ g hx)
  exact (compMap_comp _ _ _ _ _ _ _ _ hk e b).trans
    (compMap_comp _ _ _ _ _ _ (ker_σ g) (kerP_le p A) hk (fun _ => rfl) b).symm

section
variable {I : Type} {e : I → A} {c : AinfWithCoefficients p A →+ I → Ainf p} (h : T.IsCoord p A e c)
include h
theorem coord_linearIndependent : LinearIndependent ℤ_[p] e := by
  classical
  refine linearIndependent_iff'.2 fun s z hz i hi => ?_
  have := congrArg (fun a => c (aR p A a) i) hz
  simp only [Algebra.smul_def, map_sum, map_mul, aR_alg, Finset.sum_apply, h.lin, h.base, map_zero,
    Pi.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, if_true] at this
  have hc := padicInt_isAdicComplete_span_p (p := p)
  exact haus_dvd (p : ℤ_[p]) fun k => p_pow_dvd_of_algebraMap_mem_ainfIdeal_pow (by rw [this]; exact zero_mem _)
theorem coord_fin {V : Type} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [FiniteDimensional ℚ_[p] V] (f : A →ₗ[ℤ_[p]] V)
    (hf : Function.Injective f) : Finite I :=
  (((coord_linearIndependent h).map' f (LinearMap.ker_eq_bot.2 hf)).localization ℚ_[p] (nonZeroDivisors ℤ_[p])).finite
variable [Fintype I]
theorem coord_c (b : I → Ainf p) : c (∑ i, iR p A (b i) * aR p A (e i)) = b := by
  classical
  ext1 i
  simp [h.lin, h.base, Pi.single_apply]
theorem coord_sum (r : AinfWithCoefficients p A) : r = ∑ i, iR p A (c r i) * aR p A (e i) := h.inj (coord_c h _).symm
theorem coord_span (hA : Coef p A) (a : A) : ∃ z : I → ℤ_[p], a = ∑ i, z i • e i := by
  choose z hz using (h.coef _).2 ⟨a, rfl⟩
  refine ⟨z, coeffToCompletedAinf_injective hA ?_⟩
  rw [coord_sum h (aR p A a)]
  simp [hz, Algebra.smul_def, aR_alg]
omit h in
def cD (e : I → A) : (I → BdRPlus p) →+ BdRPlusWithCoefficients p A where
  toFun b := ∑ i, jD p A (b i) * coeffAinfToBdRPlus p A (aR p A (e i))
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
omit h in
theorem cD_smul_eq_jD_mul (x : BdRPlus p) (b : I → BdRPlus p) : cD e (x • b) = jD p A x * cD e b := by
  simp [cD, Finset.mul_sum, mul_assoc]
omit h in
theorem cD_aD_eq_rD_sum (b : I → Ainf p) : cD e (fun i => aD p (b i)) = coeffAinfToBdRPlus p A (∑ i, iR p A (b i) * aR p A (e i)) := by
  simp [cD, jD_aD_eq_rD_iR]
theorem deRhamCoord_surjective : Function.Surjective (cD (p := p) e) := fun y => by
  have := PadicHodge.bdRPlus_isAdicComplete_span_xi (p := p) (A := A)
  obtain ⟨b, hb⟩ := surj_iter (P := I → BdRPlus p) (xiD p A) (DistribSMul.toAddMonoidHom _ (xiBdRPlus p)) (fun x => by
      choose L c hc using fun i => sum_lim (xiBdRPlus p) fun n => x n i
      refine ⟨L, fun n => ⟨fun i => c i n, funext fun i => ?_⟩⟩
      have : ∀ n y, (DistribSMul.toAddMonoidHom (I → BdRPlus p) (xiBdRPlus p))^[n] y = xiBdRPlus p ^ n • y :=
        fun n y => congrFun (smul_iterate (xiBdRPlus p) n) y
      simp [hc i n, this]) (cD e) (fun x => by rw [← jD_xB_eq_xiD, ← cD_smul_eq_jD_mul]; rfl) (fun _ => True)
    (fun a _ => by
      obtain ⟨n, r, d, e1⟩ := PadicHodge.D_bdd 1 a
      obtain ⟨u, hu⟩ := (isUnit_p_bdRPlus (p := p)).pow n
      have h1 := congrArg (jD p A) u.inv_mul
      rw [hu, map_mul, map_pow, map_natCast, map_one] at h1
      refine ⟨(u⁻¹ : _ˣ).val • fun i => aD p (c r i), jD p A (u⁻¹ : _ˣ) * d, trivial, ?_⟩
      rw [cD_smul_eq_jD_mul, cD_aD_eq_rD_sum, ← coord_sum h]
      linear_combination jD p A (u⁻¹ : _ˣ) * e1 - a * h1) y trivial
  exact ⟨b, hb.symm⟩
theorem xi_dvd_of_xi_dvd_deRhamCoord (hA : Coef p A) (b : I → BdRPlus p) (hb : xiD p A ∣ cD e b) (i) : xiBdRPlus p ∣ b i := by
  choose n r d hn using fun i => D_bdd (b i) 1
  let N := Finset.univ.sup n
  have h1 : (p : BdRPlus p) ^ N • b = (fun i => aD p (p ^ (N - n i) * r i)) + xiBdRPlus p • fun i => p ^ (N - n i) * d i := by
    ext i
    have : N = N - n i + n i := (Nat.sub_add_cancel (Finset.le_sup (f := n) (Finset.mem_univ i))).symm
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
    conv_lhs => rw [this]
    linear_combination (p : BdRPlus p) ^ (N - n i) * hn i
  have h2 := congrArg (cD e) h1
  rw [map_add, cD_smul_eq_jD_mul, cD_smul_eq_jD_mul, cD_aD_eq_rD_sum, jD_xB_eq_xiD] at h2
  obtain ⟨w, hw⟩ := D_int hA (k := 1) (r := ∑ i, iR p A (p ^ (N - n i) * r i) * aR p A (e i)) (by
    rw [pow_one, ← sub_eq_iff_eq_add.2 h2]; exact dvd_sub (hb.mul_left _) (dvd_mul_right _ _))
  have h3 := congrFun (coord_c h fun i => p ^ (N - n i) * r i) i
  rw [hw, pow_one, h.lin] at h3
  refine ((isUnit_p_bdRPlus.pow N).dvd_mul_left).1 ?_
  have h4 := congrFun h1 i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h4
  rw [h4, ← h3, map_mul]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
theorem cD_injective (hA : Coef p A) : Function.Injective (cD (p := p) e) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => funext fun i => haus_dvd (xiBdRPlus p) fun n => ?_
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    choose b' hb' using xi_dvd_of_xi_dvd_deRhamCoord h hA b (by simp [hb])
    rw [show b = xiBdRPlus p • b' from funext hb', cD_smul_eq_jD_mul, jD_xB_eq_xiD] at hb
    rw [hb', pow_succ']
    exact mul_dvd_mul_left _ (ih b' (deRham_eq_zero_of_xi_mul_eq_zero hA _ hb))
end

theorem coef_padicInt₂ : Coef p ℤ_[p] := ⟨fun _ h => (mul_eq_zero.1 h).resolve_left
  (by exact_mod_cast (Fact.out : p.Prime).ne_zero), padicInt_isAdicComplete_span_p⟩
theorem bdRPlus_inclusion_injective (hA : Coef p A) [Nontrivial A] : Function.Injective (jD p A) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => by_contra fun h0 => ?_
  obtain ⟨n, u, rfl⟩ := D_fac h0
  rw [map_mul, (u.isUnit.map _).mul_left_eq_zero, map_pow, jD_xB_eq_xiD] at hb
  have : ∀ n, xiD p A ^ n ≠ 0 := fun n => by
    induction n with
    | zero =>
      intro h
      have h1 := D_int hA (k := 1) (r := 1) (by rw [map_one, ← pow_zero (xiD p A), h]; exact dvd_zero _)
      have := isAdicComplete_completedAinfIdeal (p := p) (A := A)
      have h2 : (1 : AinfWithCoefficients p A) = 0 := haus_eq (CompletedAinfIdeal p A) fun k => by
        simpa using pow_mem_pow (mem_of_dvd _ h1 (by simpa using xR_mem_JR)) k
      exact one_ne_zero (coeffToCompletedAinf_injective hA (by simpa using h2))
    | succ n ih => exact fun h => ih (deRham_eq_zero_of_xi_mul_eq_zero hA _ (by rw [← pow_succ', h]))
  exact this n hb
theorem jD_padicInt_bijective : Function.Bijective (jD p ℤ_[p]) := by
  refine ⟨bdRPlus_inclusion_injective coef_padicInt₂, fun y => ?_⟩
  obtain ⟨I, e, c, h, -⟩ := coord_ex (coef_padicInt₂ (p := p))
  have := coord_fin h (Algebra.linearMap ℤ_[p] ℚ_[p]) Subtype.val_injective
  have := Fintype.ofFinite I
  obtain ⟨b, rfl⟩ := deRhamCoord_surjective h y
  refine ⟨∑ i, b i * aD p (algebraMap _ _ (e i)), ?_⟩
  simp [cD, jD_aD_eq_rD_iR, ← aR_alg]

theorem ex_t (hM : T.Max p) (hD : T.DRs p) : ∃ t : BdRPlus p, Associated t (aD p (xi p)) ∧
    (∀ g, σDp g t = algClosureToBdRPlus p (epsL g) * t) ∧
    ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → jD p A t = iota p A (tB p A) := by
  obtain ⟨t, ht⟩ := jD_padicInt_bijective.2 (iota p ℤ_[p] (tB p _))
  refine ⟨t, ?_, fun g => jD_padicInt_bijective.1 ?_, fun A _ _ hA => ?_⟩
  · have := (hD _ coef_padicInt₂).iota_t
    rw [← ht, ← jD_xB_eq_xiD] at this
    have := this.map (RingEquiv.ofBijective _ jD_padicInt_bijective).symm
    erw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this
    exact this
  · rw [← jσ, ht, ← (hD _ coef_padicInt₂).iota_σ, (hM _ coef_padicInt₂).t_σ, ← coe_bmaxToDeRham_eq_iota coef_padicInt₂, map_mul, io_rB_eq_rD, map_mul,
      ← coe_algClosureToBdRPlus, cyclotomicCharacter_val_eq_algebraMap, algClosureToBdRPlus_padicInt, jD_aD_eq_rD_iR, ht, coe_bmaxToDeRham_eq_iota]
    rfl
  · rw [← xD_jD_eq_jD (Algebra.ofId ℤ_[p] A), ht, ← coeffMap_period_t (Algebra.ofId ℤ_[p] A), ← coe_bmaxToDeRham_eq_iota hA, ← coe_bmaxToDeRham_eq_iota coef_padicInt₂]
    exact (io_naturality coef_padicInt₂ hA _ _ _).symm

theorem _root_.PadicHodge.bdRPlusProperties_of_max_deRham (hM : T.Max p) (hD : T.DRs p) : T.BdRPlusProperties p where
  alg := ⟨fD p, ex_alg.choose_spec, coe_algClosureToBdRPlus⟩
  alg_σ g a := by rw [← coe_algClosureToBdRPlus, galois_algClosureToBdRPlus]
  th_σ := thetaBdR_galois
  th_a := thetaBdR_ainfToBdRPlus
  surj := thetaBdR_surjective
  ker := by ext x; rw [RingHom.mem_ker, mem_span_singleton, thetaBdR_eq_zero_iff_xi_dvd]
  dom := ⟨inferInstance, inferInstance, prime_xB.irreducible⟩
  complete := bdRPlus_isAdicComplete_span_xi
  loc := D_loc
  σ_mul := ⟨σDp_one, σDp_mul⟩
  t := ex_t hM hD
  dens := coe_algClosureToBdRPlus (p := p) ▸ dens_D
end
end PadicHodge.G
end
section

open Ideal Matrix
namespace PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def eC (g : Γ p) : ℂ_[p] := ((epsL g : Qp p) : ℂ_[p])
theorem cyclotomicCharacter_padicComplex_ne_zero (g : Γ p) : eC g ≠ 0 := fun h => (epsL g).ne_zero (coe_inj h)
theorem coe_epsL_zpow_eq_eC_zpow (g : Γ p) (i : ℤ) : (((epsL g ^ i : (Qp p)ˣ) : Qp p) : ℂ_[p]) = eC g ^ i := by
  rw [Units.val_zpow_eq_zpow_val, PadicComplex.coe_eq, map_zpow₀]; rfl

theorem serre_tate {U ι : Type} [AddCommGroup U] [Module ℂ_[p] U] [Fintype ι] (H : Subgroup (Γ p))
    (hH : IsOpen (H : Set (Γ p))) (φ : Γ p → U →+ U) (hφ : ∀ g ∈ H, ∀ (c : ℂ_[p]) u, φ g (c • u) = σC g c • φ g u)
    (m : ι → U) (lam : ι → ℤ) (hm : ∀ g ∈ H, ∀ l, φ g (m l) = eC g ^ lam l • m l)
    (h : ∀ (i : ℤ) (a : ι → Qp p), (∀ l, ∀ g ∈ H, g (a l) = a l) → (∀ l, lam l ≠ i → a l = 0) →
      ∑ l, (a l : ℂ_[p]) • m l = 0 → ∀ l, a l = 0) : LinearIndependent ℂ_[p] m := by
  classical
  rw [Fintype.linearIndependent_iff]
  suffices ∀ (s : Finset ι) (c : ι → ℂ_[p]), (∀ l ∉ s, c l = 0) → ∑ l, c l • m l = 0 → ∀ l, c l = 0 from
    fun c => this Finset.univ c (by simp)
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
  intro c hc e l₀
  by_contra h0
  have hl : l₀ ∈ s := by_contra fun h => h0 (hc _ h)
  let d : ι → ℂ_[p] := fun l => (c l₀)⁻¹ * c l
  have e1 : ∑ l, d l • m l = 0 := by simp only [d, mul_smul, ← Finset.smul_sum, e, smul_zero]
  have d0 : d l₀ = 1 := inv_mul_cancel₀ h0
  have key : ∀ g ∈ H, ∀ l, σC g (d l) = eC g ^ (lam l₀ - lam l) * d l := fun g hg l => by
    have e2 := congrArg (φ g) e1
    simp only [map_sum, hφ g hg, hm g hg, map_zero, smul_smul] at e2
    have := ih (s.erase l₀) (Finset.erase_ssubset hl) (fun l => σC g (d l) * eC g ^ lam l - eC g ^ lam l₀ * d l)
      (fun l hl => by
        by_cases h1 : l = l₀
        · simp [h1, d0]
        · simp [d, hc l fun h2 => hl (Finset.mem_erase.2 ⟨h1, h2⟩)]) (by
        simp only [sub_smul, Finset.sum_sub_distrib, e2, mul_smul (eC g ^ lam l₀), ← Finset.smul_sum, e1,
          smul_zero, sub_zero]) l
    rw [zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g))]
    exact sub_eq_zero.1 this
  have z : ∀ l, lam l ≠ lam l₀ → d l = 0 := fun l hl =>
    (tate H hH (d l)).2 _ (sub_ne_zero.2 hl.symm) fun g hg => by rw [key g hg, coe_epsL_zpow_eq_eC_zpow]
  choose a ha1 ha2 using fun l => (tate H hH (d l)).1 fun g hg => by
    by_cases h1 : lam l = lam l₀
    · rw [key g hg, h1, sub_self, zpow_zero, one_mul]
    · rw [z l h1, map_zero]
  have := h (lam l₀) a ha1 (fun l hl => coe_inj ((ha2 l).symm.trans (z l hl))) (by simp only [← ha2, e1]) l₀
  rw [ha2, this] at d0
  exact zero_ne_one d0

theorem isUnit_th {n : ℕ} (M : Matrix (Fin n) (Fin n) (BdRPlus p)) (h : IsUnit (M.map (thD p))) : IsUnit M := by
  rw [isUnit_iff_isUnit_det] at h ⊢
  rw [D_unit, RingHom.map_det]; exact h.ne_zero

theorem core_aux (t : BdRPlus p) (ht : Associated t (xiBdRPlus p)) (hσ : ∀ g, σDp g t = fD p (epsL g) * t)
    (n c : ℕ) (H : Subgroup (Γ p)) (P Q : Matrix (Fin n) (Fin n) (BdRPlus p))
    (hH : IsOpen (H : Set (Γ p))) (hPQ : P * Q = xiBdRPlus p ^ c • (1 : Matrix _ _ _))
    (hr : ∀ g ∈ H, ∃ r : GL (Fin n) (BdRPlus p), r.val * P.map (σDp g) = P) :
    ∃ (G : Matrix (Fin n) (Fin n) (Qp p)) (M : Matrix (Fin n) (Fin n) (BdRPlus p)) (lam : Fin n → ℕ),
      IsUnit G ∧ (∀ g ∈ H, G.map g = G) ∧ M * P = diagonal (fun l => t ^ lam l) * G.map (fD p) ∧ IsUnit M := by
  classical
  have nz : xiBdRPlus p ^ c ∈ nonZeroDivisors (BdRPlus p) := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ xB_ne_zero)
  have t0 : t ≠ 0 := ht.ne_zero_iff.2 xB_ne_zero
  have ex : ∃ s, ∃ (G : Matrix (Fin n) (Fin n) (Qp p)) (M : Matrix (Fin n) (Fin n) (BdRPlus p)) (lam : Fin n → ℕ),
      IsUnit G ∧ (∀ g ∈ H, G.map g = G) ∧ M * P = diagonal (fun l => t ^ lam l) * G.map (fD p) ∧
      ∑ l, lam l = s := by
    obtain ⟨u, hu⟩ := (ht.symm.pow_pow (n := c))
    refine ⟨_, 1, u.val • Q, fun _ => c, isUnit_one, fun g _ => Matrix.map_one _ (map_zero _) (map_one _), ?_, rfl⟩
    rw [Matrix.smul_mul, mul_comm_of_smul nz hPQ, smul_smul, mul_comm, hu, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mul_one, smul_one_eq_diagonal]
  obtain ⟨G, M, lam, hG, hfix, hM, hs⟩ := Nat.find_spec ex
  refine ⟨G, M, lam, hG, hfix, hM, isUnit_th M (linearIndependent_rows_iff_isUnit.1 ?_)⟩
  choose! r hr using hr
  refine serre_tate H hH (fun g => ((Matrix.vecMulLinear ((r g)⁻¹.val.map (thD p))).toAddMonoidHom).comp
    ((σC g).toAddMonoidHom.compLeft _)) (fun g _ a u => ?_) _ (fun l => lam l) (fun g hg l => ?_)
    fun i a ha h0 e l₀ => ?_
  · change vecMul (σC g ∘ (a • u)) _ = σC g a • vecMul (σC g ∘ u) _
    rw [← smul_vecMul]; congr 1; ext; simp
  · have e1 : M.map (σDp g) * (r g)⁻¹.val = diagonal (fun l => fD p (epsL g) ^ lam l) * M := by
      refine right_cancel nz hPQ ?_
      have h1 := congrArg (·.map (σDp g)) hM
      simp only [Matrix.map_mul, diagonal_map (map_zero _), map_pow, hσ, Matrix.map_map] at h1
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hM, ← Matrix.mul_assoc _ _ (G.map _), diagonal_mul_diagonal]
      conv_lhs => rw [← hr g hg, ← Matrix.mul_assoc (r g)⁻¹.val, Units.inv_mul, Matrix.one_mul, h1]
      simp only [mul_pow]
      congr 1
      conv_rhs => rw [← hfix g hg]
      ext; simp [galois_algClosureToBdRPlus]
    ext j
    have := congrArg (thD p) (congrFun (congrFun e1 l) j)
    rw [diagonal_mul, map_mul, map_pow, thetaBdR_algClosureToBdRPlus, Matrix.mul_apply, map_sum] at this
    simpa [vecMul, dotProduct, thetaBdR_galois, eC] using this
  by_contra ha0
  have hl : (lam l₀ : ℤ) = i := by_contra fun h => ha0 (h0 _ h)
  subst hl
  have h1 : ∀ j, xiBdRPlus p ∣ ((fD p ∘ a) ᵥ* M) j := fun j => (thetaBdR_eq_zero_iff_xi_dvd _).1 (by
    simpa [vecMul, dotProduct, thetaBdR_algClosureToBdRPlus] using congrFun e j)
  choose m' hm' using fun j => ht.dvd.trans (h1 j)
  have h2 : t • (m' ᵥ* P) = t ^ lam l₀ • (fD p ∘ (a ᵥ* G)) := by
    rw [← smul_vecMul, show t • m' = (fD p ∘ a) ᵥ* M from (funext hm').symm, vecMul_vecMul, hM, ← vecMul_vecMul,
      show fD p ∘ (a ᵥ* G) = (fD p ∘ a) ᵥ* G.map (fD p) from funext (RingHom.map_vecMul _ _ _), ← smul_vecMul]
    congr 1; ext l
    rw [vecMul_diagonal]
    by_cases h : lam l = lam l₀
    · simp [h, mul_comm]
    · simp [h0 l (by exact_mod_cast h)]
  rcases hk : lam l₀ with _ | k
  · have : a ᵥ* G = 0 := funext fun j => coe_inj (by
      have := congrArg (thD p) (congrFun h2 j)
      simpa [hk, thetaBdR_algClosureToBdRPlus, (thetaBdR_eq_zero_iff_xi_dvd t).2 ht.symm.dvd] using this.symm)
    exact ha0 (congrFun ((vecMul_injective_iff_isUnit.2 hG) (this.trans (zero_vecMul G).symm)) l₀)
  refine Nat.find_min ex (m := ∑ l, Function.update lam l₀ k l) ?_
    ⟨G.updateRow l₀ (a ᵥ* G), M.updateRow l₀ m', _, ?_, fun g hg => ?_, ?_, rfl⟩
  · rw [← hs]
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨l₀, Finset.mem_univ _, by simp [hk]⟩
    by_cases h : l = l₀
    · simp [h, hk]
    · simp [h]
  · rw [isUnit_iff_isUnit_det] at hG ⊢
    rw [vecMul_eq_sum, det_updateRow_sum]
    exact (IsUnit.mk0 _ ha0).mul hG
  · rw [map_updateRow, hfix g hg]
    congr 1; ext j
    have := fun i => congrFun (congrFun (hfix g hg) i) j
    simp only [Matrix.map_apply] at this
    simp [vecMul, dotProduct, ha _ g hg, this]
  · ext l j
    rw [diagonal_mul]
    by_cases h : l = l₀
    · subst h
      have := congrFun h2 j
      rw [hk, pow_succ', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc] at this
      simpa [Matrix.mul_apply, vecMul, dotProduct] using mul_left_cancel₀ t0 this
    · simpa [Matrix.mul_apply, h, diagonal_mul] using (congrFun (congrFun hM l) j).trans (diagonal_mul _ _ _ _)

theorem _root_.PadicHodge.core (hB : T.BdRPlusProperties p) : T.Core p := fun n c H P Q hH hPQ hr => by
  obtain ⟨t, ht, hσ, -⟩ := hB.t
  rw [← coe_algClosureToBdRPlus] at hσ ⊢
  obtain ⟨G, M, lam, ⟨G, rfl⟩, hfix, hM, ⟨M, rfl⟩⟩ := core_aux t ht hσ n c H P Q hH hPQ hr
  obtain ⟨u, hu⟩ := ht.symm
  let s := Tuple.sort (OrderDual.toDual ∘ lam)
  have hG : ∀ g ∈ H, G⁻¹.val.map g = G⁻¹.val := fun g hg => by
    have h1 := congrArg (·.map (g : Qp p →+* Qp p)) G.mul_inv
    simp only [Matrix.map_mul, RingHom.coe_coe, hfix g hg] at h1
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h1
    exact (Units.inv_eq_of_mul_eq_one_right h1).symm
  have sub : ∀ {T : Type} [CommRing T] (X : Matrix (Fin n) (Fin n) T), IsUnit X → IsUnit (X.submatrix id s) :=
    fun X hX => by
      rw [isUnit_iff_isUnit_det] at hX ⊢
      rw [det_permute']; exact ((Equiv.Perm.sign s).isUnit.map (Int.castRingHom _)).mul hX
  have hD : IsUnit (diagonal fun l => u.val ^ lam l) := by
    rw [isUnit_iff_isUnit_det, det_diagonal]
    exact IsUnit.prod_iff.2 fun l _ => u.isUnit.pow _
  obtain ⟨γ, hγ⟩ := sub _ G⁻¹.isUnit
  obtain ⟨M', hM'⟩ := sub _ (M⁻¹.isUnit.mul hD)
  refine ⟨γ, M', lam ∘ s, Tuple.monotone_sort (OrderDual.toDual ∘ lam), fun g hg => ?_, ?_⟩
  · rw [hγ, ← submatrix_map, hG g hg]
  · have e : P * G⁻¹.val.map (fD p) = M⁻¹.val * diagonal fun l => t ^ lam l := by
      rw [← Matrix.one_mul P, ← M.inv_mul, Matrix.mul_assoc _ _ P, hM, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.map_mul, G.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    ext i j
    have := congrFun (congrFun e i) (s j)
    rw [hγ, hM', mul_diagonal, submatrix_apply, mul_diagonal, mul_assoc, Function.comp_apply, ← mul_pow,
      mul_comm u.val, hu,
      ← mul_diagonal (fun l => t ^ lam l)]
    exact this
end
end PadicHodge.G
end
section

open Ideal Matrix
open scoped TensorProduct Classical
namespace PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_OE_coe_eq_pow_mul {E : PadicCoeffField p} (x : E) : ∃ (k : ℕ) (a : OE E), (a : Qp p) = p ^ k * x := by
  have hp : ‖(p : Qp p)‖ < 1 := by rw [npQ]; exact norm_p_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (‖(x : Qp p)‖ + 1)⁻¹ by positivity) hp
  refine ⟨n, ⟨p ^ n * x, mul_mem (pow_mem (natCast_mem _ _) _) x.2, ?_⟩, rfl⟩
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity)]; linarith
theorem natCast_p_ne_zero_algClosure : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
def toE (E : PadicCoeffField p) : OE E →ₐ[ℤ_[p]] E where
  toFun a := ⟨a, a.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem Sg_ext_of_toE {E : PadicCoeffField p} {σ τ : Sg E} (h : ∀ a, σ (toE E a) = τ (toE E a)) : σ = τ := AlgHom.ext fun x => by
  obtain ⟨k, a, ha⟩ := exists_OE_coe_eq_pow_mul x
  have := h a
  rw [show toE E a = p ^ k * x from Subtype.ext ha] at this
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero _ natCast_p_ne_zero_algClosure) this

theorem emb_unit {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {I : Type} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℚ_[p] E) :
    ∃ f : I ≃ Sg E, IsUnit (Matrix.of fun i j => f j (b i)) := by
  have f : I ≃ Sg E := Fintype.equivOfCardEq (by rw [AlgHom.card, Module.finrank_eq_card_basis b])
  refine ⟨f, linearIndependent_cols_iff_isUnit.1 ?_⟩
  exact ((linearIndependent_algHom_toLinearMap ℚ_[p] E (Qp p)).map' (b.constr (Qp p)).symm.toLinearMap
    (LinearEquiv.ker _)).comp f f.injective

variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
theorem ex_bas : ∃ (I : Type) (_ : Fintype I) (e : I → OE E) (c : _) (b : Module.Basis I ℚ_[p] E),
    T.IsCoord p _ e c ∧ ∀ i, b i = toE E (e i) := by
  obtain ⟨I, e, c, h, -⟩ := coord_ex (integers_isCoefficientRing E)
  have hi : Function.Injective (toE E).toLinearMap := fun a b h => Subtype.ext (congrArg (fun x : E => (x : Qp p)) h)
  have := coord_fin h _ hi
  have := Fintype.ofFinite I
  refine ⟨I, this, e, c, Module.Basis.mk (v := fun i => toE E (e i)) (((coord_linearIndependent h).map' _
    (LinearMap.ker_eq_bot.2 hi)).localization ℚ_[p] (nonZeroDivisors ℤ_[p])) fun x _ => ?_, h,
    Module.Basis.mk_apply _ _⟩
  obtain ⟨k, a, ha⟩ := exists_OE_coe_eq_pow_mul x
  obtain ⟨z, hz⟩ := coord_span h (integers_isCoefficientRing E) a
  have h1 : toE E a = (p ^ k : ℚ_[p]) • x := Subtype.ext (by simp [toE, ha, Algebra.smul_def])
  rw [← Submodule.smul_mem_iff _ (pow_ne_zero k (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℚ_[p]) ≠ 0)),
    ← h1, hz, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem D_ext {T : Type} [CommRing T] {f g : BdRPlusWithCoefficients p (OE E) →+* T} (h1 : ∀ b, f (jD p _ b) = g (jD p _ b))
    (h2 : ∀ a, f (coeffAinfToBdRPlus p _ (aR p _ a)) = g (coeffAinfToBdRPlus p _ (aR p _ a))) (y) : f y = g y := by
  obtain ⟨I, _, e, c, b, h, -⟩ := ex_bas E
  obtain ⟨v, rfl⟩ := deRhamCoord_surjective h y
  simp [cD, h1, h2]

theorem ex_pi_aux {B D O I S : Type} [CommRing B] [CommRing D] [CommRing O] [Fintype I] [Fintype S]
    (j : B →+* D) (a : O →+* D) (e : I → O) (s : S → O →+* B)
    (h1 : ∀ x, ∃ z : I → B, a x = ∑ i, j (z i) * a (e i) ∧ ∀ σ, s σ x = ∑ i, z i * s σ (e i))
    (h2 : Function.Bijective fun b : I → B => ∑ i, j (b i) * a (e i)) (f : I ≃ S)
    (hf : IsUnit (of fun i k => s (f k) (e i))) : ∃ π : S → D →+* B,
    (∀ σ x, π σ (a x) = s σ x) ∧ (∀ σ b, π σ (j b) = b) ∧ Function.Bijective fun d σ => π σ d := by
  let _ : Algebra B D := j.toAlgebra
  let L₀ : (I → B) →ₗ[B] D := Fintype.linearCombination B fun i => a (e i)
  let L : (I → B) ≃ₗ[B] D := LinearEquiv.ofBijective L₀ h2
  let β := Module.Basis.ofEquivFun L.symm
  have hβ : ∀ i, β i = a (e i) := fun i => by
    rw [Module.Basis.coe_ofEquivFun]
    change L₀ (Pi.single i 1) = _
    simp [L₀]
  let π : S → D →ₗ[B] B := fun σ => β.constr ℕ fun i => s σ (e i)
  have h3 : ∀ σ (z : I → B), π σ (∑ i, j (z i) * a (e i)) = ∑ i, z i * s σ (e i) := fun σ z => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul (π σ) _ _).trans (by simp [π, ← hβ])
  have h4 : ∀ σ x, π σ (a x) = s σ x := fun σ x => by
    obtain ⟨z, e1, e2⟩ := h1 x
    rw [e1, e2, h3]
  let π' : S → D →ₐ[B] B := fun σ => AlgHom.ofLinearMap (π σ)
    (by simpa using h4 σ 1) ((LinearMap.map_mul_iff _).2 (β.ext fun i => β.ext fun j => by
      simpa [hβ, h4] using h4 σ (e i * e j)))
  refine ⟨fun σ => π' σ, h4, fun σ => (π' σ).commutes, ?_⟩
  rw [← Function.Bijective.of_comp_iff _ h2,
    ← Function.Bijective.of_comp_iff' (Equiv.arrowCongr f.symm (Equiv.refl _)).bijective]
  refine Eq.mpr (congrArg Function.Bijective ?_)
    (⟨vecMul_injective_of_isUnit hf, vecMul_surjective_iff_isUnit.2 hf⟩ : Function.Bijective _)
  ext v k
  exact h3 (f k) v

theorem ex_pi : ∃ π : Sg E → BdRPlusWithCoefficients p (OE E) →+* BdRPlus p,
    (∀ σ a, π σ (coeffAinfToBdRPlus p _ (aR p _ a)) = fD p (σ (toE E a))) ∧ (∀ σ b, π σ (jD p _ b) = b) ∧
    Function.Bijective fun d σ => π σ d := by
  obtain ⟨I, _, e, c, b, h, hb⟩ := ex_bas E
  obtain ⟨f, hf⟩ := emb_unit b
  refine ex_pi_aux (jD p _) ((coeffAinfToBdRPlus p _).comp (aR p _)) e
    (fun σ : Sg E => (fD p).comp ((σ : E →+* Qp p).comp (toE E))) (fun x => ?_) ⟨cD_injective h (integers_isCoefficientRing E), deRhamCoord_surjective h⟩ f ?_
  · obtain ⟨z, rfl⟩ := coord_span h (integers_isCoefficientRing E) x
    refine ⟨fun i => aD p (algebraMap _ _ (z i)), ?_, fun σ => ?_⟩
    · simp only [map_sum, Algebra.smul_def, map_mul, RingHom.comp_apply, aR_alg, jD_aD_eq_rD_iR]
    · simp only [map_sum, Algebra.smul_def, map_mul, RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes,
        IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] E, algClosureToBdRPlus_padic, ← qD_eq_aD_algebraMap]
      rfl
  · simp only [hb] at hf
    exact hf.map (fD p).mapMatrix

variable {E}
def piD (σ : Sg E) : BdRPlusWithCoefficients p (OE E) →+* BdRPlus p := (ex_pi E).choose σ
theorem deRhamProj_coeff (σ : Sg E) (a) : piD σ (coeffAinfToBdRPlus p _ (aR p _ a)) = fD p (σ (toE E a)) := (ex_pi E).choose_spec.1 σ a
theorem deRhamProj_inclusion (σ : Sg E) (b) : piD σ (jD p _ b) = b := (ex_pi E).choose_spec.2.1 σ b
theorem deRhamProj_bijective : Function.Bijective fun d (σ : Sg E) => piD σ d := (ex_pi E).choose_spec.2.2
theorem deRhamProj_ext {x y} (h : ∀ σ : Sg E, piD σ x = piD σ y) : x = y := deRhamProj_bijective.1 (funext h)
theorem deRhamProj_xi (σ : Sg E) : piD σ (xiD p _) = xiBdRPlus p := by rw [← jD_xB_eq_xiD, deRhamProj_inclusion]
theorem isIdem_embeddingIdempotent : IsIdem E (eS E) := by
  refine Classical.epsilon_spec (p := IsIdem E) ?_
  choose e he using fun σ : Sg E => deRhamProj_bijective.2 (Pi.single σ 1)
  have he : ∀ σ τ, piD τ (e σ) = if τ = σ then 1 else 0 := fun σ τ => by
    rw [← Pi.single_apply]; exact congrFun (he σ) τ
  refine ⟨e, ⟨⟨fun σ => deRhamProj_ext fun τ => ?_, fun σ σ' h => deRhamProj_ext fun τ => ?_⟩, deRhamProj_ext fun τ => ?_⟩,
    fun σ a => deRhamProj_ext fun τ => ?_⟩
  · simp [he]
  · simp only [map_mul, he, map_zero]; aesop
  · simp [he]
  · simp only [map_mul, he, deRhamProj_coeff, deRhamProj_inclusion, ← coe_algClosureToBdRPlus]
    split_ifs with h
    · subst h; rfl
    · simp
theorem deRhamProj_embeddingIdempotent (σ τ : Sg E) : piD τ (eS E σ) = if τ = σ then 1 else 0 := by
  have h0 : ∀ σ, τ ≠ σ → piD τ (eS E σ) = 0 := fun σ h => by
    by_contra h1
    refine h (Sg_ext_of_toE fun a => (fD p).injective ?_)
    have := congrArg (piD τ) (isIdem_embeddingIdempotent.2 σ a)
    rw [map_mul, map_mul, deRhamProj_coeff, deRhamProj_inclusion, ← coe_algClosureToBdRPlus] at this
    exact mul_right_cancel₀ h1 this
  split_ifs with h
  · have := congrArg (piD τ) isIdem_embeddingIdempotent.1.complete
    rwa [map_sum, map_one, Finset.sum_eq_single σ (fun b _ hb => h0 b (h ▸ hb.symm)) (by simp)] at this
  · exact h0 σ h
theorem deRhamProj_galois (g : Γ p) (τ : Sg E) (y) :
    piD ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp τ) (gD _ g y) = σDp g (piD τ y) :=
  D_ext E (f := (piD _).comp (gD _ g)) (g := (σDp g).comp (piD τ)) (fun b => by simp [jσ, deRhamProj_inclusion])
    (fun a => by
      simp only [RingHom.comp_apply, gD_rD_eq_rD_galois, Mor.morphism_map_coeff, deRhamProj_coeff, galois_algClosureToBdRPlus]; rfl) y
theorem deRhamProj_coeffInclusion {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (τ : Sg E') (y) :
    piD τ (xD (inc h) y) = piD (τ.comp (IntermediateField.inclusion h)) y :=
  D_ext E (f := (piD _).comp (xD (inc h))) (fun b => by simp [xD_jD_eq_jD, deRhamProj_inclusion])
    (fun a => by
      simp only [RingHom.comp_apply, xD_rD_eq_rD_mx, Mor.morphism_map_coeff, deRhamProj_coeff]; rfl) y

theorem Smooth_add {T : Type} [CommRing T] {σ : Γ p → T →+* T} {x y : T} (hx : Smooth (fun g => σ g) x)
    (hy : Smooth (fun g => σ g) y) : Smooth (fun g => σ g) (x + y) := by
  obtain ⟨U, h1, h2⟩ := hx
  obtain ⟨V, h3, h4⟩ := hy
  exact ⟨U ⊓ V, h1.inter h3, fun g hg => by
    have := h2 g hg.1; have := h4 g hg.2; simp_all⟩
theorem open_stab (a : Qp p) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g a = a :=
  ⟨MulAction.stabilizer _ a, stabilizer_isOpen_of_isIntegral a, fun _ h => h⟩

theorem cmp_dens (A : Type) [CommRing A] [Algebra ℤ_[p] A] (y : BdRPlusWithCoefficients p A) (κ m : ℕ) :
    ∃ y', Smooth (fun g => gD A g) y' ∧ IsSmallInDeRham p A κ m (y' - y) := by
  have h1 : ∀ m (x : A ⊗[ℤ_[p]] Ainf p), ∃ y', Smooth (fun g => gD A g) y' ∧
      IsSmallInDeRham p A κ m (y' - coeffAinfToBdRPlus p A (algebraMap _ _ x)) := fun m x => by
    induction x with
    | tmul a b =>
      obtain ⟨α, r, d, e⟩ := dens_A κ m b
      obtain ⟨U, hU, h⟩ := open_stab α
      refine ⟨coeffAinfToBdRPlus p A (aR p A a) * jD p A (fD p α), ⟨U, hU, fun g hg => ?_⟩, -(aR p A a * iR p A r),
        -(coeffAinfToBdRPlus p A (aR p A a) * jD p A d), ?_⟩
      · simp only [map_mul, gD_rD_eq_rD_galois, Mor.morphism_map_coeff, jσ, galois_algClosureToBdRPlus, h g hg]; rfl
      · have := congrArg (jD p A) e
        simp only [map_sub, map_add, map_mul, map_pow, map_natCast, jD_aD_eq_rD_iR, alg_tmul, map_neg, xiD] at this ⊢
        linear_combination -coeffAinfToBdRPlus p A (aR p A a) * this
    | add x x' hx hx' =>
      obtain ⟨y, h1, r, d, e⟩ := hx
      obtain ⟨y', h1', r', d', e'⟩ := hx'
      exact ⟨y + y', Smooth_add h1 h1', r + r', d + d', by simp only [map_add]; linear_combination e + e'⟩
  obtain ⟨c, r, d, e⟩ := PadicHodge.D_bdd κ y
  obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense r (m + c + κ)
  obtain ⟨y', ⟨U, hU, h2⟩, r', d', e'⟩ := h1 (m + c) x
  rw [JR_eq_span_p_sup_span_xi] at hx
  obtain ⟨s, s', hs⟩ := sup_pow_mem hx
  obtain ⟨u, hu⟩ := (isUnit_p_bdRPlus (p := p)).pow c
  obtain ⟨U', hU', h3⟩ := open_stab ((p : Qp p) ^ c)⁻¹
  have h4 : jD p A (fD p ((p : Qp p) ^ c)⁻¹) * p ^ c = 1 := by
    have := congrArg (fun x => jD p A (fD p x)) (inv_mul_cancel₀ (pow_ne_zero c (natCast_p_ne_zero_algClosure (p := p))))
    simpa only [map_mul, map_pow, map_natCast, map_one] using this
  refine ⟨jD p A (fD p ((p : Qp p) ^ c)⁻¹) * y', ⟨U ⊓ U', hU.inter hU', fun g hg => ?_⟩, r' - s,
    jD p A (fD p ((p : Qp p) ^ c)⁻¹) * (d' - d - coeffAinfToBdRPlus p A s'), ?_⟩
  · have := h2 g hg.1
    simp only [map_mul, jσ, galois_algClosureToBdRPlus, h3 g hg.2] at this ⊢
    rw [this]
  · have := congrArg (coeffAinfToBdRPlus p A) hs
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast, xiD] at this e e' ⊢
    generalize jD p A (fD p ((p : Qp p) ^ c)⁻¹) = v at *
    linear_combination v * (e' - e - this) + (y + p ^ m * (coeffAinfToBdRPlus p A r' - coeffAinfToBdRPlus p A s)) * h4

theorem _root_.PadicHodge.deRham_component_decomposition : T.Cmp p where
  idem _ _ := isIdem_embeddingIdempotent
  bij E _ := by
    rw [← Function.Bijective.of_comp_iff' deRhamProj_bijective]
    convert Function.bijective_id
    ext b τ
    simp [deRhamProj_embeddingIdempotent, deRhamProj_inclusion]
  fix E _ g σ h := deRhamProj_ext fun τ => by
    have e : τ = (g : Qp p →ₐ[ℚ_[p]] Qp p).comp ((g.symm : Qp p →ₐ[ℚ_[p]] Qp p).comp τ) := by ext; simp
    conv_lhs => rw [e, deRhamProj_galois, deRhamProj_embeddingIdempotent, apply_ite (σDp g), map_one, map_zero]
    rw [deRhamProj_embeddingIdempotent]
    refine if_congr ⟨fun h1 => ?_, fun h1 => ?_⟩ rfl rfl
    · rw [e, h1]; exact AlgHom.ext h
    · rw [h1]; exact AlgHom.ext fun a => g.symm_apply_eq.2 (h a).symm
  ext E E' _ _ h σ := deRhamProj_ext fun τ => by
    rw [deRhamProj_coeffInclusion, deRhamProj_embeddingIdempotent, map_sum, Finset.sum_eq_single τ _ (by simp)]
    · simp [apply_ite, deRhamProj_embeddingIdempotent]
    · intro b _ hb
      simp [apply_ite, deRhamProj_embeddingIdempotent, hb.symm]
  jσ _ _ _ := jσ
  dens A _ _ _ := cmp_dens A
end
end PadicHodge.G
end
section

open Matrix
open scoped TensorProduct Classical
namespace PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_ext {E : PadicCoeffField p} (σ : Sg E) : ∃ δ : Γ p, ∀ a : E, δ a = σ a := by
  obtain ⟨φ, h⟩ := IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (K := ℚ_[p]) (L := E) (M := Qp p)
    (E := Qp p) σ
  exact ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), fun a => AlgHom.congr_fun h a⟩
theorem ex_fld {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g, g ∈ U ↔ ∀ a ∈ E, g a = a := by
  refine ⟨_, fin_fixed U hU, fun g => ?_⟩
  rw [← IntermediateField.mem_fixingSubgroup_iff,
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen hU⟩]
theorem open_fix (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ a ∈ E, g a = a :=
  ⟨_, E.fixingSubgroup_isOpen, fun _ h => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h⟩

section
variable {B : Type} [CommRing B] [Algebra ℚ_[p] B] (f : Qp p →ₐ[ℚ_[p]] B)
def ev (δ : Γ p) : Qp p ⊗[ℚ_[p]] B →ₐ[ℚ_[p]] B :=
  Algebra.TensorProduct.productMap (f.comp δ) (AlgHom.id _ _)
theorem ev_tmul (δ : Γ p) (a b) : ev f δ (a ⊗ₜ b) = f (δ a) * b := rfl
theorem ev_alg (δ : Γ p) (a) : ev f δ (algebraMap _ _ a) = f (δ a) := mul_one _
theorem ev_smul (δ : Γ p) (a : Qp p) (x) : ev f δ (a • x) = f (δ a) * ev f δ x := by
  rw [Algebra.smul_def, map_mul, ev_alg]
theorem tens_fin (x : Qp p ⊗[ℚ_[p]] B) : ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ E' : PadicCoeffField p, E ≤ E' →
    ∀ (I : Type) [Fintype I] (b : Module.Basis I ℚ_[p] E'), ∃ c : I → B, x = ∑ i, (b i : Qp p) ⊗ₜ c i := by
  induction x with
  | tmul a y =>
    refine ⟨IntermediateField.adjoin _ {a}, IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral a), fun E' h I _ b => ?_⟩
    let a' : E' := ⟨a, h (IntermediateField.mem_adjoin_simple_self _ _)⟩
    refine ⟨fun i => b.repr a' i • y, ?_⟩
    have : a = ∑ i, b.repr a' i • (b i : Qp p) := by
      have := congrArg E'.val (b.sum_repr a')
      rw [map_sum] at this
      exact this.symm
    conv_lhs => rw [this, TensorProduct.sum_tmul]
    simp only [TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨E, _, h⟩ := hx
    obtain ⟨E', _, h'⟩ := hy
    refine ⟨E ⊔ E', inferInstance, fun F hF I _ b => ?_⟩
    obtain ⟨c, rfl⟩ := h F (le_sup_left.trans hF) I b
    obtain ⟨c', rfl⟩ := h' F (le_sup_right.trans hF) I b
    exact ⟨c + c', by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
theorem ev_inj {x y} (h : ∀ δ, ev f δ x = ev f δ y) : x = y := by
  rw [← sub_eq_zero]
  obtain ⟨E, _, h1⟩ := tens_fin (x - y)
  obtain ⟨c, hc⟩ := h1 E le_rfl _ (Module.finBasis _ _)
  obtain ⟨s, hs⟩ := emb_unit (Module.finBasis ℚ_[p] E)
  have : c = 0 := vecMul_injective_of_isUnit (hs.map (f : Qp p →+* B).mapMatrix) (funext fun j => by
    obtain ⟨δ, hδ⟩ := ex_ext (s j)
    have := congrArg (ev f δ) hc
    rw [map_sub, h, sub_self, map_sum] at this
    simpa [ev_tmul, hδ, vecMul, dotProduct, mul_comm] using this.symm)
  simp [hc, this]
theorem ev_smooth (x) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ u ∈ U, ∀ δ, ev f (δ * u) x = ev f δ x := by
  obtain ⟨E, _, h1⟩ := tens_fin x
  obtain ⟨c, rfl⟩ := h1 E le_rfl _ (Module.finBasis _ _)
  obtain ⟨U, hU, h⟩ := open_fix E
  exact ⟨U, hU, fun u hu δ => by simp [ev_tmul, h u hu]⟩
theorem ev_surj (F : Γ p → B) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p)))
    (h : ∀ u ∈ U, ∀ δ, F (δ * u) = F δ) : ∃ x, ∀ δ, ev f δ x = F δ := by
  obtain ⟨E, _, hE⟩ := ex_fld hU
  obtain ⟨s, hs⟩ := emb_unit (Module.finBasis ℚ_[p] E)
  choose d hd using ex_ext (E := E)
  obtain ⟨c, hc⟩ := vecMul_surjective_iff_isUnit.2 (hs.map (f : Qp p →+* B).mapMatrix) fun j => F (d (s j))
  refine ⟨∑ i, (Module.finBasis ℚ_[p] E i : Qp p) ⊗ₜ c i, fun δ => ?_⟩
  obtain ⟨j, hj⟩ := s.surjective ((δ : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val)
  have h1 := h (δ⁻¹ * d (s j)) ((hE _).2 fun a ha => by
    rw [AlgEquiv.mul_apply, hd (s j) ⟨a, ha⟩, hj]; exact δ.symm_apply_apply a) δ
  rw [← h1, mul_inv_cancel_left, ← congrFun hc j]
  simp [ev_tmul, vecMul, dotProduct, hj, mul_comm]
theorem ev_tmap_eq_ev_inv_mul {σ : B →ₐ[ℚ_[p]] B} {g : Γ p} (h : ∀ a, σ (f a) = f (g a)) (δ : Γ p) (x) :
    ev f δ (algClosureTensorMap σ x) = σ (ev f (g⁻¹ * δ) x) := by
  induction x with
  | tmul a b => simp [algClosureTensorMap, ev_tmul, h]
  | add x y hx hy => simp [hx, hy]
end

def cA : Qp p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom _ _ _
theorem galois_cyclotomicCharacter_padicComplex (g h : Γ p) : σC g (eC h) = eC h := galois_padicComplex_fix_padicInt g _
theorem eC_map_mul (g h : Γ p) : eC (g * h) = eC g * eC h := by
  simp [eC, cyclotomicCharacter_map_mul, PadicComplex.coe_eq]
variable {n : ℕ} (ρ : LRep p n) (i : ℤ)
def twistedSemilinearAction (δ g : Γ p) (v : Fin n → ℂ_[p]) : Fin n → ℂ_[p] :=
  eC g ^ i • ((ρ g).val.map fun a => cA (δ a)) *ᵥ fun l => σC g (v l)
variable {ρ} {H : Subgroup (Γ p)}
theorem twistedSemilinearAction_mul {g k : Γ p} (h : ρ (g * k) = ρ g * ρ k) (δ v) :
    twistedSemilinearAction ρ i δ g (twistedSemilinearAction ρ i (g⁻¹ * δ) k v) = twistedSemilinearAction ρ i δ (g * k) v := by
  have hc : ∀ a, σC g (cA a) = cA (g a) := σC_coe g
  have e : (fun l => σC g (twistedSemilinearAction ρ i (g⁻¹ * δ) k v l)) =
      eC k ^ i • ((ρ k).val.map fun a => cA (δ a)) *ᵥ fun l => σC (g * k) (v l) := by
    ext l
    simp [twistedSemilinearAction, mulVec, dotProduct, galois_cyclotomicCharacter_padicComplex, hc, σC_mul]
  rw [twistedSemilinearAction, e, mulVec_smul, smul_smul, mulVec_mulVec, twistedSemilinearAction, h, eC_map_mul, mul_zpow, Units.val_mul]
  congr 2
  exact (Matrix.map_mul (f := (cA.comp (δ : Qp p →ₐ[ℚ_[p]] Qp p)))).symm
theorem ev_act (δ g : Γ p) (x : Fin n → Qp p ⊗[ℚ_[p]] ℂ_[p]) (l) :
    ev cA δ ((((epsL g ^ i : (Qp p)ˣ) : Qp p) •
      ((ρ g).val.map (algebraMap _ _) *ᵥ fun l => algClosureTensorMap (σCa g) (x l))) l) =
    twistedSemilinearAction ρ i δ g (fun l => ev cA (g⁻¹ * δ) (x l)) l := by
  have : cA (δ ((epsL g ^ i : (Qp p)ˣ) : Qp p)) = eC g ^ i := by
    rw [← coe_epsL_zpow_eq_eC_zpow, Units.val_zpow_eq_zpow_val, map_zpow₀, cyclotomicCharacter_val_eq_algebraMap, galois_apply_algebraMap_padicInt]; rfl
  rw [Pi.smul_apply, ev_smul, this]
  simp only [twistedSemilinearAction, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, ev_alg, Pi.smul_apply, smul_eq_mul,
    ev_tmap_eq_ev_inv_mul cA (σ := σCa g) (σC_coe g)]
  rfl
theorem mem_HT (γ : Γ p) (hH : IsOpen (H : Set (Γ p))) (x) : x ∈ HodgeTateSpace H ρ γ i ↔
    (∀ g ∈ H, ∀ δ, twistedSemilinearAction ρ i δ g (fun l => ev cA (g⁻¹ * δ) (x l)) = fun l => ev cA δ (x l)) ∧
    ∀ δ, δ * γ ∉ H → ∀ l, ev cA δ (x l) = 0 := by
  obtain ⟨K, -, hK⟩ := ex_fld hH
  have e : ∀ δ (a : Qp p) l, ev cA δ (((1 : Qp p) ⊗ₜ (a : ℂ_[p])) * x l) = cA a * ev cA δ (x l) := fun δ a l => by
    rw [map_mul, ev_tmul, map_one, map_one, one_mul]; rfl
  refine and_congr (forall₂_congr fun g _ => ⟨fun h δ => funext fun l => by rw [← ev_act, h],
    fun h => funext fun l => ev_inj cA fun δ => by rw [ev_act, h]⟩) ⟨fun h δ hδ l => ?_, fun h a ha l => ?_⟩
  · by_contra h0
    refine hδ ((hK _).2 fun a ha => cA.injective (mul_right_cancel₀ h0 ?_))
    refine Eq.trans ?_ (e δ a l)
    rw [← h a (fun g hg => (hK g).1 hg a ha), ev_smul]; rfl
  · refine ev_inj cA fun δ => ?_
    rw [e, ev_smul]
    by_cases h1 : δ * γ ∈ H
    · rw [← AlgEquiv.mul_apply, ha _ h1]
    · simp [h δ h1]
theorem HT_inj (γ : Γ p) (hH : IsOpen (H : Set (Γ p))) {x} (hx : x ∈ HodgeTateSpace H ρ γ i)
    (h : ∀ l, ev cA γ⁻¹ (x l) = 0) : x = 0 := by
  rw [mem_HT i γ hH] at hx
  refine funext fun l => ev_inj cA fun δ => ?_
  by_cases h1 : δ * γ ∈ H
  · rw [← congrFun (hx.1 _ h1 δ) l]
    simp [twistedSemilinearAction, h, mulVec]
  · simp [hx.2 δ h1]
theorem HT_ex (γ : Γ p) (hH : IsOpen (H : Set (Γ p))) (hom : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    {U H' : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (hρ : ∀ u ∈ U, ∀ g ∈ H, (ρ g).val.map u = (ρ g).val)
    (hH' : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) (v) (hv : ∀ h ∈ H', twistedSemilinearAction ρ i γ⁻¹ h v = v) :
    ∃ x ∈ HodgeTateSpace H ρ γ i, ∀ l, ev cA γ⁻¹ (x l) = v l := by
  let F : Γ p → Fin n → ℂ_[p] := fun δ => if δ * γ ∈ H then twistedSemilinearAction ρ i δ (δ * γ) v else 0
  have hc : Continuous (MulAut.conj γ⁻¹).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  choose x hx using fun l => ev_surj cA (fun δ => F δ l) (U ⊓ H'.comap (MulAut.conj γ⁻¹).toMonoidHom)
    (hU.inter (hH'.preimage hc)) fun u hu δ => by
      have h1 : γ⁻¹ * u * γ ∈ H' := by simpa using hu.2
      have e : δ * u * γ = δ * γ * (γ⁻¹ * u * γ) := by group
      simp only [F, e, H.mul_mem_cancel_right (le h1)]
      split_ifs with h2
      · have h3 : twistedSemilinearAction ρ i (δ * u) (δ * γ * (γ⁻¹ * u * γ)) v = twistedSemilinearAction ρ i δ (δ * γ * (γ⁻¹ * u * γ)) v := by
          conv_rhs => rw [twistedSemilinearAction, ← hρ u hu.1 _ (mul_mem h2 (le h1))]
          rfl
        rw [h3, ← twistedSemilinearAction_mul i (hom _ h2 _ (le h1)), show (δ * γ)⁻¹ * δ = γ⁻¹ by group, hv _ h1]
      · rfl
  refine ⟨x, (mem_HT i γ hH x).2 ⟨fun g hg δ => ?_, fun δ h l => by simp [hx, F, h]⟩, fun l => ?_⟩
  · simp only [hx, F, mul_assoc, H.mul_mem_cancel_left (inv_mem hg)]
    split_ifs with h
    · rw [twistedSemilinearAction_mul i (hom _ hg _ (mul_mem (inv_mem hg) h)), mul_inv_cancel_left]
    · ext l; simp [twistedSemilinearAction, mulVec]
  · simp [hx, F, H.one_mem, hv 1 H'.one_mem]

theorem twistedSemilinearAction_mulVec (δ g : Γ p) (W : Matrix (Fin n) (Fin n) ℂ_[p]) (lam : Fin n → ℤ)
    (hW : ∀ l, twistedSemilinearAction ρ (lam l) δ g (W.col l) = W.col l) (y : Fin n → ℂ_[p]) :
    twistedSemilinearAction ρ i δ g (W *ᵥ y) = W *ᵥ fun l => eC g ^ (i - lam l) * σC g (y l) := by
  have e : (fun l => σC g ((W *ᵥ y) l)) = ∑ l, σC g (y l) • fun k => σC g (W.col l k) := by
    ext k; simp [mulVec, dotProduct, mul_comm]
  rw [twistedSemilinearAction, e, mulVec_sum, Finset.smul_sum, mulVec_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := hW l
  rw [twistedSemilinearAction] at this
  rw [mulVec_smul, op_smul_eq_smul, show Wᵀ l = W.col l from rfl, ← this, smul_smul, smul_smul,
    zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), this]
  congr 1
  field_simp [cyclotomicCharacter_padicComplex_ne_zero g]

theorem hasHT_of_invariant_columns (γ : Γ p) (hH : IsOpen (H : Set (Γ p)))
    (hom : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    {U H' : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (hρ : ∀ u ∈ U, ∀ g ∈ H, (ρ g).val.map u = (ρ g).val)
    (hH' : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) (W : Matrix (Fin n) (Fin n) ℂ_[p]) (hu : IsUnit W)
    (lam : Fin n → ℤ) (hW : ∀ h ∈ H', ∀ l, twistedSemilinearAction ρ (lam l) γ⁻¹ h (W.col l) = W.col l) :
    HasHT H ρ γ (Finset.univ.val.map lam) := fun i => by
  choose x hx1 hx2 using fun l => HT_ex (lam l) γ hH hom hU hρ hH' le (W.col l) fun h hh => hW h hh l
  have inj := mulVec_injective_of_isUnit hu
  have key : ∀ a : Fin n → Qp p, (fun k => ev cA γ⁻¹ ((∑ l, a l • x l) k)) = W *ᵥ fun l => cA (γ⁻¹ (a l)) :=
    fun a => funext fun k => by
      simp only [Finset.sum_apply, Pi.smul_apply, map_sum, ev_smul, hx2, mulVec, dotProduct, mul_comm]; rfl
  have li : LinearIndependent (Qp p) x := Fintype.linearIndependent_iff.2 fun a ha l => by
    have := key a
    rw [ha] at this
    have := congrFun (inj (this.symm.trans (by ext; simp : _ = W *ᵥ 0))) l
    simpa using this
  have sp : HodgeTateSpace H ρ γ i = Submodule.span _ (Set.range fun l : {l // lam l = i} => x l) := by
    refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 (by rintro _ ⟨⟨l, rfl⟩, rfl⟩; exact hx1 l))
    obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 hu fun k => ev cA γ⁻¹ (y k)
    obtain ⟨V, hV, h1⟩ := open_fin (P := fun k u => ∀ δ, ev cA (δ * u) (y k) = ev cA δ (y k))
      fun k => ev_smooth cA (y k)
    have hcont : Continuous (MulAut.conj γ).toMonoidHom :=
      (continuous_const.mul continuous_id).mul continuous_const
    have T := fun l => tate _ (show IsOpen ((H' ⊓ V.comap (MulAut.conj γ).toMonoidHom : Subgroup _) : Set (Γ p))
      from hH'.inter (hV.preimage hcont)) (c l)
    have h2 : ∀ h ∈ H' ⊓ V.comap (MulAut.conj γ).toMonoidHom, ∀ l, σC h (c l) = eC h ^ (lam l - i) * c l := by
      intro h hh l
      have h3 := ((mem_HT i γ hH y).1 hy).1 h (le hh.1) γ⁻¹
      have e : h⁻¹ * γ⁻¹ = γ⁻¹ * (γ * h * γ⁻¹)⁻¹ := by group
      simp only [e, h1 _ (inv_mem (show γ * h * γ⁻¹ ∈ V from hh.2))] at h3
      rw [← hc] at h3
      have := congrFun (inj ((twistedSemilinearAction_mulVec i _ _ W lam (hW h hh.1) c).symm.trans h3)) l
      rw [← this, ← mul_assoc, ← zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero h), sub_add_sub_cancel, sub_self, zpow_zero, one_mul, this]
    have z : ∀ l, lam l ≠ i → c l = 0 := fun l hl =>
      (T l).2 _ (sub_ne_zero.2 hl) fun g hg => by rw [h2 g hg, coe_epsL_zpow_eq_eC_zpow]
    choose b _ hb using fun l => (T l).1 fun g hg => by
      by_cases h1 : lam l = i
      · rw [h2 g hg, h1, sub_self, zpow_zero, one_mul]
      · rw [z l h1, map_zero]
    have z' : ∀ l, lam l ≠ i → γ (b l) • x l = 0 := fun l hl => by
      rw [coe_inj ((hb l).symm.trans (z l hl)) , map_zero, zero_smul]
    have h4 : y - ∑ l, γ (b l) • x l = 0 := HT_inj i γ hH (sub_mem hy (sum_mem fun l _ => by
      by_cases h1 : lam l = i
      · exact Submodule.smul_mem _ _ (h1 ▸ hx1 l)
      · rw [z' l h1]; exact zero_mem _)) fun k => by
      rw [Pi.sub_apply, map_sub, congrFun (key _) k, ← congrFun hc k, sub_eq_zero]
      congr 1; ext l
      rw [hb]; exact congrArg cA (γ.symm_apply_apply _).symm
    rw [sub_eq_zero.1 h4]
    refine sum_mem fun l _ => ?_
    by_cases h1 : lam l = i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, h1⟩, rfl⟩)
    · rw [z' l h1]; exact zero_mem _
  rw [sp, finrank_span_eq_card (b := fun l : {l // lam l = i} => x l) (li.comp _ Subtype.val_injective), Fintype.card_subtype, Multiset.count_map]
  simp only [eq_comm]
  rfl
end
end PadicHodge.G
end
