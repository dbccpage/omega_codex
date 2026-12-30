import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.InertPrime
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.SplittingCharacterAvatar
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.LocalIdeleConjugation
open AutomorphicRepresentationsGL (ev abF)
open ArtinGalois.AutZ
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem norm_p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  have e : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p]) := (map_natCast _ p).symm
  rw [e, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem norm_unit_nat {m : ℕ} (h : ¬ p ∣ m) : ‖(m : ℂ_[p])‖ = 1 := by
  have e : (m : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (m : ℚ_[p]) := (map_natCast _ m).symm
  rw [e, norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)

theorem norm_dvd_nat {m : ℕ} (h : p ∣ m) : ‖(m : ℂ_[p])‖ < 1 := by
  obtain ⟨d, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_p_lt (IsUltrametricDist.norm_natCast_le_one ℂ_[p] d)

theorem norm_eq_one {u : ℂ_[p]} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := (1 : ℂ_[p])) (by simpa using h.ne)
  rw [sub_add_cancel, norm_one] at this
  rw [this, max_eq_right h.le]

def U1 (p : ℕ) [Fact p.Prime] : Subgroup ℂ_[p]ˣ where
  carrier := {u | ‖(u : ℂ_[p]) - 1‖ < 1}
  one_mem' := by simp
  mul_mem' {a b} (ha : ‖(a : ℂ_[p]) - 1‖ < 1) (hb : ‖(b : ℂ_[p]) - 1‖ < 1) := by
    show ‖((a * b : ℂ_[p]ˣ) : ℂ_[p]) - 1‖ < 1
    rw [Units.val_mul, show (a : ℂ_[p]) * b - 1 = a * ((b : ℂ_[p]) - 1) + ((a : ℂ_[p]) - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha)
    rwa [norm_mul, norm_eq_one ha, one_mul]
  inv_mem' {a} (ha : ‖(a : ℂ_[p]) - 1‖ < 1) := by
    show ‖((a⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1‖ < 1
    rw [Units.val_inv_eq_inv_val, show (a : ℂ_[p])⁻¹ - 1 = -((a : ℂ_[p])⁻¹ * ((a : ℂ_[p]) - 1)) by
      rw [mul_sub, inv_mul_cancel₀ a.ne_zero]; ring, norm_neg, norm_mul, norm_inv, norm_eq_one ha]
    simpa using ha

theorem mem_U1 {u : ℂ_[p]ˣ} : u ∈ U1 p ↔ ‖(u : ℂ_[p]) - 1‖ < 1 := Iff.rfl

theorem pow_p_U1 {u : ℂ_[p]ˣ} (h : u ^ p ∈ U1 p) : u ∈ U1 p := by
  rw [mem_U1, Units.val_pow_eq_pow_val] at h
  have hp : p.Prime := Fact.out
  have hu : ‖(u : ℂ_[p])‖ = 1 := by
    have := norm_eq_one h
    rw [norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 this
  rw [mem_U1]
  let d := (u : ℂ_[p]) - 1
  have hd : ‖d‖ ≤ 1 := by
    show ‖(u : ℂ_[p]) - 1‖ ≤ 1
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max (u : ℂ_[p]) (-1)).trans ?_
    simp [hu]
  let s := ∑ i ∈ Finset.Ioo 0 p, d ^ i * (p.choose i : ℂ_[p])
  have hs : ‖s‖ < 1 := by
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le (Finset.Ioo 0 p) fun i => d ^ i * (p.choose i : ℂ_[p])
    refine hle.trans_lt ?_
    have hi' := hi ⟨1, by simp [hp.one_lt]⟩
    rw [Finset.mem_Ioo] at hi'
    rw [norm_mul, norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ (norm_nonneg _) hd) (norm_nonneg _)
      (norm_dvd_nat (hp.dvd_choose_self hi'.1.ne' hi'.2))
  have e : (u : ℂ_[p]) ^ p - 1 = d ^ p + s := by
    have h1 : (u : ℂ_[p]) ^ p = ∑ i ∈ Finset.range (p + 1), d ^ i * 1 ^ (p - i) * (p.choose i : ℂ_[p]) := by
      rw [← add_pow]; simp [d]
    rw [h1, Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    have : Finset.Ico 1 p = Finset.Ioo 0 p := by ext i; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    simp only [s, one_pow, mul_one, zero_add, this, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    ring
  by_contra hd1
  push Not at hd1
  have h1 : ‖d ^ p‖ = 1 := by rw [norm_pow, le_antisymm hd hd1, one_pow]
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hs.ne'), h1] at h
  exact absurd h (not_lt.2 (le_max_left _ _))

theorem prime_to_p {u : ℂ_[p]ˣ} {n : ℕ} (hn : 0 < n) (h : u ^ n ∈ U1 p) : ∃ m, ¬ p ∣ m ∧ u ^ m ∈ U1 p := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (Fact.out : p.Prime).ne_one
  refine ⟨m, hm, ?_⟩
  clear hn
  induction e with
  | zero => simpa using h
  | succ e ih =>
    refine ih (pow_p_U1 ?_)
    rwa [← pow_mul, show p ^ e * m * p = p ^ (e + 1) * m by ring]

theorem root_unique (j : ℂ →+* ℂ_[p]) {ω : ℂˣ} {m : ℕ} (hm : ¬ p ∣ m) (hω : ω ^ m = 1)
    (h : Units.map j.toMonoidHom ω ∈ U1 p) : ω = 1 := by
  by_contra h1
  have h0 : ∑ i ∈ Finset.range m, (j (ω : ℂ)) ^ i = 0 := by
    have e := geom_sum_mul (j (ω : ℂ)) m
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hω, Units.val_one, map_one, sub_self] at e
    exact (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 fun e' => h1 (Units.ext (j.injective (e'.trans (map_one j).symm))))
  have hs : ‖∑ i ∈ Finset.range m, ((j (ω : ℂ)) ^ i - 1)‖ < 1 := by
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le (Finset.range m) fun i => (j (ω : ℂ)) ^ i - 1
    refine hle.trans_lt ?_
    simpa [mem_U1] using pow_mem h i
  rw [Finset.sum_sub_distrib, h0, zero_sub, norm_neg, Finset.sum_const, Finset.card_range, nsmul_one,
    norm_unit_nat hm] at hs
  exact lt_irrefl _ hs

theorem root_exists (j : ℂ →+* ℂ_[p]) {u : ℂ_[p]ˣ} {m : ℕ} (hm : ¬ p ∣ m) (h : u ^ m ∈ U1 p) :
    ∃ ω : ℂˣ, ω ^ m = 1 ∧ (Units.map j.toMonoidHom ω)⁻¹ * u ∈ U1 p := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => hm (e ▸ dvd_zero p)
  have hr := Complex.isPrimitiveRoot_exp m hm0.ne'
  have hrj : IsPrimitiveRoot (j (Complex.exp (2 * Real.pi * Complex.I / m))) m := hr.map_of_injective j.injective
  have e := congrArg (Polynomial.eval (u : ℂ_[p])) (Polynomial.X_pow_sub_one_eq_prod hm0 hrj)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod,
    Polynomial.eval_C] at e
  rw [mem_U1, Units.val_pow_eq_pow_val, e, norm_prod] at h
  obtain ⟨μ, hμ, hlt⟩ : ∃ μ ∈ Polynomial.nthRootsFinset m (1 : ℂ_[p]), ‖(u : ℂ_[p]) - μ‖ < 1 := by
    by_contra! hc
    exact absurd h (not_lt.2 (Finset.one_le_prod₀ hc))
  rw [Polynomial.mem_nthRootsFinset hm0] at hμ
  haveI : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨i, -, rfl⟩ := hrj.eq_pow_of_pow_eq_one hμ
  refine ⟨Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / m) ^ i) (pow_ne_zero _ (Complex.exp_ne_zero _)),
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, pow_right_comm, hr.pow_eq_one, one_pow, Units.val_one]), ?_⟩
  rw [mem_U1, Units.val_mul, Units.val_inv_eq_inv_val]
  set v := j (Complex.exp (2 * Real.pi * Complex.I / m)) ^ i with hv
  have hv0 : v ≠ 0 := pow_ne_zero _ (hrj.ne_zero hm0.ne')
  have hn : ‖v‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0.ne').1 ?_
    rw [← norm_pow, hμ, norm_one]
  show ‖(j (Complex.exp (2 * Real.pi * Complex.I / m) ^ i))⁻¹ * (u : ℂ_[p]) - 1‖ < 1
  rw [map_pow, ← hv, show v⁻¹ * (u : ℂ_[p]) - 1 = v⁻¹ * ((u : ℂ_[p]) - v) by rw [mul_sub, inv_mul_cancel₀ hv0],
    norm_mul, norm_inv, hn, inv_one, one_mul]
  exact hlt

def finiteIdeleAvatarHom (j : ℂ →+* ℂ_[p]) (χ : HeckeCharacter₂ K) (wt : (K →+* ℂ) → ℤ) (e : (K →+* ℂ) → AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p]) :
    (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* ℂ_[p]ˣ where
  toFun z := Units.map j.toMonoidHom (muF χ z) * ∏ σ, Units.map (e σ).toMonoidHom z ^ wt σ
  map_one' := by simp
  map_mul' a b := by simp [mul_zpow, Finset.prod_mul_distrib, mul_mul_mul_comm]

theorem finiteIdeleAvatarHom_val (j : ℂ →+* ℂ_[p]) (χ : HeckeCharacter₂ K) (wt : (K →+* ℂ) → ℤ) (e : (K →+* ℂ) → AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p])
    (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : (finiteIdeleAvatarHom j χ wt e z : ℂ_[p]) = ArtinGalois.UnitaryWeilRepresentation.padicAvatarOfWeight j χ wt e z := by
  show ((Units.map j.toMonoidHom (muF χ z) * ∏ σ, Units.map (e σ).toMonoidHom z ^ wt σ : ℂ_[p]ˣ) : ℂ_[p]) = _
  rw [Units.val_mul, Units.coe_prod]
  simp only [Units.val_zpow_eq_zpow_val]
  rfl

theorem isOpen_comap_finiteIdeleAvatarHom (j : ℂ →+* ℂ_[p]) (χ : HeckeCharacter₂ K) (wt : (K →+* ℂ) → ℤ) (e : (K →+* ℂ) → AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p])
    (he : ∀ σ, Continuous (e σ)) : IsOpen ((U1 p).comap (finiteIdeleAvatarHom j χ wt e) : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) := by
  have hc : Continuous fun z : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ => ∏ σ, (e σ z.val) ^ wt σ :=
    continuous_finsetProd _ fun σ _ => ((he σ).comp Units.continuous_val).zpow₀ _
      fun z => Or.inl ((Units.isUnit z).map (e σ)).ne_zero
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (inter_mem ((hc_open χ).mem_nhds (one_mem _))
    ((isOpen_lt (hc.sub continuous_const).norm continuous_const).mem_nhds (show ‖(∏ σ, (e σ (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).val) ^ wt σ) - 1‖ < (1 : ℝ) by simp))) ?_)
  rintro z ⟨hz, hz'⟩
  show ‖(finiteIdeleAvatarHom j χ wt e z : ℂ_[p]) - 1‖ < 1
  rw [finiteIdeleAvatarHom_val, ArtinGalois.UnitaryWeilRepresentation.padicAvatarOfWeight, show χ.χ (ofFin z) = 1 from MonoidHom.mem_ker.1 hz, Units.val_one, map_one, one_mul]
  exact hz'

theorem finiteIdeleAvatarHom_principal (j : ℂ →+* ℂ_[p]) (χ : HeckeCharacter₂ K) (wt : (K →+* ℂ) → ℤ) (h : χ.Alg wt)
    (e : (K →+* ℂ) → AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p]) (he : IsPadicAdelicExtension j e) (x : Kˣ) : finiteIdeleAvatarHom j χ wt e (prF x) = 1 := by
  refine Units.ext ?_
  have h2 : ∀ σ, e σ (prF x).val = j (σ (x : K)) := fun σ => (he σ).2 _
  rw [finiteIdeleAvatarHom_val, ArtinGalois.UnitaryWeilRepresentation.padicAvatarOfWeight]
  simp only [h2]
  rw [Finset.prod_congr rfl fun σ _ => (map_zpow₀ j (σ (x : K)) (wt σ)).symm, ← map_prod, ← map_mul, mul_comm,
    alg_rat χ wt h x, map_one, Units.val_one]

theorem apply_sg_one_eq_zero_of_notMem {j : ℂ →+* ℂ_[p]} {e : (K →+* ℂ) → AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p]} (he : IsPadicAdelicExtension j e) (σ : K →+* ℂ)
    {v : RamanujanSelberg.Pl K} (hv : (p : 𝓞 K) ∉ v.asIdeal) : e σ (sg v 1) = 0 := by
  obtain ⟨l, hl, hlv⟩ := exists_prime_mem v
  refine map_finiteAdeleSingle_one_eq_zero (e σ) (he σ).1 hlv (le_of_eq ?_)
  rw [(he σ).2]
  simp only [map_natCast]
  exact (norm_nat hl (by rintro rfl; exact hv hlv)).symm

theorem finiteIdeleAvatarHom_localIdele {j : ℂ →+* ℂ_[p]} {e : (K →+* ℂ) → AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p]} (he : IsPadicAdelicExtension j e) (χ : HeckeCharacter₂ K)
    (wt : (K →+* ℂ) → ℤ) {v : RamanujanSelberg.Pl K} (hv : (p : 𝓞 K) ∉ v.asIdeal) (y : (AdelicSymplecticBasics.Fv K v)ˣ) :
    finiteIdeleAvatarHom j χ wt e (finId v y) = Units.map j.toMonoidHom (muF χ (finId v y)) := by
  refine Units.ext ?_
  rw [finiteIdeleAvatarHom_val, ArtinGalois.UnitaryWeilRepresentation.padicAvatarOfWeight, Finset.prod_eq_one, mul_one]
  · rfl
  · intro σ _
    rw [finId_one (e σ) (apply_sg_one_eq_zero_of_notMem he σ hv), one_zpow]

end ArtinGaloisProofs.LocalIdeleConjugation
