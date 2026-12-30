import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.BorelCongruence
import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
open ArtinGalois.PrincipalSeriesJacquet (cK PS rr)
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem norm_one_of_v {z : x.K} (h : Valued.v z = 1) : ‖z‖ = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr h.le) (Valued.toNormedField.one_le_norm_iff.mpr h.ge)

def rho (k : Fin n) : ℂ := ((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2

def normalisedDiagonalCharacter (C : Fin n → (x.Kˣ →* ℂˣ)) (d : Fin n → x.K) : ℂ :=
  ∏ k : Fin n, cK (C k) (d k) * (‖d k‖ : ℂ) ^ rho k

def chi (C : Fin n → (x.Kˣ →* ℂˣ)) (b : GL (Fin n) x.K) : ℂ := normalisedDiagonalCharacter C fun k => b.val k k

theorem cK_coe_units (c : x.Kˣ →* ℂˣ) (z : x.Kˣ) : cK c (z : x.K) = (c z : ℂ) := by
  rw [cK, dif_pos z.ne_zero, Units.mk0_val]

theorem extendedCharacter_mul₃ (c : x.Kˣ →* ℂˣ) {s t : x.K} (hs : s ≠ 0) (ht : t ≠ 0) : cK c (s * t) = cK c s * cK c t := by
  rw [cK, cK, cK, dif_pos hs, dif_pos ht, dif_pos (mul_ne_zero hs ht), ← Units.val_mul, ← map_mul,
    show Units.mk0 (s * t) (mul_ne_zero hs ht) = Units.mk0 s hs * Units.mk0 t ht from Units.ext rfl]

theorem diagonalCharacter_mul (C : Fin n → (x.Kˣ →* ℂˣ)) {d e : Fin n → x.K} (hd : ∀ k, d k ≠ 0) (he : ∀ k, e k ≠ 0) :
    normalisedDiagonalCharacter C (fun k => d k * e k) = normalisedDiagonalCharacter C d * normalisedDiagonalCharacter C e := by
  simp only [normalisedDiagonalCharacter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [extendedCharacter_mul₃ _ (hd k) (he k), norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  ring

theorem chi_mul (C : Fin n → (x.Kˣ →* ℂˣ)) {b b' : GL (Fin n) x.K} (h : b ∈ BorelSubgroup₂) (h' : b' ∈ BorelSubgroup₂) :
    chi C (b * b') = chi C b * chi C b' := by
  rw [chi, show (fun k => (b * b').val k k) = fun k => b.val k k * b'.val k k from funext (BorelSubgroup₂.diag_mul h h'),
    diagonalCharacter_mul C (BorelSubgroup₂.diag_ne h) (BorelSubgroup₂.diag_ne h')]
  rfl

def Triv (C : Fin n → (x.Kˣ →* ℂˣ)) (M : ℕ) : Prop :=
  ∀ k (z : x.Kˣ), Valued.v ((z : x.K) - 1) ≤ ee M → C k z = 1

theorem v_one_of {M : ℕ} (hM : 1 ≤ M) {z : x.K} (h : Valued.v (z - 1) ≤ ee M) : Valued.v z = 1 :=
  (Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt h (by rw [map_one]; exact ee_lt_one_of_pos (by omega)))).trans (map_one _)

theorem chi_one {C : Fin n → (x.Kˣ →* ℂˣ)} {M : ℕ} (hM : 1 ≤ M) (hC : Triv C M) {b : GL (Fin n) x.K}
    (hK : b ∈ PrincipalCongruenceSubgroup₈ M) : chi C b = 1 := by
  rw [chi, normalisedDiagonalCharacter]
  refine Finset.prod_eq_one fun k _ => ?_
  have h : Valued.v (b.val k k - 1) ≤ ee M := by simpa using hK.2.2 k k
  have h1 := v_one_of hM h
  have hne : b.val k k ≠ 0 := fun h' => by rw [h', map_zero] at h1; exact zero_ne_one h1
  rw [norm_one_of_v h1, Complex.ofReal_one, Complex.one_cpow, mul_one, cK, dif_pos hne, hC k _ (by simpa using h)]
  simp

def PrincipalSeriesFixedVectors (C : Fin n → (x.Kˣ →* ℂˣ)) (M : ℕ) : Submodule ℂ (GL (Fin n) x.K → ℂ) where
  carrier := {f | ∀ b ∈ BorelSubgroup₂, ∀ g, ∀ u ∈ PrincipalCongruenceSubgroup₈ M, f (b * g * u) = chi C b * f g}
  zero_mem' := fun b _ g u _ => by simp
  add_mem' := fun {f f'} hf hf' b hb g u hu => by simp [hf b hb g u hu, hf' b hb g u hu, mul_add]
  smul_mem' := fun c f hf b hb g u hu => by simp [hf b hb g u hu, mul_left_comm]

theorem principalSeries_apply_borel_mul {C : Fin n → (x.Kˣ →* ℂˣ)} {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) {b : GL (Fin n) x.K}
    (hb : b ∈ BorelSubgroup₂) (g : GL (Fin n) x.K) : f (b * g) = chi C b * f g := by
  induction hf using Submodule.span_induction with
  | mem f h => exact h.2 b g hb
  | zero => simp
  | add f f' _ _ h h' => simp [h, h', mul_add]
  | smul c f _ h => simp [h, mul_left_comm]

theorem chi_id (C : Fin n → (x.Kˣ →* ℂˣ)) : chi C 1 = 1 := by simp [chi, normalisedDiagonalCharacter, cK]

theorem principalSeriesFixedVectors_le_principalSeries {C : Fin n → (x.Kˣ →* ℂˣ)} {M : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) : PrincipalSeriesFixedVectors C M ≤ PS C := by
  intro f hf
  refine Submodule.subset_span ⟨?_, fun b g hb => ?_⟩
  · refine isOpen_iff_forall_mem_open.2 fun k hk => ⟨(fun y => k⁻¹ * y) ⁻¹' (PrincipalCongruenceSubgroup₈ M : Subgroup (GL (Fin n) x.K)),
      ?_, (isOpen_principalCongruenceSubgroup₅ M hu).preimage (continuous_const_mul _), by simp [one_mem]⟩
    intro y (hy : k⁻¹ * y ∈ PrincipalCongruenceSubgroup₈ M) g
    have h := hf 1 (one_mem _) (g * k) (k⁻¹ * y) hy
    rw [chi_id, one_mul, one_mul, hk g] at h
    rw [← h]; congr 1; group
  · have h := hf b hb g 1 (one_mem _)
    rwa [mul_one] at h

theorem mem_Wf {C : Fin n → (x.Kˣ →* ℂˣ)} {M : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {f : GL (Fin n) x.K → ℂ} :
    f ∈ PrincipalSeriesFixedVectors C M ↔ f ∈ PS C ∧ ∀ u ∈ PrincipalCongruenceSubgroup₈ M, rr (x := x) (n := n) u f = f := by
  refine ⟨fun hf => ⟨principalSeriesFixedVectors_le_principalSeries hu hf, fun u hu' => funext fun y => ?_⟩, fun ⟨h1, h2⟩ b hb g u hu' => ?_⟩
  · have h := hf 1 (one_mem _) y u hu'
    rwa [one_mul, chi_id, one_mul] at h
  · have h : f (b * g * u) = f (b * g) := congrFun (h2 u hu') (b * g)
    rw [h, principalSeries_apply_borel_mul h1 hb]

def omS (x : LocalCorrespondence.LF) (n M : ℕ) : Setoid (PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) where
  r r r' := ∃ b ∈ BorelSubgroup₂ (x := x) (n := n), ∃ u ∈ PrincipalCongruenceSubgroup₈ (x := x) (n := n) M, r'.1 = b * r.1 * u
  iseqv := ⟨fun r => ⟨1, one_mem _, 1, one_mem _, (by simp : r.1 = 1 * r.1 * 1)⟩,
    fun ⟨b, hb, u, hu, e⟩ => ⟨b⁻¹, inv_mem hb, u⁻¹, inv_mem hu, by rw [e]; group⟩,
    fun ⟨b, hb, u, hu, e⟩ ⟨b', hb', u', hu', e'⟩ =>
      ⟨b' * b, mul_mem hb' hb, u * u', mul_mem hu hu', by rw [e', e]; group⟩⟩

abbrev FixedVectorBasisIndex (x : LocalCorrespondence.LF) (n M : ℕ) : Type := Quotient (omS x n M)

theorem finite_Om (M : ℕ) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) : Finite (FixedVectorBasisIndex x n M) := by
  haveI := finite_quotient_principalCongruenceSubgroup (x := x) (n := n) M hu
  refine Finite.of_surjective (fun q : (PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) ⧸ (PrincipalCongruenceSubgroup₈ M).subgroupOf (PrincipalCongruenceSubgroup₈ 0) =>
    Quotient.liftOn' q (fun r => (Quotient.mk (omS x n M) r : FixedVectorBasisIndex x n M)) fun a b h => Quotient.sound ?_) ?_
  · exact ⟨1, one_mem _, (a⁻¹ * b : (PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K))).1,
      Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 h), by simp⟩
  · rintro ⟨r⟩; exact ⟨QuotientGroup.mk r, rfl⟩

def rp {M : ℕ} (ω : FixedVectorBasisIndex x n M) : GL (Fin n) x.K :=
  if h : ∃ w : Equiv.Perm (Fin n), Quotient.mk (omS x n M) ⟨PermutationMatrix₃ w, Pm_mem_Kc_zero w⟩ = ω then PermutationMatrix₃ h.choose
  else (ω.out : (PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K))).1

theorem rp_mem_Kc_zero {M : ℕ} (ω : FixedVectorBasisIndex x n M) : rp ω ∈ PrincipalCongruenceSubgroup₈ 0 := by
  rw [rp]; split_ifs with h
  · exact Pm_mem_Kc_zero _
  · exact ω.out.2

theorem mk_doubleCosetRep {M : ℕ} (ω : FixedVectorBasisIndex x n M) : Quotient.mk (omS x n M) ⟨rp ω, rp_mem_Kc_zero ω⟩ = ω := by
  by_cases h : ∃ w : Equiv.Perm (Fin n), Quotient.mk (omS x n M) ⟨PermutationMatrix₃ w, Pm_mem_Kc_zero w⟩ = ω
  · have e : rp ω = PermutationMatrix₃ h.choose := by rw [rp, dif_pos h]
    simp only [e]; exact h.choose_spec
  · have e : rp ω = ω.out.1 := by rw [rp, dif_neg h]
    simp only [e, Subtype.coe_eta, Quotient.out_eq]

theorem exists_eq_borel_mul_doubleCosetRep_mul (M : ℕ) (y : GL (Fin n) x.K) : ∃ ω : FixedVectorBasisIndex x n M, ∃ b ∈ BorelSubgroup₂, ∃ u ∈ PrincipalCongruenceSubgroup₈ M, y = b * rp ω * u := by
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa_decomposition₅ y
  obtain ⟨b', hb', u, hu, e⟩ := Quotient.exact (mk_doubleCosetRep (Quotient.mk (omS x n M) ⟨k, hk⟩))
  refine ⟨Quotient.mk (omS x n M) ⟨k, hk⟩, b * b', mul_mem hb hb', u, hu, ?_⟩
  calc b * k = b * (b' * rp (Quotient.mk (omS x n M) ⟨k, hk⟩) * u) := congrArg (b * ·) e
    _ = _ := by simp only [mul_assoc]

theorem doubleCosetRep_inj {M : ℕ} {ω ω' : FixedVectorBasisIndex x n M} {b u : GL (Fin n) x.K} (hb : b ∈ BorelSubgroup₂) (hu : u ∈ PrincipalCongruenceSubgroup₈ M)
    (e : rp ω' = b * rp ω * u) : ω = ω' := by
  rw [← mk_doubleCosetRep ω, ← mk_doubleCosetRep ω']
  exact Quotient.sound ⟨b, hb, u, hu, e⟩

def phi (C : Fin n → (x.Kˣ →* ℂˣ)) (M : ℕ) (r y : GL (Fin n) x.K) : ℂ :=
  if h : ∃ b, b ∈ BorelSubgroup₂ ∧ ∃ u, u ∈ PrincipalCongruenceSubgroup₈ M ∧ y = b * r * u then chi C h.choose else 0

variable {C : Fin n → (x.Kˣ →* ℂˣ)} {M : ℕ}

theorem phi_eq (hM : 1 ≤ M) (hC : Triv C M) {r y b u : GL (Fin n) x.K} (hr : r ∈ PrincipalCongruenceSubgroup₈ 0) (hb : b ∈ BorelSubgroup₂)
    (hu : u ∈ PrincipalCongruenceSubgroup₈ M) (e : y = b * r * u) : phi C M r y = chi C b := by
  have h : ∃ b, b ∈ BorelSubgroup₂ ∧ ∃ u, u ∈ PrincipalCongruenceSubgroup₈ M ∧ y = b * r * u := ⟨b, hb, u, hu, e⟩
  rw [phi, dif_pos h]
  obtain ⟨hb', u', hu', e'⟩ := h.choose_spec
  set b' := h.choose
  have hd : b⁻¹ * b' ∈ PrincipalCongruenceSubgroup₈ M := by
    rw [show b⁻¹ * b' = b⁻¹ * (b' * r * u') * u'⁻¹ * r⁻¹ by group, ← e', e,
      show b⁻¹ * (b * r * u) * u'⁻¹ * r⁻¹ = r * (u * u'⁻¹) * r⁻¹ by group]
    exact conj_mem_Kc hr (mul_mem hu (inv_mem hu'))
  have := chi_mul C hb (mul_mem (inv_mem hb) hb')
  rwa [mul_inv_cancel_left, chi_one hM hC hd, mul_one] at this

theorem phi_zero {r y : GL (Fin n) x.K} (h : ¬ ∃ b, b ∈ BorelSubgroup₂ ∧ ∃ u, u ∈ PrincipalCongruenceSubgroup₈ M ∧ y = b * r * u) : phi C M r y = 0 :=
  dif_neg h

theorem phi_mem (hM : 1 ≤ M) (hC : Triv C M) {r : GL (Fin n) x.K} (hr : r ∈ PrincipalCongruenceSubgroup₈ 0) : phi C M r ∈ PrincipalSeriesFixedVectors C M := by
  intro b hb g u hu
  by_cases h : ∃ b, b ∈ BorelSubgroup₂ ∧ ∃ u, u ∈ PrincipalCongruenceSubgroup₈ M ∧ g = b * r * u
  · obtain ⟨b', hb', u', hu', e⟩ := h
    rw [phi_eq hM hC hr hb' hu' e, phi_eq hM hC hr (mul_mem hb hb') (mul_mem hu' hu) (by rw [e]; group),
      chi_mul C hb hb']
  · rw [phi_zero h, phi_zero, mul_zero]
    rintro ⟨b', hb', u', hu', e⟩
    exact h ⟨b⁻¹ * b', mul_mem (inv_mem hb) hb', u' * u⁻¹, mul_mem hu' (inv_mem hu), by
      rw [show b⁻¹ * b' * r * (u' * u⁻¹) = b⁻¹ * (b' * r * u') * u⁻¹ by group, ← e]; group⟩

theorem basisFunction_doubleCosetRep (hM : 1 ≤ M) (hC : Triv C M) (ω ω' : FixedVectorBasisIndex x n M) :
    phi C M (rp ω) (rp ω') = if ω' = ω then 1 else 0 := by
  split_ifs with h
  · subst h; rw [phi_eq hM hC (rp_mem_Kc_zero _) (one_mem _) (one_mem _) (by simp), chi_id]
  · exact phi_zero fun ⟨b, hb, u, hu, e⟩ => h (doubleCosetRep_inj hb hu e).symm

variable [Fintype (FixedVectorBasisIndex x n M)]

theorem expand (hM : 1 ≤ M) (hC : Triv C M) {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PrincipalSeriesFixedVectors C M) (y : GL (Fin n) x.K) :
    f y = ∑ ω : FixedVectorBasisIndex x n M, f (rp ω) * phi C M (rp ω) y := by
  obtain ⟨ω, b, hb, u, hu, rfl⟩ := exists_eq_borel_mul_doubleCosetRep_mul M y
  have h : ∀ ω' : FixedVectorBasisIndex x n M, phi C M (rp ω') (b * rp ω * u) = chi C b * phi C M (rp ω') (rp ω) := fun ω' =>
    phi_mem hM hC (rp_mem_Kc_zero ω') b hb _ u hu
  simp only [h, basisFunction_doubleCosetRep hM hC]
  rw [Finset.sum_eq_single ω (fun ω' _ h' => by simp [Ne.symm h']) (by simp), hf b hb _ u hu]
  simp [mul_comm]

def coord (hM : 1 ≤ M) (hC : Triv C M) : PrincipalSeriesFixedVectors C M ≃ₗ[ℂ] (FixedVectorBasisIndex x n M → ℂ) where
  toFun f ω := f.1 (rp ω)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ ω, c ω • phi C M (rp ω),
    Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (phi_mem hM hC (rp_mem_Kc_zero ω))⟩
  left_inv f := Subtype.ext (funext fun y => by
    rw [expand hM hC f.2 y]; simp [Finset.sum_apply])
  right_inv c := funext fun ω => by simp [Finset.sum_apply, basisFunction_doubleCosetRep hM hC]

theorem finrank_Wf (hM : 1 ≤ M) (hC : Triv C M) : Module.finrank ℂ (PrincipalSeriesFixedVectors C M) = Fintype.card (FixedVectorBasisIndex x n M) := by
  rw [(coord hM hC).finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem trace_Wf (hM : 1 ≤ M) (hC : Triv C M) (Rs : Finset (GL (Fin n) x.K)) (cx : GL (Fin n) x.K → ℂ)
    (T : Module.End ℂ (PrincipalSeriesFixedVectors C M)) (hT : ∀ f : PrincipalSeriesFixedVectors C M, ∀ y, (T f).1 y = ∑ g ∈ Rs, cx g * f.1 (y * g)) :
    LinearMap.trace ℂ (PrincipalSeriesFixedVectors C M) T = ∑ ω : FixedVectorBasisIndex x n M, ∑ g ∈ Rs, cx g * phi C M (rp ω) (rp ω * g) := by
  rw [← LinearMap.trace_conj' T (coord hM hC), LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (FixedVectorBasisIndex x n M)),
    Matrix.trace]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  show (T ((coord hM hC).symm (Pi.single ω 1))).1 (rp ω) = _
  rw [hT]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  simp [coord, Finset.sum_apply, Pi.single_apply]

end ArtinGaloisProofs.loctrin
