import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TateDeRham
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.FrobeniusInvariantPeriods
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.Frobenius
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights PadicHodge.G PeriodModulesAndTowers.PeriodRingRegularity
open PadicHodge hiding io
open PadicHodge.W (dD dD_injective bT βT)
open PadicHodge.Z (ιp φT)
open Cris (incl mem_bcrisFrobeniusInvariants_iff incl_σ incl_injective)
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {g : Γ p} {x y : BdR p}

def qq : ℚ_[p] →ₐ[ℤ_[p]] BdR p := ⟨al.comp (algebraMap _ _), al_algebraMap_padicInt⟩
theorem qq_eq_al_algebraMap (q : ℚ_[p]) : qq q = al (algebraMap _ _ q) := rfl

variable (p) in
def be : Subalgebra ℤ_[p] (BdR p) :=
  ((AlgHom.equalizer φB (AlgHom.id ℤ_[p] _)).map (incl p)).copy (BcrisFrobeniusInvariants p) (Set.ext fun _ => mem_bcrisFrobeniusInvariants_iff)

theorem galois_mem_Be (g : Γ p) (h : x ∈ be p) : σD g x ∈ be p := by
  obtain ⟨b, e, rfl⟩ := mem_bcrisFrobeniusInvariants_iff.1 h
  exact mem_bcrisFrobeniusInvariants_iff.2 ⟨σB g b, by rw [← PadicHodge.W.galois_frobenius_comm_bcris, e], incl_σ g b⟩

theorem incl_eq {b : Bcris p} {k : ℕ} {m} (h : bT p _ m = bT p _ (tB p _) ^ k * βT ℤ_[p] b) : incl p b = tt p (-k) * dD p (ιp m) := by
  have e := (ex_κM (p := p)).choose_spec.2.2
  rw [← e, h, map_mul, map_pow, e, ← PadicHodge.Z.tD, ← tt_nat, ← mul_assoc, tt_neg, one_mul]; rfl

theorem mem_Be_of_frobenius_eq_pow_mul {k : ℕ} {m} (h : (mφ p ℤ_[p]).B m = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k * m) : tt p (-k) * dD p (ιp m) ∈ be p := by
  obtain ⟨b, e⟩ := ((Frob.isUnit_psB_t (p := p)).pow k).dvd (a := Frob.psB m)
  have u := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).map (bT p _)).pow k
  have e : bT p _ m = bT p _ (tB p _) ^ k * βT ℤ_[p] b := u.mul_left_cancel (by
    simpa only [map_mul, map_pow, Frob.βT_ps, BreuilKisin.fB, h, t_phi, mul_pow, mul_assoc] using congrArg (βT ℤ_[p]) e)
  refine mem_bcrisFrobeniusInvariants_iff.2 ⟨b, βT_inj ((PadicHodge.W.tT_unit.pow k).mul_left_cancel (u.mul_left_cancel ?_)), incl_eq e⟩
  rw [← e]
  simpa only [map_mul, map_pow, PadicHodge.Z.φT_b, h, t_phi, mul_pow, mul_assoc, PadicHodge.Z.βT_φ] using congrArg φT e.symm

theorem qq_mem_Be (q : ℚ_[p]) : qq q ∈ be p := by
  simpa [PadicHodge.Z.ιp_q, ← algClosureToBdRPlus_padic, dD_fD_eq_al, qq_eq_al_algebraMap] using mem_Be_of_frobenius_eq_pow_mul (k := 0) (m := PadicHodge.Z.padicToBmaxPlus q) (by simp [PadicHodge.Z.mor_q])

theorem exists_qq_eq_of_mem_Be_inter_Fil_zero (h : x ∈ be p) (f : x ∈ Fil p 0) : ∃ q, qq q = x := by
  obtain ⟨b, e, rfl⟩ := mem_bcrisFrobeniusInvariants_iff.1 h
  obtain ⟨y, hy⟩ := mem_Bplus.2 f
  obtain ⟨d, m, r⟩ := PadicHodge.Z.T_rep (βT ℤ_[p] b)
  obtain ⟨q, e⟩ := PadicHodge.Z.fs_T (y := βT ℤ_[p] b) (by rw [← PadicHodge.Z.βT_φ, e]) ⟨d, m, r, y, dD_injective (by
    rw [map_mul, map_pow, ← tt_nat, hy, incl_eq r, mul_left_comm, ← mul_assoc, tt_neg, one_mul])⟩
  exact ⟨q, by simp [incl_eq (b := b) (k := 0) (m := PadicHodge.Z.padicToBmaxPlus q) (by simp [e]), PadicHodge.Z.ιp_q, ← algClosureToBdRPlus_padic, dD_fD_eq_al, qq_eq_al_algebraMap]⟩

theorem exists_regular (ho : IsOpen (H : Set (Γ p))) : ∃ f, PeriodModulesAndTowers.Regular σB H f := by
  obtain ⟨K, _, h⟩ := ex_fld ho
  obtain rfl : H = K.fixingSubgroup := Subgroup.ext fun g => (h g).trans (K.mem_fixingSubgroup_iff g).symm
  exact ⟨_, Cris.regular K⟩

theorem exists_eq_qq_mul_of_mem_Be (hx : x ∈ be p) (hy : y ∈ be p) (y0 : y ≠ 0) (h : ∀ᶠ g in 𝓝 1, σD g x * y = x * σD g y) : ∃ q, x = qq q * y := by
  obtain ⟨H, ho, h⟩ := ex_open h
  obtain ⟨_, R⟩ := exists_regular ho
  have := R.dom
  obtain ⟨a, ha, rfl⟩ := mem_bcrisFrobeniusInvariants_iff.1 hx
  obtain ⟨b, hb, rfl⟩ := mem_bcrisFrobeniusInvariants_iff.1 hy
  have b0 : b ≠ 0 := ne_zero_of_map y0
  obtain ⟨e, f, rfl⟩ := R.frac a b b0 fun g hg => incl_injective (by simpa only [map_mul, incl_σ] using h g hg)
  obtain ⟨c, hc⟩ := PadicHodge.W.D_inv ho (incl p e) fun g hg => by rw [← incl_σ, f g hg]
  obtain ⟨q, hq⟩ := exists_qq_eq_of_mem_Be_inter_Fil_zero (mem_bcrisFrobeniusInvariants_iff.2 ⟨e, mul_right_cancel₀ b0 (by rwa [map_mul, hb] at ha), rfl⟩) (hc ▸ (leadingTerm_zero_al c).mem)
  exact ⟨q, by rw [hq, map_mul]⟩

theorem mem_Fil_zero_of_stable_line_Be (ho : IsOpen (H : Set (Γ p))) {η : Γ p → Qp p} (c : Ch H η) (hx : x ∈ be p)
    (h : ∀ g ∈ H, ∃ q : ℚ_[p], ‖q‖ = 1 ∧ algebraMap _ _ q = η g ∧ σD g x = qq q * x) : x ∈ Fil p 0 := by
  by_cases x0 : x = 0
  · exact x0 ▸ zero_mem _
  obtain ⟨_, R⟩ := exists_regular ho
  obtain ⟨b, hb, rfl⟩ := mem_bcrisFrobeniusInvariants_iff.1 hx
  have : ∀ g ∈ H, ∃ u : ℤ_[p]ˣ, algebraMap ℤ_[p] _ u.1 = η g ∧ σB g b = u.1 • b := fun g hg => by
    obtain ⟨q, n, e, h⟩ := h g hg
    exact ⟨PadicInt.mkUnits n, e, incl_injective (by rw [incl_σ, h, map_smul, Algebra.smul_def, ← qq.commutes]; rfl)⟩
  choose! u e h using this
  have I : Isometry (algebraMap ℤ_[p] (Qp p)) :=
    AddMonoidHomClass.isometry_of_norm _ fun z => norm_algebraMap' (Qp p) (z : ℚ_[p])
  obtain ⟨i, hi⟩ := (R.line u b (fun g hg k hk => Units.ext (I.injective (by
    rw [Units.val_mul, map_mul, e g hg, e k hk, e _ (mul_mem hg hk), c.mul g hg k hk])))
    (I.comp_continuousOn_iff.1 (c.cont.congr e)) (ne_zero_of_map x0) h).exists_right_inv
  have h1 := congrArg φB hi
  have h2 := congrArg (incl p) hi
  simp only [map_mul, map_one, hb] at h1 h2
  obtain ⟨n, Ω, l, h0⟩ := exists_hasLeadingTerm_ne_zero x0
  obtain ⟨y, hy, l'⟩ := l.inv h0
  obtain rfl := left_inv_eq_right_inv hy h2
  rcases le_total 0 n with le | le
  · exact fil_le l.mem le
  obtain ⟨q, hq⟩ := exists_qq_eq_of_mem_Be_inter_Fil_zero (mem_bcrisFrobeniusInvariants_iff.2 ⟨i, by linear_combination i * h1 - φB i * hi, rfl⟩) (fil_le l'.mem (by omega))
  rw [← hq, qq_eq_al_algebraMap] at hy
  exact (fil_smul_iff (ne_zero_of_map (left_ne_zero_of_mul_eq_one hy))).1 (mem_of_eq (leadingTerm_tt_one 0).mem (by rw [hy, tt_zero]))

def ai : Ainf p →ₐ[ℤ_[p]] BdR p := ⟨(dD p).comp (aD p), fun _ => rfl⟩
theorem ai_eq_dD_aD (r : Ainf p) : ai r = dD p (aD p r) := rfl
theorem Ld_zero_ai_theta (r : Ainf p) : HasLeadingTerm₂ 0 (ai r) (θ p r) := thetaBdR_ainfToBdRPlus r ▸ leadingTerm_zero_dD _
theorem galois_ainf_image (g : Γ p) (r : Ainf p) : σD g (ai r) = ai (σA g r) := by rw [ai_eq_dD_aD, PadicHodge.W.sD_d, galois_ainfToBdRPlus, ai_eq_dD_aD]

theorem fil_of_dvd {k : ℕ} {y : BdRPlus p} (h : xiBdRPlus p ^ k ∣ y) : dD p y ∈ Fil p k := by
  obtain ⟨c, rfl⟩ := PadicHodge.Z.associated_tBdRPlus_xi.pow_pow.dvd.trans h
  exact ⟨_, c, by simp [tt_nat], rfl⟩

theorem exists_Be_lift_sub_mul_mem_Fil_zero {k : ℕ} (h : x ∈ Fil p (-k)) : ∃ q, ∀ r, ∃ m, qq q * (tt p (-k) * dD p (ιp (mB p _ m))) ∈ be p ∧
    qq q * (tt p (-k) * dD p (ιp (mB p _ m))) - x * ai r ∈ Fil p 0 := by
  obtain ⟨_, y, rfl, -⟩ := h
  obtain ⟨c, hc⟩ := (fs ℤ_[p] (coef_padicInt₂ (p := p))).fs1 k
  obtain ⟨d, a, z, e⟩ := D_bdd y k
  have P : ∀ c : ℕ, qq ((p : ℚ_[p]) ^ c)⁻¹ * (p : BdR p) ^ c = 1 := fun c => by
    rw [← map_natCast qq, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne _)), map_one]
  refine ⟨(p ^ d : ℚ_[p])⁻¹ * (p ^ c : ℚ_[p])⁻¹, fun r => ?_⟩
  obtain ⟨b, ⟨m, hm⟩, φ, v⟩ := hc (iR p _ (a * r))
  rw [← PadicHodge.coe_bmaxToDeRham_eq_iota coef_padicInt₂, ← io_rB_eq_rD coef_padicInt₂, ← map_sub, ← PadicHodge.Z.dvd_ι, map_sub, PadicHodge.Z.ιp_i, map_mul] at v
  rw [pow_zero, one_mul] at hm
  have : qq ((p ^ d : ℚ_[p])⁻¹ * (p ^ c : ℚ_[p])⁻¹) * (tt p (-k) * dD p (ιp (mB p _ m))) = qq (p ^ d : ℚ_[p])⁻¹ * (tt p (-k) * dD p (ιp b)) := by
    rw [mB, ← hm]; simp only [map_mul, map_pow, map_natCast]
    linear_combination qq (p ^ d : ℚ_[p])⁻¹ * (tt p (-k) * dD p (ιp b)) * P c
  refine ⟨m, this ▸ mul_mem (qq_mem_Be _) (mem_Be_of_frobenius_eq_pow_mul φ), ?_⟩
  have f := fil_smul (algebraMap ℚ_[p] _ (p ^ d : ℚ_[p])⁻¹) (fil_mul (leadingTerm_tt_one (-k)).mem (fil_of_dvd (k := k) (y := ιp b - (p : BdRPlus p) ^ d * y * aD p r) (by
    rw [e, add_mul, ← sub_sub, mul_assoc]; exact v.sub (dvd_mul_right ..))))
  rw [neg_add_cancel, ← qq_eq_al_algebraMap] at f
  refine mem_of_eq f ?_
  rw [this]; simp only [map_sub, map_mul, map_pow, map_natCast, ai_eq_dD_aD]
  linear_combination tt p (-k) * dD p y * dD p (aD p r) * P d

theorem exists_mem_Be_sub_mem_Fil_zero (x : BdR p) : ∃ b ∈ be p, b - x ∈ Fil p 0 := by
  obtain ⟨k, h⟩ := exists_fil x
  obtain ⟨q, h⟩ := exists_Be_lift_sub_mul_mem_Fil_zero h
  obtain ⟨m, a, b⟩ := h 1
  exact ⟨_, a, by rwa [map_one, mul_one] at b⟩

theorem linearMap_padic_mul (l : BdR p →ₗ[ℤ_[p]] ℚ_[p]) (q : ℚ_[p]) (x : BdR p) : l (qq q * x) = q * l x := by
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) q
  refine (IsLocalization.map_units ℚ_[p] b).mul_left_cancel ?_
  rw [mul_comm] at e
  rw [← mul_assoc, e, ← Algebra.smul_def, ← Algebra.smul_def, ← map_smul, ← map_smul, ← smul_mul_assoc, ← map_smul qq,
    Algebra.smul_def, e, qq.commutes, Algebra.smul_def]

theorem exists_form (k : ℕ) : ∃ (l : BdR p →ₗ[ℤ_[p]] ℚ_[p]) (C : ℝ), l 1 = 1 ∧ ∀ m, ‖l (tt p (-k) * dD p (ιp (mB p _ m)))‖ ≤ C := by
  let _ : Algebra ℤ_[p] (AmaxWithCoefficients p ℤ_[p]) := ((aM p _).comp ((iR p _).comp (algebraMap ℤ_[p] _))).toAlgebra
  have M := PadicHodge.max ℤ_[p] (coef_padicInt₂ (p := p))
  let j : AmaxWithCoefficients p ℤ_[p] →ₐ[ℤ_[p]] BdR p := ⟨(dD p).comp (ιp.comp (mB p _)), fun a => congrArg (dD p) (PadicHodge.Z.ιp_i _)⟩
  let f := (LinearMap.mulLeft ℤ_[p] (tt p (-k))).comp j.toLinearMap
  have inj : Function.Injective f := (mul_right_injective₀ (tt_ne _)).comp (dD_injective.comp (PadicHodge.Z.ιp_inj.comp
    (IsLocalization.injective (BmaxPlusWithCoefficients p ℤ_[p]) (Submonoid.powers_le.2 (mem_nonZeroDivisors_iff_left.2 M.tf)))))
  obtain ⟨t, ft⟩ : ∃ t, f t = 1 := ⟨cM p _ (tC p) ^ k, show _ * j _ = _ by rw [map_pow, ← tt_neg k, tt_nat]; rfl⟩
  obtain ⟨I, e, l, h1, h2⟩ := ex_coord (p := p) (A := AmaxWithCoefficients p ℤ_[p]) ⟨M.tf, M.complete⟩
  obtain ⟨i, hi⟩ : ∃ i, l i t ≠ 0 := by
    by_contra! h
    have : t = 0 := M_haus fun n => by
      obtain ⟨c, hc⟩ := h2 n t
      refine (dvd_sub_left (Finset.dvd_sum fun i hi => ?_)).1 hc
      obtain ⟨b, hb⟩ := hc
      rw [← Nat.cast_pow, ← nsmul_eq_mul] at hb
      have := congrArg (l i) hb
      simp only [map_sub, h, map_nsmul, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h1] at this
      rw [Finset.sum_eq_single_of_mem i hi (by simp +contextual), if_pos rfl, zero_sub, smul_eq_mul, mul_one, neg_eq_iff_eq_neg] at this
      exact ⟨-(l i b • e i), by simp [this, Algebra.smul_def, mul_assoc]⟩
    simp [this] at ft
  have B : Module.Baer ℤ_[p] ℚ_[p] := fun I g => by
    by_cases h : ∃ a : I, a.1 ≠ 0
    · obtain ⟨a, a0⟩ := h
      refine ⟨LinearMap.toSpanSingleton _ _ (g a / a.1), fun x hx => ?_⟩
      rw [LinearMap.toSpanSingleton_apply, ← smul_div_assoc, ← map_smul, show x • a = a.1 • ⟨x, hx⟩ from Subtype.ext (mul_comm ..), map_smul]
      exact mul_div_cancel_left₀ _ (PadicInt.coe_ne_zero.2 a0)
    · exact ⟨0, fun x hx => by rw [show (⟨x, hx⟩ : I) = 0 from Subtype.ext (not_not.1 fun k => h ⟨_, k⟩), map_zero]; rfl⟩
  obtain ⟨L, hL⟩ := B.extension_property f inj ((Algebra.linearMap _ _).comp (l i))
  replace hL : ∀ m, L (f m) = l i m := LinearMap.congr_fun hL
  refine ⟨(l i t : ℚ_[p])⁻¹ • L, ‖(l i t : ℚ_[p])⁻¹‖, by simp [← ft, hL, hi], fun m => ?_⟩
  change ‖_ * L (f m)‖ ≤ _
  rw [hL, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (l i m).2

theorem exists_section (k : ℕ) : ∃ S : BdR p →ₗ[ℤ_[p]] BdR p, (∀ x, S x ∈ be p) ∧ (∀ x, S x - x ∈ Fil p 0) ∧ (∀ x ∈ Fil p 0, S x = 0) ∧
    ∀ g, ∃ δ : BdR p →ₗ[ℤ_[p]] ℚ_[p], (∀ x, σD g (S x) = S (σD g x) + qq (δ x)) ∧ ∀ x ∈ Fil p (-k), ∃ C, ∀ r, ‖δ (x * ai r)‖ ≤ C := by
  obtain ⟨l, C, l1, hC⟩ := exists_form (p := p) k
  have lq : ∀ q, l (qq q) = q := fun q => by simpa [l1] using linearMap_padic_mul l q 1
  choose b h1 h2 using exists_mem_Be_sub_mem_Fil_zero (p := p)
  have key : ∀ {x y}, y ∈ be p → y - x ∈ Fil p 0 → b x - qq (l (b x)) = y - qq (l y) := fun {x y} k1 k2 => by
    obtain ⟨q, e⟩ := exists_qq_eq_of_mem_Be_inter_Fil_zero (sub_mem (h1 x) k1) (by simpa using sub_mem (h2 x) k2)
    rw [← eq_sub_iff_add_eq.1 e, map_add, lq, map_add]; ring
  obtain ⟨S, key⟩ : ∃ S : BdR p →ₗ[ℤ_[p]] BdR p, ∀ {x y}, y ∈ be p → y - x ∈ Fil p 0 → S x = y - qq (l y) :=
    ⟨⟨⟨fun x => b x - qq (l (b x)), fun x y =>
      (key (add_mem (h1 x) (h1 y)) (mem_of_eq (add_mem (h2 x) (h2 y)) (by ring))).trans (by simp only [map_add]; ring)⟩,
      fun a x => (key (Subalgebra.smul_mem _ (h1 x) a) (by
        rw [← smul_sub, Algebra.smul_def, ← al_algebraMap_padicInt]; exact fil_smul _ (h2 x))).trans (by simp [smul_sub])⟩, key⟩
  have e := fun x => key (h1 x) (h2 x)
  have s1 : ∀ x, S x ∈ be p := fun x => e x ▸ sub_mem (h1 x) (qq_mem_Be _)
  have s2 : ∀ x, S x - x ∈ Fil p 0 := fun x => by rw [e, sub_right_comm]; exact sub_mem (h2 x) (leadingTerm_zero_al _).mem
  refine ⟨S, s1, s2, fun x h => by simpa using key (x := x) (zero_mem _) (by simpa), fun g => ⟨l ∘ₗ (σD g).toLinearMap ∘ₗ S,
    fun x => ?_, fun x h => ?_⟩⟩
  · rw [key (x := σD g x) (galois_mem_Be g (s1 x)) (map_sub (σD g) .. ▸ fil_σ g (s2 x))]; simp
  obtain ⟨q, h⟩ := exists_Be_lift_sub_mul_mem_Fil_zero h
  refine ⟨‖q‖ * (‖(chi g : ℚ_[p]) ^ (-k : ℤ)‖ * C) + ‖q‖ * C, fun r => ?_⟩
  obtain ⟨m, a, b⟩ := h r
  have f : ∀ q, σD g (qq q) = qq q := fun q => by rw [qq_eq_al_algebraMap, galois_al, g.commutes]
  have t : al ((epsL g : Qp p) ^ (-k : ℤ)) = qq ((chi g : ℚ_[p]) ^ (-k : ℤ)) := by rw [qq_eq_al_algebraMap, map_zpow₀ (algebraMap ℚ_[p] (Qp p))]; rfl
  change ‖l (σD g (S _))‖ ≤ _
  rw [key a b, map_sub, f, map_sub, lq, map_mul, f, linearMap_padic_mul, linearMap_padic_mul, map_mul, σ_tt, t, mul_assoc, linearMap_padic_mul, PadicHodge.W.sD_d, ← PadicHodge.Z.ιp_σ,
    show (mσ ℤ_[p] g).B (mB p _ m) = mB p _ ((mσ ℤ_[p] g).M m) from IsLocalization.map_eq ..]
  refine (norm_sub_le ..).trans ?_
  simp only [norm_mul]; gcongr <;> exact hC _

end ArtinSoluble.P.DeRhamPeriods₂
