import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.WachModules
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.Contractions
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace TameTaylorWilesSystems.Fr
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l}

theorem localSubgroup_eq_top (hd : Dec P ≤ Gal k) (hj : Ind j P) : localGaloisComap j k P = ⊤ := by
  refine top_unique fun γ _ => ?_
  have h1 : res j γ ∈ Dec P := by rw [← (trans l).range P j hj]; exact ⟨γ, rfl⟩
  exact Subgroup.mem_inf.2 ⟨h1, hd h1⟩

theorem ht_all {ρ : LRep l n} {M : Multiset ℤ} (h : HasHT ⊤ ρ 1 M) (γ : Γ l) : HasHT ⊤ ρ γ M :=
  fun i => by
    have := (local_admissibility_laws l).dep n ⊤ ρ 1 γ trivial
    rw [one_mul] at this
    rw [h i, this]

theorem integral_pullback₄ (σ : Rep n (Ol l)) (H : Subgroup (Γ l)) : IsIntegralRepOn H (localPullbackRep j σ) := fun g _ a b =>
  mem_padicClosureIntegers_iff_norm_le_one₂.1 ((σ (res j g)).val a b).2

variable {h : ℕ}

theorem exists_isFontaineLaffaille (hess : TameTaylorWilesSystems.T.FontaineLaffailleEssentialSurjectivity l) (hcr : TameTaylorWilesSystems.T.FontaineLaffailleCrystalline l) (hl : 4 * h + 7 ≤ l) (a : LocalLiftingRing.At l k P)
    (hd : Dec P ≤ Gal k) (hj : Ind j P) {σ : Rep n (Ol l)} (hb : Box n h k P σ) :
    ∃ (E : PadicCoeffField l) (ρ : Γ l → GL (Fin n) (OE E)) (X : GL (Fin n) (OE E)) (μ : Fin n → ℕ)
      (Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (OE E))), FiniteDimensional ℚ_[l] E ∧
      (∀ g, toL ρ g = localPullbackRep j σ g) ∧ IsFontaineLaffaille h X μ ρ Y ∧
      D.dR n l k P σ (fun _ => Finset.univ.val.map fun i => (μ i : ℤ)) := by
  obtain ⟨hc, M, hM, hbd⟩ := hb
  have top := localSubgroup_eq_top hd hj
  have c := hc.2 j hj
  rw [top] at c
  obtain ⟨E, ρ, -, fd, e⟩ := (trans l).fld n ⊤ (localPullbackRep j σ) c.1 (integral_pullback₄ σ ⊤) ⊥ inferInstance
  have e' : toL ρ = localPullbackRep j σ := funext fun g => e g trivial
  have w := (hM.2 j hj).2
  rw [top] at w
  have ad : BreuilKisin.IsCrystallineWithBasis ⊤ ρ h := (BreuilKisin.int' l E n h ⊤ ρ fd (e' ▸ c.1)).2 ⟨e' ▸ c, fun γ i hi => by
    rw [e'] at hi
    have hc' : (M j).count i ≠ 0 := by rw [ht_all w γ i]; exact hi
    exact hbd j hj i (Multiset.count_ne_zero.1 hc')⟩
  obtain ⟨X, μ, Y, hf⟩ := hess n h E ρ fd hl (e' ▸ c.1) ad
  obtain ⟨-, d, w'⟩ := hcr n h E X μ ρ Y fd (by omega) hf
  rw [e'] at d w'
  refine ⟨E, ρ, X, μ, Y, fd, fun g => e g trivial, hf, ?_⟩
  exact deRham_of_one_embedding (local_admissibility_laws l) hj a.1 (by rw [top]; exact d) fun γ => by rw [top]; exact ht_all w' γ

theorem crystalline_of_isFontaineLaffaille (hcr : TameTaylorWilesSystems.T.FontaineLaffailleCrystalline l) (hl : h + 2 ≤ l) (a : LocalLiftingRing.At l k P) (hd : Dec P ≤ Gal k)
    (hj : Ind j P) {σ : Rep n (Ol l)} {E : PadicCoeffField l} (fd : FiniteDimensional ℚ_[l] E)
    {ρ : Γ l → GL (Fin n) (OE E)} {X : GL (Fin n) (OE E)} {μ : Fin n → ℕ}
    {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (OE E))} (hf : IsFontaineLaffaille h X μ ρ Y) (e : ∀ g, toL ρ g = localPullbackRep j σ g) :
    Box n h k P σ ∧ D.dR n l k P σ (fun _ => Finset.univ.val.map fun i => (μ i : ℤ)) := by
  have top := localSubgroup_eq_top hd hj
  have e' : toL ρ = localPullbackRep j σ := funext e
  obtain ⟨c, d, w⟩ := hcr n h E X μ ρ Y fd hl hf
  rw [e'] at c d w
  have hdr : D.dR n l k P σ (fun _ => Finset.univ.val.map fun i => (μ i : ℤ)) :=
    deRham_of_one_embedding (local_admissibility_laws l) hj a.1 (by rw [top]; exact d) fun γ => by rw [top]; exact ht_all w γ
  refine ⟨⟨cris_one (local_admissibility_laws l) hj a.1 (by rw [top]; exact c), _, hdr, fun _ _ x hx => ?_⟩, hdr⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  exact ⟨by positivity, by exact_mod_cast hf.le i⟩

end TameTaylorWilesSystems.Fr
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem frob_fix {x : Fl p} {f : ℕ} (hf : 0 < f) (h1 : x ^ p ^ f = x) (h2 : ∀ g, σF g x = x) : x ^ p = x := by
  have hp : p.Prime := Fact.out
  have hfix : ∀ g, σC g (x.untilt : ℂ_[p]) = x.untilt := fun g => by
    have := congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) (untilt_σF g x)
    rw [h2] at this; exact this.symm
  obtain ⟨a, -, ha⟩ := (tate ⊤ isOpen_univ (x.untilt : ℂ_[p])).1 fun g _ => hfix g
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := ℚ_[p]) a).2 fun g => by
    have := congrArg (σC g) ha
    rw [σC_coe, hfix, ha] at this
    exact coe_inj this.symm
  replace ha : (x.untilt : ℂ_[p]) = ((algebraMap ℚ_[p] (Qp p) q : Qp p) : ℂ_[p]) := ha
  have nq : ‖q‖ ≤ 1 := by
    have := nOC x.untilt
    rwa [ha, PadicComplex.norm_extends, PadicAlgCl.norm_extends] at this
  obtain ⟨w, hw⟩ := padicInt_exists_eq_toZMod_val_add_p_mul (⟨q, nq⟩ : ℤ_[p])
  generalize (PadicInt.toZMod (⟨q, nq⟩ : ℤ_[p])).val = n at hw
  obtain ⟨v, hv⟩ : (p : ℤ_[p]) ∣ (n + p * w) ^ p - (n + p * w) := by
    have e1 : (p : ℤ_[p]) ∣ (n + p * w) ^ p - (n : ℤ_[p]) ^ p := (Dvd.intro w rfl).trans (by
      simpa using sub_dvd_pow_sub_pow (n + p * w : ℤ_[p]) n p)
    have e2 : (p : ℤ_[p]) ∣ (n : ℤ_[p]) ^ p - n := by
      have : PadicInt.toZMod ((n : ℤ_[p]) ^ p - (n : ℤ_[p])) = 0 := by simp [ZMod.pow_card]
      rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        mem_span_singleton] at this
    have := dvd_sub (dvd_add e1 e2) (Dvd.intro w rfl)
    convert this using 1; ring
  have hq : q ^ p - q = p * (v : ℚ_[p]) := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hv
    rw [← hw] at this
    push_cast at this
    exact this
  have h3 : ‖((x ^ p).untilt : ℂ_[p]) - x.untilt‖ ≤ ‖(p : ℂ_[p])‖ := by
    have e : ((x ^ p).untilt : ℂ_[p]) - x.untilt = ((algebraMap ℚ_[p] (Qp p) (p * v) : Qp p) : ℂ_[p]) := by
      rw [map_pow]; push_cast; rw [ha]; simp only [PadicComplex.coe_eq]
      rw [← map_pow, ← map_sub, ← map_pow, ← map_sub, hq]
      rw [map_mul, map_mul, map_natCast, map_natCast]
    rw [e, PadicComplex.norm_extends, PadicAlgCl.norm_extends, norm_mul, ← npQ,
      ← PadicAlgCl.norm_extends, map_natCast]
    exact mul_le_of_le_one_right (norm_nonneg _) v.2
  have h4 := (coeff0_iff' _ _).2 h3
  by_contra hz
  have z1 : (x ^ p - x) ^ p ^ f = x ^ p - x := by
    rw [sub_pow_char_pow, ← pow_mul, mul_comm, pow_mul, h1]
  have z2 : nF (x ^ p - x) = 1 := by
    have h0 := tiltNorm_pos (sub_ne_zero.2 hz)
    have := congrArg nF z1
    rw [tiltNorm_pow₃] at this
    have e : nF (x ^ p - x) * (nF (x ^ p - x) ^ (p ^ f - 1) - 1) = 0 := by
      rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), this, mul_one, sub_self]
    have := (mul_eq_zero.1 e).resolve_left h0.ne'
    exact (pow_eq_one_iff_of_nonneg h0.le (by have := Nat.one_lt_pow hf.ne' hp.one_lt; omega)).1
      (sub_eq_zero.1 this)
  exact absurd (z2 ▸ h4) (not_le.2 norm_p_lt)
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_padicInt_of_mem_witt_bot {w : Ainf p} (hw : w ∈ WittResidueFieldSet (⊥ : PadicCoeffField p)) : ∃ z : ℤ_[p], w = algebraMap _ _ z := by
  refine (ai (p := p)).fix w (WittVector.ext fun i => ?_)
  obtain ⟨⟨f, hf, h1⟩, h2⟩ := hw i
  have := frob_fix hf h1 fun g => h2 g (by simp)
  change frobenius (Fl p) p (w.coeff i) = w.coeff i
  rw [frobenius_def, this]

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem K0_bot {b : BmaxPlusWithCoefficients p A} (hb : b ∈ BreuilKisin.K0 A (⊥ : PadicCoeffField p)) : ∃ (c : ℕ) (a : A), (p : BmaxPlusWithCoefficients p A) ^ c * b = BreuilKisin.aB A a := by
  obtain ⟨c, hc⟩ := hb
  have key : AddSubgroup.closure {y | ∃ a, ∃ w ∈ WittResidueFieldSet (⊥ : PadicCoeffField p), y = BreuilKisin.aB A a * BreuilKisin.iB A w} ≤
      (BreuilKisin.aB (p := p) A).range.toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, w, hw, rfl⟩
    obtain ⟨z, rfl⟩ := exists_padicInt_of_mem_witt_bot hw
    refine ⟨a * algebraMap _ _ z, ?_⟩
    rw [map_mul]
    congr 1
    exact congrArg (rB p A) (aR_alg z)
  obtain ⟨a, ha⟩ := key hc
  exact ⟨c, a, ha.symm⟩

theorem frobenius_apply_eq_qElement : φA (xt (ep p)) = qq p := by
  have h2 : φA (mu p) = mu p * φA (xt (ep p)) := by
    conv_lhs => rw [mu_eq]
    rw [map_mul, AinfFrobeniusEquations.frobenius_muRoot]
  exact mul_left_cancel₀ AinfFrobeniusEquations.mu_ne (h2.symm.trans AinfFrobeniusEquations.φ_mu)

variable (hA : Coef p A)
include hA
theorem ex_beta : ∃ β : AmaxWithCoefficients p A, (p : AmaxWithCoefficients p A) * β = aM p A (iR p A (mu p)) ^ (p - 1) ∧
    aM p A (iR p A (qq p)) = p * (aM p A (iR p A (ww p)) + β) := by
  obtain ⟨u, hu⟩ := (PadicHodge.max A hA).frobenius_xi_eq_p_mul_unit
  obtain ⟨v, hv⟩ := associated_xt_xi (fl1 (p := p)).ep.1 fl1.ep.2
  have e : qq p = φA (xi p) * φA (↑v⁻¹) := by rw [← map_mul, ← hv, mul_assoc, Units.mul_inv, mul_one, frobenius_apply_eq_qElement]
  have e2 : aM p A (iR p A (qq p)) = p * (u * aM p A (iR p A (φA (↑v⁻¹)))) := by
    rw [e, map_mul, map_mul, hu, mul_assoc]
  refine ⟨u * aM p A (iR p A (φA (↑v⁻¹))) - aM p A (iR p A (ww p)), ?_, by rw [e2]; ring⟩
  have e3 := congrArg (fun x => aM p A (iR p A x)) (AinfFrobeniusEquations.qElement_eq_mul_add_mu_pow (p := p))
  simp only [map_add, map_mul, map_natCast, map_pow] at e3
  linear_combination -(e3.symm.trans e2)
omit hA in
def InPeriodSubring (β : AmaxWithCoefficients p A) (y : BmaxPlusWithCoefficients p A) : Prop := ∃ r z, y = rB p A r + mB p A (β * z)
omit hA in
theorem InPeriodSubring.add {β : AmaxWithCoefficients p A} {y y'} (h : InPeriodSubring β y) (h' : InPeriodSubring β y') : InPeriodSubring β (y + y') := by
  obtain ⟨r, z, rfl⟩ := h
  obtain ⟨r', z', rfl⟩ := h'
  exact ⟨r + r', z + z', by simp only [map_add, mul_add]; ring⟩
omit hA in
theorem InPeriodSubring.zero (β : AmaxWithCoefficients p A) : InPeriodSubring β 0 := ⟨0, 0, by simp⟩
omit hA in
theorem InPeriodSubring.aB {β : AmaxWithCoefficients p A} {y} (a : A) (h : InPeriodSubring β y) : InPeriodSubring β (BreuilKisin.aB A a * y) := by
  obtain ⟨r, z, rfl⟩ := h
  refine ⟨aR p A a * r, aM p A (aR p A a) * z, ?_⟩
  simp only [BreuilKisin.aB, RingHom.comp_apply, map_mul, mul_add]
  rw [show rB p A (aR p A a) = mB p A (aM p A (aR p A a)) from rfl]
  ring
omit hA in
theorem InPeriodSubring.sm {β : AmaxWithCoefficients p A} {y} (h : InPeriodSubring β y) : IsPowMultipleOfAmax p A 0 y := by
  obtain ⟨r, z, rfl⟩ := h
  exact ⟨aM p A r + β * z, by rw [pow_zero, one_mul, map_add]; rfl⟩
omit hA in
theorem InPeriodSubring.sum {β : AmaxWithCoefficients p A} {ι : Type} (s : Finset ι) {y : ι → BmaxPlusWithCoefficients p A} (h : ∀ i ∈ s, InPeriodSubring β (y i)) :
    InPeriodSubring β (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InPeriodSubring.zero β
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_pow_mul_inPeriodSubring {β : AmaxWithCoefficients p A} (hβ : (p : AmaxWithCoefficients p A) * β = aM p A (iR p A (mu p)) ^ (p - 1)) (b : BmaxPlusWithCoefficients p A) :
    ∃ c : ℕ, InPeriodSubring β ((p : BmaxPlusWithCoefficients p A) ^ c * b) := by
  obtain ⟨c, r, z, ⟨z0, rfl⟩, e⟩ := (BreuilKisin.rg p A hA).dec (p - 1) 0 b
  refine ⟨c, r, p ^ (c + 1) * z0, ?_⟩
  have key : mB p A (β * (p ^ (c + 1) * z0)) =
      p ^ c * (BreuilKisin.iB A (mu p) ^ (p - 1) * (p ^ 0 * algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) z0)) := by
    rw [show BreuilKisin.iB A (mu p) = mB p A (aM p A (iR p A (mu p))) from rfl, ← map_pow, ← hβ]
    simp only [map_mul, map_pow, map_natCast, pow_zero, one_mul, pow_succ]
    ring
  rw [← e, key]; ring

theorem inPeriodSubring_frobenius_eq_pow_mul {β : AmaxWithCoefficients p A} (hβ : (p : AmaxWithCoefficients p A) * β = aM p A (iR p A (mu p)) ^ (p - 1))
    (hq : aM p A (iR p A (qq p)) = p * (aM p A (iR p A (ww p)) + β)) {y : BmaxPlusWithCoefficients p A} (hy : InPeriodSubring β y) {i : ℕ}
    (hi : i ≤ p - 1) (hd : xiD p A ^ i ∣ io hA y) : ∃ y', InPeriodSubring β y' ∧ BreuilKisin.fB A y = (p : BmaxPlusWithCoefficients p A) ^ i * y' := by
  obtain ⟨r, z, rfl⟩ := hy
  obtain ⟨v, hv⟩ := associated_xt_xi (fl1 (p := p)).ep.1 fl1.ep.2
  have hD := (PadicHodge.drs A hA).p_unit
  have h0 : mu p = xi p * (mu1 p * ↑v⁻¹) := by
    rw [mu_eq, ← hv, mul_comm (mu1 p), mul_assoc, ← mul_assoc (↑v : Ainf p), mul_comm (↑v : Ainf p) (mu1 p),
      mul_assoc, Units.mul_inv, mul_one]
  have h1 : xiD p A ∣ coeffAinfToBdRPlus p A (iR p A (mu p)) := ⟨coeffAinfToBdRPlus p A (iR p A (mu1 p * ↑v⁻¹)), by
    rw [h0, map_mul, map_mul]; rfl⟩
  have h2 : xiD p A ^ (p - 1) ∣ io hA (mB p A β) := by
    obtain ⟨u, hu⟩ := hD
    have : (p : BdRPlusWithCoefficients p A) * io hA (mB p A β) = coeffAinfToBdRPlus p A (iR p A (mu p)) ^ (p - 1) := by
      rw [← map_natCast (io hA), ← map_mul, ← map_natCast (mB p A), ← map_mul, hβ, ← map_pow (aM p A),
        ← map_pow (iR p A), show mB p A (aM p A (iR p A (mu p ^ (p - 1)))) = rB p A (iR p A (mu p ^ (p - 1)))
        from rfl, io_rB_eq_rD, map_pow, map_pow]
    obtain ⟨w, hw⟩ := pow_dvd_pow_of_dvd h1 (p - 1)
    refine ⟨↑u⁻¹ * w, ?_⟩
    rw [mul_left_comm, ← hw, ← this, ← hu, Units.inv_mul_cancel_left]
  have h3 : xiD p A ^ i ∣ coeffAinfToBdRPlus p A r := by
    have := dvd_sub hd ((pow_dvd_pow _ hi).trans (h2.mul_right (io hA (mB p A z))))
    rwa [map_add, ← map_mul, ← map_mul, add_sub_cancel_right, io_rB_eq_rD] at this
  obtain ⟨r', rfl⟩ := D_int hA h3
  obtain ⟨s, hs⟩ : β ∣ (aM p A (iR p A (ww p)) + β) ^ i - aM p A (iR p A (ww p)) ^ i := by
    simpa using sub_dvd_pow_sub_pow (aM p A (iR p A (ww p)) + β) (aM p A (iR p A (ww p))) i
  have e1 : φA (xi p) = qq p * φA (↑v) := by rw [← hv, map_mul, frobenius_apply_eq_qElement]
  have hR : ∀ x, (mφ p A).R (iR p A x) = iR p A (φA x) := fun x => Mor.morphism_map_ainf _ x
  set W := aM p A (iR p A (ww p)) with hW
  set V := aM p A (iR p A (φA ↑v)) with hV
  have hφβ : (mφ p A).M β = β * p ^ (p - 1) * (W + β) ^ (p - 1) := by
    have e3 : (p : AmaxWithCoefficients p A) * (mφ p A).M β = aM p A (iR p A (mu p)) ^ (p - 1) * aM p A (iR p A (qq p)) ^ (p - 1) := by
      rw [← map_natCast (mφ p A).M, ← map_mul, hβ, map_pow, Mor.M_alg, hR, AinfFrobeniusEquations.φ_mu, map_mul, map_mul, mul_pow]
    refine sub_eq_zero.1 ((PadicHodge.max A hA).tf _ ?_)
    rw [mul_sub, e3, hq, ← hβ, mul_pow]; ring
  have e2 : aM p A ((mφ p A).R (xR p A ^ i * r')) = p ^ i * (W + β) ^ i * V ^ i * aM p A ((mφ p A).R r') := by
    rw [map_mul, map_pow, xR, hR, e1]
    simp only [map_mul, map_pow]
    rw [hq, ← hV, mul_right_comm, mul_pow, mul_pow]; ring
  have hpow : (p : AmaxWithCoefficients p A) ^ (p - 1) = p ^ i * p ^ (p - 1 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  have key : aM p A ((mφ p A).R (xR p A ^ i * r')) + (mφ p A).M (β * z) = p ^ i *
      (aM p A (iR p A (ww p ^ i * φA ↑v ^ i) * (mφ p A).R r') + β * (s * (V ^ i * aM p A ((mφ p A).R r')) +
        p ^ (p - 1 - i) * (W + β) ^ (p - 1) * (mφ p A).M z)) := by
    rw [e2, map_mul (mφ p A).M, hφβ, map_mul (aM p A), map_mul (iR p A), map_mul (aM p A), map_pow (iR p A),
      map_pow (aM p A), map_pow (iR p A), map_pow (aM p A), ← hW, ← hV]
    linear_combination (p ^ i * V ^ i * aM p A ((mφ p A).R r')) * hs + (β * (W + β) ^ (p - 1) * (mφ p A).M z) * hpow
  refine ⟨_, ⟨iR p A (ww p ^ i * φA ↑v ^ i) * (mφ p A).R r', s * (V ^ i * aM p A ((mφ p A).R r')) +
    p ^ (p - 1 - i) * (W + β) ^ (p - 1) * (mφ p A).M z, rfl⟩, ?_⟩
  rw [show rB p A (xR p A ^ i * r') = mB p A (aM p A (xR p A ^ i * r')) from rfl,
    show rB p A (iR p A (ww p ^ i * φA ↑v ^ i) * (mφ p A).R r') =
      mB p A (aM p A (iR p A (ww p ^ i * φA ↑v ^ i) * (mφ p A).R r')) from rfl, ← map_add, ← map_add]
  change (mφ p A).B (algebraMap _ _ _) = _
  rw [Mor.B_alg, map_add, Mor.M_alg, key, map_mul, map_pow, map_natCast]
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O] {n : ℕ}

def Fil' (hA : Coef p O) (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)) (i : ℕ) (x : Fin n → O) : Prop :=
  ∀ j, xiD p O ^ i ∣ io hA ((P *ᵥ (BreuilKisin.aB (p := p) O ∘ x)) j)
def MemPowPeriodLattice (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)) (β : AmaxWithCoefficients p O) (N : ℕ) (x : Fin n → O) : Prop :=
  ∀ j, ∃ y, InPeriodSubring β y ∧ (P *ᵥ (BreuilKisin.aB (p := p) O ∘ x)) j = (p : BmaxPlusWithCoefficients p O) ^ N * y

theorem aB_mulVec {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O] (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)) (x y : Fin n → O) (c d : O) :
    P *ᵥ (BreuilKisin.aB (p := p) O ∘ (c • x + d • y)) = BreuilKisin.aB (p := p) O c • P *ᵥ (BreuilKisin.aB (p := p) O ∘ x) + BreuilKisin.aB (p := p) O d • P *ᵥ (BreuilKisin.aB (p := p) O ∘ y) := by
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_add]
  congr 1; ext j; simp [map_add, map_mul]

theorem MemPowPeriodLattice.comb {P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)} {β N x y} (hx : MemPowPeriodLattice P β N x) (hy : MemPowPeriodLattice P β N y) (c d : O) :
    MemPowPeriodLattice P β N (c • x + d • y) := fun j => by
  obtain ⟨u, hu, eu⟩ := hx j
  obtain ⟨v, hv, ev⟩ := hy j
  refine ⟨_, (hu.aB c).add (hv.aB d), ?_⟩
  rw [aB_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, eu, ev, smul_eq_mul, smul_eq_mul]; ring
theorem Fil'.comb {hA : Coef p O} {P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)} {i x y} (hx : Fil' hA P i x)
    (hy : Fil' hA P i y) (c d : O) : Fil' hA P i (c • x + d • y) := fun j => by
  rw [aB_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  exact dvd_add ((hx j).mul_left _) ((hy j).mul_left _)
theorem Fil'.mono {hA : Coef p O} {P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)} {i k x} (hx : Fil' hA P i x) (h : k ≤ i) :
    Fil' hA P k x := fun j => (pow_dvd_pow _ h).trans (hx j)

variable (hA : Coef p O)
include hA
theorem periodRing_nontrivial₃ [Nontrivial O] : Nontrivial (BmaxPlusWithCoefficients p O) := ⟨⟨0, 1, fun e => by
  have := BreuilKisin.CoefficientPeriodRings.aB_inj (p := p) hA (show BreuilKisin.aB (p := p) O 0 = BreuilKisin.aB (p := p) O 1 by rw [map_zero, map_one, e])
  exact zero_ne_one this⟩⟩
theorem xi_nu [Nontrivial O] : ¬ IsUnit (xiD p O) := by
  intro hu
  have := (PadicHodge.drs O hA).complete
  have h1 : (1 : BdRPlusWithCoefficients p O) = 0 := IsHausdorff.haus this.toIsHausdorff 1 fun k => by
    rw [smul_eq_mul, mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton]
    exact (hu.pow k).dvd
  have := periodRing_nontrivial₃ hA
  have := (PadicHodge.drs O hA).iota_inj (a₁ := 1) (a₂ := 0) (by
    rw [← coe_bmaxToDeRham_eq_iota hA, map_one, map_zero, h1])
  exact one_ne_zero this
theorem isUnit_image_of_ne_zero [IsDomain O] [IsDiscreteValuationRing O] (p1 : ¬ IsUnit (p : O)) {o : O} (ho : o ≠ 0) :
    IsUnit (coeffAinfToBdRPlus p O (aR p O o)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p0 : (p : O) ≠ 0 := fun e => by
    have := hA.1 1 (by rw [e, zero_mul]); exact one_ne_zero this
  obtain ⟨k, u, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ho hϖ
  obtain ⟨l, v, hl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible p0 hϖ
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 fun e => p1 (by rw [hl, e, pow_zero, mul_one]; exact v.isUnit)
  have : o ∣ (p : O) ^ k := ⟨↑u⁻¹ * ϖ ^ (k * l - k) * ↑v ^ k, by
    have e : ϖ ^ (l * k) = ϖ ^ k * ϖ ^ (k * l - k) := by
      rw [← pow_add]; congr 1
      have := Nat.le_mul_of_pos_right k hl1
      rw [Nat.add_sub_cancel' this, mul_comm]
    rw [hk, hl, mul_pow, ← pow_mul, e, show (↑u : O) * ϖ ^ k * (↑u⁻¹ * ϖ ^ (k * l - k) * ↑v ^ k) =
      (↑u * ↑u⁻¹) * (ϖ ^ k * ϖ ^ (k * l - k) * ↑v ^ k) by ring, Units.mul_inv, one_mul]
    ring⟩
  obtain ⟨c, hc⟩ := this
  have h := ((PadicHodge.drs O hA).p_unit.pow k)
  rw [← map_natCast (coeffAinfToBdRPlus p O), ← map_natCast (aR p O), ← map_pow, ← map_pow, hc, map_mul, map_mul] at h
  exact isUnit_of_mul_isUnit_left h

theorem ex_c (Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)) : ∃ c : ℕ, ∀ i j, IsPowMultipleOfAmax p O 0 ((p : BmaxPlusWithCoefficients p O) ^ c * Q i j) := by
  choose c z hz using fun i j => exists_p_pow_mul_eq_mB (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun i j => ⟨p ^ (∑ i, ∑ j, c i j - c i j) * z i j, ?_⟩⟩
  have : c i j ≤ ∑ i, ∑ j, c i j := (Finset.single_le_sum (f := fun j => c i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, c i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))
  rw [pow_zero, one_mul, map_mul, map_pow, map_natCast, ← hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel this]
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O] {n h : ℕ}
variable (hA : Coef p O) {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)} (hPQ : P * Q = tB p O ^ h • 1)
include hA hPQ

theorem mul_eq_period_pow_smul_one : Q * P = tB p O ^ h • 1 := BreuilKisin.GaloisInvariantsOfPeriods.swap (pow_mem (PadicHodge.max O hA).t_nzd h) hPQ

theorem bound (β : AmaxWithCoefficients p O) : ∃ N0, ∀ m x, MemPowPeriodLattice P β (N0 + m) x → ∀ j, (p : O) ^ m ∣ x j := by
  obtain ⟨C, hC⟩ := ex_c hA Q
  obtain ⟨c3, h3⟩ := (PadicHodge.max O hA).fs3 h
  refine ⟨C + c3, fun m x hx j => h3 _ _ ?_⟩
  choose y hy ey using hx
  choose z hz using fun k => (hy k).sm
  choose w hw using hC
  have e : tB p O ^ h * rB p O (aR p O (x j)) = (Q *ᵥ (P *ᵥ (BreuilKisin.aB (p := p) O ∘ x))) j := by
    rw [mulVec_mulVec, mul_eq_period_pow_smul_one hA hPQ, smul_mulVec, one_mulVec]; rfl
  have hu := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := O)).pow C
  refine ⟨(∑ k, w j k * z k : AmaxWithCoefficients p O), hu.mul_left_cancel ?_⟩
  rw [e, show (Q *ᵥ (P *ᵥ (BreuilKisin.aB (p := p) O ∘ x))) j = ∑ k, Q j k * (P *ᵥ (BreuilKisin.aB (p := p) O ∘ x)) k from rfl,
    map_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ey, hz, ← mul_assoc, hw, map_mul]
  simp only [pow_zero, one_mul, pow_add]; ring

theorem dec_Lt {β : AmaxWithCoefficients p O} (hβ : (p : AmaxWithCoefficients p O) * β = aM p O (iR p O (mu p)) ^ (p - 1)) (N : ℕ) (x : Fin n → O) :
    ∃ k, MemPowPeriodLattice P β N ((p : O) ^ k • x) := by
  choose c hc using fun j => exists_pow_mul_inPeriodSubring hA hβ ((P *ᵥ (BreuilKisin.aB (p := p) O ∘ x)) j)
  refine ⟨N + ∑ j, c j, fun j => ⟨_, (hc j).aB ((p : O) ^ (∑ j, c j - c j)), ?_⟩⟩
  have hle : c j ≤ ∑ j, c j := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [show BreuilKisin.aB (p := p) O ∘ ((p : O) ^ (N + ∑ j, c j) • x) = BreuilKisin.aB (p := p) O ((p : O) ^ (N + ∑ j, c j)) • (BreuilKisin.aB (p := p) O ∘ x)
    from funext fun k => by simp, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  simp only [map_pow, map_natCast]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, pow_add, pow_add]
  conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

theorem wt_le [IsDomain O] [IsDiscreteValuationRing O] (p1 : ¬ IsUnit (p : O)) {i : ℕ} {x : Fin n → O}
    (hF : Fil' hA P i x) (hx : x ≠ 0) : i ≤ h := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have e : tB p O ^ h * rB p O (aR p O (x j)) = (Q *ᵥ (P *ᵥ (BreuilKisin.aB (p := p) O ∘ x))) j := by
    rw [mulVec_mulVec, mul_eq_period_pow_smul_one hA hPQ, smul_mulVec, one_mulVec]; rfl
  have d : xiD p O ^ i ∣ io hA (tB p O) ^ h * coeffAinfToBdRPlus p O (aR p O (x j)) := by
    rw [← io_rB_eq_rD hA, ← map_pow, ← map_mul, e, mulVec, dotProduct, map_sum]
    exact Finset.dvd_sum fun k _ => by rw [map_mul]; exact (hF k).mul_left _
  obtain ⟨u, hu⟩ := associated_io_tB_xiD hA
  by_contra hc
  have e2 : io hA (tB p O) ^ h * coeffAinfToBdRPlus p O (aR p O (x j)) = xiD p O ^ h * ((↑u⁻¹) ^ h * coeffAinfToBdRPlus p O (aR p O (x j))) := by
    have hu1 : (↑u : BdRPlusWithCoefficients p O) ^ h * (↑u⁻¹) ^ h = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    rw [← hu, mul_pow]
    linear_combination (-(io hA (tB p O) ^ h * coeffAinfToBdRPlus p O (aR p O (x j)))) * hu1
  obtain ⟨c, hc'⟩ := (pow_dvd_pow (xiD p O) (by omega : h + 1 ≤ i)).trans (e2 ▸ d)
  have hw : IsUnit ((↑u⁻¹ : BdRPlusWithCoefficients p O) ^ h * coeffAinfToBdRPlus p O (aR p O (x j))) :=
    ((Units.isUnit _).pow h).mul (isUnit_image_of_ne_zero hA p1 hj)
  have : xiD p O * c = (↑u⁻¹) ^ h * coeffAinfToBdRPlus p O (aR p O (x j)) :=
    (mul_cancel_left_mem_nonZeroDivisors (pow_mem (PadicHodge.drs O hA).nzd h)).1 (by
      rw [← mul_assoc, ← pow_succ, ← hc'])
  exact xi_nu hA (isUnit_of_dvd_unit ⟨c, this.symm⟩ hw)
omit hPQ in
theorem phi_Lt {β : AmaxWithCoefficients p O} (hβ : (p : AmaxWithCoefficients p O) * β = aM p O (iR p O (mu p)) ^ (p - 1))
    (hq : aM p O (iR p O (qq p)) = p * (aM p O (iR p O (ww p)) + β)) {a0 : Matrix (Fin n) (Fin n) O} {e : ℕ}
    (hphi : (p : BmaxPlusWithCoefficients p O) ^ e • P.map (BreuilKisin.fB O) = P * a0.map (BreuilKisin.aB (p := p) O)) {N0 : ℕ}
    (hN0 : ∀ m x, MemPowPeriodLattice P β (N0 + m) x → ∀ j, (p : O) ^ m ∣ x j) {i : ℕ} (hi : i ≤ p - 1) {x : Fin n → O}
    (hF : Fil' hA P i x) (hL : MemPowPeriodLattice P β N0 x) : ∃ x', a0 *ᵥ x = (p : O) ^ (i + e) • x' ∧ MemPowPeriodLattice P β N0 x' := by
  choose y hy ey using hL
  have hD := (PadicHodge.drs O hA).p_unit
  have d : ∀ j, xiD p O ^ i ∣ io hA (y j) := fun j => by
    have := hF j
    rw [ey, map_mul, map_pow, map_natCast] at this
    exact (hD.pow N0).dvd_mul_left.1 this
  choose y' hy' ey' using fun j => inPeriodSubring_frobenius_eq_pow_mul hA hβ hq (hy j) hi (d j)
  have e1 : P *ᵥ (BreuilKisin.aB (p := p) O ∘ (a0 *ᵥ x)) = fun j => (p : BmaxPlusWithCoefficients p O) ^ (N0 + (i + e)) * y' j := by
    have : BreuilKisin.aB (p := p) O ∘ (a0 *ᵥ x) = a0.map (BreuilKisin.aB (p := p) O) *ᵥ (BreuilKisin.aB (p := p) O ∘ x) :=
      funext fun j => RingHom.map_mulVec _ _ _ j
    rw [this, mulVec_mulVec, ← hphi, smul_mulVec]
    funext j
    have e2 : (P.map (BreuilKisin.fB O) *ᵥ (BreuilKisin.aB (p := p) O ∘ x)) j = BreuilKisin.fB O ((P *ᵥ (BreuilKisin.aB (p := p) O ∘ x)) j) := by
      rw [RingHom.map_mulVec]; congr 1; funext k; exact (BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient _).symm
    rw [Pi.smul_apply, e2, ey, map_mul, map_pow, map_natCast, ey', smul_eq_mul]; ring
  choose x' hx' using hN0 (i + e) (a0 *ᵥ x) fun j => ⟨y' j, hy' j, by rw [e1]⟩
  refine ⟨x', funext hx', fun j => ⟨y' j, hy' j, ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := O)).pow (i + e)).mul_left_cancel ?_⟩⟩
  have := congrFun e1 j
  rw [show a0 *ᵥ x = (p : O) ^ (i + e) • x' from funext hx',
    show BreuilKisin.aB (p := p) O ∘ ((p : O) ^ (i + e) • x') = BreuilKisin.aB (p := p) O ((p : O) ^ (i + e)) • (BreuilKisin.aB (p := p) O ∘ x')
      from funext fun k => by simp, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_pow, map_natCast] at this
  rw [this]; ring
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O] {n h : ℕ}

theorem dvr_dvd_of_not_dvdNotUnit [IsDomain O] [IsDiscreteValuationRing O] {c d : O} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ¬ DvdNotUnit c d) : d ∣ c := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨a, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  obtain ⟨b, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hϖ
  by_cases hab : b ≤ a
  · exact ⟨↑v⁻¹ * ↑u * ϖ ^ (a - b), by
      rw [show (↑v : O) * ϖ ^ b * (↑v⁻¹ * ↑u * ϖ ^ (a - b)) = (↑v * ↑v⁻¹) * ↑u * (ϖ ^ b * ϖ ^ (a - b)) by ring,
        ← pow_add, Nat.add_sub_cancel' hab, Units.mul_inv, one_mul]⟩
  · refine absurd ⟨hc, ↑u⁻¹ * ↑v * ϖ ^ (b - a), fun hu => ?_, ?_⟩ h
    · exact hϖ.not_isUnit ((isUnit_pow_iff (by omega)).1 (isUnit_of_mul_isUnit_right hu))
    · rw [show (↑u : O) * ϖ ^ a * (↑u⁻¹ * ↑v * ϖ ^ (b - a)) = (↑u * ↑u⁻¹) * ↑v * (ϖ ^ a * ϖ ^ (b - a)) by ring,
        ← pow_add, Nat.add_sub_cancel' (by omega), Units.mul_inv, one_mul]

theorem col_ne {γ : Matrix (Fin n) (Fin n) O} (h : γ.det ≠ 0) (j : Fin n) : (fun i => γ i j) ≠ 0 := fun e =>
  h (det_eq_zero_of_column_eq_zero j fun i => congrFun e i)

theorem mulVec_sum (γ : Matrix (Fin n) (Fin n) O) (c : Fin n → O) :
    γ *ᵥ c = ∑ j, c j • fun i => γ i j := by
  ext i; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
def FiltrationSubmodule (hA : Coef p O) (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)) (i : ℕ) : Submodule O (Fin n → O) where
  carrier := {x | Fil' hA P i x}
  zero_mem' := fun j => by simp
  add_mem' := fun hx hy => by simpa using hx.comb hy 1 1
  smul_mem' := fun c x hx => by simpa using hx.comb hx c 0
def LtS (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)) (β : AmaxWithCoefficients p O) (N : ℕ) : Submodule O (Fin n → O) where
  carrier := {x | MemPowPeriodLattice P β N x}
  zero_mem' := fun j => ⟨0, InPeriodSubring.zero β, by simp⟩
  add_mem' := fun hx hy => by simpa using hx.comb hy 1 1
  smul_mem' := fun c x hx => by simpa using hx.comb hx c 0

theorem S_mulVec (S : Submodule O (Fin n → O)) {γ : Matrix (Fin n) (Fin n) O} {c : Fin n → O}
    (h : ∀ j, c j ≠ 0 → (fun i => γ i j) ∈ S) : γ *ᵥ c ∈ S := by
  rw [mulVec_sum]
  exact Submodule.sum_mem _ fun j _ => by
    by_cases hc : c j = 0
    · rw [hc, zero_smul]; exact S.zero_mem
    · exact S.smul_mem _ (h j hc)

theorem col_update (γ : Matrix (Fin n) (Fin n) O) (j : Fin n) (x : Fin n → O) (k : Fin n) :
    (fun i => γ.updateCol j x i k) = if k = j then x else fun i => γ i k := by
  ext i; by_cases hk : k = j <;> simp [updateCol_apply, hk]

theorem cramer_self (γ : Matrix (Fin n) (Fin n) O) (q : Fin n → O) : γ.cramer (γ *ᵥ q) = γ.det • q := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O] {n h : ℕ}
  [IsDomain O] [IsDiscreteValuationRing O]

theorem Fil'.cancel {hA : Coef p O} (p1 : ¬ IsUnit (p : O)) {P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)} {i : ℕ}
    {d : O} (hd : d ≠ 0) {x : Fin n → O} (h : Fil' hA P i (d • x)) : Fil' hA P i x := fun j => by
  have := h j
  rw [show BreuilKisin.aB (p := p) O ∘ (d • x) = BreuilKisin.aB (p := p) O d • (BreuilKisin.aB (p := p) O ∘ x) from funext fun k => by simp,
    mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
  rw [show io hA (BreuilKisin.aB (p := p) O d) = coeffAinfToBdRPlus p O (aR p O d) from io_rB_eq_rD hA _] at this
  exact (isUnit_image_of_ne_zero hA p1 hd).dvd_mul_left.1 this

theorem basis (hA : Coef p O) (p1 : ¬ IsUnit (p : O)) {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)}
    (hPQ : P * Q = tB p O ^ h • 1) (hh : h ≤ p - 1) {β : AmaxWithCoefficients p O}
    (hβ : (p : AmaxWithCoefficients p O) * β = aM p O (iR p O (mu p)) ^ (p - 1))
    (hq : aM p O (iR p O (qq p)) = p * (aM p O (iR p O (ww p)) + β)) {a0 : Matrix (Fin n) (Fin n) O} {e : ℕ}
    (hphi : (p : BmaxPlusWithCoefficients p O) ^ e • P.map (BreuilKisin.fB O) = P * a0.map (BreuilKisin.aB (p := p) O))
    {γ0 : Matrix (Fin n) (Fin n) O} {lam : Fin n → ℕ} (h0 : γ0.det ≠ 0) (hl : ∀ j, Fil' hA P (lam j) fun i => γ0 i j) :
    ∃ (γ X : Matrix (Fin n) (Fin n) O) (μ : Fin n → ℕ), γ.det ≠ 0 ∧ (∀ j, μ j ≤ h) ∧
      (∀ j, Fil' hA P (μ j) fun i => γ i j) ∧ ∑ j, lam j ≤ ∑ j, μ j ∧
      a0 * γ = γ * X * diagonal fun j => (p : O) ^ (μ j + e) := by
  classical
  let Adm : (Fin n → ℕ) → Prop := fun μ => ∃ γ : Matrix (Fin n) (Fin n) O, γ.det ≠ 0 ∧
    ∀ j, Fil' hA P (μ j) fun i => γ i j
  obtain ⟨N0, hN0⟩ := bound hA hPQ β
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun m : Fin n → Fin (h + 1) => Adm fun j => m j) (fun m => ∑ j, (m j : ℕ))
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, by simp, fun j k => by simp⟩⟩
  set μ : Fin n → ℕ := fun j => m j with hμ
  have μh : ∀ j, μ j ≤ h := fun j => Nat.lt_succ_iff.1 (m j).2
  have C1 : ∀ γ : Matrix (Fin n) (Fin n) O, γ.det ≠ 0 → (∀ j, Fil' hA P (μ j) fun i => γ i j) →
      ∀ i ≤ h, ∀ x, Fil' hA P i x → ∀ j, μ j < i → γ.cramer x j = 0 := by
    intro γ hγ hF i hi x hx j hj
    by_contra hc
    have := hmax (Function.update m j ⟨i, by omega⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      γ.updateCol j x, by rwa [← cramer_apply], fun k => by
        rw [col_update]
        by_cases hk : k = j
        · subst hk; simpa using hx
        · simpa [hk] using hF k⟩)
    have : ∑ k, (m k : ℕ) < ∑ k, (Function.update m j ⟨i, by omega⟩ k : ℕ) :=
      Finset.sum_lt_sum (fun k _ => by
          by_cases hk : k = j
          · subst hk; simp only [hμ] at hj; simp; omega
          · simp [hk]) ⟨j, Finset.mem_univ _, by simp only [hμ] at hj; simp; omega⟩
    simp only [hμ] at *; omega
  have hlam : ∑ j, lam j ≤ ∑ j, μ j := by
    have hl' : ∀ j, lam j ≤ h := fun j => wt_le hA hPQ p1 (hl j) (col_ne h0 j)
    have := hmax (fun j => ⟨lam j, Nat.lt_succ_of_le (hl' j)⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, γ0, h0, hl⟩)
    simpa using this
  obtain ⟨γ1, hγ1, hF1⟩ := (Finset.mem_filter.1 hm).2
  choose k hk using fun j => dec_Lt hA hPQ hβ N0 (fun i => γ1 i j)
  have p0 : (p : O) ≠ 0 := fun e => by have := hA.1 1 (by rw [e, zero_mul]); exact one_ne_zero this
  let G : Set O := {d | ∃ γ : Matrix (Fin n) (Fin n) O, γ.det = d ∧ d ≠ 0 ∧
    ∀ j, Fil' hA P (μ j) (fun i => γ i j) ∧ MemPowPeriodLattice P β N0 (fun i => γ i j)}
  obtain ⟨_, ⟨γ, rfl, hd, hγ⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min G ⟨_, γ1 * diagonal fun j => (p : O) ^ k j,
    rfl, by rw [det_mul, det_diagonal]; exact mul_ne_zero hγ1 (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ p0),
    fun j => by
      have e : (fun i => (γ1 * diagonal fun j => (p : O) ^ k j) i j) = (p : O) ^ (k j) • fun i => γ1 i j :=
        funext fun i => by simp [mul_diagonal, mul_comm]
      rw [e]
      exact ⟨by simpa using (hF1 j).comb (hF1 j) ((p : O) ^ k j) 0, hk j⟩⟩
  have T : ∀ k ≤ h + 1, ∀ x, MemPowPeriodLattice P β N0 x → (∀ j, μ j < h + 1 - k → γ.cramer x j = 0) →
      ∀ j, γ.det ∣ γ.cramer x j := by
    intro k
    induction k with
    | zero =>
      intro _ x _ hc j
      rw [hc j (by have := μh j; omega)]; exact dvd_zero _
    | succ k ih =>
      intro hk x hx hc
      have hFx : Fil' hA P (h - k) x := by
        refine Fil'.cancel p1 hd (show γ.det • x ∈ FiltrationSubmodule hA P (h - k) from ?_)
        rw [← mulVec_cramer]
        exact S_mulVec _ fun j hj => ((hγ j).1.mono (by by_contra c; exact hj (hc j (by omega))))
      have hdiv : ∀ j, μ j = h - k → γ.det ∣ γ.cramer x j := fun j hj => by
        by_cases c0 : γ.cramer x j = 0
        · rw [c0]; exact dvd_zero _
        refine dvr_dvd_of_not_dvdNotUnit c0 hd fun hdn => hmin _ ⟨γ.updateCol j x, (cramer_apply _ _ _).symm, c0, fun l => ?_⟩ hdn
        rw [col_update]
        by_cases hl : l = j
        · subst hl; simp only [if_true]; exact ⟨hj ▸ hFx, hx⟩
        · simpa [hl] using hγ l
      choose q hq using hdiv
      let q' : Fin n → O := fun j => if hj : μ j = h - k then q j hj else 0
      have hx' : MemPowPeriodLattice P β N0 (x - γ *ᵥ q') :=
        (LtS P β N0).sub_mem hx (S_mulVec (LtS P β N0) fun j _ => (hγ j).2)
      have ec : γ.cramer (x - γ *ᵥ q') = γ.cramer x - γ.det • q' := by rw [map_sub, cramer_self]
      intro j
      have := ih (by omega) _ hx' (fun l hl => by
        rw [ec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases e : μ l = h - k
        · simp only [q', e, dif_pos]; rw [hq l e, sub_self]
        · simp only [q', e, dif_neg, not_false_eq_true, mul_zero, sub_zero]; exact hc l (by omega)) j
      rw [ec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      simpa using dvd_add this (dvd_mul_right γ.det (q' j))
  have T0 := fun x hx => T (h + 1) le_rfl x hx fun j hj => absurd hj (by omega)
  choose x' hx1 hx2 using fun j => phi_Lt hA hβ hq hphi hN0 (i := μ j) (by have := μh j; omega) (hγ j).1 (hγ j).2
  choose Xc hXc using fun j i => T0 (x' j) (hx2 j) i
  have hcol : ∀ j, γ *ᵥ Xc j = x' j := fun j => smul_right_injective (Fin n → O) hd (by
    dsimp only
    rw [← mulVec_smul, show γ.det • Xc j = γ.cramer (x' j) from funext fun i => (hXc j i).symm, mulVec_cramer])
  refine ⟨γ, Matrix.of fun i j => Xc j i, μ, hd, μh, fun j => (hγ j).1, hlam, ?_⟩
  ext i j
  rw [mul_diagonal]
  have e1 := congrFun (hx1 j) i
  have e2 := congrFun (hcol j) i
  rw [Pi.smul_apply, smul_eq_mul] at e1
  simp only [mulVec, dotProduct] at e1 e2
  simp only [mul_apply, of_apply]
  rw [e1, ← e2, mul_comm]
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O] {n h : ℕ}

theorem tdiv (hA : Coef p O) {b v w : BmaxPlusWithCoefficients p O} {S : ℕ} (hb : v * BreuilKisin.fB O b = w * b) (hv : IsUnit (io hA v))
    (hvφ : BreuilKisin.fB O v = v) (hwφ : BreuilKisin.fB O w = w) (hd : xiD p O ^ S ∣ io hA b) : tB p O ^ S ∣ b := by
  refine (BreuilKisin.rg p O hA).tcrit S b fun m => ?_
  have e : ∀ m, v ^ m * (BreuilKisin.fB O)^[m] b = w ^ m * b := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_assoc, pow_succ, mul_assoc, ← hb]
      have := congrArg (BreuilKisin.fB O) ih
      rw [map_mul, map_mul, map_pow, map_pow, hvφ, hwφ] at this
      rw [mul_left_comm, this]; ring
  rw [← coe_bmaxToDeRham_eq_iota hA]
  have := congrArg (io hA) (e m)
  rw [map_mul, map_mul] at this
  exact (hv.pow m).dvd_mul_left.1 (by rw [map_pow] at this; rw [this]; exact hd.mul_left _)

theorem det_dvd {R : Type} [CommRing R] {x : R} {M : Matrix (Fin n) (Fin n) R} {μ : Fin n → ℕ}
    (h : ∀ i j, x ^ μ j ∣ M i j) : x ^ (∑ j, μ j) ∣ M.det := by
  choose N hN using h
  have : M = Matrix.of N * diagonal fun j => x ^ μ j := by ext i j; rw [mul_diagonal, hN, mul_comm]; rfl
  rw [this, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_left _ _
theorem unit_of_fix [IsDomain O] [IsDiscreteValuationRing O] (hA : Coef p O) (p1 : ¬ IsUnit (p : O))
    {q0 d0 : BmaxPlusWithCoefficients p O} {x g : O} (hg : g ≠ 0) (hq : BreuilKisin.aB (p := p) O x * BreuilKisin.fB O q0 = q0)
    (hdq : d0 * q0 = BreuilKisin.aB (p := p) O g) : IsUnit x := by
  have p0 : (p : O) ≠ 0 := fun e => by have := hA.1 1 (by rw [e, zero_mul]); exact one_ne_zero this
  have st : ∀ N, (BreuilKisin.fB O)^[N] q0 = BreuilKisin.aB (p := p) O x * (BreuilKisin.fB O)^[N + 1] q0 := fun N => by
    induction N with
    | zero => simpa using hq.symm
    | succ N ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient, ← Function.iterate_succ_apply' (BreuilKisin.fB O)]
  have it : ∀ N, BreuilKisin.aB (p := p) O x ^ N * (BreuilKisin.fB O)^[N] q0 = q0 := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ, mul_assoc, ← st, ih]
  by_contra hx
  obtain ⟨b, w, hb⟩ : ∃ b w, x ^ b = p * w := by
    by_cases x0 : x = 0
    · exact ⟨1, 0, by simp [x0]⟩
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨a, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 hϖ
    obtain ⟨l, v, hl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible p0 hϖ
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun e => hx (by rw [e, pow_zero, mul_one]; exact u.isUnit)
    refine ⟨l, ↑v⁻¹ * ↑u ^ l * ϖ ^ (a * l - l), ?_⟩
    rw [hl, mul_pow, ← pow_mul, show (↑v : O) * ϖ ^ l * (↑v⁻¹ * ↑u ^ l * ϖ ^ (a * l - l)) =
      (↑v * ↑v⁻¹) * ↑u ^ l * (ϖ ^ l * ϖ ^ (a * l - l)) by ring, Units.mul_inv, one_mul, ← pow_add,
      Nat.add_sub_cancel' (Nat.le_mul_of_pos_left l ha)]
  obtain ⟨c, z, hz⟩ := exists_p_pow_mul_eq_mB q0
  obtain ⟨c', z', hz'⟩ := exists_p_pow_mul_eq_mB d0
  obtain ⟨c3, h3⟩ := (PadicHodge.max O hA).fs3 0
  have fi : ∀ N (y : AmaxWithCoefficients p O), (BreuilKisin.fB O)^[N] (mB p O y) = mB p O ((mφ p O).M^[N] y) := fun N => by
    induction N with
    | zero => simp
    | succ N ih => intro y; rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; exact Mor.B_alg _ _
  have fp : ∀ N (y : BmaxPlusWithCoefficients p O), (BreuilKisin.fB O)^[N] ((p : BmaxPlusWithCoefficients p O) ^ c * y) = (p : BmaxPlusWithCoefficients p O) ^ c * (BreuilKisin.fB O)^[N] y := fun N => by
    induction N with
    | zero => simp
    | succ N ih => intro y; rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_natCast,
        Function.iterate_succ_apply']
  have key : ∀ m, IsPowMultipleOfAmax p O m ((p : BmaxPlusWithCoefficients p O) ^ (c + c') * BreuilKisin.aB (p := p) O g) := fun m => by
    have e := it (b * m)
    rw [pow_mul, ← map_pow, hb, map_mul, map_natCast, mul_pow] at e
    refine ⟨z' * (aM p O (aR p O (w ^ m)) * (mφ p O).M^[b * m] z), ?_⟩
    rw [← hdq, pow_add, show (p : BmaxPlusWithCoefficients p O) ^ c * (p : BmaxPlusWithCoefficients p O) ^ c' * (d0 * q0) = ((p : BmaxPlusWithCoefficients p O) ^ c' * d0) *
      ((p : BmaxPlusWithCoefficients p O) ^ c * q0) by ring, hz', ← e]
    rw [show (p : BmaxPlusWithCoefficients p O) ^ c * ((p : BmaxPlusWithCoefficients p O) ^ m * BreuilKisin.aB (p := p) O w ^ m * (BreuilKisin.fB O)^[b * m] q0) =
      (p : BmaxPlusWithCoefficients p O) ^ m * BreuilKisin.aB (p := p) O w ^ m * (BreuilKisin.fB O)^[b * m] ((p : BmaxPlusWithCoefficients p O) ^ c * q0) by rw [fp]; ring,
      hz, fi, map_mul, map_mul, show mB p O (aM p O (aR p O (w ^ m))) = BreuilKisin.aB (p := p) O (w ^ m) from rfl, map_pow]
    ring
  have := hA.2
  have hpg : (p : O) ^ (c + c') * g = 0 := haus_dvd (p : O) fun m => h3 _ m (by
    obtain ⟨y, hy⟩ := key (m + c3)
    exact ⟨y, by rw [pow_zero, one_mul, ← hy]; simp [BreuilKisin.aB]⟩)
  have : ∀ k, (p : O) ^ k * g = 0 → g = 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro e; exact ih (hA.1 _ (by rw [← mul_assoc, ← pow_succ']; exact e))
  exact hg (this _ hpg)
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O] {n h : ℕ}
  [IsDomain O] [IsDiscreteValuationRing O]

theorem det_map_periodRing (M : Matrix (Fin n) (Fin n) O) : (M.map (BreuilKisin.aB (p := p) O)).det = BreuilKisin.aB (p := p) O M.det := by
  rw [RingHom.map_det]; rfl

theorem det_map_ringHom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (M : Matrix (Fin n) (Fin n) R) : (M.map f).det = f M.det := by
  rw [RingHom.map_det]; rfl

theorem isUnit_det_of_frobenius_relation (hA : Coef p O) (p1 : ¬ IsUnit (p : O)) {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)}
    (hPQ : P * Q = tB p O ^ h • 1) {a0 : Matrix (Fin n) (Fin n) O} {e : ℕ}
    (hphi : (p : BmaxPlusWithCoefficients p O) ^ e • P.map (BreuilKisin.fB O) = P * a0.map (BreuilKisin.aB (p := p) O))
    {γ X : Matrix (Fin n) (Fin n) O} {μ : Fin n → ℕ} (hγ : γ.det ≠ 0) (hμ : ∀ j, μ j ≤ h)
    (hF : ∀ j, Fil' hA P (μ j) fun i => γ i j) (ha : a0 * γ = γ * X * diagonal fun j => (p : O) ^ (μ j + e))
    {γ0 : Matrix (Fin n) (Fin n) O} {lam : Fin n → ℕ} (hl : ∀ j, lam j ≤ h) (hsum : ∑ j, lam j ≤ ∑ j, μ j)
    {M0 : GL (Fin n) (BdRPlusWithCoefficients p O)} (h0 : γ0.det ≠ 0)
    (hM0 : P.map (io hA) * γ0.map (fun x => coeffAinfToBdRPlus p O (aR p O x)) = M0.val * diagonal fun j => xiD p O ^ lam j) :
    IsUnit X.det := by
  have tn : ∀ k, tB p O ^ k ∈ nonZeroDivisors (BmaxPlusWithCoefficients p O) := fun k => pow_mem (PadicHodge.max O hA).t_nzd k
  have pu := isUnit_p_bmaxPlusWithCoefficients (p := p) (A := O)
  have nt := periodRing_nontrivial₃ hA
  set S := ∑ j, μ j with hS
  set L := ∑ j, lam j with hL
  have hSn : S ≤ h * n := by simpa [mul_comm] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hμ j
  have hLn : L ≤ h * n := by simpa [mul_comm] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hl j
  have hdet : P.det * Q.det = tB p O ^ (h * n) := by
    rw [← det_mul, hPQ, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul]
  have fa : ∀ x : O, BreuilKisin.fB O (BreuilKisin.aB (p := p) O x) = BreuilKisin.aB (p := p) O x := fun x => BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient _
  have dprod : ∏ j, (p : O) ^ (μ j + e) = p ^ (S + e * n) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]; simp [hS, mul_comm]
  set d := P.det * BreuilKisin.aB (p := p) O γ.det with hd
  have e1 : d * BreuilKisin.aB (p := p) O X.det * (p : BmaxPlusWithCoefficients p O) ^ (S + e * n) = (p : BmaxPlusWithCoefficients p O) ^ (e * n) * BreuilKisin.fB O d := by
    have := congrArg det (show P * (a0 * γ).map (BreuilKisin.aB (p := p) O) = ((p : BmaxPlusWithCoefficients p O) ^ e • P.map (BreuilKisin.fB O)) *
      γ.map (BreuilKisin.aB (p := p) O) by rw [hphi, Matrix.map_mul, Matrix.mul_assoc])
    rw [ha, Matrix.map_mul, Matrix.map_mul, det_mul, det_mul, det_mul, det_mul, det_smul, det_map_periodRing, det_map_periodRing, det_map_periodRing,
      det_map_ringHom, Fintype.card_fin, det_diagonal, dprod, map_pow, map_natCast, ← pow_mul] at this
    rw [hd, map_mul, fa]
    linear_combination this
  have e2 : BreuilKisin.fB O d = BreuilKisin.aB (p := p) O X.det * p ^ S * d :=
    (pu.pow (e * n)).mul_left_cancel (by rw [← e1]; ring)
  have hdxi : xiD p O ^ S ∣ io hA d := by
    rw [show d = (P * γ.map (BreuilKisin.aB (p := p) O)).det by rw [det_mul, det_map_periodRing], RingHom.map_det]
    exact det_dvd fun i j => hF j i
  obtain ⟨d0, hd0⟩ := tdiv hA (v := 1) (w := BreuilKisin.aB (p := p) O X.det * p ^ S) (b := d) (by rw [one_mul, e2])
    (by simp) (map_one _) (by rw [map_mul, fa, map_pow, map_natCast]) hdxi
  have tphi := (PadicHodge.max O hA).t_phi
  have hQφ : a0.map (BreuilKisin.aB (p := p) O) * Q.map (BreuilKisin.fB O) = ((p : BmaxPlusWithCoefficients p O) ^ (e + h)) • Q :=
    BreuilKisin.GaloisInvariantsOfPeriods.left_cancel (tn h) hPQ (by
      have ht : (tB p O ^ h • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O))).map (BreuilKisin.fB O) =
          ((p : BmaxPlusWithCoefficients p O) * tB p O) ^ h • 1 := by
        ext i j; by_cases hij : i = j <;> simp [one_apply, hij, BreuilKisin.fB, tphi]
      rw [← Matrix.mul_assoc, ← hphi, Matrix.smul_mul, ← Matrix.map_mul, hPQ, ht, Matrix.mul_smul, hPQ,
        smul_smul, smul_smul, mul_pow, pow_add]; ring_nf)
  have da0 : a0.det ≠ 0 := fun z => by
    have := congrArg det hphi
    rw [det_smul, det_mul, det_map_periodRing, z, map_zero, mul_zero, det_map_ringHom] at this
    have h1 := (BreuilKisin.rg p O hA).phi_inj (a₁ := P.det) (a₂ := 0) (by
      rw [map_zero]; exact ((pu.pow e).pow _).mul_left_cancel (by rw [this, mul_zero]))
    rw [h1, zero_mul] at hdet
    exact nonZeroDivisors.ne_zero (tn (h * n)) hdet.symm
  have eQ : BreuilKisin.aB (p := p) O a0.det * BreuilKisin.fB O Q.det = ((p : BmaxPlusWithCoefficients p O) ^ (e + h)) ^ n * Q.det := by
    have := congrArg det hQφ
    rwa [det_mul, det_map_periodRing, det_map_ringHom, det_smul, Fintype.card_fin] at this
  have hQxi : xiD p O ^ (h * n - S) ∣ io hA Q.det := by
    have e3 := congrArg det hM0
    rw [det_mul, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum, ← hL,
      show γ0.map (fun x => coeffAinfToBdRPlus p O (aR p O x)) = γ0.map ((coeffAinfToBdRPlus p O).comp (aR p O)) from rfl,
      det_map_ringHom, det_map_ringHom] at e3
    have e4 : io hA P.det * io hA Q.det = io hA (tB p O) ^ (h * n) := by rw [← map_mul, hdet, map_pow]
    obtain ⟨u, hu⟩ := associated_io_tB_xiD hA
    have Du : IsUnit M0.val.det := isUnit_det_of_left_inverse M0.inv_mul
    have e5 : xiD p O ^ L * (M0.val.det * io hA Q.det) =
        xiD p O ^ L * (xiD p O ^ (h * n - L) * ((↑u⁻¹) ^ (h * n) * coeffAinfToBdRPlus p O (aR p O γ0.det))) := by
      have hu' : io hA (tB p O) = xiD p O * ↑u⁻¹ := by rw [← hu, Units.mul_inv_cancel_right]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hLn, mul_comm (xiD p O ^ L), ← e3,
        RingHom.comp_apply]
      rw [hu', mul_pow] at e4
      linear_combination (coeffAinfToBdRPlus p O (aR p O γ0.det)) * e4
    have e6 := (mul_cancel_left_mem_nonZeroDivisors (pow_mem (PadicHodge.drs O hA).nzd L)).1 e5
    refine (pow_dvd_pow (xiD p O) (show h * n - S ≤ h * n - L by omega)).trans ⟨Du.unit⁻¹ * ((↑u⁻¹) ^ (h * n) * coeffAinfToBdRPlus p O (aR p O γ0.det)), ?_⟩
    rw [mul_left_comm, ← e6, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  obtain ⟨q0, hq0⟩ := tdiv hA (v := BreuilKisin.aB (p := p) O a0.det) (w := ((p : BmaxPlusWithCoefficients p O) ^ (e + h)) ^ n) (b := Q.det) eQ
    (by rw [show BreuilKisin.aB (p := p) O a0.det = rB p O (aR p O a0.det) from rfl, io_rB_eq_rD]; exact isUnit_image_of_ne_zero hA p1 da0)
    (fa _) (by simp [map_natCast]) hQxi
  have hdq : d0 * q0 = BreuilKisin.aB (p := p) O γ.det := by
    refine (mul_cancel_left_mem_nonZeroDivisors (tn (h * n))).1 ?_
    calc tB p O ^ (h * n) * (d0 * q0) = (tB p O ^ S * d0) * (tB p O ^ (h * n - S) * q0) := by
          rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' hSn]
      _ = d * Q.det := by rw [hd0, hq0]
      _ = tB p O ^ (h * n) * BreuilKisin.aB (p := p) O γ.det := by rw [hd, mul_right_comm, hdet]
  have da : a0.det = (p : O) ^ (S + e * n) * X.det := by
    have := congrArg det ha
    rw [det_mul, det_mul, det_mul, det_diagonal, dprod] at this
    exact mul_right_cancel₀ hγ (by rw [this]; ring)
  have fq : BreuilKisin.aB (p := p) O X.det * BreuilKisin.fB O q0 = q0 := by
    rw [hq0, map_mul, map_pow, show BreuilKisin.fB O (tB p O) = p * tB p O from tphi, da, map_mul, map_pow,
      map_natCast, mul_pow] at eQ
    have hx : (p : BmaxPlusWithCoefficients p O) ^ ((e + h) * n) = p ^ (S + e * n) * p ^ (h * n - S) := by
      rw [← pow_add]; congr 1; rw [add_mul]; omega
    refine (mul_cancel_left_mem_nonZeroDivisors (mul_mem (tn (h * n - S))
      (pu.pow ((e + h) * n)).mem_nonZeroDivisors)).1 ?_
    rw [hx]
    rw [← pow_mul, hx] at eQ
    linear_combination eQ
  exact unit_of_fix hA p1 hγ fq hdq
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O] {n h : ℕ}

theorem intertwiner_relation (hA : Coef p O) {ρ ρ1 : Γ p → GL (Fin n) O} {Pi P1 Q1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)}
    (hPi : BreuilKisin.Inv ⊤ ρ Pi) (hP1 : BreuilKisin.Inv ⊤ ρ1 P1) (hPQ1 : P1 * Q1 = tB p O ^ h • 1) {c : Matrix (Fin n) (Fin n) O}
    {k : ℕ} (hc : (p : BmaxPlusWithCoefficients p O) ^ k • Pi = c.map (BreuilKisin.aB (p := p) O) * P1) (g : Γ p) :
    (ρ g).val * c = c * (ρ1 g).val := by
  have ga : ∀ M : Matrix (Fin n) (Fin n) O, (M.map (BreuilKisin.aB (p := p) O)).map (BreuilKisin.gB O g) = M.map (BreuilKisin.aB (p := p) O) :=
    fun M => Matrix.ext fun _ _ => W.σ_a g _
  have e1 : (ρ g).val.map (BreuilKisin.aB (p := p) O) * (c.map (BreuilKisin.aB (p := p) O) * P1.map (BreuilKisin.gB O g)) =
      c.map (BreuilKisin.aB (p := p) O) * P1 := by
    have h1 : c.map (BreuilKisin.aB (p := p) O) * P1.map (BreuilKisin.gB O g) = (p : BmaxPlusWithCoefficients p O) ^ k • Pi.map (BreuilKisin.gB O g) := by
      have := congrArg (fun M => M.map (BreuilKisin.gB O g)) hc
      simp only [map_smul_ringHom, map_pow, map_natCast, Matrix.map_mul, ga] at this
      exact this.symm
    rw [h1, Matrix.mul_smul, hPi g trivial, hc]
  have e2 : P1.map (BreuilKisin.gB O g) = (ρ1 g)⁻¹.val.map (BreuilKisin.aB (p := p) O) * P1 := by
    rw [show P1.map (BreuilKisin.gB O g) = ((ρ1 g)⁻¹.val * (ρ1 g).val).map (BreuilKisin.aB (p := p) O) * P1.map (BreuilKisin.gB O g) by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul], Matrix.map_mul,
      Matrix.mul_assoc, hP1 g trivial]
  rw [e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul] at e1
  have e3 := congrArg (· * Q1) e1
  simp only [Matrix.mul_assoc, hPQ1, Matrix.mul_smul, Matrix.mul_one] at e3
  have e4 := BreuilKisin.GaloisInvariantsOfPeriods.smul_cancel (pow_mem (PadicHodge.max O hA).t_nzd h) e3
  have e5 := Matrix.map_injective (BreuilKisin.CoefficientPeriodRings.aB_inj (p := p) hA) e4
  have := congrArg (· * (ρ1 g).val) e5
  simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at this
  exact this

theorem ex_cm (hA : Coef p O) {C : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p O)}
    (hφ : ∀ i j, BreuilKisin.fB O (C i j) = (p : BmaxPlusWithCoefficients p O) ^ h * C i j) (hξ : ∀ i j, xiD p O ^ h ∣ io hA (C i j)) :
    ∃ (c : Matrix (Fin n) (Fin n) O) (k : ℕ), (p : BmaxPlusWithCoefficients p O) ^ k • C = tB p O ^ h • c.map (BreuilKisin.aB (p := p) O) := by
  choose a k hk using fun i j => (PadicHodge.fs O hA).fs2 h (C i j) (hφ i j) (by rw [← coe_bmaxToDeRham_eq_iota hA]; exact hξ i j)
  refine ⟨Matrix.of fun i j => (p : O) ^ (∑ i, ∑ j, k i j - k i j) * a i j, ∑ i, ∑ j, k i j, Matrix.ext fun i j => ?_⟩
  have : k i j ≤ ∑ i, ∑ j, k i j := (Finset.single_le_sum (f := fun j => k i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, k i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
  rw [show BreuilKisin.aB (p := p) O (a i j) = rB p O (aR p O (a i j)) from rfl]
  conv_lhs => rw [← Nat.sub_add_cancel this, pow_add, mul_assoc, hk]
  ring
end
end TameTaylorWilesSystems.FB
end
