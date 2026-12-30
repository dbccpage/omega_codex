import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Gln.ForMathlib.Compatibility.MemLp
section
open PadicHodge IsLocalRing AutomorphyLiftingStatement Module
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.h
variable {p : ℕ} [hp : Fact p.Prime]
theorem h90 (H U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (a : Γ p → Qp p) (a1 : ∀ g, a g ≠ 0)
    (hc : ∀ g ∈ H, ∀ h ∈ H, a (g * h) = a g * g (a h)) (hu : ∀ g ∈ U, a g = 1) :
    ∃ y ≠ 0, ∀ g ∈ H, g y = a g * y := by
  have : Finite (Γ p ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let Q := H ⧸ U.subgroupOf H
  let _ : Fintype Q := Fintype.ofFinite _
  let L := IntermediateField.fixedField U
  have hL : L.fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen hU⟩
  let σ : Q → (L →* Qp p) := fun q => ⟨⟨fun x => (q.out : Γ p) x, map_one _⟩, fun x y => map_mul _ _ _⟩
  have hσ : Function.Injective σ := fun q q' e => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (hL.le fun x => ?_))
    have : (q.out : Γ p) x = (q'.out : Γ p) x := DFunLike.congr_fun e x
    change (q.out : Γ p).symm ((q'.out : Γ p) x) = x
    rw [← this, AlgEquiv.symm_apply_apply]
  obtain ⟨x, hx⟩ : ∃ x : L, ∑ q : Q, a (q.out : H) * (q.out : Γ p) x ≠ 0 := by
    by_contra hn
    push Not at hn
    exact a1 _ (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom L (Qp p)).comp σ hσ)
      (fun q => a (q.out : H)) (funext fun x => by rw [Finset.sum_apply]; exact hn x) ((1 : H) : Q))
  have k : ∀ h : H, a ((h : Q).out : H) * ((h : Q).out : Γ p) x = a h * (h : Γ p) x := fun h => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf H) h
    have u1 : (u.1 : Γ p) ∈ U := u.2
    have u2 : (u.1 : Γ p) x = x := x.2 ⟨_, u1⟩
    rw [show (h : Q).out = h * u from e, Subgroup.coe_mul, hc _ h.2 _ u.1.2, hu _ u1, map_one, mul_one,
      AlgEquiv.mul_apply, u2]
  refine ⟨_, inv_ne_zero hx, fun g hg => ?_⟩
  have e := Equiv.sum_comp (MulAction.toPerm (⟨g, hg⟩ : H)) fun q : Q => a (q.out : H) * (q.out : Γ p) x
  have e2 : ∀ q : Q, a ((MulAction.toPerm (⟨g, hg⟩ : H) q).out : H) * ((MulAction.toPerm (⟨g, hg⟩ : H) q).out : Γ p) x
      = a g * g (a (q.out : H) * (q.out : Γ p) x) := fun q => by
    rw [show MulAction.toPerm (⟨g, hg⟩ : H) q = ((⟨g, hg⟩ * q.out : H) : Q) from
      (MulAction.Quotient.coe_smul_out _ _ _).symm, k, Subgroup.coe_mul, hc _ hg _ q.out.2, map_mul,
      AlgEquiv.mul_apply, mul_assoc]
  simp only [e2, ← Finset.mul_sum, ← map_sum] at e
  rw [map_inv₀]
  conv_rhs => rw [← e, mul_inv, mul_inv_cancel_left₀ (a1 g)]
theorem semi {k κ M G : Type} [Field k] [Field κ] [Algebra k κ] [AddCommGroup M] [Module κ M] [Module k M]
    [IsScalarTower k κ M] (σ : G → κ → κ) (Φ : G → M →+ M) (hΦ : ∀ g a m, Φ g (a • m) = σ g a • Φ g m)
    (hσ : ∀ a, (∀ g, σ g a = a) → ∃ b, algebraMap k κ b = a) {n : ℕ} (v : Fin n → M) (hv : ∀ g i, Φ g (v i) = v i)
    (h : LinearIndependent k v) : LinearIndependent κ v := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    rw [linearIndependent_finSucc] at h ⊢
    have i := ih (Fin.tail v) (fun g i => hv g _) h.1
    refine ⟨i, fun hc => h.2 ?_⟩
    obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hc
    choose b hb using fun j => hσ (a j) fun g => by
      refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun j => σ g (a j) - a j) ?_ j)
      have := congrArg (Φ g) e
      rw [map_sum, hv] at this
      simp only [hΦ, Fin.tail, hv] at this e
      simp only [sub_smul, Finset.sum_sub_distrib, Fin.tail, this, e, sub_self]
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, by simp only [← e, ← hb, algebraMap_smul]⟩
abbrev tw {k : Type} [Field k] [Algebra (ZMod p) k] (t : Dual (ZMod p) k) (a : k) : Dual (ZMod p) k :=
  t ∘ₗ LinearMap.mulLeft (ZMod p) a
theorem eig {k κ G : Type} [Field k] [Finite k] [Field κ] [Algebra (ZMod p) k] [Algebra (ZMod p) κ] (σ : G → κ →+* κ)
    (hσ : ∀ a, (∀ g, σ g a = a) → ∃ n : ℕ, n = a) (χ : G → k) (Λ₁ Λ₂ : Dual (ZMod p) k →+ κ)
    (h₁ : ∀ g t, σ g (Λ₁ (tw t (χ g))) = Λ₁ t) (h₂ : ∀ g t, σ g (Λ₂ (tw t (χ g))) = Λ₂ t) :
    ∃ a₁ a₂ : k, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ ∀ t, Λ₁ (tw t a₁) + Λ₂ (tw t a₂) = 0 := by
  let M := Dual (ZMod p) k →ₗ[ZMod p] κ
  let T : k → Dual (ZMod p) k →ₗ[ZMod p] Dual (ZMod p) k := fun a => (LinearMap.mulLeft (ZMod p) a).dualMap
  have ta : ∀ (t : Dual (ZMod p) k) a b, tw t (a + b) = tw t a + tw t b := fun t a b => by ext; simp [add_mul]
  have tc : ∀ (t : Dual (ZMod p) k) a b, tw (tw t a) b = tw (tw t b) a := fun t a b => by ext; simp [mul_left_comm]
  let F : k × k →ₗ[ZMod p] M := (AddMonoidHom.mk' (fun a : k × k =>
    (Λ₁.toZModLinearMap p ∘ₗ T a.1 + Λ₂.toZModLinearMap p ∘ₗ T a.2 : M)) fun a b => LinearMap.ext fun t => by
      change Λ₁ (tw t (a.1 + b.1)) + Λ₂ (tw t (a.2 + b.2)) = Λ₁ (tw t a.1) + Λ₂ (tw t a.2) + (Λ₁ (tw t b.1) + Λ₂ (tw t b.2))
      rw [ta, ta, map_add, map_add]; ring).toZModLinearMap p
  by_contra hc
  have hF : LinearMap.ker F = ⊥ := LinearMap.ker_eq_bot'.2 fun a e => by
    by_contra z
    exact hc ⟨a.1, a.2, by simpa [Prod.ext_iff, not_and_or, imp_iff_not_or] using z, fun t => LinearMap.congr_fun e t⟩
  have i := semi (k := ZMod p) (κ := κ) (M := M) (fun g => σ g)
    (fun g => AddMonoidHom.mk' (fun m => ((σ g).toAddMonoidHom.toZModLinearMap p ∘ₗ m ∘ₗ T (χ g) : M))
      fun a b => LinearMap.ext fun t => map_add (σ g) _ _)
    (fun g a m => LinearMap.ext fun t => map_mul (σ g) _ _)
    (fun a h => let ⟨n, e⟩ := hσ a h; ⟨n, by rw [map_natCast, e]⟩) (F ∘ finBasis (ZMod p) (k × k))
    (fun g j => LinearMap.ext fun t => by
      change σ g (Λ₁ (tw (tw t (χ g)) _) + Λ₂ (tw (tw t (χ g)) _)) = Λ₁ (tw t _) + Λ₂ (tw t _)
      rw [map_add, tc, h₁, tc, h₂])
    ((finBasis (ZMod p) (k × k)).linearIndependent.map' F hF)
  have := i.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_prod, show finrank κ M = finrank (ZMod p) k by
    rw [Module.finrank_linearMap, finrank_self, mul_one, Subspace.dual_finrank_eq]] at this
  have := finrank_pos (R := ZMod p) (M := k)
  omega
theorem np0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast hp.out.ne_zero)
theorem np1 : ‖(p : Qp p)‖ < 1 := by
  have : residue (Ol p) (p : Ol p) = 0 := by rw [map_natCast]; exact CharP.cast_eq_zero (kl p) p
  simpa using LocalLiftingRing.res_eq_zero.1 this
theorem one_of {w : Qp p} (h : ‖w‖ ≤ 1) (e : ‖w ^ p - 1‖ < 1) : ‖w - 1‖ < 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : Ol p, (y : Qp p) = w := ⟨⟨w, mem_padicClosureIntegers_iff_norm_le_one₂.2 h⟩, rfl⟩
  have a : residue (Ol p) (y ^ p - 1) = 0 := LocalLiftingRing.res_eq_zero.2 (by simpa using e)
  have b : residue (Ol p) (y - 1) = 0 := by
    refine pow_eq_zero_iff hp.out.ne_zero |>.1 ?_
    rw [map_sub, map_pow, map_one] at a
    rw [map_sub, map_one, sub_pow_char (R := kl p), one_pow, a]
  simpa using LocalLiftingRing.res_eq_zero.1 b
theorem pw2 {w : Qp p} (h : ‖w‖ ≤ 1) (e : ‖w - 1‖ ≤ ‖(p : Qp p)‖) : ‖w ^ p - 1‖ < ‖(p : Qp p)‖ := by
  have t : ∑ i ∈ Finset.range p, w ^ i = ∑ i ∈ Finset.range p, (w ^ i - 1) + p := by simp [Finset.sum_sub_distrib]
  have := norm_add_le_of_le₅ (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range p) (f := fun i => w ^ i - 1)
    (norm_nonneg (p : Qp p)) fun i _ => (norm_pow_sub_one_le₇ h i).trans e) (le_refl ‖(p : Qp p)‖)
  rw [← mul_geom_sum, norm_mul, t]
  exact (mul_le_mul e this (norm_nonneg _) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left np0 np1)
theorem ex_r (h2 : p ≠ 2) : ∃ r : ℝ, ‖(p : Qp p)‖ < r ∧ ‖(p : Qp p)‖ * ‖(p : Qp p)‖ < r ^ p ∧
    ∀ u v : Qp p, u ^ p = 1 → v ^ p = 1 → ‖u - v‖ < r → u = v := by
  have h3 := hp.out.two_le
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ m = ‖(p : Qp p)‖ :=
    ⟨_, Real.rpow_nonneg (norm_nonneg _) _, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)⟩
  have r1 : r < 1 := lt_of_pow_lt_pow_left₀ m zero_le_one (by rw [hr, one_pow]; exact np1)
  have r2 : 0 < r := r0.lt_of_ne fun e => by rw [← e, zero_pow (by omega)] at hr; exact np0.ne hr
  have a : ‖(p : Qp p)‖ < r := by rw [← hr]; exact pow_lt_self_of_lt_one₀ r2 r1 (by omega)
  refine ⟨r, a, ?_, fun u v hu hv c => ?_⟩
  · rw [show r ^ p = ‖(p : Qp p)‖ * r by rw [← hr, ← pow_succ, ← hm]]; exact mul_lt_mul_of_pos_left a np0
  have vn := norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero hv
  have v0 : v ≠ 0 := by rintro rfl; simp at vn
  rw [← div_eq_one_iff_eq v0]
  have e : (u / v) ^ p = 1 := by rw [div_pow, hu, hv, div_one]
  replace c : ‖u / v - 1‖ < r := by rwa [div_sub_one v0, norm_div, vn, div_one]
  generalize u / v = w at e c
  by_contra z
  have pr : IsPrimitiveRoot w (m + 1) := by
    have := IsPrimitiveRoot.orderOf w
    rwa [(orderOf_eq_prime e z).trans hm] at this
  have := congrArg norm pr.prod_one_sub_pow_eq_order
  rw [show (m : Qp p) + 1 = p by rw [← Nat.cast_succ]; exact congrArg Nat.cast hm.symm, ← hr, norm_prod] at this
  have l : ∏ k ∈ Finset.range m, ‖1 - w ^ (k + 1)‖ ≤ ∏ _k ∈ Finset.range m, ‖w - 1‖ :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_sub_rev]; exact norm_pow_sub_one_le₇ (norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero e).le _
  rw [this, Finset.prod_const, Finset.card_range] at l
  exact l.not_gt (pow_lt_pow_left₀ c (norm_nonneg _) (by omega))
end TotallyRealModularity.FontaineLaffaille.h
end
end
section
open PadicHodge IsLocalRing AutomorphyLiftingStatement Module
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.h
variable {p : ℕ} [hp : Fact p.Prime]
def ce (g : Γ p) : ZMod p := PadicInt.toZMod (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ).val
instance instNeZeroNat_functoriality : NeZero p := ⟨hp.out.ne_zero⟩
def rootOfUnityPow : AddChar (ZMod p) (Qp p) := AddChar.zmodChar p (prim (p := p) hp.out.ne_zero).choose_spec.pow_eq_one
theorem rootOfUnityPow_pow_eq_one (a : ZMod p) : rootOfUnityPow a ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
theorem rootOfUnityPow_ne_zero (a : ZMod p) : rootOfUnityPow a ≠ 0 := fun e => by simpa [e, hp.out.ne_zero] using rootOfUnityPow_pow_eq_one a
theorem rootOfUnityPow_inj₂ {a b : ZMod p} (h : rootOfUnityPow a = rootOfUnityPow b) : a = b :=
  ZMod.val_injective p ((prim (p := p) hp.out.ne_zero).choose_spec.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)
theorem exists_rootOfUnityPow_eq_of_pow_eq_one {w : Qp p} (h : w ^ p = 1) : ∃ a, rootOfUnityPow a = w := by
  obtain ⟨i, a, rfl⟩ := (prim (p := p) hp.out.ne_zero).choose_spec.eq_pow_of_pow_eq_one h
  exact ⟨i, AddChar.zmodChar_apply' _ _⟩
theorem galois_zz_eq_zz_ce_mul (g : Γ p) (a : ZMod p) : g (rootOfUnityPow a) = rootOfUnityPow (ce g * a) := by
  have : ∀ i, HasEnoughRootsOfUnity (Qp p) (p ^ i) := fun i =>
    ⟨prim (pow_ne_zero _ hp.out.ne_zero), rootsOfUnity.isCyclic _ _⟩
  have h := cyclotomicCharacter.spec p (n := 1) g.toRingEquiv (rootOfUnityPow a) (by rw [pow_one, rootOfUnityPow_pow_eq_one])
  refine h.trans ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ce]
  generalize (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ).val = x
  congr 2
  rw [← map_natCast PadicInt.toZMod, eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, ← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  simp
theorem alg_eq {k : Type} [Field k] [Algebra ℤ_[p] k] [Algebra (ZMod p) k] (x : ℤ_[p]) :
    algebraMap ℤ_[p] k x = algebraMap (ZMod p) k (PadicInt.toZMod x) := by
  have := PadicInt.toZMod_spec x
  rw [PadicInt.maximalIdeal_eq_span_p, ZMod.cast_eq_val] at this
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton'.1 this
  have p0 : (p : k) = 0 := by rw [← map_natCast (algebraMap (ZMod p) k), CharP.cast_eq_zero, map_zero]
  have := congrArg (algebraMap ℤ_[p] k) e
  rw [map_mul, map_sub, map_natCast, map_natCast, p0, mul_zero, eq_comm, sub_eq_zero] at this
  rw [this, ← map_natCast (algebraMap (ZMod p) k), ZMod.natCast_zmod_val]
def gO (g : Γ p) : Ol p →+* Ol p :=
  ((g : Qp p →+* Qp p).comp (Ol p).subtype).codRestrict _ fun x => mem_padicClosureIntegers_iff_norm_le_one₂.2 ((norm_gal g _).trans_le (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2))
def gk (g : Γ p) : kl p →+* kl p := Ideal.Quotient.lift _ ((residue (Ol p)).comp (gO g)) fun a h =>
  LocalLiftingRing.res_eq_zero.2 ((norm_gal g _).trans_lt (LocalLiftingRing.res_eq_zero.1 ((residue_eq_zero_iff a).2 h)))
theorem exists_natCast_eq_of_gk_fixed (a : kl p) (h : ∀ g, gk g a = a) : ∃ n : ℕ, n = a := by
  obtain ⟨x, rfl⟩ := residue_surjective a
  obtain ⟨n, e⟩ := exists_nat_norm_sub_lt_one_of_fixed₂ (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2) fun g => LocalLiftingRing.res_eq_zero (x := gO g x - x) |>.1 (by
    rw [map_sub, sub_eq_zero]; exact h g)
  have : residue (Ol p) (x - n) = 0 := LocalLiftingRing.res_eq_zero.2 (by simpa using e)
  exact ⟨n, by rw [map_sub, map_natCast, sub_eq_zero] at this; exact this.symm⟩
def IsInertialKummerGenerator (c : Γ p → ZMod p) (y : Qp p) : Prop := ∀ g : Γ p, Deg g 0 0 → g y = rootOfUnityPow (c g) * y
def IsKummerResidue (c : Γ p → ZMod p) (l : kl p) : Prop :=
  ∃ (y : Qp p) (x : Ol p), IsInertialKummerGenerator c y ∧ y ^ p = 1 + p * x ∧ residue (Ol p) x = l
variable {c c' : Γ p → ZMod p} {y y' : Qp p} {l l' : kl p}
theorem IsInertialKummerGenerator.mul (h : IsInertialKummerGenerator c y) (h' : IsInertialKummerGenerator c' y') : IsInertialKummerGenerator (c + c') (y * y') := fun g a => by
  rw [map_mul, h g a, h' g a, Pi.add_apply, AddChar.map_add_eq_mul]; ring
theorem IsInertialKummerGenerator.div (h : IsInertialKummerGenerator c y) (h' : IsInertialKummerGenerator c' y') : IsInertialKummerGenerator (c - c') (y / y') := fun g a => by
  rw [map_div₀, h g a, h' g a, Pi.sub_apply, AddChar.map_sub_eq_div, mul_div_mul_comm]
theorem IsInertialKummerGenerator.pow (h : IsInertialKummerGenerator c y) (g : Γ p) (a : Deg g 0 0) : g (y ^ p) = y ^ p := by
  rw [map_pow, h g a, mul_pow, rootOfUnityPow_pow_eq_one, one_mul]
theorem IsInertialKummerGenerator.conj (h : IsInertialKummerGenerator c y) (f : Γ p) (a : ZMod p)
    (e : ∀ g, Deg g 0 0 → ce f * c (f⁻¹ * g * f) = c' g + (ce g - 1) * a) : IsInertialKummerGenerator c' (f y * rootOfUnityPow (-a)) := fun g b => by
  have : g (f y) = f ((f⁻¹ * g * f) y) := by simp
  rw [map_mul, this, h _ (W.deg_conj f b), map_mul, galois_zz_eq_zz_ce_mul, galois_zz_eq_zz_ce_mul, e g b, mul_right_comm, mul_comm (f y), ← mul_assoc,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2; ring
theorem px (x : Ol p) : ‖(p : Qp p) * x‖ < 1 := by
  rw [norm_mul]; exact (mul_le_of_le_one_right np0.le (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2)).trans_lt np1
theorem n1 {x : Ol p} (h : y ^ p = 1 + p * x) : ‖y‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 ?_
  rw [← norm_pow, h, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (px x).ne'), norm_one]
  exact max_eq_left (px x).le
theorem IsKummerResidue.add (h : IsKummerResidue c l) (h' : IsKummerResidue c' l') : IsKummerResidue (c + c') (l + l') := by
  obtain ⟨y, x, a, b, rfl⟩ := h
  obtain ⟨y', x', a', b', rfl⟩ := h'
  refine ⟨_, x + x' + p * x * x', a.mul a', by rw [mul_pow, b, b']; push_cast; ring, ?_⟩
  rw [map_add, map_add, map_mul, map_mul, map_natCast, CharP.cast_eq_zero (kl p) p, zero_mul, zero_mul, add_zero]
theorem IsKummerResidue.uniq (h : IsKummerResidue c l) (h' : IsKummerResidue c l') : l = l' := by
  obtain ⟨y, x, a, b, rfl⟩ := h
  obtain ⟨y', x', a', b', rfl⟩ := h'
  have y0 : y' ≠ 0 := norm_ne_zero_iff.1 (by rw [n1 b']; exact one_ne_zero)
  have e : ‖(y / y') ^ p - 1‖ = ‖(p : Qp p) * (x - x' : Ol p)‖ := by
    rw [div_pow, div_sub_one (pow_ne_zero _ y0), norm_div, norm_pow, n1 b', one_pow, div_one, b, b']
    congr 1; push_cast; ring
  have w1 : ‖y / y'‖ ≤ 1 := by rw [norm_div, n1 b, n1 b', div_one]
  have := pw2 w1 (disc (fun g d => by rw [map_sub, map_one, a.div a' g d]; simp) (one_of w1 (e ▸ px _)))
  rw [e, norm_mul] at this
  rw [← sub_eq_zero, ← map_sub]
  exact LocalLiftingRing.res_eq_zero.2 ((mul_lt_iff_lt_one_right np0).1 this)
theorem IsInertialKummerGenerator.ex (h : IsInertialKummerGenerator c y) (h1 : ‖y‖ = 1) : ∃ l, IsKummerResidue c l := by
  obtain ⟨w, a, b⟩ := teich h1
  have w0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [a.n]; exact one_ne_zero)
  have k : IsInertialKummerGenerator c (y / w) := fun g d => by
    rw [map_div₀, h g d, sep (a.g g) a (by simpa using d w a.n.le), mul_div_assoc]
  have := disc (x := (y / w) ^ p - 1) (fun g d => by rw [map_sub, map_one, k.pow g d])
    ((norm_pow_sub_one_le₇ (by rw [norm_div, h1, a.n, div_one]) p).trans_lt (by rwa [div_sub_one w0, norm_div, a.n, div_one]))
  refine ⟨_, y / w, ⟨((y / w) ^ p - 1) / p, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_div]; exact div_le_one_of_le₀ this np0.le)⟩, k, ?_, rfl⟩
  rw [mul_div_cancel₀ _ (norm_pos_iff.1 np0), add_sub_cancel]
theorem IsKummerResidue.zero (h2 : p ≠ 2) (h : IsKummerResidue c 0) : ∃ i, ∀ g, Deg g 0 0 → c g = (ce g - 1) * i := by
  obtain ⟨y, x, a, b, e⟩ := h
  obtain ⟨r, r1, r2, r3⟩ := ex_r h2
  have x1 : ‖(x : Qp p)‖ < 1 := LocalLiftingRing.res_eq_zero.1 e
  generalize (x : Qp p) = x at b x1
  have := disc (fun g d => by
    have := a.pow g d
    rw [b, map_add, map_one, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (norm_pos_iff.1 np0) (add_left_cancel this)) x1
  have s : ‖y ^ p - 1‖ < r ^ p := by
    rw [b, add_sub_cancel_left, norm_mul]; exact (mul_le_mul_of_nonneg_left this np0.le).trans_lt r2
  obtain ⟨w, hw, cl⟩ := close hp.out.ne_zero (np0.trans r1).le s
  obtain ⟨i, rfl⟩ := exists_rootOfUnityPow_eq_of_pow_eq_one hw
  refine ⟨i, fun g d => ?_⟩
  have := r3 (rootOfUnityPow (c g) * rootOfUnityPow i) (g (rootOfUnityPow i)) (by rw [mul_pow, rootOfUnityPow_pow_eq_one, rootOfUnityPow_pow_eq_one, one_mul]) (by rw [galois_zz_eq_zz_ce_mul, rootOfUnityPow_pow_eq_one]) (by
    rw [show rootOfUnityPow (c g) * rootOfUnityPow i - g (rootOfUnityPow i) = g (y - rootOfUnityPow i) - rootOfUnityPow (c g) * (y - rootOfUnityPow i) by rw [map_sub, a g d]; ring]
    exact norm_sub_lt_of_lt₃ (by rwa [norm_gal]) (by rwa [norm_mul, norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero (rootOfUnityPow_pow_eq_one _), one_mul]))
  rw [galois_zz_eq_zz_ce_mul, ← AddChar.map_add_eq_mul] at this
  rw [sub_mul, one_mul, ← rootOfUnityPow_inj₂ this, add_sub_cancel_right]
theorem ram (h2 : p ≠ 2) : ∃ g : Γ p, Deg g 0 0 ∧ ce g ≠ 1 := by
  by_contra h
  push Not at h
  obtain ⟨r, r1, -, r3⟩ := ex_r h2
  have := disc (x := rootOfUnityPow (1 : ZMod p) - 1) (fun g d => by rw [map_sub, galois_zz_eq_zz_ce_mul, h g d, one_mul, map_one g])
    (one_of (norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero (rootOfUnityPow_pow_eq_one _)).le (by simp [rootOfUnityPow_pow_eq_one]))
  exact one_ne_zero (rootOfUnityPow_inj₂ ((r3 _ 1 (rootOfUnityPow_pow_eq_one 1) (one_pow _) (this.trans_lt r1)).trans (AddChar.map_zero_eq_one _).symm))
section
variable {k : Type} [Field k] [Algebra (ZMod p) k] {χ : Γ p →* kˣ} {C : Γ p → k}
  (hχ : ∀ g, Deg g 0 0 → χ g = 1) (hC : ∀ g h, C (g * h) = C g + algebraMap (ZMod p) k (ce g) * χ g * C h)
include hχ hC
theorem cj (t : Dual (ZMod p) k) (f g : Γ p) (d : Deg g 0 0) :
    ce f * tw t (χ f) (C (f⁻¹ * g * f)) = t (C g) + (ce g - 1) * t (C f) := by
  have a := hC f (f⁻¹ * g * f)
  rw [show f * (f⁻¹ * g * f) = g * f by group, hC, hχ g d] at a
  rw [← smul_eq_mul, ← smul_eq_mul (ce g - 1), ← map_smul, ← map_smul, ← map_add, Algebra.smul_def, Algebra.smul_def]
  refine congrArg t ?_
  simp only [LinearMap.mulLeft_apply, map_sub, map_one, Units.val_one] at a ⊢
  linear_combination -a
theorem lam (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (h0 : ∀ g ∈ U, C g = 0) (h1 : χ ≠ 1) :
    ∃ Λ : Dual (ZMod p) k →+ kl p, (∀ t : Dual (ZMod p) k, IsKummerResidue (fun g => t (C g)) (Λ t)) ∧
      ∀ g t, gk g (Λ (tw t (χ g))) = Λ t := by
  obtain ⟨f, hf⟩ : ∃ f, χ f ≠ 1 := not_forall.1 fun h => h1 (MonoidHom.ext h)
  have f1 : 1 - (χ f : k) ≠ 0 := fun e => hf (Units.ext (sub_eq_zero.1 e).symm)
  have ex : ∀ t : Dual (ZMod p) k, ∃ l, IsKummerResidue (fun g => t (C g)) l := fun t => by
    obtain ⟨y, y0, hy⟩ := h90 (Z.InertiaSubgroup₂ p) U hU (fun g => rootOfUnityPow (tw (tw t (1 - χ f)⁻¹) (χ f) (C g))) (fun _ => rootOfUnityPow_ne_zero _)
      (fun g a h _ => by
        rw [hC, hχ g a, galois_zz_eq_zz_ce_mul, ← AddChar.map_add_eq_mul, map_add, Units.val_one, mul_one, ← Algebra.smul_def,
          map_smul, smul_eq_mul]) fun g a => by rw [h0 g a, map_zero, AddChar.map_zero_eq_one]
    have a : IsInertialKummerGenerator (fun g => tw (tw t (1 - χ f)⁻¹) (χ f) (C g)) y := hy
    have b := (a.conj (c' := fun g => tw t (1 - χ f)⁻¹ (C g)) f _ (cj hχ hC _ f)).div a
    refine IsInertialKummerGenerator.ex (y := _) (fun g d => (b g d).trans ?_) (by
      rw [norm_div, norm_mul, norm_gal, norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero (rootOfUnityPow_pow_eq_one _), mul_one, div_self (norm_ne_zero_iff.2 y0)])
    congr 2
    simp only [Pi.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_sub]
    congr 1; field_simp
  choose Λ hΛ using ex
  refine ⟨AddMonoidHom.mk' Λ fun a b => (hΛ (a + b)).uniq ((hΛ a).add (hΛ b)), hΛ, fun g t => ?_⟩
  obtain ⟨y, x, a, b, e⟩ := hΛ (tw t (χ g))
  refine IsKummerResidue.uniq ⟨_, gO g x, a.conj g _ (cj hχ hC t g), ?_, congrArg (gk g) e⟩ (hΛ t)
  rw [mul_pow, rootOfUnityPow_pow_eq_one, mul_one, ← map_pow, b, map_add, map_one, map_mul, map_natCast]; rfl
theorem cob [Finite k] (h2 : p ≠ 2) (h : ∀ t : Dual (ZMod p) k, IsKummerResidue (fun g => t (C g)) 0) :
    ∃ b, ∀ g, C g = (algebraMap (ZMod p) k (ce g) * χ g - 1) * b := by
  obtain ⟨g₀, d₀, e₀⟩ := ram h2
  have n : algebraMap (ZMod p) k (ce g₀) - 1 ≠ 0 := fun e =>
    e₀ ((algebraMap (ZMod p) k).injective (by rw [map_one]; exact sub_eq_zero.1 e))
  refine ⟨C g₀ / (algebraMap (ZMod p) k (ce g₀) - 1), fun g => ?_⟩
  rw [← mul_div_assoc, eq_div_iff n, ← sub_eq_zero]
  refine (forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun t => ?_
  obtain ⟨i, hi⟩ := (h (tw t (χ g))).zero h2
  have b := cj hχ hC t g g₀ d₀
  have ec : ce (g⁻¹ * g₀ * g) = ce g₀ := rootOfUnityPow_inj₂ (by
    rw [← mul_one (ce _), ← mul_one (ce g₀), ← galois_zz_eq_zz_ce_mul, ← galois_zz_eq_zz_ce_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, galois_zz_eq_zz_ce_mul g,
      galois_zz_eq_zz_ce_mul g₀, mul_left_comm, ← galois_zz_eq_zz_ce_mul g, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, galois_zz_eq_zz_ce_mul])
  rw [hi _ (W.deg_conj g d₀), ec, ← hi _ d₀] at b
  have : C g * (algebraMap (ZMod p) k (ce g₀) - 1) - (algebraMap (ZMod p) k (ce g) * χ g - 1) * C g₀
      = (ce g₀ - 1) • C g + C g₀ - ce g • (χ g * C g₀) := by
    simp only [Algebra.smul_def, map_sub, map_one]; ring
  rw [this, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at b
  linear_combination -b
end
end TotallyRealModularity.FontaineLaffaille.h
namespace TotallyRealModularity.FontaineLaffaille
open h
theorem h1 (p : ℕ) [hp : Fact p.Prime] : H1 p := by
  intro k _ _ _ χ c₁ c₂ U h2 hU h0 hχ h1 k₁ k₂
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    by_contra z
    have hl := CharP.char_is_prime k (ringChar k)
    have u : IsUnit ((ringChar k : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
      ((Nat.coprime_primes hp.out hl).2 fun e => z (by rw [e]; exact CharP.cast_eq_zero k _)))
    simpa using u.map (algebraMap ℤ_[p] k))
  let _ := ZMod.algebra k p
  let _ := ZMod.algebra (kl p) p
  have e : ∀ g, cy p k g = algebraMap (ZMod p) k (ce g) := fun g => alg_eq _
  simp only [e] at k₁ k₂ ⊢
  obtain ⟨Λ₁, s₁, t₁⟩ := lam hχ k₁ U hU (fun g a => (h0 g a).2.1) h1
  obtain ⟨Λ₂, s₂, t₂⟩ := lam hχ k₂ U hU (fun g a => (h0 g a).2.2) h1
  obtain ⟨a₁, a₂, n, z⟩ := eig gk exists_natCast_eq_of_gk_fixed (fun g => (χ g : k)) Λ₁ Λ₂ t₁ t₂
  obtain ⟨b, hb⟩ := cob (C := fun g => a₁ * c₁ g + a₂ * c₂ g) hχ (fun g h => by rw [k₁, k₂]; ring) h2 fun t => by
    have := (s₁ (tw t a₁)).add (s₂ (tw t a₂))
    rw [z] at this
    simp only [map_add]; exact this
  exact ⟨a₁, a₂, b, n, hb⟩
end TotallyRealModularity.FontaineLaffaille
end
end
