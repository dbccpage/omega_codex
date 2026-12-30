import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Polynomial Matrix
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusIterateEval
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem one_lt_sq : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt

theorem exists_prim : ∃ z : PadicAlgCl p, IsPrimitiveRoot z (p ^ 2 - 1) := by
  have : NeZero (p ^ 2 - 1) := ⟨by have := one_lt_sq (p := p); omega⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

theorem prim_ne {z : PadicAlgCl p} (hz : IsPrimitiveRoot z (p ^ 2 - 1)) : z ^ (p - 1) ≠ 1 :=
  hz.pow_ne_one_of_pos_of_lt (by have := (Fact.out : p.Prime).two_le; omega)
    (by have h2 := (Fact.out : p.Prime).two_le
        have : p < p ^ 2 := by nlinarith
        omega)

theorem f_even {H : Subgroup (Γ p)} {f : ℕ} {z : PadicAlgCl p} (hz : IsPrimitiveRoot z (p ^ 2 - 1))
    (hfix : ∀ g ∈ H, g z = z) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) : Even f := by
  have hp := (Fact.out : p.Prime)
  have hq := one_lt_sq (p := p)
  by_contra ho
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 ho
  have h1 : z ^ p ^ 2 = z := by rw [← Nat.sub_add_cancel hq.le, pow_succ, hz.pow_eq_one, one_mul]
  have hi : ∀ j, z ^ (p ^ 2) ^ j = z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, h1]
  have hn : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (show p ^ 2 - 1 ≠ 0 by omega)).1
      (by rw [← norm_pow, hz.pow_eq_one, norm_one])
  have e : z ^ p ^ (2 * k + 1) = z ^ p := by rw [pow_succ, pow_mul, pow_mul, hi k]
  have hlt := hf.2 z hfix hn.le
  rw [e] at hlt
  set u := z ^ (p - 1) with hu
  have hu1 : ‖u - 1‖ < 1 := by
    rw [show z ^ p - z = z * (u - 1) by rw [hu, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.pos],
      norm_mul, hn, one_mul] at hlt
    exact hlt
  have hun : u ^ (p + 1) = 1 := by
    rw [hu, ← pow_mul, show (p - 1) * (p + 1) = p ^ 2 - 1 by
      have := Nat.sq_sub_sq p 1; rw [one_pow] at this; rw [this, mul_comm]]
    exact hz.pow_eq_one
  have hg : (∑ i ∈ Finset.range (p + 1), u ^ i) = 0 := by
    have := geom_sum_mul u (p + 1)
    rw [hun, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (prim_ne hz))
  have hun1 : ‖u‖ ≤ 1 := by rw [hu, norm_pow, hn, one_pow]
  have hterm : ∀ i ∈ Finset.range (p + 1), ‖u ^ i - 1‖ < 1 := fun i _ => by
    rw [← geom_sum_mul, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) hu1
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hun1
  have hpn : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hs : ‖∑ i ∈ Finset.range (p + 1), (u ^ i - 1)‖ < 1 := by
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero p)) (fun i => u ^ i - 1)
    exact lt_of_le_of_lt hle (hterm i hi)
  rw [Finset.sum_sub_distrib, hg, Finset.sum_const, Finset.card_range, nsmul_one, zero_sub, norm_neg] at hs
  push_cast at hs
  have := IsUltrametricDist.norm_add_le_max ((p : PadicAlgCl p) + 1) (-(p : PadicAlgCl p))
  rw [norm_neg, show (p : PadicAlgCl p) + 1 + -p = 1 by ring, norm_one] at this
  exact absurd this (not_le.2 (max_lt hs hpn))

theorem card_roots_tilt_eq_natDegree : ∀ (d : ℕ) (f : (Fl p)[X]), f.Monic → f.natDegree = d → Multiset.card f.roots = d := by
  intro d
  induction d with
  | zero =>
    intro f hf hd
    rw [eq_one_of_monic_natDegree_zero hf hd]
    simp
  | succ d ih =>
    intro f hf hd
    obtain ⟨r, hr⟩ := (fl1 (p := p)).root f hf (by omega)
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hr
    have hg : g.Monic := (monic_X_sub_C r).of_mul_monic_left hf
    rw [(monic_X_sub_C r).natDegree_mul hg, natDegree_X_sub_C] at hd
    rw [roots_mul hf.ne_zero, roots_X_sub_C, Multiset.card_add, Multiset.card_singleton, ih g hg (by omega)]
    omega

set_option maxHeartbeats 800000 in
theorem root_lift (ω : PadicAlgCl p) (hω : ω ^ (p ^ 2 - 1) = 1) :
    ∃ ζ : Fl p, ζ ^ (p ^ 2 - 1) = 1 ∧ ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = (ω : ℂ_[p]) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq := one_lt_sq (p := p)
  obtain ⟨f, hf⟩ : ∃ f : (Fl p)[X], f = X ^ p ^ 2 - X := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ_[p][X], g = X ^ p ^ 2 - X := ⟨_, rfl⟩
  have hm : f.Monic := by rw [hf]; exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hgm : g.Monic := by rw [hg]; exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hd : f.natDegree = p ^ 2 := by
    rw [hf, natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    rw [natDegree_X]; exact hq
  have hgd : g.natDegree = p ^ 2 := by
    rw [hg, natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    rw [natDegree_X]; exact hq
  have hnd : f.roots.Nodup := by
    refine nodup_roots ?_
    rw [separable_def]
    have : derivative f = -1 := by
      simp only [hf, derivative_sub, derivative_X_pow, derivative_X]
      rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega), map_zero, zero_mul, zero_sub]
    rw [this]
    exact isCoprime_one_right.neg_right
  let S := f.roots.toFinset
  let u : Fl p → ℂ_[p] := fun x => ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p])
  have hS : ∀ x ∈ S, x ^ p ^ 2 = x := fun x hx => by
    have := (mem_roots hm.ne_zero).1 (Multiset.mem_toFinset.1 hx)
    simpa [hf, sub_eq_zero] using this
  have inj : Set.InjOn u S := fun x hx y hy e => by
    refine sub_eq_zero.1 (eq_zero_of_pow_eq_self_of_tiltNorm_lt_one fl1 two_pos ?_ ?_)
    · rw [sub_pow_char_pow, hS x hx, hS y hy]
    · have : (x - y).untilt - (x.untilt - y.untilt) ∈ Ideal.span {(p : PadicComplexIntegers₃ p)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, RingHom.map_sub]
        simp only [PreTilt.mk_untilt_eq_coeff_zero, map_sub, sub_self]
      rw [show x.untilt = y.untilt from Subtype.ext e, sub_self, sub_zero, Ideal.mem_span_singleton] at this
      obtain ⟨c, hc⟩ := this
      rw [nF, hc]
      push_cast
      rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_p_lt ((mem_padicComplexInt_iff_norm_le_one₃ _).1 c.2)
  have hcard : S.card = p ^ 2 := by
    rw [Multiset.toFinset_card_of_nodup hnd, card_roots_tilt_eq_natDegree _ _ hm hd]
  have sub : S.image u ⊆ g.roots.toFinset := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    refine Multiset.mem_toFinset.2 ((mem_roots hgm.ne_zero).2 ?_)
    have : u x ^ p ^ 2 = u x := by
      have := congrArg u (hS x hx)
      simpa [u, map_pow] using this
    simp [hg, this]
  have heq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injOn inj, hcard]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' g).trans hgd.le))
  have hωq : ω ^ p ^ 2 = ω := by
    rw [← Nat.sub_add_cancel hq.le, pow_succ, hω, one_mul]
  have hωm : (ω : ℂ_[p]) ∈ g.roots.toFinset := by
    refine Multiset.mem_toFinset.2 ((mem_roots hgm.ne_zero).2 ?_)
    have : (ω : ℂ_[p]) ^ p ^ 2 = (ω : ℂ_[p]) := by
      have h2 := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) hωq
      rw [map_pow] at h2
      exact h2
    simp [hg, this]
  obtain ⟨x, hx, hxu⟩ := Finset.mem_image.1 (heq ▸ hωm)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hu0 : u 0 = 0 := by
      show (((0 : Fl p).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = 0
      rw [show (0 : Fl p).untilt = 0 from Perfection.teichmuller_zero]; simp
    have hω0 : ω ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hω; exact zero_ne_one hω
    have : ‖(ω : ℂ_[p])‖ = 0 := by rw [← hxu, hu0, norm_zero]
    rw [PadicComplex.norm_extends, norm_eq_zero] at this
    exact hω0 this
  refine ⟨x, mul_right_cancel₀ hx0 ?_, hxu⟩
  rw [← pow_succ, Nat.sub_add_cancel hq.le, hS x hx, one_mul]

theorem idem_fixed (E : PadicCoeffField p) (g : Γ p) (z : OE E) (hz : IsPrimitiveRoot (z : PadicAlgCl p) (p ^ 2 - 1))
    (hgz : g (z : PadicAlgCl p) = z) (e₀ e₁ : AinfWithCoefficients p (OE E)) (idem : e₀ * e₀ = e₀) (sum : e₀ + e₁ = 1)
    (phi : (mφ p (OE E)).R e₀ = e₁)
    (s0 : ∀ (ζ : Fl p), ζ ^ (p ^ 2 - 1) = 1 →
      ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = ((z : PadicAlgCl p) : ℂ_[p]) →
      aR p (OE E) z * e₀ = iR p (OE E) (tm ζ) * e₀) :
    (mσ (OE E) g).R e₀ = e₀ := by
  obtain ⟨ζ, hζ, hζz⟩ := root_lift (z : PadicAlgCl p) hz.pow_eq_one
  set η := σF g ζ with hη
  have hη1 : η ^ (p ^ 2 - 1) = 1 := by rw [hη, ← map_pow, hζ, map_one]
  have hηz : ((PreTilt.untilt η : PadicComplexIntegers₃ p) : ℂ_[p]) = ((z : PadicAlgCl p) : ℂ_[p]) := by
    rw [hη, untilt_σF]
    show σC g ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = _
    rw [hζz, σC_coe, hgz]
  set za := aR p (OE E) z
  set x := iR p (OE E) (tm η)
  set y := iR p (OE E) (tm (η ^ p))
  set φ := (mφ p (OE E)).R with hφ
  set e := (mσ (OE E) g).R e₀ with he
  have a0 : za * e₀ = x * e₀ := s0 η hη1 hηz
  have b0 : za * e = x * e := by
    have := congrArg (mσ (OE E) g).R (s0 ζ hζ hζz)
    rw [map_mul, map_mul, Mor.morphism_map_coeff, Mor.morphism_map_ainf] at this
    have e' : (mσ (OE E) g).f (tm ζ) = tm η := by simp [mσ, σA, hη, WittVector.map_teichmuller]
    rw [e'] at this
    exact this
  have fx : φ x = y := by
    show φ (iR p (OE E) (tm η)) = _
    rw [hφ, Mor.morphism_map_ainf]
    exact congrArg _ (frobenius_teichmuller_ainf η)
  have fz : φ za = za := by rw [hφ, Mor.morphism_map_coeff]; rfl
  have a1 : za * e₁ = y * e₁ := by
    have := congrArg φ a0
    rwa [map_mul, map_mul, fx, fz, phi] at this
  have esum : e + φ e = 1 := by
    rw [hφ, he, ← σR_φR, phi, ← map_add, sum, map_one]
  have b1 : za * φ e = y * φ e := by
    have := congrArg φ b0
    rwa [map_mul, map_mul, fx, fz] at this
  have hxy : IsUnit (x - y) := by
    rw [show x - y = iR p (OE E) (tm η - tm (η ^ p)) from (map_sub _ _ _).symm]
    refine IsUnit.map _ ((ai (p := p)).unit _ |>.2 ?_)
    have hc : (tm η - tm (η ^ p)).coeff 0 = η - η ^ p := by
      show c0 (tm η - tm (η ^ p)) = _
      rw [map_sub, coeffZero_teichmuller, coeffZero_teichmuller]
    rw [hc]
    set d := η - η ^ p
    have hq := one_lt_sq (p := p)
    have hη2 : η ^ p ^ 2 = η := by rw [← Nat.sub_add_cancel hq.le, pow_succ, hη1, one_mul]
    have hd : d ^ p ^ 2 = d := by
      rw [sub_pow_char_pow, hη2, ← pow_mul, mul_comm, pow_mul, hη2]
    have d0 : d ≠ 0 := fun h => prim_ne hz (by
      have h' : η * η ^ (p - 1) = η * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos, ← sub_eq_zero.1 h]
      have η0 : η ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega)] at hη1; exact zero_ne_one hη1
      have h1 := mul_left_cancel₀ η0 h'
      have := congrArg (fun v : Fl p => ((PreTilt.untilt v : PadicComplexIntegers₃ p) : ℂ_[p])) h1
      simp only [map_pow, map_one, SubmonoidClass.coe_pow, OneMemClass.coe_one, hηz] at this
      refine (algebraMap (PadicAlgCl p) ℂ_[p]).injective ?_
      rw [map_pow, map_one]
      exact this)
    refine IsUnit.of_mul_eq_one (d ^ (p ^ 2 - 2)) (mul_right_cancel₀ d0 ?_)
    rw [one_mul, ← pow_succ', ← pow_succ, show p ^ 2 - 2 + 1 + 1 = p ^ 2 by omega, hd]
  have k1 : e₀ * φ e = 0 := hxy.mul_left_cancel (by linear_combination e₀ * b1 - φ e * a0)
  have k2 : e₁ * e = 0 := hxy.mul_left_cancel (by linear_combination e * a1 - e₁ * b0)
  linear_combination k2 - k1 + e₀ * esum - e * sum

theorem charpoly_scale {N : ℕ} (A : Matrix (Fin N) (Fin N) (PadicAlgCl p)) (b : Fin N → PadicAlgCl p)
    (c : PadicAlgCl p) (hc : c ≠ 0)
    (h : A.charpoly = X ^ N - ∑ i : Fin N, C (b i) * X ^ (N - (i.val + 1))) :
    (c • A).charpoly = X ^ N - ∑ i : Fin N, C (c ^ (i.val + 1) * b i) * X ^ (N - (i.val + 1)) := by
  refine Polynomial.funext fun x => ?_
  have h2 := congrArg (Polynomial.eval (c⁻¹ * x)) h
  rw [Matrix.eval_charpoly] at h2
  rw [Matrix.eval_charpoly,
    show Matrix.scalar (Fin N) x - c • A = c • (Matrix.scalar (Fin N) (c⁻¹ * x) - A) by
      rw [smul_sub]; congr 1; ext i j
      by_cases hij : i = j <;> simp [hij, hc],
    Matrix.det_smul, h2]
  simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, Fintype.card_fin, mul_sub, Finset.mul_sum]
  congr 1
  · rw [← mul_pow, mul_inv_cancel_left₀ hc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt i.isLt)
    rw [show N - (i.val + 1) = r by omega, show c ^ N = c ^ (i.val + 1) * c ^ r by rw [← pow_add]; congr 1,
      mul_pow]
    rw [inv_pow, mul_assoc, mul_assoc, ← mul_assoc (b i)]
    field_simp

theorem inv_fixed {R : Type} [CommRing R] {N : ℕ} (σ : R →+* R) (M : Matrix (Fin N) (Fin N) R)
    (h : M.map σ = M) : M⁻¹.map σ = M⁻¹ := by
  have hd : σ M.det = M.det := by rw [RingHom.map_det, RingHom.mapMatrix_apply, h]
  have hi : σ (Ring.inverse M.det) = Ring.inverse M.det := by
    by_cases hu : IsUnit M.det
    · refine hu.mul_left_cancel ?_
      nth_rewrite 1 [← hd]
      rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
    · rw [Ring.inverse_non_unit _ hu, map_zero]
  have ha : M.adjugate.map σ = M.adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, h]
  rw [Matrix.inv_def]
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hi, show σ (M.adjugate i j) = M.adjugate i j from congrFun (congrFun ha i) j]

theorem list_prod_fixed {R : Type} [CommRing R] {N : ℕ} (σ : R →+* R) (f : ℕ → Matrix (Fin N) (Fin N) R) (k : ℕ)
    (h : ∀ j, (f j).map σ = f j) : ((List.range k).map f).prod.map σ = ((List.range k).map f).prod := by
  rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun j _ => h j)

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem iota_bound (ι : BmaxPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A) (hι : ⇑ι = iota p A) (hD : T.DeRhamRingEmbedding p A) (κ b : ℕ) (x : BmaxPlusWithCoefficients p A)
    (h : IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) ^ b * x)) : IsSmallInDeRham p A κ 0 ((p : BdRPlusWithCoefficients p A) ^ (b + κ) * ι x) := by
  obtain ⟨z, hz⟩ := h
  rw [pow_zero, one_mul] at hz
  obtain ⟨ι', hI, hι'⟩ := hD.iota
  have e : ι' = ι := RingHom.coe_inj (hι'.trans hι.symm)
  subst e
  have h2 := hI.2 κ ((p : BmaxPlusWithCoefficients p A) ^ κ * ((p : BmaxPlusWithCoefficients p A) ^ b * x)) ⟨z, by rw [hz]⟩
  rwa [map_mul, map_mul, map_pow, map_pow, map_natCast, ← mul_assoc, ← pow_add, add_comm κ b] at h2

theorem gD_eval_fixed_polynomial (ι : BmaxPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A) (hι : ⇑ι = iota p A) (hD : T.DeRhamRingEmbedding p A) (g : Γ p) (u : PadicAlgCl p)
    (hu : g u = u) (q : (BmaxPlusWithCoefficients p A)[X]) (hq : q.map (mσ A g).B = q) :
    gD A g (q.eval₂ ι (jD p A (G.fD p u))) = q.eval₂ ι (jD p A (G.fD p u)) := by
  rw [Polynomial.hom_eval₂, G.jσ, G.galois_algClosureToBdRPlus, hu,
    show (gD A g).comp ι = ι.comp (mσ A g).B from RingHom.ext fun y => by
      simp only [RingHom.comp_apply, hι, hD.iota_σ],
    ← Polynomial.eval₂_map, hq]

theorem galois_frobenius_pow_comm (g : Γ p) (j : ℕ) (y : BmaxPlusWithCoefficients p A) :
    (mσ A g).B (((mφ p A).B ^ j : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A) y) = ((mφ p A).B ^ j : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A) ((mσ A g).B y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ]
    show (mσ A g).B (((mφ p A).B ^ j : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A) ((mφ p A).B y)) = _
    rw [ih, σB_φB]
    rfl

end ArtinAllFieldsProofs.FrobeniusIterateEval
