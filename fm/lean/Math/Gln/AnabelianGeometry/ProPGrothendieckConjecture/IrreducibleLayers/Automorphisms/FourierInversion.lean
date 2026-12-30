import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity

noncomputable section
namespace ProPGrothendieck.IR
open Polynomial

theorem rootsOfUnity_eq_one_of_sum_eq_card_mul {ι : Type} [Fintype ι] (N : ℕ) (hN : Odd N) (w : ι → ℂ) (hw : ∀ i, w i ^ N = 1) (k : ℤ) (hk : k ≠ 0)
    (hs : ∑ i, w i = (Fintype.card ι : ℂ) * k) (i : ι) : w i = 1 := by
  have n1 : ∀ i, ‖w i‖ = 1 := fun i => Complex.norm_eq_one_of_pow_eq_one (hw i) hN.pos.ne'
  have hr : ∑ i, (w i).re = (Fintype.card ι : ℝ) * k := by
    have := congrArg Complex.re hs
    rw [Complex.re_sum] at this
    simpa using this
  have sq : ∀ i, (w i).re ^ 2 + (w i).im ^ 2 = 1 := fun i => by
    have := Complex.sq_norm (w i)
    rw [n1, Complex.normSq_apply] at this
    nlinarith
  have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have nn : ∀ j ∈ Finset.univ, 0 ≤ 1 + (w j).re := fun j _ => by nlinarith [sq j, sq_nonneg (w j).im]
    have s0 : ∑ j, (1 + (w j).re) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg nn)
      rw [Finset.sum_add_distrib, hr]; simp; nlinarith
    have e := (Finset.sum_eq_zero_iff_of_nonneg nn).1 s0 i (Finset.mem_univ _)
    have e1 : (w i).re = -1 := by linarith
    have e2 : (w i).im = 0 := by
      have := sq i; rw [e1] at this; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e3 : w i = -1 := Complex.ext (by simpa using e1) (by simpa using e2)
    have := hw i
    rw [e3, hN.neg_one_pow] at this
    norm_num at this
  · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have nn : ∀ j ∈ Finset.univ, 0 ≤ 1 - (w j).re := fun j _ => by nlinarith [sq j, sq_nonneg (w j).im]
    have s0 : ∑ j, (1 - (w j).re) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg nn)
      rw [Finset.sum_sub_distrib, hr]; simp; nlinarith
    have e := (Finset.sum_eq_zero_iff_of_nonneg nn).1 s0 i (Finset.mem_univ _)
    have e1 : (w i).re = 1 := by linarith
    have e2 : (w i).im = 0 := by
      have := sq i; rw [e1] at this; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact Complex.ext (by simpa using e1) (by simpa using e2)

theorem monoidAlgebra_fourier_inversion {R K A : Type} [CommRing R] [Field K] [Algebra R K] [CommGroup A] [Finite A] [HasEnoughRootsOfUnity K (Monoid.exponent A)]
    [Fintype (A →* Kˣ)] (s : MonoidAlgebra R A) (b : A) :
    ∑ ψ : A →* Kˣ, MonoidAlgebra.lift R K A ((Units.coeHom K).comp ψ) s * (ψ b⁻¹ : Kˣ) = (Fintype.card (A →* Kˣ) : K) * algebraMap R K (s.coeff b) := by
  classical
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy, MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single a r =>
    have e : ∀ ψ : A →* Kˣ, MonoidAlgebra.lift R K A ((Units.coeHom K).comp ψ) (MonoidAlgebra.single a r) * (ψ b⁻¹ : Kˣ) =
        algebraMap R K r * ((Units.coeHom K).comp (MonoidHom.eval (a * b⁻¹))) ψ := fun ψ => by
      simp [Algebra.smul_def, mul_assoc]
    simp only [e, ← Finset.mul_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a = b
    · subst h; simp [mul_comm]
    · rw [sum_hom_units_eq_zero, if_neg h]
      · simp
      · obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A K (a := a * b⁻¹) (by rwa [Ne, mul_inv_eq_one])
        intro h'
        apply hψ
        have := DFunLike.congr_fun h' ψ
        exact Units.ext this

theorem hg_key (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) {ι : Type} [Fintype ι] (m b : ℕ) (hc : Fintype.card ι = p ^ b)
    (z : ι → AlgebraicClosure ℚ_[p]) (hz : ∀ i, z i ^ p ^ (m + 1) = 1) (x : ℤ_[p]) (hx : x ≠ 0)
    (hs : ∑ i, z i = (Fintype.card ι : AlgebraicClosure ℚ_[p]) * algebraMap ℚ_[p] _ x) (i : ι) : z i = 1 := by
  set N := p ^ (m + 1) with hN
  have N0 : N ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have : NeZero N := ⟨N0⟩
  have : NeZero (N : ℚ_[p]) := ⟨by exact_mod_cast N0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ_[p]) N
  choose e _ he using fun i => hζ.eq_pow_of_pow_eq_one (hz i)
  set g : ℤ[X] := ∑ i, X ^ e i with hg
  have mo := cyclotomic.monic N ℤ
  set r := g %ₘ cyclotomic N ℤ with hr
  have ev : ∀ {L : Type} [Field L] [CharZero L] [Algebra ℤ L] (t : L), IsPrimitiveRoot t N → aeval t r = ∑ i, t ^ e i := fun {L} _ _ _ t ht => by
    have : aeval t (cyclotomic N ℤ) = 0 := by
      rw [aeval_def, ← eval_map, map_cyclotomic]; exact ht.isRoot_cyclotomic (Nat.pos_of_ne_zero N0)
    rw [hr, aeval_modByMonic_eq_self_of_root this, hg]; simp
  have mp := hζ.minpoly_eq_cyclotomic_of_irreducible (K := ℚ_[p]) (ProPGrothendieck.AbsoluteGenusZero.N.s1_irr p m)
  have dv : cyclotomic N ℚ_[p] ∣ r.map (algebraMap ℤ ℚ_[p]) - C ((Fintype.card ι : ℚ_[p]) * x) := by
    rw [mp]
    refine minpoly.dvd _ _ ?_
    rw [map_sub, aeval_map_algebraMap, ev ζ hζ, aeval_C, map_mul, map_natCast, ← hs]
    simp [he]
  have z0 := eq_zero_of_dvd_of_degree_lt dv (by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine degree_map_le.trans_lt ?_
      rw [degree_cyclotomic, ← degree_cyclotomic N ℤ]
      exact degree_modByMonic_lt _ mo
    · exact degree_C_le.trans_lt (degree_cyclotomic_pos _ _ (Nat.pos_of_ne_zero N0)))
  rw [sub_eq_zero] at z0
  have k0 : ((r.coeff 0 : ℤ) : ℚ_[p]) = (Fintype.card ι : ℚ_[p]) * x := by
    have := congrArg (coeff · 0) z0
    simpa using this
  have rc : r = C (r.coeff 0) := by
    apply map_injective (algebraMap ℤ ℚ_[p]) (RingHom.injective_int _)
    rw [z0, map_C, ← k0]; simp
  have k1 : ((r.coeff 0 : ℤ) : ℤ_[p]) = (p : ℤ_[p]) ^ b * x := by
    apply Subtype.ext
    simpa [hc] using k0
  obtain ⟨k, hk⟩ := (PadicInt.pow_p_dvd_int_iff b _).1 ⟨x, k1⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [hk] at k1
    simp [hx, hp.out.ne_zero] at k1
  have hw := Complex.isPrimitiveRoot_exp N N0
  set w := Complex.exp (2 * Real.pi * Complex.I / N)
  have := rootsOfUnity_eq_one_of_sum_eq_card_mul N (hp.out.odd_of_ne_two h2).pow (fun i => w ^ e i)
    (fun i => by rw [← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow]) k hk0 (by
      rw [← ev w hw, rc, hk, hc]; simp) i
  rw [← he i]
  exact (hζ.pow_eq_one_iff_dvd _).2 ((hw.pow_eq_one_iff_dvd _).1 this)

theorem hg_holds : TorsionUnitsOfGroupRing := by
  intro p hp A _ _ s n h2 hA hs
  classical
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hA
  have : NeZero ((Monoid.exponent A : ℕ) : ℚ_[p]) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  set K := AlgebraicClosure ℚ_[p]
  have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A K
  have : Finite (A →* Kˣ) := Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  have := Fintype.ofFinite (A →* Kˣ)
  rw [Nat.card_eq_fintype_card, hb] at hc
  have s0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)] at hs
    exact zero_ne_one hs
  obtain ⟨a, ha⟩ : ∃ a, s.coeff a ≠ 0 := by
    by_contra! h
    exact s0 (by ext a; simpa using h a)
  have key := hg_key p h2 (n + b) b hc
    (fun ψ : A →* Kˣ => MonoidAlgebra.lift ℤ_[p] K A ((Units.coeHom K).comp ψ) s * (ψ a⁻¹ : Kˣ)) (fun ψ => by
      have e1 : s ^ p ^ (n + b + 1) = 1 := by rw [add_assoc, pow_add, pow_mul, hs, one_pow]
      have e2 : a⁻¹ ^ p ^ (n + b + 1) = 1 := by
        rw [show n + b + 1 = b + (n + 1) by ring, pow_add, pow_mul, ← hb, pow_card_eq_one', one_pow]
      rw [mul_pow, ← map_pow, e1, ← Units.val_pow_eq_pow_val, ← map_pow, e2]; simp)
    (s.coeff a) ha (by rw [monoidAlgebra_fourier_inversion]; rfl)
  refine ⟨a, ?_⟩
  have e : ∀ ψ : A →* Kˣ, MonoidAlgebra.lift ℤ_[p] K A ((Units.coeHom K).comp ψ) s =
      MonoidAlgebra.lift ℤ_[p] K A ((Units.coeHom K).comp ψ) (.of _ _ a) := fun ψ => by
    have := key ψ
    simp only [map_inv, Units.val_inv_eq_inv_val, mul_inv_eq_one₀ (Units.ne_zero _)] at this
    simp [this]
  ext c
  have f1 := monoidAlgebra_fourier_inversion (K := K) s c
  simp only [e] at f1
  rw [monoidAlgebra_fourier_inversion] at f1
  have f2 := mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) f1
  have inj : Function.Injective (algebraMap ℤ_[p] K) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
    exact (algebraMap ℚ_[p] K).injective.comp Subtype.val_injective
  rw [inj f2]
end ProPGrothendieck.IR
