import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology Subgroup IntermediateField
open ProPGrothendieck.CurveTowers.R (PadicElementCondition)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_algHom_on_constants {F : Type} [Field F] [Algebra (Qb p) F] (σ : RingAut F) (h : ∀ c : ℚ_[p], σ (algebraMap (Qb p) F (algebraMap _ _ c)) = algebraMap (Qb p) F (algebraMap _ _ c)) :
    ∃ g : Qb p →ₐ[ℚ_[p]] Qb p, ∀ c, σ (algebraMap _ F c) = algebraMap _ F (g c) := by
  have hr : ∀ c : Qb p, ∃ y, algebraMap (Qb p) F y = σ (algebraMap _ _ c) := fun c => by
    let _ := ((algebraMap (Qb p) F).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
    have : IsScalarTower ℚ_[p] (Qb p) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let σ' : F ≃ₐ[ℚ_[p]] F := AlgEquiv.ofRingEquiv (f := σ) h
    have i : IsIntegral ℚ_[p] (σ' (algebraMap (Qb p) F c)) := ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).algebraMap).map σ'
    exact i.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  choose f hf using hr
  have inj := (algebraMap (Qb p) F).injective
  exact ⟨{ toFun := f
           map_one' := inj (by rw [hf, map_one, map_one])
           map_mul' := fun x y => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
           map_zero' := inj (by rw [hf, map_zero, map_zero])
           map_add' := fun x y => inj (by rw [hf, map_add, map_add, map_add, hf, hf])
           commutes' := fun c => inj (by rw [hf, h]) }, fun c => (hf c).symm⟩
theorem norm_padic_algHom_apply (g : Qb p →ₐ[ℚ_[p]] Qb p) (c : Qb p) : ‖g c‖ = ‖c‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact congrArg spectralValue (minpoly.algHom_eq g g.toRingHom.injective c)
theorem algHom_mem_of_normal_constants (g : Qb p →ₐ[ℚ_[p]] Qb p) (B : IntermediateField ℚ_[p] (Qb p)) [Normal ℚ_[p] B] {c : Qb p} (h : c ∈ B) : g c ∈ B := by
  have i : IsIntegral ℚ_[p] (g c) := (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).map g
  have s := Normal.splits (inferInstance : Normal ℚ_[p] B) (⟨c, h⟩ : B)
  rw [← minpoly.algebraMap_eq (algebraMap B (Qb p)).injective (⟨c, h⟩ : B), show algebraMap B (Qb p) ⟨c, h⟩ = c from rfl, ← minpoly.algHom_eq g g.toRingHom.injective c] at s
  obtain ⟨y, e⟩ := i.mem_range_algebraMap_of_minpoly_splits s
  exact e ▸ y.2
theorem root_of_unity_eq_one_of_norm_sub_lt {η : Qb p} {o : ℕ} (po : ¬ p ∣ o) (h : η ^ o = 1) (l : ‖η - 1‖ < 1) : η = 1 := by
  by_contra ne
  have na := PadicAlgCl.isNonarchimedean p
  have e1 : ‖η‖ ≤ 1 := by
    have := na (η - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le l.le le_rfl)
  have k1 : ∀ k : ℕ, ‖η ^ k - 1‖ < 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show η ^ (k + 1) - 1 = η * (η ^ k - 1) + (η - 1) by ring]
      exact (na _ _).trans_lt (max_lt (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) e1).trans_lt ih) l)
  have k2 : ∀ k : ℕ, ‖(∑ i ∈ Finset.range k, η ^ i) - k‖ < 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (∑ i ∈ Finset.range (k + 1), η ^ i) - ((k + 1 : ℕ) : Qb p) = ((∑ i ∈ Finset.range k, η ^ i) - k) + (η ^ k - 1) by rw [Finset.sum_range_succ]; push_cast; ring]
      exact (na _ _).trans_lt (max_lt ih (k1 k))
  have s0 : ∑ i ∈ Finset.range o, η ^ i = 0 := by
    have := geom_sum_mul η o
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 ne)
  have := k2 o
  rw [s0, zero_sub, norm_neg, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends] at this
  exact po (Padic.norm_natCast_lt_one_iff.1 this)
theorem dvd_of_pow_fixes_constant {X : Fr p} {Φ : RingAut X.T.KK} (hQ : ∀ c : ℚ_[p], Φ (algebraMap (Qb p) _ (algebraMap _ _ c)) = algebraMap (Qb p) _ (algebraMap _ _ c))
    (te : ∀ a : Qb p, PadicElementCondition a → Φ (algebraMap _ _ a) = algebraMap _ _ a) {b : Qb p} {o : ℕ} (po : ¬ p ∣ o) (tu : RotatesByRootOfOrder X Φ b o) (j : ℕ) (h : (Φ ^ j) (algebraMap _ _ b) = algebraMap _ _ b) : o ∣ j := by
  obtain ⟨g, hg⟩ := exists_algHom_on_constants Φ hQ
  obtain ⟨b', ω, e1, hω, lt⟩ := tu
  have inj := (algebraMap (Qb p) X.T.KK).injective
  have na := PadicAlgCl.isNonarchimedean p
  have o0 : o ≠ 0 := fun z => po (z ▸ dvd_zero p)
  have gb : g b = b' := inj ((hg b).symm.trans e1)
  have w1 : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) o0).1 (by rw [← norm_pow, hω.pow_eq_one, norm_one])
  have gw : g ω = ω := inj ((hg ω).symm.trans (te ω ⟨o.totient, (Nat.totient_pos.2 (Nat.pos_of_ne_zero o0)).ne', by
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1 (Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp.out).2 po)).symm
    have : p ^ o.totient = o * k + 1 := by have := Nat.one_le_pow o.totient p hp.out.pos; omega
    rw [this, pow_succ, pow_mul, hω.pow_eq_one, one_pow, one_mul]⟩))
  have b0 : b ≠ 0 := fun z => by
    rw [z, div_zero, zero_sub, norm_neg, w1] at lt
    exact lt_irrefl _ lt
  have x1 : ‖g b / b‖ = 1 := by rw [norm_div, norm_padic_algHom_apply, div_self (norm_ne_zero_iff.2 b0)]
  have it : ∀ j : ℕ, (Φ ^ j) (algebraMap _ _ b) = algebraMap _ _ (g^[j] b) ∧ ‖g^[j] b / b - ω ^ j‖ < 1 := fun j => by
    induction j with
    | zero => simp [div_self b0]
    | succ j ih =>
      refine ⟨by rw [pow_succ', RingAut.mul_apply, ih.1, hg, Function.iterate_succ_apply'], ?_⟩
      rw [Function.iterate_succ_apply', show g (g^[j] b) / b - ω ^ (j + 1) = g (g^[j] b / b - ω ^ j) * (g b / b) + ω ^ j * (g b / b - ω) by
        rw [map_sub, map_div₀, map_pow, gw]; field_simp [(map_ne_zero g).2 b0]; ring]
      refine (na _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul, x1, mul_one, norm_padic_algHom_apply]; exact ih.2
      · rw [norm_mul, norm_pow, w1, one_pow, one_mul, gb]; exact lt
  obtain ⟨i1, i2⟩ := it j
  rw [inj (i1.symm.trans h), div_self b0, ← norm_neg, neg_sub] at i2
  exact hω.dvd_of_pow_eq_one j (root_of_unity_eq_one_of_norm_sub_lt po (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) i2)
theorem fixes_pPowerRootOfUnity_of_commute_mod_kernel {X : Fr p} {U : Subgroup X.P} (s : LayerProPTower X U) {θ : RingAut X.T.KK} (h : ∀ d ∈ U, ∃ k ∈ ProPQuotientKernel p U, θ * X.T.af d = X.T.af (d * k) * θ)
    (h' : ∀ d ∈ U, ∃ k ∈ ProPQuotientKernel p U, θ⁻¹ * X.T.af d = X.T.af (d * k) * θ⁻¹) {z : Qb p} {n : ℕ} (hz : z ^ p ^ n = 1) : θ (algebraMap _ _ z) = algebraMap _ _ z := by
  obtain ⟨-, r2, -, i1, i2, -, fl, -⟩ := s.ok
  have kU : ProPQuotientKernel p U ≤ U := map_subtype_le _
  have keep : ∀ τ : RingAut X.T.KK, (∀ d ∈ U, ∃ k ∈ ProPQuotientKernel p U, τ⁻¹ * X.T.af d = X.T.af (d * k) * τ⁻¹) → ∀ a ∈ fx (Qb p) X.T.af (ProPQuotientKernel p U), τ a ∈ fx (Qb p) X.T.af (ProPQuotientKernel p U) :=
    fun τ hτ a ha => (tower_mem_fixedField_iff X.T _ _).2 fun d hd => by
      obtain ⟨k, hk, e⟩ := hτ d (kU hd)
      have e2 : X.T.af d * τ = τ * X.T.af (d * k) := by
        have := congrArg (fun x => τ * x * τ) e
        simpa [mul_assoc] using this
      rw [← RingAut.mul_apply, e2, RingAut.mul_apply, (tower_mem_fixedField_iff X.T _ _).1 ha _ (mul_mem hd hk)]
  have rg : ∀ x, x ∈ fx (Qb p) X.T.af (ProPQuotientKernel p U) → ∃ a, s.ι a = x := fun x hx => by rw [← i1] at hx; exact hx
  have gr : ∀ a, s.ι a ∈ fx (Qb p) X.T.af (ProPQuotientKernel p U) := fun a => i1 ▸ ⟨a, rfl⟩
  choose f hf using fun a => rg _ (keep θ h' _ (gr a))
  choose f' hf' using fun a => rg _ (keep θ⁻¹ (by rwa [inv_inv]) _ (gr a))
  have inj := s.ι.toRingHom.injective
  let σ : RingAut s.T.KK :=
    { toFun := f
      invFun := f'
      left_inv := fun a => inj (show s.ι _ = s.ι _ by rw [hf', hf]; exact θ.symm_apply_apply _)
      right_inv := fun a => inj (show s.ι _ = s.ι _ by rw [hf, hf']; exact θ.apply_symm_apply _)
      map_mul' := fun a c => inj (show s.ι _ = s.ι _ by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_add' := fun a c => inj (show s.ι _ = s.ι _ by rw [hf, map_add, map_add, map_add, hf, hf]) }
  have hσ : ∀ a, s.ι (σ a) = θ (s.ι a) := hf
  have cm : ∀ q, Commute σ (s.T.af q) := fun q => by
    obtain ⟨d, rfl⟩ := r2 q
    refine RingEquiv.ext fun a => inj (show s.ι _ = s.ι _ from ?_)
    obtain ⟨k, hk, e⟩ := h d d.2
    rw [RingAut.mul_apply, RingAut.mul_apply, hσ, i2, i2, hσ, ← RingAut.mul_apply, e, RingAut.mul_apply, map_mul, RingAut.mul_apply,
      (tower_mem_fixedField_iff X.T _ _).1 (keep θ h' _ (gr a)) k hk]
  have := fl σ cm (algebraMap _ _ z) n (by rw [← map_pow, hz, map_one])
  have e := hσ (algebraMap _ _ z)
  rwa [this, s.ι.commutes, eq_comm] at e
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
