import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.RegularFunctionSize
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.Part01

open MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
variable {p N : ℕ} [Fact p.Prime]

theorem coordinate_mem_polynomialSubring (i) : yy Φ i ∈ Pol Φ K := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem bd_mem (h : Std Φ K l) : bd Φ ∈ Pol Φ K := by
  obtain ⟨D, e, -⟩ := bd_pol h
  exact pol_range (Φ := Φ) (K := K) ▸ ⟨_, e⟩
theorem inv_mem_regularFunctions : (bd Φ)⁻¹ ∈ RegK Φ K := Subring.subset_closure (.inr (by simp))
theorem bi_mem : cst Φ (Φ.b : ℂ)⁻¹ ∈ RegK Φ K := Subring.subset_closure (.inr (.inr (.inr rfl)))
theorem a_mem : (fun τ => Φ.a τ : BaseFunction Φ) ∈ RegK Φ K := Subring.subset_closure (.inr (.inl rfl))
theorem bd_unit (h : Std Φ K l) : (⟨_, pol_le (bd_mem h)⟩ : RegK Φ K) * ⟨_, inv_mem_regularFunctions⟩ = 1 :=
  Subtype.ext (funext fun τ => mul_inv_cancel₀ (bd_ne h.fam τ))

section
variable {F : Type} [CommRing F] {R P : Subring F} {A : Subring R}
def RootCl (A : Subring F) : Prop := ∀ θ (Q : Polynomial F), (∀ i, Q.coeff i ∈ A) → Q.eval θ = 0 → IsUnit (Q.derivative.eval θ) → θ ∈ A
theorem RootCl.inv {A : Subring F} (hr : RootCl A) {u v : F} (e : u * v = 1) (hu : u ∈ A) : v ∈ A := by
  refine hr _ (Polynomial.C u * Polynomial.X - 1) (fun i => ?_) (by simp [e]) (by simpa using IsUnit.of_mul_eq_one _ e)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
  refine A.sub_mem (A.mul_mem hu ?_) ?_ <;> split_ifs <;> simp
theorem mem_map_sub (f : R) : f.1 ∈ A.map R.subtype ↔ f ∈ A :=
  ⟨fun ⟨x, hx, e⟩ => (Subtype.ext e : x = f) ▸ hx, fun hf => ⟨f, hf, rfl⟩⟩
theorem RootCl.root (hr : RootCl A) (le : P ≤ R) (hP : P ≤ A.map R.subtype) {θ u : R} (hu : IsUnit u) {C : ℕ} {B w : Polynomial P}
    (e0 : Polynomial.aeval θ.1 B = 0) (e1 : Polynomial.aeval θ.1 (w * B.derivative) = u.1 ^ C) : θ ∈ A := by
  let ι := Subring.inclusion le
  have ev : ∀ Q : Polynomial P, ((Q.map ι).eval θ).1 = Polynomial.aeval θ.1 Q := fun Q => by
    rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ Q ι R.subtype θ
  refine hr θ (B.map ι) (fun i => (mem_map_sub _).1 ?_) (Subtype.ext ((ev B).trans e0)) ?_
  · rw [Polynomial.coeff_map]; exact hP (B.coeff i).2
  · have : ((w * B.derivative).map ι).eval θ = u ^ C := Subtype.ext (by rw [ev, e1, SubmonoidClass.coe_pow])
    rw [Polynomial.map_mul, Polynomial.eval_mul, ← Polynomial.derivative_map] at this
    exact isUnit_of_mul_isUnit_right (by rw [this]; exact hu.pow C)
end
theorem pol_ind {A : Subring (BaseFunction Φ)} (hc : ∀ c ∈ IntegersAwayFrom₂ K 1, cst Φ c ∈ A) (hy : ∀ i, yy Φ i ∈ A) : Pol Φ K ≤ A :=
  Subring.closure_le.2 (by rintro f (⟨c, k, rfl⟩ | ⟨i, rfl⟩); exacts [hc c k, hy i])
theorem cst_pol {c} (k : c ∈ IntegersAwayFrom₂ K 1) : cst Φ c ∈ Pol Φ K := Subring.subset_closure (.inl ⟨c, k, rfl⟩)
theorem reg_le {A : Subring (BaseFunction Φ)} (hP : Pol Φ K ≤ A) (h1 : (fun τ => Φ.a τ : BaseFunction Φ) ∈ A) (h2 : (bd Φ)⁻¹ ∈ A)
    (h3 : cst Φ (Φ.b : ℂ)⁻¹ ∈ A) : RegK Φ K ≤ A :=
  Subring.closure_le.2 (by rintro f (hf | rfl | rfl | rfl); exacts [hP hf, h1, h2, h3])
theorem pow_mul_mem_regularRing (k : ℕ) : (fun τ => Φ.b ^ k * Φ.a τ : BaseFunction Φ) ∈ RegK Φ K := by
  have : (fun τ => Φ.b ^ k * Φ.a τ : BaseFunction Φ) = (Φ.b : BaseFunction Φ) ^ k * fun τ : Φ.T => Φ.a τ := funext fun τ => by simp
  rw [this]; exact mul_mem (pow_mem (natCast_mem _ _) k) a_mem
theorem a_eq (h : Φ.Fam l) (k : ℕ) : (fun τ => Φ.a τ : BaseFunction Φ) = cst Φ (Φ.b : ℂ)⁻¹ ^ k * fun τ : Φ.T => Φ.b ^ k * Φ.a τ := by
  have : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.toBase.b_dvd.2.1
  funext τ
  simp [cst, this]

theorem reg_ind (h : Std Φ K l) (A : Subring (RegK Φ K)) (hc : ∀ c hc, ⟨cst Φ c, hc⟩ ∈ A) (hy : ∀ i, ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩ ∈ A)
    (hr : RootCl A) (f) : f ∈ A := by
  have hP : Pol Φ K ≤ A.map (RegK Φ K).subtype :=
    pol_ind (fun c k => (mem_map_sub ⟨_, pol_le (cst_pol k)⟩).2 (hc c _)) fun i => (mem_map_sub ⟨_, _⟩).2 (hy i)
  have hb : cst Φ (Φ.b : ℂ)⁻¹ ∈ A.map (RegK Φ K).subtype := (mem_map_sub ⟨_, bi_mem⟩).2 (hc _ _)
  refine (mem_map_sub f).1 (reg_le hP ?_ ?_ hb f.2)
  · obtain ⟨k, C, B, w, -, e0, e1⟩ := a_root h
    rw [a_eq h.fam k]
    exact mul_mem (pow_mem hb k) ((mem_map_sub ⟨_, pow_mul_mem_regularRing k⟩).2 (hr.root pol_le hP (.of_mul_eq_one _ (bd_unit h)) e0 e1))
  · exact (mem_map_sub ⟨_, inv_mem_regularFunctions⟩).2 (hr.inv (bd_unit h) ((mem_map_sub _).1 (hP (bd_mem h))))

theorem unit_norm {S : Type} [CommRing S] (φ : S →+* ℂ_[p]) (h : ∀ f, ‖φ f‖ ≤ 1) {u : S} (hu : IsUnit u) : ‖φ u‖ = 1 := by
  obtain ⟨v, e⟩ := hu.exists_right_inv
  have := congrArg (‖φ ·‖) e
  simp only [map_mul, norm_mul, map_one, norm_one] at this
  exact le_antisymm (h u) (this ▸ mul_le_of_le_one_right (norm_nonneg _) (h v))

theorem map_regular_mem_integralSeries (h : Std Φ K l) (T : RegK Φ K →+* MvPowerSeries (Fin n) ℂ_[p]) (h0 : ∀ f, ‖constantCoeff (T f)‖ ≤ 1)
    (hc : ∀ c hc, ∃ c', T ⟨cst Φ c, hc⟩ = C c') (hy : ∀ i, ∃ c', T ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩ = C c' + X i) (f) : T f ∈ IntS p n := by
  refine reg_ind h ((IntS p n).comap T) (fun c k => ?_) (fun i => ?_) (fun θ Q hQ e u => ?_) f
  · obtain ⟨c', e⟩ := hc c k
    have := h0 ⟨_, k⟩
    rw [Subring.mem_comap, e]; exact C_mem_integralSeries (by simpa [e] using this)
  · obtain ⟨c', e⟩ := hy i
    have := h0 ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩
    rw [Subring.mem_comap, e]; exact add_mem (C_mem_integralSeries (by simpa [e] using this)) (X_mem_integralSeries₂ i)
  · refine hensel_int _ (Q.map T) (fun i => by rw [Polynomial.coeff_map]; exact hQ i) (by simp [e]) (h0 _) ?_
    rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
    exact unit_norm (constantCoeff.comp T) h0 u

namespace Tow
variable (X : Tow Φ K N)
theorem D_cst (h : Φ.Fam l) {β} (hβ : β ≠ 0) (c hc) : X.D β ⟨cst Φ c, hc⟩ = 0 := Subtype.ext (coordDeriv_const_of_ne_zero h hβ c)
def residueDiscTaylorSeries (φ : X.S →+* ℂ_[p]) (f : X.S) : MvPowerSeries (Fin n) ℂ_[p] := fun β => φ (X.D β f) / (∏ i, (β i).factorial : ℕ)
theorem coeff_residueDiscTaylorSeries (φ : X.S →+* ℂ_[p]) (f β) : coeff β (X.residueDiscTaylorSeries φ f) = φ (X.D β f) / (∏ i, (β i).factorial : ℕ) := rfl
def tay (h : Φ.Fam l) (φ : X.S →+* ℂ_[p]) : X.S →+* MvPowerSeries (Fin n) ℂ_[p] := RingHom.mk'
  { toFun := X.residueDiscTaylorSeries φ
    map_one' := by
      ext β
      rw [coeff_residueDiscTaylorSeries, coeff_one]
      split_ifs with e
      · simp [e, X.D_zero h]
      · rw [show X.D β 1 = 0 from X.D_cst h e 1 X.S.one_mem]; simp
    map_mul' := fun f f' => by
      ext β
      rw [coeff_mul, coeff_residueDiscTaylorSeries, X.D_mul h, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x hx => ?_
      have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have : ∏ i, (β i).factorial = (∏ i, (β i).choose (x.1 i)) * ((∏ i, (x.1 i).factorial) * ∏ i, (x.2 i).factorial) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← e, Finsupp.add_apply, add_comm, mul_comm (x.1 i).factorial, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
      have z : ∏ i, (β i).factorial ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _
      rw [this] at z
      rw [coeff_residueDiscTaylorSeries, coeff_residueDiscTaylorSeries, this, map_nsmul, nsmul_eq_mul, map_mul, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (left_ne_zero_of_mul z)), mul_div_mul_comm] }
  fun f f' => by ext β; simp only [MonoidHom.coe_mk, OneHom.coe_mk, coeff_residueDiscTaylorSeries, X.D_add h, map_add, add_div]
variable (h : Φ.Fam l) (φ : X.S →+* ℂ_[p])
theorem tay_coeff (f β) : coeff β (X.tay h φ f) = φ (X.D β f) / (∏ i, (β i).factorial : ℕ) := rfl
theorem tay_const (f) : constantCoeff (X.tay h φ f) = φ f := by
  rw [← coeff_zero_eq_constantCoeff_apply, tay_coeff, X.D_zero h]; simp
theorem tay_cst (c hc) : X.tay h φ ⟨cst Φ c, hc⟩ = C (φ ⟨_, hc⟩) := by
  ext β
  rw [coeff_C]
  split_ifs with e
  · rw [e, coeff_zero_eq_constantCoeff_apply, tay_const]
  · rw [tay_coeff, X.D_cst h e]; simp
theorem tay_y (i) : X.tay h φ (X.y i) = C (φ (X.y i)) + MvPowerSeries.X i := by
  ext β
  by_cases e : β = 0
  · rw [e, coeff_zero_eq_constantCoeff_apply, tay_const]; simp
  have z : ((∏ i, (β i).factorial : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
  have : X.D β (X.y i) = (∏ i, (β i).factorial : ℕ) * if β = Finsupp.single i 1 then 1 else 0 := by
    refine Subtype.ext (funext fun τ => ?_)
    change _ * coeff β (Φ.ser τ (ext Φ (yy Φ i))) = _
    rw [chartSeries_coordinate h, map_add, coeff_C, coeff_X, if_neg e]
    split_ifs <;> simp
  rw [tay_coeff, this, map_add, coeff_C, coeff_X, if_neg e, map_mul, map_natCast, mul_div_cancel_left₀ _ z]
  split_ifs <;> simp
omit h in
theorem sep_sheet (hφ : ∀ f, ‖φ f‖ ≤ 1) (hs : p ≠ 2 ∨ ‖φ ⟨_, X.le a_mem⟩‖ < 1) : ∀ σ ∈ X.G, (∀ f, ‖φ (σ f) - φ f‖ < 1) → σ = 1 := fun σ hσ e => by
  obtain ⟨F, _, ρ, k⟩ := res_hom φ hφ
  have fix (f) : ρ (σ f) = ρ f := by rw [← sub_eq_zero, ← map_sub, k, map_sub]; exact e f
  by_cases! two : 2 ∣ Φ.b ∨ (2 : F) ≠ 0
  · have : Φ.AwayFromTwo F := ⟨two⟩
    exact (X.sep F ρ).1 σ hσ fix
  refine X.free two.1 F ρ two.2 (fun f a => (k f).2 ?_) σ hσ fix
  obtain rfl : f = ⟨_, X.le a_mem⟩ := Subtype.ext a
  refine hs.resolve_left fun odd => odd ?_
  have := (k (2 : ℕ)).1 (by rw [map_natCast]; exact_mod_cast two.2)
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_lt_one_iff] at this
  exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this
omit h in
open Classical in
theorem exists_dual : ∃ (k : ℕ) (s : Finset (X.S × X.S)), ∀ σ : X.G, ∑ x ∈ s, x.1 * σ.1 x.2 = if σ = 1 then 2 ^ k else 0 := by
  let T : X.G → TensorProduct ℤ X.S X.S →ₐ[ℤ] X.S := fun σ => Algebra.TensorProduct.productMap (AlgHom.id ℤ X.S) σ.1.toRingHom.toIntAlgHom
  have e : ∀ σ x y, T σ (x ⊗ₜ y) = x * σ.1 y := fun _ _ _ => rfl
  have a : ∀ τ : X.G, ∃ (k : ℕ) (t : _), T 1 t = 2 ^ k ∧ (τ ≠ 1 → T τ t = 0) := fun τ => by
    by_cases k : τ = 1
    · exact ⟨0, 1, (map_one _).trans (pow_zero _).symm, fun n => absurd k n⟩
    obtain ⟨j, o⟩ : 2 ∈ ((RingHom.ker (T τ)).map (T 1)).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro m ⟨le, hm⟩
      by_contra two
      have : Φ.AwayFromTwo m.ResidueField := ⟨.inr fun z => two (Ideal.algebraMap_residueField_eq_zero.1 ((map_ofNat _ 2).trans z))⟩
      refine k (Subtype.ext ((X.sep _ (algebraMap _ m.ResidueField)).1 τ τ.2 fun f => ?_))
      rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
      have := le (Ideal.mem_map_of_mem (T 1) (I := RingHom.ker (T τ)) (x := τ.1 f ⊗ₜ 1 - 1 ⊗ₜ f) (by simp [e]))
      rw [show T 1 (τ.1 f ⊗ₜ 1 - 1 ⊗ₜ f) = τ.1 f * 1 - 1 * f from (T 1).toRingHom.map_sub _ _, mul_one, one_mul] at this
      exact this
    obtain ⟨t, a, b⟩ := (Ideal.mem_map_iff_of_surjective (T 1) fun x => ⟨x ⊗ₜ 1, by simp [e]⟩).1 o
    exact ⟨j, t, b, fun _ => a⟩
  choose j t t1 t0 using a
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (∏ τ, t τ)
  refine ⟨∑ τ, j τ, s, fun σ => ?_⟩
  have := congrArg (T σ) hs
  rw [map_sum, map_prod] at this
  refine this.symm.trans ?_
  split_ifs with k
  · simp only [k, t1, Finset.prod_pow_eq_pow_sum]
  · exact Finset.prod_eq_zero (Finset.mem_univ σ) (t0 σ k)
omit h in
theorem sep_res [Φ.InvertsTwo] (hφ : ∀ f, ‖φ f‖ ≤ 1) : ∀ σ ∈ X.G, (∀ f, ‖φ (σ f) - φ f‖ < 1) → σ = 1 := fun σ hσ e => by
  obtain ⟨F, _, ρ, k⟩ := res_hom φ hφ
  exact (X.sep F ρ).1 σ hσ fun f => by rw [← sub_eq_zero, ← map_sub, k, map_sub]; exact e f
omit h in
theorem tay_int (h : Std Φ K l) (hφ : ∀ f, ‖φ f‖ ≤ 1) (f) : X.tay h.fam φ f ∈ IntS p n := by
  by_cases! two : ¬2 ∣ Φ.b
  · intro β
    rw [tay_coeff, show X.D β f = (∏ i, (β i).factorial : ℕ) * ⟨_, X.coeff_mem two β f f.2⟩ from rfl, map_mul, map_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by positivity))]
    exact hφ _
  have : Φ.InvertsTwo := ⟨two⟩
  refine gal_int X.G _ (fun f => by rw [tay_const]; exact hφ f) (fun f hf => ?_) (by simpa only [tay_const] using X.sep_res φ hφ) f
  exact map_regular_mem_integralSeries h ((X.tay h.fam φ).comp (Subring.inclusion X.le)) (fun f => by rw [RingHom.comp_apply, tay_const]; exact hφ _)
    (fun c k => ⟨_, X.tay_cst h.fam φ c (X.le k)⟩) (fun i => ⟨_, X.tay_y h.fam φ i⟩) ⟨f.1, (X.fixed f).1 hf⟩
omit h in
theorem hom_uniq_of (h : Std Φ K l) (hφ : ∀ f, ‖φ f‖ ≤ 1) (free : ∀ σ ∈ X.G, (∀ f, ‖φ (σ f) - φ f‖ < 1) → σ = 1) (ψ : X.S →+* ℂ_[p]) (near : ∀ f, ‖ψ f - φ f‖ < 1)
    (hc : ∀ c hc, ψ ⟨cst Φ c, hc⟩ = φ ⟨_, hc⟩) (hy : ∀ i, ψ (X.y i) = φ (X.y i)) : ψ = φ := by
  let ι := Subring.inclusion X.le
  have := reg_ind h ((ψ.comp ι).eqLocus (φ.comp ι)) (fun c k => hc c (X.le k)) hy fun θ Q hQ e u => by
    have q : Q.map (ψ.comp ι) = Q.map (φ.comp ι) := by ext i; rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact hQ i
    refine root_uniq (Q.map (φ.comp ι)) (fun i => by rw [Polynomial.coeff_map]; exact hφ _) (hφ _) (near _) ?_ ?_ ?_
    · rw [Polynomial.eval_map_apply, e, map_zero]
    · rw [← q, Polynomial.eval_map_apply, e, map_zero]
    · rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact unit_norm (φ.comp ι) (fun f => hφ _) u
  obtain ⟨σ, hσ, e⟩ := (X.sep _ φ).2.1 ψ fun f hf => this ⟨f.1, hf⟩
  obtain rfl := free σ hσ fun f => e f ▸ near f
  exact RingHom.ext e
omit h in
theorem hom_uniq [Φ.InvertsTwo] (h : Std Φ K l) (hφ : ∀ f, ‖φ f‖ ≤ 1) (ψ : X.S →+* ℂ_[p]) (near : ∀ f, ‖ψ f - φ f‖ < 1)
    (hc : ∀ c hc, ψ ⟨cst Φ c, hc⟩ = φ ⟨_, hc⟩) (hy : ∀ i, ψ (X.y i) = φ (X.y i)) : ψ = φ :=
  X.hom_uniq_of φ h hφ (X.sep_res φ hφ) ψ near hc hy
omit h in
theorem analyticFunctions_lemma1₂ (h : Std Φ K l) (hφ : ∀ f, ‖φ f‖ ≤ 1) {u v : Fin n → ℂ_[p]} (hu : ∀ i, ‖u i‖ < 1) (hv : ∀ i, ‖v i‖ < 1) (ψ : X.S →+* ℂ_[p])
    (e : ∀ f, ψ f = evS u (X.tay h.fam φ f)) (f) : evS v (X.tay h.fam ψ f) = evS (v + u) (X.tay h.fam φ f) := by
  let A (x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) : ℂ_[p] :=
    coeff (x.1 + x.2) (X.tay h.fam φ f) * (∏ i, (x.1 i + x.2 i).choose (x.1 i) : ℕ) * ((∏ i, v i ^ x.1 i) * ∏ i, u i ^ x.2 i)
  have geo {w : Fin n → ℂ_[p]} (hw : ∀ i, ‖w i‖ < 1) : Summable fun d : Fin n →₀ ℕ => ∏ i, w i ^ d i :=
    (HasPolynomialGrowthCoeff.summable hw (polynomialGrowth_of_mem_integralSeries (F := fun _ => 1) fun _ => norm_one.le)).congr fun _ => one_mul _
  have sA : Summable A := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun x => (norm_mul _ _).trans_le
    (mul_le_of_le_one_left (norm_nonneg _) ((norm_mul _ _).trans_le (mul_le_one₀ (X.tay_int φ h hφ f _) (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ _))))) (tendsto_zero_iff_norm_tendsto_zero.1 (summable_prod_mul_of_summable (geo hv) (geo hu)).tendsto_cofinite_zero))
  have z (β : Fin n →₀ ℕ) : ((∏ i, (β i).factorial : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  trans ∑' x, A x
  · rw [sA.tsum_prod]
    refine tsum_congr fun β => ?_
    rw [tay_coeff, e, evS, ← tsum_div_const, ← tsum_mul_right]
    refine tsum_congr fun γ => ?_
    have w : ∏ i, ((β + γ) i).factorial = (∏ i, (β i + γ i).choose (β i)) * (∏ i, (γ i).factorial) * ∏ i, (β i).factorial := by
      simp only [← Finset.prod_mul_distrib, Finsupp.add_apply, add_comm (β _), Nat.add_choose_mul_factorial_mul_factorial]
    have nz := z (β + γ)
    rw [w, Nat.cast_mul, Nat.cast_mul] at nz
    have := left_ne_zero_of_mul (left_ne_zero_of_mul nz)
    simp only [A, tay_coeff, X.D_D h.fam, add_comm γ, w, Nat.cast_mul]
    field_simp
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq A]
  refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 sA).tsum_sigma.trans (tsum_congr fun δ => (Finset.tsum_subtype _ A).trans ?_)
  simp only [Pi.add_apply, fun i => (Commute.all (v i) (u i)).add_pow' (δ i)]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun x i => (x.1 i, x.2 i)) (fun t => (Finsupp.equivFunOnFinite.symm fun i => (t i).1, Finsupp.equivFunOnFinite.symm fun i => (t i).2))
    (by simp [Finsupp.ext_iff]) (by simp [Finsupp.ext_iff]) (by simp) (by simp) fun x hx => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  simp only [A, nsmul_eq_mul, Finset.prod_mul_distrib, Finsupp.add_apply, Nat.cast_prod, mul_assoc]
omit h in
theorem exists_ringHom_residueDisc_point (h : Std Φ K l) (hφ : ∀ f, ‖φ f‖ ≤ 1) (x : Fin n → ℂ_[p]) (hx : ∀ i, ‖x i - φ (X.y i)‖ < 1) :
    ∃ ψ : X.S →+* ℂ_[p], (∀ f, ψ f = X.taylorSumAt φ x f ∧ ‖ψ f - φ f‖ < 1) ∧ (∀ i, ψ (X.y i) = x i) ∧
      (∀ c hc, ψ ⟨cst Φ c, hc⟩ = φ ⟨_, hc⟩) ∧ ∀ f, ‖ψ f‖ ≤ 1 := by
  let ψ := (evHom hx).comp ((X.tay h.fam φ).codRestrict _ (X.tay_int φ h hφ))
  have e : ∀ f, ψ f = evS (fun i => x i - φ (X.y i)) (X.tay h.fam φ f) := fun _ => rfl
  have nr : ∀ f, ‖ψ f - φ f‖ < 1 := fun f => by simpa only [e, tay_const] using ev_near hx (X.tay_int φ h hφ f)
  refine ⟨ψ, fun f => ⟨rfl, nr f⟩, fun i => ?_, fun c k => ?_, fun f => ?_⟩
  · rw [e, tay_y, evalSeries_C_add_X, add_sub_cancel]
  · rw [e, tay_cst, evalSeries_C]
  · simpa using (IsUltrametricDist.norm_add_le_max (ψ f - φ f) (φ f)).trans (max_le (nr f).le (hφ f))
end Tow

theorem near_trans {a b c : ℂ_[p]} (h : ‖a - b‖ < 1) (k : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  simpa using (IsUltrametricDist.norm_add_le_max (a - b) (b - c)).trans_lt (max_lt h k)

theorem residueDisc_holds : TowerDiscProperty := by
  intro K₀ n g l _ Φ K h1 h2 h3 _ N X p _ φ hφ
  have h : Std Φ K l := ⟨h1, h2, h3⟩
  refine ⟨fun β f => X.tay_int φ h hφ f β, fun x hx => ?_⟩
  obtain ⟨ψ, a1, a2, a3, a4⟩ := X.exists_ringHom_residueDisc_point φ h hφ x hx
  refine ⟨ψ, a1, a2, fun x' hx' => ?_⟩
  funext f
  have := X.analyticFunctions_lemma1₂ φ h hφ hx hx' ψ (fun f => (a1 f).1) f
  simpa only [evS, Tow.taylorSumAt, Tow.tay_coeff, a2, Pi.add_apply, sub_add_sub_cancel] using this

end MumfordTateTateForms.LG
