import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part11
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem o3_lc {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group A] (t : G →* A) (o : IsOpen (t.ker : Set G)) : IsLocallyConstant t :=
  (IsLocallyConstant.iff_isOpen_fiber_apply).2 fun x => by
    have : t ⁻¹' {t x} = (fun d => x⁻¹ * d) ⁻¹' (t.ker : Set G) := Set.ext fun d => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact eq_comm
    rw [this]; exact o.preimage (continuous_const_mul _)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {H : Subgroup X.P} {ζ : Qb p}
theorem o3_mu (z : IsPrimitiveRoot ζ p) {y : X.T.KK} (y0 : y ≠ 0) (yL : y ^ p ∈ fx (Qb p) X.T.af H) (d : H) : ∃ i : ℕ, X.T.af d y = ζ ^ i • y := by
  have : NeZero p := ⟨hp.1.ne_zero⟩
  obtain ⟨i, -, hi⟩ := (z.map_of_injective (algebraMap (Qb p) X.T.KK).injective).eq_pow_of_pow_eq_one (ξ := X.T.af d y / y) (by
    rw [div_pow, ← map_pow, (tower_mem_fixedField_iff X.T _ _).1 yL d d.2, div_self (pow_ne_zero _ y0)])
  exact ⟨i, by rw [Algebra.smul_def, map_pow, hi, div_mul_cancel₀ _ y0]⟩
theorem o3_gen (z : IsPrimitiveRoot ζ p) {g : ℕ} {a b : Fin g → H} (sf : IsProPSurfaceGroup p a b) {y : X.T.KK} (y0 : y ≠ 0) (yL : y ^ p ∈ fx (Qb p) X.T.af H)
    (ha : ∀ j, X.T.af (a j) y = y) (hb : ∀ j, X.T.af (b j) y = y) : y ∈ fx (Qb p) X.T.af H := by
  have : NeZero p := ⟨hp.1.ne_zero⟩
  let χ : H →* X.T.KK :=
    { toFun := fun d => X.T.af d y / y
      map_one' := by
        show X.T.af ((1 : H) : X.P) y / y = 1
        rw [Subgroup.coe_one, map_one]; exact div_self y0
      map_mul' := fun d e => by
        obtain ⟨i, hi⟩ := o3_mu z y0 yL e
        show X.T.af ((d * e : H) : X.P) y / y = X.T.af d y / y * (X.T.af e y / y)
        rw [Subgroup.coe_mul, af_mul_apply, hi, fieldAction_smul, Algebra.smul_def, Algebra.smul_def, mul_div_assoc, mul_div_assoc, div_self y0, mul_one, mul_comm] }
  have hχ : ∀ d, χ.toHomUnits d ∈ rootsOfUnity p X.T.KK := fun d => (mem_rootsOfUnity _ _).2 (Units.ext (by
    show (X.T.af d y / y) ^ p = 1
    rw [div_pow, ← map_pow, (tower_mem_fixedField_iff X.T _ _).1 yL d d.2, div_self (pow_ne_zero _ y0)]))
  let t : H →* rootsOfUnity p X.T.KK := χ.toHomUnits.codRestrict _ hχ
  have t1 : ∀ d, t d = 1 ↔ X.T.af d y = y := fun d => by
    rw [Subtype.ext_iff, Units.ext_iff]
    show X.T.af d y / y = 1 ↔ _
    rw [div_eq_one_iff_eq y0]
  have lt : IsLocallyConstant t := o3_lc t (by
    have : (t.ker : Set H) = Subtype.val ⁻¹' {f : X.P | X.T.af f y = y} := Set.ext fun d => t1 d
    rw [this]; exact (X.T.lin.2 y).preimage continuous_subtype_val)
  have pg : IsPGroup p (rootsOfUnity p X.T.KK) := fun w => ⟨1, by rw [pow_one]; exact Subtype.ext ((mem_rootsOfUnity _ _).1 w.2)⟩
  have e := (sf.2.2 (rootsOfUnity p X.T.KK) pg (fun _ => 1) (fun _ => 1) (by simp [rel])).unique
    ⟨lt, funext fun j => (t1 _).2 (ha j), funext fun j => (t1 _).2 (hb j)⟩ ⟨IsLocallyConstant.const 1, rfl, rfl⟩ (y₂ := 1)
  exact (tower_mem_fixedField_iff X.T _ _).2 fun d hd => (t1 ⟨d, hd⟩).1 (by rw [e]; rfl)
variable {s : X.P} (hs : s ∈ Subgroup.normalizer (H : Set X.P))
theorem o3_b2 (oH : IsOpen (H : Set X.P)) (z : IsPrimitiveRoot ζ p) {g : ℕ} {a b : Fin g → H} (sf : IsProPSurfaceGroup p a b) (u : ∀ α β, ∃! E : H → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β)
    {l : ℕ} (hl : l.Prime) (lp : l ≠ p) (sl : s ^ l ∈ H) {y : X.T.KK} (y0 : y ≠ 0) (nw : CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l (y ^ p)) :
    ∃ w ∈ HomClassModule p, (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) w = 0 ∧ ∀ d : H, X.T.af d y = ζ ^ (w d).appr 1 • y := by
  obtain ⟨⟨-, yL, -⟩, c, cL, nc⟩ := nw
  have z1 : IsPrimitiveRoot ζ (p ^ 1) := by rwa [pow_one]
  have ζ0 : ∀ n : ℕ, ζ ^ n ≠ 0 := fun n => pow_ne_zero _ (z.ne_zero hp.1.ne_zero)
  choose i hi using o3_mu z y0 yL
  obtain ⟨E, ⟨hE, ea, eb⟩, -⟩ := u (fun j => (i (a j) : ℤ_[p])) fun j => (i (b j) : ℤ_[p])
  obtain ⟨y₁, y10, k1⟩ := exists_kummer_root_of_mem_homClassModule oH z1 hE
  have fxg : ∀ d : H, E d = (i d : ℤ_[p]) → X.T.af d (y / y₁) = y / y₁ := fun d e => by
    rw [map_div₀, hi, k1, e, g2_ap z1.1 (a := i d) (by rw [sub_self]; exact dvd_zero _), Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (ζ0 _))]
  have q : y / y₁ ∈ fx (Qb p) X.T.af H := o3_gen z sf (div_ne_zero y0 y10) (by rw [div_pow]; exact div_mem yL (pow_prime_mem_fixedField_of_eigenvector z k1)) (fun j => fxg _ (congrFun ea j)) fun j => fxg _ (congrFun eb j)
  have kE : ∀ d : H, X.T.af d y = ζ ^ (E d).appr 1 • y := fun d => by
    have := (tower_mem_fixedField_iff X.T _ _).1 q d d.2
    rw [map_div₀, k1, div_eq_div_iff (smul_ne_zero (ζ0 _) y10) y10] at this
    exact mul_right_cancel₀ y10 (this.trans (by rw [mul_smul_comm, smul_mul_assoc]))
  have B0 : ∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (map_ne_zero _).2 y0
  have Bp : (∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y) ^ p = c ^ p := by rw [← nc, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ => (map_pow _ _ _).symm
  have c0 : c ≠ 0 := fun e => pow_ne_zero p B0 (by rw [Bp, e, zero_pow hp.1.ne_zero])
  have BL : ∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y ∈ fx (Qb p) X.T.af H := by
    have : NeZero p := ⟨hp.1.ne_zero⟩
    obtain ⟨n, -, hn⟩ := (z.map_of_injective (algebraMap (Qb p) X.T.KK).injective).eq_pow_of_pow_eq_one (ξ := (∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y) / c) (by rw [div_pow, Bp, div_self (pow_ne_zero _ c0)])
    rw [← div_mul_cancel₀ (∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y) c0, ← hn, ← map_pow]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) cL
  obtain ⟨w, hw, Nw, dv⟩ := exists_projection_to_norm_zero_classes hs hl lp sl hE
  refine ⟨w, hw, Nw, fun d => ?_⟩
  rw [kE d]
  congr 1
  refine (g2_ap z1.1 ?_).symm
  have := dvd_sub (g2_as (E d) 1) (dv 1 (o3_n1 hs z1 y0 kE BL) d)
  rwa [sub_sub_sub_cancel_left] at this
theorem o3_et (z : IsPrimitiveRoot ζ p) {E : H → ℤ_[p]} {y : X.T.KK} (y0 : y ≠ 0) (kr : ∀ d : H, X.T.af d y = ζ ^ (E d).appr 1 • y) (et : CurvesPositiveChar.IsUnramifiedClassAt X.v (fx (Qb p) X.T.af H) (y ^ p)) (d : H) (hd : d.1 ∈ X.TowerInertiaSet X.v) :
    (p : ℤ_[p]) ∣ E d := by
  obtain ⟨na, vc, -⟩ := X.gd
  obtain ⟨a, aL, G, -, vG, e⟩ := et ζ z
  have a0 : a ≠ 0 := fun q => pow_ne_zero p y0 (by rw [e, q, zero_pow hp.1.ne_zero, zero_mul])
  have pr := z.map_of_injective (algebraMap (Qb p) X.T.KK).injective
  have o := sub_ne_zero.2 (pr.ne_one hp.1.one_lt)
  have e' : (y / a) ^ p = 1 + (algebraMap (Qb p) X.T.KK ζ - 1) ^ p * G := by
    rw [div_pow, e, mul_div_cancel_left₀ _ (pow_ne_zero _ a0), Algebra.smul_def, map_pow, map_sub, map_one]
  have t1 := et_y na pr vG e'
  have w1 : X.v (algebraMap (Qb p) X.T.KK ζ - 1) < 1 := by rw [← map_one (algebraMap (Qb p) X.T.KK), ← map_sub, vc]; exact (g2_nz z).1
  have vt : X.v (y / a) = 1 := by simpa using na.add_eq_left_of_lt (b := 1) (a := y / a - 1) X.v.map_neg (by simpa using t1.trans_lt w1)
  by_contra nd
  have n0 : 0 < (E d).appr 1 := Nat.pos_of_ne_zero fun q => nd (by simpa [q] using g2_as (E d) 1)
  have np : (E d).appr 1 < p := by simpa using (E d).appr_lt 1
  have := hd ((y / a - 1) / (algebraMap (Qb p) X.T.KK ζ - 1)) (by rw [map_div₀]; exact div_le_one_of_le₀ t1 (X.v.nonneg _))
  have h1 : X.T.af d (y / a) = algebraMap (Qb p) X.T.KK ζ ^ (E d).appr 1 * (y / a) := by rw [map_div₀, (tower_mem_fixedField_iff X.T _ _).1 aL d d.2, kr, Algebra.smul_def, map_pow, mul_div_assoc]
  have h2 : X.T.af d (algebraMap (Qb p) X.T.KK ζ - 1) = algebraMap (Qb p) X.T.KK ζ - 1 := by rw [map_sub, map_one, X.T.lin.1]
  have el : X.T.af d ((y / a - 1) / (algebraMap (Qb p) X.T.KK ζ - 1)) - (y / a - 1) / (algebraMap (Qb p) X.T.KK ζ - 1) = (algebraMap (Qb p) X.T.KK ζ ^ (E d).appr 1 - 1) * (y / a) / (algebraMap (Qb p) X.T.KK ζ - 1) := by
    rw [map_div₀, map_sub, map_one, h1, h2]; ring
  rw [el, map_div₀, map_mul, abv_primitiveRoot_pow_sub_one_eq na pr n0 np, vt, mul_one, div_self (X.v.pos o).ne'] at this
  exact lt_irrefl _ this
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
