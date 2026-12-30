import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.UniformizationSurjectivity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.AdelicLemmas
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianFibreSectionsOfVeryAmple
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.ProfiniteIntegerUnits
theorem val_gcd {A Γ : Type} [CommRing A] [LinearOrderedCommGroupWithZero Γ] (V : Valuation A Γ)
    (hint : ∀ z : ℤ, V (z : A) ≤ 1) {a a' r : A} {P : ℕ} {m : ℤ} (hP0 : V (P : A) ≠ 0) (hP : 0 < P)
    (h1 : V a ≤ 1) (h2 : V ((P : A) * a') ≤ 1) (haa : a * a' = 1) (hr : V r ≤ 1)
    (e : a - (m : A) = (P : A) ^ 2 * r) : V a = V ((Int.gcd m ((P : ℤ) ^ 2) : ℕ) : A) := by
  set g : ℕ := Int.gcd m ((P : ℤ) ^ 2) with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  obtain ⟨m', P', hm', hP', hco⟩ : ∃ m' P' : ℤ, m = g * m' ∧ (P : ℤ) ^ 2 = g * P' ∧ IsCoprime m' P' := by
    obtain ⟨m', P', hc, e1, e2⟩ := Int.exists_gcd_one hg0
    exact ⟨m', P', by rw [mul_comm]; exact e1, by rw [mul_comm]; exact e2, Int.isCoprime_iff_gcd_eq_one.2 hc⟩
  have vm : V (m : A) = V (g : A) * V (m' : A) := by
    rw [hm']; push_cast; rw [map_mul]
  have vP : V (P : A) ^ 2 = V (g : A) * V (P' : A) := by
    have : ((P : A)) ^ 2 = (g : A) * (P' : A) := by exact_mod_cast congrArg (Int.cast : ℤ → A) hP'
    rw [← map_pow, this, map_mul]
  have vg1 : V (g : A) ≤ 1 := by simpa using hint g
  have hva : V (P : A) ≤ V a := by
    have h3 : V (P : A) = V a * V ((P : A) * a') := by
      rw [← map_mul, mul_left_comm, haa, mul_one]
    rw [h3]; exact mul_le_of_le_one_right' h2
  have hco' : V (m' : A) = 1 ∨ V (P' : A) = 1 := by
    obtain ⟨s, t, hst⟩ := hco
    have e1 : (s : A) * m' + t * P' = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) hst
    have e2 : (1 : Γ) ≤ max (V ((s : A) * m')) (V ((t : A) * P')) := by
      have := V.map_add ((s : A) * m') (t * P')
      rwa [e1, map_one] at this
    rcases le_max_iff.1 e2 with h | h
    · rw [map_mul] at h
      exact Or.inl (le_antisymm (hint _) (h.trans (mul_le_of_le_one_left' (hint _))))
    · rw [map_mul] at h
      exact Or.inr (le_antisymm (hint _) (h.trans (mul_le_of_le_one_left' (hint _))))
  have hP1 : V (P : A) ≤ 1 := by simpa using hint P
  rcases hP1.lt_or_eq with hlt | heq
  · have hP2 : V (P : A) ^ 2 < V (P : A) := by
      rw [sq]; simpa using mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 hP0)
    have hlt2 : V ((P : A) ^ 2 * r) < V a := by
      refine lt_of_le_of_lt ?_ (hP2.trans_le hva)
      rw [map_mul, map_pow]; exact mul_le_of_le_one_right' hr
    have hm : V (m : A) = V a := by
      have : (m : A) = a - (P : A) ^ 2 * r := by rw [← e]; ring
      rw [this]; exact Valuation.map_sub_eq_of_lt_left V hlt2
    rcases hco' with h | h
    · rw [← hm, vm, h, mul_one]
    · exfalso
      rw [h, mul_one] at vP
      have : V a ≤ V (g : A) := by
        rw [← hm, vm]; exact mul_le_of_le_one_right' (hint _)
      exact absurd (vP ▸ hP2.trans_le hva) (not_lt.2 this)
  · have ha : V a = 1 := le_antisymm h1 (heq ▸ hva)
    rw [ha]
    have : (1 : Γ) = V (g : A) * V (P' : A) := by rw [← vP, heq, one_pow]
    exact (le_antisymm vg1 (this.le.trans (mul_le_of_le_one_right' (hint _)))).symm
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)
def IsAdelicIntegerLimit (a : Ad k) : Prop := ∀ N : ℕ, 0 < N → ∃ m : ℤ, ∃ r ∈ finiteIntegralAdeles k, a - (m : Ad k) = (N : Ad k) * r
theorem nat_inv_mul {N : ℕ} (h : 0 < N) : algebraMap k (Ad k) ((N : k)⁻¹) * (N : Ad k) = 1 := by
  have : (N : Ad k) = algebraMap k (Ad k) (N : k) := by simp
  rw [this, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h.ne'), map_one]
theorem natCast_mem_finR₂ (N : ℕ) : (N : Ad k) ∈ finiteIntegralAdeles k := natCast_mem _ N
theorem isAdelicIntegerLimit_of_valued_le_one {a : Ad k} (ha : a ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (h : ∀ u, Valued.v (a u) ≤ 1) : IsAdelicIntegerLimit a := fun N hN => by
  have hU : IsOpen {x : Ad k | algebraMap k (Ad k) ((N : k)⁻¹) * (x - a) ∈ finiteIntegralAdeles k} :=
    (isOpen_finiteIntegralAdeles (E := k)).preimage (by fun_prop)
  have haU : a ∈ {x : Ad k | algebraMap k (Ad k) ((N : k)⁻¹) * (x - a) ∈ finiteIntegralAdeles k} := by
    simp [zero_mem]
  obtain ⟨x, hxU, r, rfl⟩ := mem_closure_iff.1 ha _ hU haU
  set t := algebraMap k (Ad k) ((N : k)⁻¹) *
    (((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r - a) with ht
  have e : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r - a = (N : Ad k) * t := by
    rw [ht, ← mul_assoc, mul_comm (N : Ad k), nat_inv_mul hN, one_mul]
  have hr : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r ∈ finiteIntegralAdeles k := by
    have : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r = (N : Ad k) * t + a := by rw [← e]; ring
    rw [this]
    exact add_mem (mul_mem (natCast_mem_finR₂ N) hxU) h
  have hi : IsIntegral ℤ (algebraMap ℚ k r) := (algebraMap_mem_finiteIntegralAdeles_iff _).1 hr
  have hi' : IsIntegral ℤ r := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ k).injective).1 hi
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  refine ⟨m, -t, neg_mem hxU, ?_⟩
  have : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) (algebraMap ℤ ℚ m) = (m : Ad k) := by simp
  rw [this] at e
  rw [mul_neg, ← e]; ring
theorem IsAdelicIntegerLimit.neg {a : Ad k} (h : IsAdelicIntegerLimit a) : IsAdelicIntegerLimit (-a) := fun N hN => by
  obtain ⟨m, r, hr, e⟩ := h N hN
  refine ⟨-m, -r, neg_mem hr, ?_⟩
  rw [mul_neg, ← e]; push_cast; ring
theorem chi_surj : Function.Surjective b.χ := fun x => by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd : (Module.finrank ℚ k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  refine ⟨algebraMap k (Ad k) (algebraMap ℚ k (r / Module.finrank ℚ k)), ?_⟩
  rw [b.χ_rat, Algebra.trace_algebraMap]
  simp only [nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hd]
theorem chi_mul_eq_zero_of_isAdelicIntegerLimit {ε : Ad k} (hε : IsAdelicIntegerLimit ε) {a : Ad k} (ha : b.χ a = 0) : b.χ (ε * a) = 0 := by
  obtain ⟨N, hN, hNa⟩ := den_ad a
  obtain ⟨m, r, hr, e⟩ := hε N hN
  have e1 : ε * a = m • a + r * (N • a) := by
    have : ε = (m : Ad k) + (N : Ad k) * r := by rw [← e]; ring
    rw [this, zsmul_eq_mul, nsmul_eq_mul]; ring
  rw [e1, map_add, map_zsmul, ha, smul_zero, zero_add]
  exact b.χ_int _ (mul_mem hr hNa)
theorem exists_F {ε : Ad k} (hε : IsAdelicIntegerLimit ε) : ∃ F : UnitaryShimuraModels.RatModInt →+ UnitaryShimuraModels.RatModInt, ∀ a, F (b.χ a) = b.χ (ε * a) := by
  let s := Function.surjInv (chi_surj b)
  have hs : ∀ x, b.χ (s x) = x := Function.surjInv_eq _
  have h0 : ∀ a c, b.χ a = b.χ c → b.χ (ε * a) = b.χ (ε * c) := fun a c h => by
    have := chi_mul_eq_zero_of_isAdelicIntegerLimit b hε (a := a - c) (by rw [map_sub, h, sub_self])
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  refine ⟨AddMonoidHom.mk' (fun x => b.χ (ε * s x)) fun x y => ?_, fun a => h0 _ _ (hs _)⟩
  rw [← map_add, ← mul_add]
  exact h0 _ _ (by rw [map_add, hs, hs, hs])
theorem exists_u {ε ε' : Ad k} (hε : IsAdelicIntegerLimit ε) (hε' : IsAdelicIntegerLimit ε') (h : ε * ε' = 1) :
    ∃ u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt, ∀ a, b.χ (ε * a) = u (b.χ a) := by
  obtain ⟨F, hF⟩ := exists_F b hε
  obtain ⟨F', hF'⟩ := exists_F b hε'
  refine ⟨{ toFun := F, invFun := F', left_inv := fun x => ?_, right_inv := fun x => ?_, map_add' := map_add F },
    fun a => (hF a).symm⟩
  · obtain ⟨a, rfl⟩ := chi_surj b x
    rw [hF, hF', ← mul_assoc, mul_comm ε', h, one_mul]
  · obtain ⟨a, rfl⟩ := chi_surj b x
    rw [hF', hF, ← mul_assoc, h, one_mul]
def vU (u : Pl k) := (Valued.v : Valuation (Ew k u) _).comap (ev (E := k) u).toRingHom
theorem placeValuation_apply (u : Pl k) (x : Ad k) : vU u x = Valued.v (x u) := rfl
theorem split_pos (n n' : Ad k) (hn : n ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (hn' : n' ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (h : n * n' = 1) :
    ∃ (q : ℚ) (ε ε' : Ad k), 0 < q ∧ IsAdelicIntegerLimit ε ∧ IsAdelicIntegerLimit ε' ∧ ε * ε' = 1 ∧ n = algebraMap k (Ad k) (q : k) * ε := by
  obtain ⟨M, hM, hMn⟩ := den_ad n
  set Mi : ℚ := (M : ℚ)⁻¹ with hMi
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  set a : Ad k := algebraMap k (Ad k) ((M : ℚ) : k) * n with ha
  set a' : Ad k := algebraMap k (Ad k) (Mi : k) * n' with ha'
  have haa : a * a' = 1 := by
    have : algebraMap k (Ad k) ((M : ℚ) : k) * algebraMap k (Ad k) (Mi : k) = 1 := by
      rw [← map_mul, ← Rat.cast_mul, hMi, mul_inv_cancel₀ hM0]; simp
    calc a * a' = (algebraMap k (Ad k) ((M : ℚ) : k) * algebraMap k (Ad k) (Mi : k)) * (n * n') := by
          rw [ha, ha']; ring
      _ = 1 := by rw [this, h, one_mul]
  have haQ : a ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k := mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) hn
  have haQ' : a' ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k := mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) hn'
  have hai : a ∈ finiteIntegralAdeles k := by
    have : a = M • n := by rw [ha, nsmul_eq_mul]; simp
    rw [this]; exact hMn
  obtain ⟨P, hP, hPa⟩ := den_ad a'
  obtain ⟨m, r, hr, e⟩ := isAdelicIntegerLimit_of_valued_le_one haQ hai (P ^ 2) (by positivity)
  set g : ℕ := Int.gcd m ((P : ℤ) ^ 2) with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  have hg0' : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hg0.ne'
  have key : ∀ u : Pl k, vU u a = vU u (g : Ad k) := fun u =>
    val_gcd (vU u) (fun z => intCast_mem (finiteIntegralAdeles k) z u) (r := r) (a' := a') (P := P) (m := m)
      (by
        have e0 : (P : Ad k) u = (P : Ew k u) := map_natCast (ev (E := k) u) P
        rw [placeValuation_apply, Valuation.ne_zero_iff, e0]
        have : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
        exact Nat.cast_ne_zero.2 hP.ne') hP (hai u) (by rw [← nsmul_eq_mul]; exact hPa u) haa (hr u)
      (by rw [e]; push_cast; ring)
  have hgc : (g : Ad k) = algebraMap k (Ad k) ((g : ℚ) : k) := by simp
  have hgg : algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) * algebraMap k (Ad k) ((g : ℚ) : k) = 1 := by
    rw [← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hg0']; simp
  set ε : Ad k := algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) * a with hε
  set ε' : Ad k := algebraMap k (Ad k) ((g : ℚ) : k) * a' with hε'
  have h1 : ε * ε' = 1 := by
    calc ε * ε' = (algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) * algebraMap k (Ad k) ((g : ℚ) : k)) * (a * a') := by
          rw [hε, hε']; ring
      _ = 1 := by rw [hgg, haa, one_mul]
  have v1 : ∀ u : Pl k, vU u ε = 1 := fun u => by
    rw [hε, map_mul, key, hgc, ← map_mul, hgg, map_one]
  have v2 : ∀ u : Pl k, vU u ε' = 1 := fun u => by
    have := congrArg (vU u) h1
    rwa [map_mul, v1, one_mul, map_one] at this
  refine ⟨g * Mi, ε, ε', by positivity, isAdelicIntegerLimit_of_valued_le_one (mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) haQ) fun u => (v1 u).le,
    isAdelicIntegerLimit_of_valued_le_one (mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) haQ') fun u => (v2 u).le, h1, ?_⟩
  have e1 : algebraMap k (Ad k) (((g * Mi : ℚ)) : k) * algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) *
      algebraMap k (Ad k) ((M : ℚ) : k) = 1 := by
    rw [← map_mul, ← map_mul, ← Rat.cast_mul, ← Rat.cast_mul]
    have : (g : ℚ) * Mi * (g : ℚ)⁻¹ * (M : ℚ) = 1 := by rw [hMi]; field_simp
    rw [this]; simp
  calc n = (algebraMap k (Ad k) (((g * Mi : ℚ)) : k) * algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) *
        algebraMap k (Ad k) ((M : ℚ) : k)) * n := by rw [e1, one_mul]
    _ = _ := by rw [hε, ha]; ring
theorem split (n n' : Ad k) (hn : n ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (hn' : n' ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (h : n * n' = 1) {e : ℝ} (he : e ≠ 0) :
    ∃ (q : ℚ) (ε ε' : Ad k), 0 < q * e ∧ IsAdelicIntegerLimit ε ∧ IsAdelicIntegerLimit ε' ∧ ε * ε' = 1 ∧ n = algebraMap k (Ad k) (q : k) * ε := by
  obtain ⟨q, ε, ε', hq, h1, h2, h3, h4⟩ := split_pos n n' hn hn' h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases he.lt_or_gt with c | c
  · refine ⟨-q, -ε, -ε', ?_, h1.neg, h2.neg, by rw [neg_mul_neg, h3], ?_⟩
    · push_cast; nlinarith
    · rw [h4]; push_cast; simp
  · exact ⟨q, ε, ε', by positivity, h1, h2, h3, h4⟩
end UnitaryShimuraModels.ProfiniteIntegerUnits
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.ProfiniteIntegerUnits
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)
theorem dag_inv_mul_inv_eq_tmul {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {β : B} {n n' : Ad k} (h : n * n' = 1)
    (hs : dag B (adc C) x.val * (1 ⊗ₜ[k] β) * x.val = n ⊗ₜ[k] (1 : B)) :
    dag B (adc C) (x⁻¹).val * (x⁻¹).val = n' ⊗ₜ[k] β := by
  set dX := dag B (adc C) (x⁻¹).val with hdX
  have d1 : dX * dag B (adc C) x.val = 1 := by rw [hdX, ← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have hT : (1 : Ad k) ⊗ₜ[k] β = dX * (n ⊗ₜ[k] (1 : B)) * (x⁻¹).val := by
    rw [← hs]
    calc _ = (dX * dag B (adc C) x.val) * (1 ⊗ₜ[k] β) * (x.val * (x⁻¹).val) := by
          rw [d1, Units.mul_inv, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have h12 : (n' ⊗ₜ[k] (1 : B)) * (n ⊗ₜ[k] (1 : B)) = (1 : Ad k ⊗[k] B) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm n', h, mul_one, Algebra.TensorProduct.one_def]
  calc dX * (x⁻¹).val = dX * ((n' ⊗ₜ[k] (1 : B)) * (n ⊗ₜ[k] (1 : B))) * (x⁻¹).val := by rw [h12, mul_one]
    _ = (n' ⊗ₜ[k] (1 : B)) * (dX * (n ⊗ₜ[k] (1 : B)) * (x⁻¹).val) := by
        rw [← mul_assoc dX, ← UnitarySimilitudeShimura.cen n' dX]; simp only [mul_assoc]
    _ = n' ⊗ₜ[k] β := by rw [← hT, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
theorem form_mul {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {β : B} {n n' : Ad k} (h : n * n' = 1)
    (hs : dag B (adc C) x.val * (1 ⊗ₜ[k] β) * x.val = n ⊗ₜ[k] (1 : B)) (y y' : B) :
    dag B (adc C) ((x⁻¹).val * (1 ⊗ₜ[k] y)) * ((x⁻¹).val * (1 ⊗ₜ[k] y')) =
      n' • ((1 : Ad k) ⊗ₜ[k] (star y * β * y')) := by
  have e : dag B (adc C) ((1 : Ad k) ⊗ₜ[k] y) = 1 ⊗ₜ[k] star y := by
    rw [dagger_tmul₂]; congr 1; exact map_one (C.c)
  rw [adjointInvolution_mul, e]
  calc _ = (1 ⊗ₜ[k] star y) * (dag B (adc C) (x⁻¹).val * (x⁻¹).val) * (1 ⊗ₜ[k] y') := by
        simp only [mul_assoc]
    _ = _ := by
        rw [dag_inv_mul_inv_eq_tmul h hs, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          TensorProduct.smul_tmul', smul_eq_mul, one_mul, mul_one]
theorem rat_mul_ratTrace (ξ : k) (w : B) (q : ℚ) :
    q * trQ k (algebraMap k B ξ * w) = Algebra.trace ℚ k ((q : k) * (ξ * LinearMap.trace k B (LinearMap.mulLeft k w))) := by
  have e : LinearMap.mulLeft k (algebraMap k B ξ * w) = ξ • LinearMap.mulLeft k w :=
    LinearMap.ext fun z => by simp [Algebra.smul_def]
  have e2 : (q : k) * (ξ * LinearMap.trace k B (LinearMap.mulLeft k w)) =
      q • (ξ * LinearMap.trace k B (LinearMap.mulLeft k w)) := by rw [Rat.smul_def]
  rw [trQ, e, map_smul, smul_eq_mul, e2, map_smul, smul_eq_mul]
theorem form_gen (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (β : B) (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) (hs : UnitarySimilitudeShimura.Sim C β x ν) {e : ℝ} (he : e ≠ 0) :
    ∃ (q : ℚ) (u : RatModInt ≃+ RatModInt), 0 < q * e ∧ ∀ y y' : B,
      D.ψ (b.eV.symm ((x⁻¹).val * (1 ⊗ₜ[k] y))) (b.eV.symm ((x⁻¹).val * (1 ⊗ₜ[k] y'))) =
        u ((q * trQ k (algebraMap k B b.ξ * (star y * β * y')) : ℚ) : RatModInt) := by
  set n : Ad k := ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hn
  set n' : Ad k := (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hn'
  have h : n * n' = 1 := by
    rw [hn, hn', ← Subring.coe_mul, Units.mul_inv]; rfl
  obtain ⟨q, ε, ε', hq, h1, h2, h3, h4⟩ := split n' n (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k)).2 (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2
    (by rw [mul_comm]; exact h) he
  obtain ⟨u, hu⟩ := exists_u b h1 h2 h3
  refine ⟨q, u, hq, fun y y' => ?_⟩
  rw [b.ψ_eq, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, form_mul h hs, Un.Bd.adelicTrace_smul, Un.Bd.adelicTrace_one_tmul,
    rat_mul_ratTrace, ← b.χ_rat, ← hu]
  congr 1
  rw [h4, map_mul, map_mul]
  ring
end UnitaryShimuraModels.ProfiniteIntegerUnits
namespace UnitaryShimuraModels
theorem formScaledByRational_holds₂ : FormScaledByRational := fun c τ e he => by
  obtain ⟨ν, hν⟩ := τ.sim
  exact ProfiniteIntegerUnits.form_gen c.b τ.x τ.β ν hν he
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate MonoidalCategory
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace UniformisationSurjectivity
variable {c : UnitaryAlgebraSetting} {τ : c.Tri} (C : Cx τ)
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem exists_differential_kottwitzCondition (un0 : DifferentialInducesHom) {i : c.D.O →+* End X} (hi : ∀ b, Un.Ind h h (C.T b) (End.h (i b)))
    (d : X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)) (hl : IsLieDifferentialOfUniformization d C.Γ e ℓ) :
    ∃ Dv : c.D.O →+* Module.End ℂ d.V, (∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b)) ∧
      (∀ b v, ℓ (Dv b v) = C.T b (ℓ v)) ∧ KottwitzCondition₂ c.D (sC c.k c.I.φ) X i := by
  let Dv : c.D.O →+* Module.End ℂ d.V := RingHom.mk'
    { toFun := fun b => ℓ.symm.toLinearMap ∘ₗ (C.T b) ∘ₗ ℓ.toLinearMap
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun a b => LinearMap.ext fun v => by simp }
    fun a b => LinearMap.ext fun v => by simp
  have hv : ∀ b v, ℓ (Dv b v) = C.T b (ℓ v) := fun b v => by
    change ℓ (ℓ.symm _) = _
    simp
  have hD : ∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b) := fun b => by
    obtain ⟨D, hD, -⟩ := lieD_holds ℂ c.D.g c.D.g X X d d (End.h (i b))
    have ind := Un.ind_of h h un0 hl hl hD
    have e1 := Un.Ind.uniq ind (hi b)
    have e2 : D = Dv b := LinearMap.ext fun v => by
      apply ℓ.injective
      rw [hv, ← e1]
      simp
    rwa [← e2]
  refine ⟨Dv, hD, hv, d, Dv, hD, fun z v hz => ?_, fun 𝔭 => ?_⟩
  · have h1 : ℓ v ∈ LinearMap.range C.κ := by
      rw [← C.ker, ← hv, hz, map_smul]
    apply ℓ.injective
    rw [hv, C.cen z _ h1, map_smul]
  · set K := Dv (c.D.a : c.D.O) - sC c.k c.I.φ (c.D.τ c.D.a) • (1 : Module.End ℂ d.V) with hK
    have hm : Submodule.map ℓ.toLinearMap (LinearMap.ker K) = LinearMap.range C.κ := by
      ext z
      rw [← C.ker]
      constructor
      · rintro ⟨v, hv', rfl⟩
        have : Dv (c.D.a : c.D.O) v = sC c.k c.I.φ (c.D.τ c.D.a) • v := by
          have := LinearMap.mem_ker.1 hv'
          simpa [hK, sub_eq_zero] using this
        change C.T _ (ℓ v) = _ • ℓ v
        rw [← hv, this, map_smul]
      · intro hz
        refine ⟨ℓ.symm z, ?_, by simp⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hK]
        apply ℓ.injective
        simp [hv, hz]
    rw [Module.rankAtStalk_eq_finrank_of_free]
    have h1 := LinearEquiv.finrank_map_eq ℓ (LinearMap.ker K)
    rw [← h1]
    change Module.finrank ℂ (Submodule.map ℓ.toLinearMap (LinearMap.ker K)) = _
    rw [hm, LinearMap.finrank_range_of_inj C.κinj, Module.finrank_fin_fun]
end UniformisationSurjectivity
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate MonoidalCategory
open Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace UniformisationSurjectivity
section
variable {g : ℕ} {X : AbS ℂ g}
theorem sc_symm {M M' : X.A.Modules} (h : Inv M) (h' : Inv M') (e : SameCl X M M') : SameCl X M' M :=
  ((clCalc_of_bcEx bcEx_holds ℂ g g X X).1.symm (x := ⟨M, h⟩) (y := ⟨M', h'⟩) e)
theorem sc_trans {M M' M'' : X.A.Modules} (h : Inv M) (h' : Inv M') (h'' : Inv M'') (e : SameCl X M M')
    (e' : SameCl X M' M'') : SameCl X M M'' :=
  ((clCalc_of_bcEx bcEx_holds ℂ g g X X).1.trans (x := ⟨M, h⟩) (y := ⟨M', h'⟩) (z := ⟨M'', h''⟩) e e')
theorem sameCl_tensorPower_one {M : X.A.Modules} (h : Inv M) : SameCl X (tp M 1) M :=
  (clCalc_of_bcEx bcEx_holds ℂ g g X X).2.1 _ _ (RosatiCalculusLemmas.inv_tensorPower h 1) h (RosatiCalculusLemmas.loc_of_iso _ (λ_ M))
end
end UniformisationSurjectivity
theorem uniformisationSurjective_holds₃ (un0 : DifferentialInducesHom) : UniformisationSurjective₃ := by
  intro c τ
  obtain ⟨C⟩ := UniformisationSurjectivity.nonempty_complexData existsCMTypeSplitting_holds₂ latticeFGAndDense_holds₂ formScaledByRational_holds₂ τ
  obtain ⟨A, f, Lg, e, m, 𝓛, hU, hm, hI, hV, hP⟩ := c.un2 c.D.g C.Γ C.E C.lat C.rf
  let X : AbS ℂ c.D.g := ⟨A, f, Lg, hU.comm, hU.ab, hU.dim⟩
  have h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e := hU
  obtain ⟨i, hi⟩ := UniformisationSurjectivity.exists_i C h
  have RT := root_holds₃ ℂ c.D.g X
  have CC := clCalc_of_bcEx bcEx_holds ℂ c.D.g c.D.g X X
  have hsg := c.hsg
  have hK𝓛 : ∀ x : X.P ℂ, m • x = 0 → MemPolarisationKernel X 𝓛 x := fun x hx => by
    rw [Lvc.mem_polarisationKernel_iff_weilPairing hI hm hx]
    intro x' hx'
    obtain ⟨a, ha, rfl⟩ := Un.tors_pt h hm hx
    obtain ⟨b, hb, rfl⟩ := Un.tors_pt h hm hx'
    have W := Un.pair_W h hP hm ha hb
    obtain ⟨n, hn⟩ := C.rf.1.int a ha b hb
    have e1 : c.sg * ((m : ℝ) • C.E) a b / (m : ℝ) = ((c.sg * n : ℝ)) := by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hn, smul_eq_mul]
      field_simp
    rw [e1] at W
    have e2 : exp (2 * Real.pi * I * ((c.sg * n : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      rcases hsg with e0 | e0
      · exact ⟨n, by rw [e0]; push_cast; ring⟩
      · exact ⟨-n, by rw [e0]; push_cast; ring⟩
    rwa [e2] at W
  obtain ⟨M₀, hM₀, hS⟩ := RT.1 𝓛 m hI hm hK𝓛
  obtain ⟨E₀, -, hP₀, -⟩ := c.un1 f Lg c.D.g C.Γ e hU M₀ hM₀
  have hE₀ : E₀ = C.E := by
    have cl : SameCl X (tp M₀ m) (tp 𝓛 1) :=
      UniformisationSurjectivity.sc_symm (RosatiCalculusLemmas.inv_tensorPower hI 1) (RosatiCalculusLemmas.inv_tensorPower hM₀ m)
        (UniformisationSurjectivity.sc_trans (RosatiCalculusLemmas.inv_tensorPower hI 1) hI (RosatiCalculusLemmas.inv_tensorPower hM₀ m) (UniformisationSurjectivity.sameCl_tensorPower_one hI) hS)
    have key := Un.form_of_cl h hsg hI hM₀ hP hP₀ one_pos hm cl
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    refine LinearMap.ext₂ fun z w => ?_
    have e1 := key z w
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at e1
    simp only [Nat.cast_one, one_mul] at e1
    exact mul_left_cancel₀ this e1
  subst hE₀
  have hRos₀ : Ros X i M₀ := rosatiOfAdjointForm_holds c.D.g X C.Γ e h c.sg M₀ _ c.D.O i (fun b => C.T b) hsg hM₀ hP₀ hi C.FormAdjoint
  obtain ⟨μ₀, -⟩ := UniformisationSurjectivity.exists_mark C h i hi hP₀
  have hKeq₀ : KEq X M₀ 1 := by
    obtain ⟨ζ, ζi, hw⟩ := μ₀.weil
    exact RT.2.1 M₀ 1 hM₀ one_pos (LevelGroupActionPolarization.pairingPolarisationKernel_holds _ c.D ℂ X M₀ μ₀.η 1 ζ one_pos hM₀ μ₀.ker μ₀.surj ζi hw)
  have RC := rosatiCalculus_of_clCalc (clCalc_of_bcEx bcEx_holds) ℂ c.D.g X c.D.O i
  obtain ⟨M, hM, hSM, hN⟩ := (RC.2.2.2.2 (c.D.a : c.D.O) c.D.t₀ c.D.a.2 c.D.odd c.D.a_tr).2.2 M₀ hM₀ hRos₀
  have hRos : Ros X i M := RC.1 M₀ M hM₀ hM hSM hRos₀
  have hKeq : KEq X M 1 := fun T _ _ x => by
    rw [← hKeq₀ T x]
    exact (CC.2.2.2.2.2.2.1 M₀ M hM₀ hM hSM T x).symm
  have hPM : UnitarySimilitudeShimura.HasWeilPairingOfForm c.sg X.f X.L C.Γ e M C.E := fun n hn a ha b hb => by
    have W := Un.pair_W h hP₀ hn ha hb
    have W' := LevelGroupActionPolarization.pairCl_holds ℂ c.D.g X M₀ M n _ _ _ hM₀ hM hSM hn (Un.pt_tors h hn ha) (Un.pt_tors h hn hb) W
    rw [Un.pt_eq, Un.pt_eq] at W'
    exact W'
  have hS' : SameCl X 𝓛 (tp M m) :=
    UniformisationSurjectivity.sc_trans hI (RosatiCalculusLemmas.inv_tensorPower hM₀ m) (RosatiCalculusLemmas.inv_tensorPower hM m) hS ((CC.2.2.2.1 M₀ M m hM₀ hM hm).2 hSM)
  have hK𝓛e : KEq X 𝓛 m := fun T _ _ x => by
    rw [CC.2.2.2.2.2.2.1 𝓛 (tp M₀ m) hI (RosatiCalculusLemmas.inv_tensorPower hM₀ m) hS T x,
      CC.2.2.2.2.2.2.2.1 M₀ m hM₀ T x, hKeq₀ T, one_smul]
  have hPos : Pos X M := (RT.2.2 𝓛 M m m hI hM hm hm hK𝓛e hS').1 fun k _ _ sk =>
    GoodReductionJacobian.AbelianSchemePropertyBundle.geomFibreH0Finrank_pos_of_closedImmersionBySections X.f X.bundle 𝓛 hI hV k sk
  obtain ⟨μ, hμ⟩ := UniformisationSurjectivity.exists_mark C h i hi hPM
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds ℂ c.D.g X
  obtain ⟨ℓ, hl⟩ := un0.1 c.D.g X d C.Γ e h
  obtain ⟨Dv, hD, hv, hK⟩ := UniformisationSurjectivity.exists_differential_kottwitzCondition C h un0 hi d ℓ hl
  refine ⟨{ X := X, i := i, L := M, inv := hM, ker := hKeq, nrm := hN, ros := hRos, pos := hPos, kott := hK, μ := μ },
    C.Γ, e, d, ℓ, Dv (c.D.a : c.D.O), C.j, C.E, C.q, C.κ, h, hl, hD _, C.mem, C.all, fun y => ?_, C.rf, hPM, C.FormEqTrace,
    C.κinj, fun y => ?_⟩
  · have := hμ y
    change (μ.η (UniformisationSurjectivity.th τ y)).1 = _
    rw [this, Un.pt_val]
  · rw [hv, LinearEquiv.apply_symm_apply]
    exact C.κeq y
end UnitaryShimuraModels
end
end
