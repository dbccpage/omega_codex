import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical

theorem exists_involution_of_index_two {G : Type} [Group G] (A H : Subgroup G) (hA : A.index = 2) (h : ∀ g ∈ H, g ∈ A → g = 1) :
    ∃ a, a * a = 1 ∧ ∀ g ∈ H, g = 1 ∨ g = a := by
  by_cases e : ∀ g ∈ H, g = 1
  · exact ⟨1, mul_one _, fun g hg => .inl (e g hg)⟩
  push Not at e
  obtain ⟨a, ha, a1⟩ := e
  have na : a ∉ A := fun x => a1 (h a ha x)
  have k : ∀ g ∈ H, g ≠ 1 → g * a = 1 := fun g hg g1 => h _ (H.mul_mem hg ha)
    ((Subgroup.mul_mem_iff_of_index_two hA).2 (iff_of_false (fun x => g1 (h g hg x)) na))
  refine ⟨a, k a ha a1, fun g hg => or_iff_not_imp_left.2 fun g1 => ?_⟩
  exact mul_right_cancel ((k g hg g1).trans (k a ha a1).symm)

theorem card_le_two_of_forall_eq_one_or_eq {G : Type} [Group G] (H : Subgroup G) (a : G) (h : ∀ g ∈ H, g = 1 ∨ g = a) : Nat.card H ≤ 2 := by
  have : (H : Set G).ncard ≤ ({1, a} : Set G).ncard := Set.ncard_le_ncard (fun g hg => h g hg) (Set.toFinite _)
  exact this.trans ((Set.ncard_insert_le _ _).trans (by simp))

theorem mem_zpowers_mul_or_mul_self_eq_one {G : Type} [Group G] (H K : Subgroup G) (a b : G) (ha : a * a = 1) (hb : b * b = 1) (h : ∀ g ∈ H, g = 1 ∨ g = a)
    (k : ∀ g ∈ K, g = 1 ∨ g = b) (t : H ⊔ K = ⊤) (g : G) : g ∈ Subgroup.zpowers (a * b) ∨ g * g = 1 := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have c : ∀ h ∈ Subgroup.zpowers (a * b), a * h * a = h⁻¹ := by
    rintro _ ⟨j, rfl⟩
    have : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by rw [← mul_assoc, ha, one_mul, mul_inv_rev, ib]
    show a * (a * b) ^ j * a = ((a * b) ^ j)⁻¹
    rw [← inv_zpow, ← this, conj_zpow, ia]
  have c' : ∀ h ∈ Subgroup.zpowers (a * b), a * h * a ∈ Subgroup.zpowers (a * b) := fun h x => c h x ▸ inv_mem x
  have aa : ∀ u, a * (a * u) = u := fun u => by rw [← mul_assoc, ha, one_mul]
  let S : Subgroup G :=
    { carrier := {g | g ∈ Subgroup.zpowers (a * b) ∨ g * a ∈ Subgroup.zpowers (a * b)}
      one_mem' := .inl (one_mem _)
      mul_mem' := by
        rintro g h (x | x) (y | y)
        · exact .inl (mul_mem x y)
        · exact .inr (by simpa only [mul_assoc] using mul_mem x y)
        · exact .inr (by simpa only [mul_assoc, aa] using mul_mem x (c' _ y))
        · exact .inl (by simpa only [mul_assoc, aa, ha, mul_one] using mul_mem x (c' _ y))
      inv_mem' := by
        rintro g (x | x)
        · exact .inl (inv_mem x)
        · exact .inr (by simpa only [mul_assoc, aa, mul_inv_rev, ia] using c' _ (inv_mem x)) }
  have hS : H ⊔ K ≤ S := sup_le (fun g hg => by
      rcases h g hg with rfl | rfl
      · exact one_mem _
      · exact .inr (ha ▸ one_mem _)) fun g hg => by
      rcases k g hg with rfl | rfl
      · exact one_mem _
      · exact .inr (by simpa only [mul_inv_rev, ia, ib] using inv_mem (Subgroup.mem_zpowers (a * g)))
  rcases hS (t ▸ Subgroup.mem_top g) with x | x
  · exact .inl x
  · refine .inr ?_
    have := c _ x
    rw [mul_assoc, mul_assoc, ha, mul_one, mul_inv_rev, ia] at this
    rw [← inv_mul_cancel g, ← mul_left_cancel this]

section
variable {k KK : Type} [Field k] [Field KK] [Algebra k KK] (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] KK)
theorem exists_algEquiv_restrict_of_preserves_fieldRange (τ : RingAut KK) (h0 : ∀ c, τ (algebraMap k KK c) = algebraMap k KK c) (h1 : τ (i M.x) = i M.x)
    (h2 : ∀ z, z ∈ i.fieldRange → τ z ∈ i.fieldRange) : ∃ γ : M.F ≃ₐ[RatFunc k] M.F, ∀ z, i (γ z) = τ (i z) := by
  have hi : Function.Injective i := i.toRingHom.injective
  choose f hf using fun z => h2 (i z) ⟨z, rfl⟩
  have hf' : ∀ z, i (f z) = τ (i z) := hf
  have hp : ∀ q : k[X], τ (i (algebraMap (RatFunc k) M.F (algebraMap k[X] _ q))) = i (algebraMap (RatFunc k) M.F (algebraMap k[X] _ q)) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply, AlgHom.commutes, h0]
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      simp only [map_mul] at h ⊢
      rw [h, RatFunc.algebraMap_X]
      exact congrArg _ h1
  let g : M.F →ₐ[RatFunc k] M.F :=
    { toFun := f
      map_one' := hi (by simp only [hf', map_one])
      map_mul' := fun a b => hi (by simp only [hf', map_mul])
      map_zero' := hi (by simp only [hf', map_zero])
      map_add' := fun a b => hi (by simp only [hf', map_add])
      commutes' := fun r => hi (by rw [hf', ← RatFunc.num_div_denom r]; simp only [map_div₀, hp]) }
  exact ⟨AlgEquiv.ofBijective g (AlgHom.bijective g), hf'⟩
end

theorem exists_level_over_line_index_two {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Y.Q) {x ι κ} (hy : LiesOverDoubleCoverInvolution T x ι κ)
    (N : OpenSubgroup Y.Q) (hn : N.toSubgroup.Normal) (hκ : ∀ d, κ d ∈ N → d ∈ N) (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK) (hi : i.fieldRange = fx k T.af N)
    (hx : i M.x = x) (hd : M.deg = N.toSubgroup.index * 2) : IsGalois (RatFunc k) M.F ∧ ∃ (φ : Y.Q →* (M.F ≃ₐ[RatFunc k] M.F)) (s : M.F ≃ₐ[RatFunc k] M.F),
      (∀ d z, i (φ d z) = T.af d (i z)) ∧ (∀ z, i (s z) = ι (i z)) ∧ φ.ker = N ∧ s ∉ φ.range ∧ φ.range.index = 2 ∧ ∀ g ∈ φ.range, g * g = 1 → g = 1 := by
  obtain ⟨x1, -, ⟨o1, o2, o3⟩, y, y1, y2⟩ := hy
  have inj : Function.Injective i := i.toRingHom.injective
  choose f hf using fun d => exists_algEquiv_restrict_of_preserves_fieldRange M i (T.af d) (T.lin.1 d) (hx ▸ (tower_mem_fixedField_top_iff T _).1 x1 d) fun z hz => by
    rw [hi, tower_mem_fixedField_iff] at hz ⊢
    intro n h
    have := congrArg (T.af d) (hz _ (hn.conj_mem' n h d))
    rwa [← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul] at this
  obtain ⟨s, hs⟩ := exists_algEquiv_restrict_of_preserves_fieldRange M i ι o1 (hx ▸ o3 _ (Finset.mem_singleton_self _)) fun z hz => by
    rw [hi, tower_mem_fixedField_iff] at hz ⊢
    intro n h
    obtain ⟨n, rfl⟩ := κ.surjective n
    rw [← o2, hz n (hκ n h)]
  let φ : Y.Q →* (M.F ≃ₐ[RatFunc k] M.F) := MonoidHom.mk' f fun a b => AlgEquiv.ext fun z => inj (by
    rw [AlgEquiv.mul_apply, hf, hf, hf, map_mul]; rfl)
  have hφ : ∀ d z, i (φ d z) = T.af d (i z) := hf
  have hk : φ.ker = N := by
    ext d
    refine ⟨fun h => ?_, fun h => AlgEquiv.ext fun z => inj ?_⟩
    · obtain ⟨n, n1, n2⟩ := ((towerGaloisCorrespondence_holds k _ T).2.1 N N.isOpen).2.2 (T.af d) fun z hz => by
        obtain ⟨z, rfl⟩ : z ∈ i.fieldRange := hi ▸ hz
        exact (hφ d z).symm.trans (by rw [MonoidHom.mem_ker.1 h]; rfl)
      exact T.inj n2 ▸ n1
    · exact (hφ d z).trans ((tower_mem_fixedField_iff T _ _).1 (hi ▸ ⟨z, rfl⟩) d h)
  have ns : s ∉ φ.range := by
    rintro ⟨d, rfl⟩
    obtain ⟨z, rfl⟩ : y ∈ i.fieldRange := hi ▸ tower_fixedField_top_le T _ y1
    exact y2 ((hs z).symm.trans ((hφ d z).trans ((tower_mem_fixedField_top_iff T _).1 y1 d)))
  have c1 : Nat.card φ.range = N.toSubgroup.index := by rw [← hk, Subgroup.index_ker]
  have c2 := φ.range.card_mul_index
  have c3 : Nat.card (M.F ≃ₐ[RatFunc k] M.F) ≤ M.deg := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have c4 : φ.range.index ≠ 1 := fun h => ns (Subgroup.index_eq_one.1 h ▸ Subgroup.mem_top s)
  have c5 : φ.range.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have c6 : 0 < Nat.card φ.range := Nat.card_pos
  have c7 : φ.range.index = 2 := by
    rw [← c2, hd, ← c1] at c3
    have := Nat.le_of_mul_le_mul_left c3 c6
    omega
  refine ⟨IsGalois.of_card_aut_eq_finrank _ _ (by rw [← c2, c7, c1, ← hd]; rfl), φ, s, hφ, hs, hk, ns, c7, fun g hg h => ?_⟩
  obtain ⟨e, he⟩ := Y.pro N
  have h1 := Subgroup.orderOf_dvd_natCard _ hg
  have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq, h])
  rw [c1, he] at h1
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left e ((Nat.coprime_primes Fact.out Nat.prime_two).2 Y.odd)) h1 h2)

def surfaceCharacterKerModPow {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (l : Y.ContinuousPadicHom) (n : ℕ) : OpenSubgroup Y.Q where
  carrier := {q | ‖(l.1 q).toAdd‖ ≤ (p : ℝ) ^ (-n : ℤ)}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    show ‖(l.1 (a * b)).toAdd‖ ≤ _
    rw [map_mul, toAdd_mul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  inv_mem' := fun {a} ha => by
    show ‖(l.1 a⁻¹).toAdd‖ ≤ _
    rwa [map_inv, toAdd_inv, norm_neg]
  isOpen' := by
    have := (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-n : ℤ)) (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))).preimage
      (continuous_toAdd.comp l.2)
    convert this using 1
    ext q
    simp

theorem mem_surfaceCharacterKerModPow_iff {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (l : Y.ContinuousPadicHom) (n : ℕ) (q) : q ∈ surfaceCharacterKerModPow l n ↔ (p : ℤ_[p]) ^ n ∣ (l.1 q).toAdd :=
  (PadicInt.norm_le_pow_iff_mem_span_pow _ n).trans Ideal.mem_span_singleton

theorem padicInt_eq_zero_of_forall_prime_pow_dvd {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) (h : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ a) : a = 0 :=
  PadicInt.ext_of_toZModPow.1 fun n => by
    rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact Ideal.mem_span_singleton.2 (h n)
end ProPGrothendieck.SurfaceActionWeightCriterion
