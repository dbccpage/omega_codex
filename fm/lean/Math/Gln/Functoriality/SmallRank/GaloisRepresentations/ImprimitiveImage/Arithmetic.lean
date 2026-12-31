import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.ArithmeticStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.DimensionStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.FrobeniusElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.Statement
section

namespace ImprimitiveImage

universe u

theorem split_val {m n : ℕ} (hm : m.Prime) (hn : n ≠ 0) :
    ∃ n', n = m ^ padicValNat m n * n' ∧ Nat.Coprime m n' := by
  have := Fact.mk hm
  obtain ⟨n', h⟩ := pow_padicValNat_dvd (p := m) (n := n)
  refine ⟨n', h, (Nat.Prime.coprime_iff_not_dvd hm).mpr fun hd => ?_⟩
  refine pow_succ_padicValNat_not_dvd (p := m) hn ?_
  rw [pow_succ]
  conv_rhs => rw [h]
  exact mul_dvd_mul_left _ hd

theorem pow_dvd_order {H : Type*} [Group H] [Finite H] {m r b f f' : ℕ} (hm : m.Prime) (x : H)
    (hf : f = m ^ b * f') (hf' : Nat.Coprime m f') (h : m ^ (r + b) ∣ orderOf x) :
    m ^ r ∣ orderOf (x ^ f) := by
  have h1 : orderOf x ∣ f * orderOf (x ^ f) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, pow_orderOf_eq_one]
  have h2 := h.trans h1
  nth_rewrite 1 [hf] at h2
  rw [pow_add, mul_comm, mul_assoc] at h2
  exact (hf'.pow_left r).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hm.pos b) h2)

theorem residueCardOrderValuation_holds : ResidueCardOrderValuation.{u} := by
  intro G Γ _ _ _ m t p f ν ε g₀ hm ht hf hmod hp hε
  have := Fact.mk ht
  have hp0 : (p : ZMod t) ≠ 0 := fun h => hp ⟨0, by rw [h, zero_pow hm.ne_zero]⟩
  set a := padicValNat m (Nat.card Γ) with ha
  let P : (ZMod t)ˣ := Units.mk0 _ hp0
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_monoid_generator (α := (ZMod t)ˣ)
  obtain ⟨j, hj⟩ := hγ P
  have hγo : orderOf γ = t - 1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hγ, Nat.card_eq_fintype_card, ZMod.card_units]
  have hjm : Nat.Coprime m j := by
    refine (Nat.Prime.coprime_iff_not_dvd hm).mpr ?_
    rintro ⟨i, rfl⟩
    refine hp ⟨((γ ^ i : (ZMod t)ˣ) : ZMod t), ?_⟩
    have := congrArg Units.val hj
    simp only [P, Units.val_mk0] at this
    rw [← this, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
  have h1 : m ^ (a + 1 + padicValNat m f) ∣ orderOf P := by
    rw [← hj]
    refine pow_dvd_order (b := 0) hm γ (by simp) hjm ?_
    rw [hγo]
    exact (Nat.modEq_iff_dvd' ht.one_le).mp hmod.symm
  obtain ⟨f', hf1, hf2⟩ := split_val hm (show f ≠ 0 by omega)
  have h2 := pow_dvd_order hm P hf1 hf2 h1
  have ho : orderOf ((p : ZMod t) ^ f) = orderOf (P ^ f) := by
    rw [← orderOf_units]; simp [P]
  have hx : orderOf (ε g₀) = orderOf (P ^ f) := by
    rcases hε with h | h
    · congr 1; ext; simpa [P] using h
    · rw [← orderOf_inv, ← map_inv]; congr 1; ext
      rw [h]; simp [P]
  obtain ⟨o', ho1, ho2⟩ := split_val hm (orderOf_pos (P ^ f)).ne'
  set c := padicValNat m (orderOf (P ^ f))
  have hc : a + 1 ≤ c := by
    rw [ho1] at h2
    exact (Nat.pow_dvd_pow_iff_le_right hm.one_lt).mp ((ho2.pow_left _).dvd_of_dvd_mul_right h2)
  obtain ⟨n', hn1, hn2⟩ := split_val hm (Nat.card_pos (α := Γ)).ne'
  refine ⟨c, o', ho.trans ho1, (Nat.Prime.coprime_iff_not_dvd hm).mp ho2, hc, ?_, ?_⟩
  · rw [map_pow, mul_assoc, pow_mul, pow_card_eq_one', one_pow]
  · have hk : Nat.card Γ * o' * m ^ (c - 1 - a) = (m ^ (c - 1) * o') * n' := by
      conv_lhs => rw [hn1, ← ha]
      rw [show c - 1 = a + (c - 1 - a) by omega, pow_add, show a + (c - 1 - a) - a = c - 1 - a by omega]
      ring
    have ho0 : o' ≠ 0 := by
      rintro rfl
      exact (orderOf_pos (P ^ f)).ne' (by simpa using ho1)
    have hpos : m ^ (c - 1) * o' ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.ne_zero) ho0
    have e : orderOf (ε g₀) = (m ^ (c - 1) * o') * m := by
      rw [hx, ho1, show c = (c - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel]
      ring
    have h3 : orderOf (ε g₀ ^ (m ^ (c - 1) * o')) = m := by
      rw [orderOf_pow_of_dvd hpos (e ▸ dvd_mul_right _ _), e,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hpos)]
    rw [map_pow, hk, pow_mul, Nat.Coprime.orderOf_pow (by rwa [h3]), h3]

theorem padic_root {p l : ℕ} [hp : Fact p.Prime] (h2 : 2 < p) (hl : l.Prime) (ζ : ℚ_[p])
    (hζ : IsPrimitiveRoot ζ l) : l ∣ p - 1 := by
  have hn : ‖ζ‖ = 1 := by
    have := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hl.ne_zero).mp this
  let z : ℤ_[p] := ⟨ζ, hn.le⟩
  have hz : IsPrimitiveRoot z l :=
    IsPrimitiveRoot.of_map_of_injective (f := PadicInt.Coe.ringHom) hζ Subtype.val_injective
  have hs := hz.geom_sum_eq_zero hl.one_lt
  have hw : PadicInt.toZMod z ^ l = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  by_cases h1 : PadicInt.toZMod z = 1
  · exfalso
    have h3 := congrArg PadicInt.toZMod hs
    simp only [map_sum, map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, map_zero] at h3
    have hpl : p = l :=
      (Nat.prime_dvd_prime_iff_eq hp.out hl).mp ((ZMod.natCast_eq_zero_iff _ _).mp h3)
    subst hpl
    have h4 : z - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by simp [RingHom.mem_ker, h1]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h4
    obtain ⟨b, hb⟩ := h4
    have h5 := odd_sq_dvd_geom_sum₂_sub (1 : ℤ_[p]) b (hp.out.odd_of_ne_two (by omega))
    rw [show 1 + (p : ℤ_[p]) * b = z by rw [← hb]; ring] at h5
    simp only [one_pow, mul_one, hs, zero_sub, dvd_neg] at h5
    have h6 : (p : ℤ_[p]) ∣ 1 := by
      have h0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [← mul_dvd_mul_iff_left h0, mul_one, ← sq]
      exact h5
    exact PadicInt.prime_p.not_dvd_one h6
  · have := Fact.mk hl
    rw [← orderOf_eq_prime hw h1]
    refine ZMod.orderOf_dvd_card_sub_one fun h0 => ?_
    rw [h0, zero_pow hl.ne_zero] at hw
    exact zero_ne_one hw

theorem zEll : RootOfUnityForcesEllTwo.{u} := by
  intro L _ p₀ p₁ l _ _ ζ h0 h1 hd ⟨f₀⟩ ⟨f₁⟩ hl hζ
  have a0 := (padic_root h0 hl _ (hζ.map_of_injective f₀.injective)).trans hd
  have a1 := padic_root h1 hl _ (hζ.map_of_injective f₁.injective)
  have a2 := Nat.dvd_sub a0 a1
  rw [show p₁ + 1 - (p₁ - 1) = 2 by omega] at a2
  exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp a2

theorem height : Height.{u} := by
  intro R M₁ M M₂ N₁ N N₂ _ _ _ _ _ _ _ _ _ _ _ _ _ i p i' p' f₁ f f₂ c hi hpi hp hex h1 h2 hf₂ h
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨w, hw⟩ := h (i y)
    have e1 : f₂ (p' w) = 0 := by
      have a := LinearMap.congr_fun h2 w
      have b := LinearMap.congr_fun hpi y
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at a b
      rw [← a, hw, map_smul, b, smul_zero]
    obtain ⟨w₁, rfl⟩ := (hex w).mp (hf₂ (by rw [e1, map_zero]))
    refine ⟨w₁, hi ?_⟩
    have a := LinearMap.congr_fun h1 w₁
    simp only [LinearMap.comp_apply] at a
    rw [a, hw, map_smul]
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨w, hw⟩ := h x
    have a := LinearMap.congr_fun h2 w
    simp only [LinearMap.comp_apply] at a
    exact ⟨p' w, by rw [← a, hw, map_smul]⟩

theorem digits : Digits.{u} := by
  intro F _ l d h n₀ n hl hd hh ⟨r, hr⟩ hn
  refine ⟨fun u y hy hyd hy0 => ?_, fun ω a hω => ?_⟩
  · have key : ∀ k, k ≤ d →
        y 0 ^ l ^ k = u ^ (∑ j ∈ Finset.range k, n j * l ^ (k - 1 - j)) * y k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        rw [pow_succ, pow_mul, ih (by omega), mul_pow, hy k (by omega), ← pow_mul, ← mul_assoc,
          ← pow_add, Finset.sum_range_succ, Finset.sum_mul]
        congr 3
        · refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          rw [mul_assoc, ← pow_succ, show k - 1 - j + 1 = k + 1 - 1 - j by omega]
        · simp
    have h1 := key d le_rfl
    have h2 : 1 ≤ l ^ d := Nat.one_le_pow _ _ (by omega)
    rw [hyd, show l ^ d = (l ^ d - 1) + 1 by omega, pow_succ] at h1
    exact mul_right_cancel₀ hy0 h1
  rw [← pow_mul]
  induction a with
  | zero =>
    refine ⟨fun j => n (d - 1 - j % d), fun j => hn _, ?_⟩
    congr 1
    have hld : 2 ≤ l ^ d := le_trans hl (Nat.le_self_pow (by omega) l)
    rw [hr, pow_mul, ← Nat.geomSum_eq hld, pow_zero, mul_one]
    have hN : ∑ j ∈ Finset.range d, n j * l ^ (d - 1 - j) =
        ∑ j ∈ Finset.range d, n (d - 1 - j) * l ^ j := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [show d - 1 - (d - 1 - j) = j by omega]
    rw [hN]
    clear hr hω
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, Finset.sum_range_add,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      beta_reduce
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hj), pow_add, pow_mul]
      ring
  | succ a ih =>
    obtain ⟨n', hn', e⟩ := ih
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    refine ⟨fun j => Nat.casesOn j (n' k) n', fun j => by cases j <;> exact hn' _, ?_⟩
    have h2 : 1 ≤ l ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hω' : ω ^ l ^ (k + 1) = ω := by
      rw [show l ^ (k + 1) = (l ^ (k + 1) - 1) + 1 by omega, pow_succ, hω, one_mul]
    rw [pow_succ l a, ← mul_assoc _ (l ^ a) l, ← mul_assoc, pow_mul, e, ← pow_mul,
      Finset.sum_range_succ, Finset.sum_range_succ', add_mul, pow_add, pow_add, Finset.sum_mul,
      mul_assoc (n' k), ← pow_succ, mul_comm (n' k), pow_mul, hω']
    simp only [pow_zero, mul_one, mul_assoc, pow_succ]
    rfl

end ImprimitiveImage
end
section

namespace ImprimitiveImage

open Matrix

universe u

theorem hom_of_conj {G A : Type*} [Group G] [CommRing A] [IsDomain A] {m : ℕ} (d : Fin m → A)
    (hd : ∀ i, d i ≠ 0) (ρ : G →* Matrix (Fin m) (Fin m) A) (M : G → Matrix (Fin m) (Fin m) A)
    (h : ∀ s, M s * diagonal d = diagonal d * ρ s) :
    ∃ ρt : G →* GL (Fin m) A, ∀ s, (ρt s).val = M s := by
  have canc : ∀ X Y : Matrix (Fin m) (Fin m) A, X * diagonal d = Y * diagonal d → X = Y := by
    intro X Y hXY
    ext i j
    have := congrFun (congrFun hXY i) j
    rw [mul_diagonal, mul_diagonal] at this
    exact mul_right_cancel₀ (hd j) this
  let M' : G →* Matrix (Fin m) (Fin m) A :=
    { toFun := M
      map_one' := canc _ _ (by rw [h, map_one, mul_one, one_mul])
      map_mul' := fun s t => canc _ _ (by
        rw [h, map_mul, mul_assoc, h, ← mul_assoc, ← h, mul_assoc]) }
  exact ⟨M'.toHomUnits, fun s => rfl⟩

theorem exists_gl_diag {L : Type*} [Field L] {m : ℕ} (e : Fin m → L) (he : ∀ i, e i ≠ 0) :
    ∃ h : GL (Fin m) L, h.val = diagonal e :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (diagonal e)
    (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => he i), rfl⟩

def matHom {G O A : Type*} [Group G] [CommRing O] [CommRing A] {m : ℕ} (a : O →+* A)
    (ρ : G →* GL (Fin m) O) : G →* Matrix (Fin m) (Fin m) A :=
  (a.mapMatrix.toMonoidHom).comp ((Units.coeHom _).comp ρ)

theorem lemma761 : BlockTriangularReductionLattice.{u} := by
  intro G O' O E _ _ _ _ _ _ _ _ m k ϖ π b ρ hπ hk hb hρ
  refine ⟨fun h hu => h (hk ▸ hu.pow k), ?_⟩
  have key : ∀ s i j, ∃ x : O, x * π ^ (k - b j) = π ^ (k - b i) * algebraMap O' O ((ρ s).val i j) ∧
      (b i = b j → x = algebraMap O' O ((ρ s).val i j)) ∧ (b i ≠ b j → π ∣ x) := by
    intro s i j
    have hi := hb i
    have hj := hb j
    rcases le_or_gt (b i) (b j) with h | h
    · refine ⟨π ^ (b j - b i) * algebraMap O' O ((ρ s).val i j), ?_, fun h => by simp [h],
        fun h' => Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _⟩
      rw [show k - b i = (b j - b i) + (k - b j) by omega, pow_add]
      ring
    · obtain ⟨w, hw⟩ := hρ s i j h
      refine ⟨π ^ (k - (b i - b j)) * algebraMap O' O w, ?_, fun h' => by omega,
        fun _ => Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _⟩
      rw [hw, map_mul, ← hk, ← mul_assoc, ← pow_add,
        show k - b i + k = (k - (b i - b j)) + (k - b j) by omega, pow_add]
      ring
  choose M hM h1 h2 using key
  obtain ⟨ρ', hρ'⟩ := hom_of_conj (fun i => π ^ (k - b i)) (fun i => pow_ne_zero _ hπ)
    (matHom (algebraMap O' O) ρ) (fun s => of (M s)) (fun s => by
      ext i j
      rw [mul_diagonal, diagonal_mul]
      exact hM s i j)
  obtain ⟨g, hg⟩ := exists_gl_diag (fun i => algebraMap O E (π ^ (k - b i)))
    (fun i => (map_ne_zero_iff _ (IsFractionRing.injective O E)).mpr (pow_ne_zero _ hπ))
  refine ⟨ρ', g, hg, fun s => ?_, fun s i j h => by rw [hρ']; exact h1 s i j h,
    fun s i j h => by rw [hρ']; exact h2 s i j h⟩
  refine eq_mul_inv_of_mul_eq (Units.ext ?_)
  rw [Units.val_mul, Units.val_mul, hg]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  have := congrArg (algebraMap O E) (hM s i j)
  simpa [hρ'] using this

theorem prop72b : UpperTriangularContractionFamily.{u} := by
  intro G O' A _ _ _ _ m 𝔪 ρ' g y hup h1
  let U : G →* Matrix (Fin m) (Fin m) A :=
    { toFun := fun s => of fun i j => y ^ (j.val - i.val) * algebraMap O' A ((ρ' s).val i j)
      map_one' := by
        ext i j
        by_cases h : i = j <;> simp [h, one_apply]
      map_mul' := fun s t => by
        ext i j
        simp only [map_mul, Units.val_mul, mul_apply, of_apply, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hik : k < i
        · simp [hup s i k hik]
        by_cases hkj : j < k
        · simp [hup t k j hkj]
        rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by
          simp only [Fin.lt_def] at hik hkj; omega, pow_add]
        ring }
  have hU : ∀ s i j, U s i j = y ^ (j.val - i.val) * algebraMap O' A ((ρ' s).val i j) :=
    fun _ _ _ => rfl
  let ρt : G →* GL (Fin m) A := (MulAut.conj g).toMonoidHom.comp U.toHomUnits
  have e1 : ∀ s, (ρt s).val = g.val * U s * (g⁻¹).val := fun s => rfl
  have e2 : ∀ s, (g⁻¹ * ρt s * g).val = U s := fun s => by
    have : g⁻¹ * ρt s * g = U.toHomUnits s := by simp [ρt, mul_assoc]
    rw [this]; rfl
  have e3 : ∀ (φ : A →ₐ[O'] O') (g₀ : GL (Fin m) O'), g.val.map φ = g₀.val →
      ∀ s, (ρt s).val.map φ = g₀.val * (U s).map φ * (g₀⁻¹).val := by
    intro φ g₀ hg s
    have hgg : GeneralLinearGroup.map (φ : A →+* O') g = g₀ := Units.ext hg
    have hi : (g⁻¹).val.map φ = (g₀⁻¹).val := by
      rw [← hgg, ← map_inv]; rfl
    rw [e1, Matrix.map_mul, Matrix.map_mul, hg, hi]
  refine ⟨ρt, fun s => ?_, fun s i j h => by rw [e2, hU, hup s i j h]; simp,
    fun s i => by rw [e2, hU]; simp, fun s i j => ?_, fun φ g₀ hy hg s => ?_, fun φ hy hg s => ?_⟩
  · ext i j
    rw [e2, mul_diagonal, diagonal_mul, hU, map_apply]
    by_cases h : j < i
    · simp [hup s i j h]
    have := j.2
    rw [show m - 1 - i.val = (j.val - i.val) + (m - 1 - j.val) by
      simp only [Fin.lt_def] at h; omega, pow_add]
    ring
  · have : (ρt s).val - 1 = g.val * (U s - 1) * (g⁻¹).val := by
      rw [e1, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [this]
    simp only [mul_apply]
    refine Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _
      (Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ ?_)
    have h := Ideal.mem_map_of_mem (algebraMap O' A) (h1 s c a)
    by_cases hca : c = a
    · subst hca
      simpa [hU] using h
    · simp only [Matrix.sub_apply, one_apply_ne hca, sub_zero, hU] at h ⊢
      exact Ideal.mul_mem_left _ _ h
  · rw [e3 φ g₀ hg, Units.val_mul, Units.val_mul]
    congr 2
    ext i j
    simp [hU, hy]
  · rw [e3 φ 1 hg]
    ext i j
    simp only [Units.val_one, inv_one, one_mul, mul_one, map_apply, hU, map_mul, map_pow, hy,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [zero_pow (by simp only [Fin.lt_def] at h; omega), diagonal_apply_ne _ h.ne, zero_mul]
    · subst h; simp
    · rw [hup s i j h, diagonal_apply_ne _ h.ne', mul_zero]

theorem gt_split {A : Type u} [CommRing A] {m : ℕ} (y : ℕ → A) (i j : Fin m) (h : i.val ≤ j.val) :
    tailProductDiagonal m y i = (∏ a ∈ Finset.Ico i.val j.val, y a) * tailProductDiagonal m y j := by
  have := j.2
  unfold tailProductDiagonal
  rw [Finset.prod_Ico_consecutive _ h (by omega)]

theorem lemma762 : DiagonalConjugationFamily.{u} := by
  intro G O E A _ _ _ _ _ _ _ _ _ m l d c y z ρ ρ' hinj hd hc hyz hconj hρ
  have hc0 : ∀ i, i + 1 < m → c i ≠ 0 := fun i hi h0 =>
    hd i (by omega) (by rw [hc i hi, h0, map_zero, zero_mul])
  have hmem : ∀ {i a : ℕ}, a ∈ Finset.Ico i (m - 1) → a + 1 < m := fun h => by
    have := (Finset.mem_Ico.mp h).2
    omega
  have hy0 : ∀ i, tailProductDiagonal m y i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mpr fun a ha h0 =>
    hc0 a (hmem ha) (hinj (by rw [← hyz a (hmem ha), h0, zero_mul, map_zero]))
  have key : ∀ s i j, ∃ x : A, x * tailProductDiagonal m y j = tailProductDiagonal m y i * algebraMap O A ((ρ s).val i j) ∧
      algebraMap O A l ∣ x - (1 : Matrix (Fin m) (Fin m) A) i j := by
    intro s i j
    have hl := hρ s i j
    rcases lt_trichotomy i j with h | h | h
    · refine ⟨(∏ a ∈ Finset.Ico i.val j.val, y a) * algebraMap O A ((ρ s).val i j), ?_, ?_⟩
      · rw [gt_split y i j h.le]; ring
      · rw [Matrix.sub_apply, one_apply_ne h.ne, sub_zero] at hl
        rw [one_apply_ne h.ne, sub_zero]
        exact Dvd.dvd.mul_left (map_dvd _ (dvd_of_mul_right_dvd hl)) _
    · subst h
      refine ⟨algebraMap O A ((ρ s).val i i), mul_comm _ _, ?_⟩
      simpa using map_dvd (algebraMap O A) (dvd_of_mul_right_dvd hl)
    · rw [Matrix.sub_apply, one_apply_ne h.ne', sub_zero] at hl
      have hi := i.2
      have hsub : ∏ a ∈ Finset.Ico j.val i.val, c a ∣ ∏ a ∈ Finset.range (m - 1), c a :=
        Finset.prod_dvd_prod_of_subset _ _ _ fun a ha => by
          rw [Finset.mem_Ico] at ha
          rw [Finset.mem_range]
          omega
      obtain ⟨w, hw⟩ := (mul_dvd_mul_left l hsub).trans hl
      refine ⟨(∏ a ∈ Finset.Ico j.val i.val, z a) * algebraMap O A (l * w), ?_, ?_⟩
      · have : (∏ a ∈ Finset.Ico j.val i.val, y a) * (∏ a ∈ Finset.Ico j.val i.val, z a) =
            algebraMap O A (∏ a ∈ Finset.Ico j.val i.val, c a) := by
          rw [← Finset.prod_mul_distrib, map_prod]
          refine Finset.prod_congr rfl fun a ha => hyz a ?_
          rw [Finset.mem_Ico] at ha
          omega
        rw [gt_split y j i h.le, hw, map_mul, map_mul, map_mul, ← this]
        ring
      · rw [one_apply_ne h.ne', sub_zero, map_mul]
        exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  choose M hM h1 using key
  obtain ⟨ρt, hρt⟩ := hom_of_conj (tailProductDiagonal m y) hy0 (matHom (algebraMap O A) ρ) (fun s => of (M s))
    (fun s => by
      ext i j
      rw [mul_diagonal, diagonal_mul]
      exact hM s i j)
  refine ⟨ρt, fun s => ?_, fun s i j => by rw [hρt]; exact h1 s i j, fun φ hφ s => ?_,
    fun φ hφ s => ?_, fun L _ _ φ hL => ?_⟩
  · ext i j
    rw [mul_diagonal, diagonal_mul, hρt]
    exact hM s i j
  · have h : ∀ i, φ (tailProductDiagonal m y i) = 1 := fun i => by
      unfold tailProductDiagonal
      rw [map_prod]
      exact Finset.prod_eq_one fun a ha => hφ a (hmem ha)
    ext i j
    simpa [hρt, h] using congrArg φ (hM s i j)
  · have h : ∀ i, φ (tailProductDiagonal m y i) = tailProductDiagonal m c i := fun i => by
      unfold tailProductDiagonal
      rw [map_prod]
      refine Finset.prod_congr rfl fun a ha => ?_
      simpa [hφ a (hmem ha)] using congrArg φ (hyz a (hmem ha))
    have hdd : ∀ n i, i + n + 1 = m →
        d i = algebraMap O E (∏ a ∈ Finset.Ico i (m - 1), c a) * d (m - 1) := by
      intro n
      induction n with
      | zero => intro i hi; simp [show i = m - 1 by omega]
      | succ n ih =>
        intro i hi
        rw [hc i (by omega), ih (i + 1) (by omega),
          Finset.prod_eq_prod_Ico_succ_bot (show i < m - 1 by omega), map_mul, mul_assoc]
    have hdi : ∀ i : Fin m, d i = algebraMap O E (tailProductDiagonal m c i) * d (m - 1) := fun i =>
      hdd (m - 1 - i.val) i (by have := i.2; omega)
    ext i j
    have e1 := congrArg φ (hM s i j)
    simp only [map_mul, h, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at e1
    have e2 := congrFun (congrFun (hconj s) i) j
    rw [mul_diagonal, diagonal_mul, map_apply, map_apply] at e2
    have e3 : algebraMap O E (φ (M s i j)) * d j = algebraMap O E ((ρ' s).val i j) * d j := by
      rw [e2, hdi j, ← mul_assoc, ← map_mul, e1, map_mul, hdi i]
      ring
    rw [map_apply, hρt]
    exact IsFractionRing.injective O E (mul_right_cancel₀ (hd j j.2) e3)
  · obtain ⟨g, hg⟩ := exists_gl_diag (fun i => φ (tailProductDiagonal m y i)) (fun i => by
      unfold tailProductDiagonal
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun a ha h0 => hc0 a (hmem ha) (hL ?_)
      have := congrArg φ (hyz a (hmem ha))
      rw [map_mul, h0, zero_mul, AlgHom.commutes] at this
      rw [← this, map_zero])
    refine ⟨g, fun s => eq_mul_inv_of_mul_eq (Units.ext ?_)⟩
    rw [Units.val_mul, Units.val_mul, hg]
    ext i j
    rw [mul_diagonal, diagonal_mul]
    simpa [hρt] using congrArg φ (hM s i j)

end ImprimitiveImage
end
section

namespace ImprimitiveImage

open TensorProduct

universe u

theorem inj_of_dim {C B : Type*} [CommRing C] [CommRing B] [IsDomain C] (f : C →+* B)
    (hf : Function.Surjective f) (n : ℕ) (hC : ringKrullDim C = n) (hB : (n : WithBot ℕ∞) ≤ ringKrullDim B) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra h0
  have h := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero h0) hr
  have h2 : (n : WithBot ℕ∞) + 1 ≤ n := le_trans (by gcongr) (hC ▸ h)
  norm_cast at h2
  omega

theorem quotSameDim : QuotientSameDimensionInjective.{u} := by
  intro C B _ _ _ _ _ f hf h
  have h1 : ringKrullDim C ≠ ⊤ := ringKrullDim_ne_top
  have h2 : ringKrullDim C ≠ ⊥ := ringKrullDim_ne_bot
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp h2
  have h3 : a ≠ ⊤ := by
    rintro rfl
    exact h1 ha.symm
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp h3
  exact inj_of_dim f hf n ha.symm (by rw [h, ← ha]; rfl)

theorem dim_ps_ge (R : Type*) [CommRing R] (n : ℕ) :
    ringKrullDim R + n ≤ ringKrullDim (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero => simp [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv]
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv R n).toRingEquiv, Nat.cast_succ,
      ← add_assoc]
    exact le_trans (by gcongr) ringKrullDim_succ_le_ringKrullDim_powerseries

theorem dim_ps_one (R : Type*) [CommRing R] [IsNoetherianRing R] :
    ringKrullDim (PowerSeries R) = ringKrullDim R + 1 := by
  have hX : (PowerSeries.X : PowerSeries R) ∈ Ring.jacobson (PowerSeries R) := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
    intro y
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hreg : IsSMulRegular (PowerSeries R) (PowerSeries.X : PowerSeries R) := by
    intro a b hab
    exact PowerSeries.X_mul_injective hab
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hreg hX]
  congr 1
  have hk : Ideal.span {(PowerSeries.X : PowerSeries R)} = RingHom.ker PowerSeries.constantCoeff := by
    ext a
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  rw [hk]
  exact ringKrullDim_eq_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (fun a => ⟨PowerSeries.C a, by simp⟩))

theorem dim_ps (R : Type*) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) R) = ringKrullDim R + n := by
  induction n with
  | zero => simp [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv]
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv R n).toRingEquiv, dim_ps_one, ih,
      Nat.cast_succ, add_assoc]

theorem ringKrullDim_le_of_faithfullyFlat₂ (A S : Type*) [CommRing A] [CommRing S] [Algebra A S]
    [Module.FaithfullyFlat A S] : ringKrullDim A ≤ ringKrullDim S := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  obtain ⟨P, hP, hl⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) l.last.asIdeal
  obtain ⟨L, h, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  exact le_iSup_of_le L (by rw [h])

theorem ps_tensor_domain (O O'' B σ : Type*) [CommRing O] [CommRing O''] [CommRing B]
    [Algebra O O''] [Algebra O B] [Module.Finite O O''] [Module.Free O O'']
    [IsDomain (B ⊗[O] O'')] : NoZeroDivisors (MvPowerSeries σ B ⊗[O] O'') := by
  classical
  let ψ : MvPowerSeries σ B ⊗[O] O'' →ₐ[O] MvPowerSeries σ (B ⊗[O] O'') :=
    Algebra.TensorProduct.lift
      (MvPowerSeries.mapAlgHom (Algebra.TensorProduct.includeLeft (R := O) (S := O)))
      ((IsScalarTower.toAlgHom O (B ⊗[O] O'') (MvPowerSeries σ (B ⊗[O] O''))).comp
        Algebra.TensorProduct.includeRight) (fun _ _ => Commute.all _ _)
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    let b := Module.Free.chooseBasis O O''
    let b1 := Algebra.TensorProduct.basis (MvPowerSeries σ B) b
    let b2 := Algebra.TensorProduct.basis B b
    have h1 : t = ∑ i, (b1.repr t i) ⊗ₜ[O] b i := by
      conv_lhs => rw [← b1.sum_repr t]
      simp [b1, Algebra.TensorProduct.basis_apply, smul_tmul']
    have h2 : ∀ n, ∑ i, MvPowerSeries.coeff n (b1.repr t i) • b2 i = 0 := by
      intro n
      have := congrArg (MvPowerSeries.coeff n) ht
      rw [h1, map_sum, map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ψ, b2, Algebra.TensorProduct.basis_apply, smul_tmul', MvPowerSeries.algebraMap_apply,
        MvPowerSeries.coeff_mul_C, MvPowerSeries.mapAlgHom_apply]
    have h3 : ∀ i, b1.repr t i = 0 := fun i => MvPowerSeries.ext fun n => by
      simpa using Fintype.linearIndependent_iff.mp b2.linearIndependent _ (h2 n) i
    rw [h1]
    simp [h3]
  exact hψ.noZeroDivisors ψ (map_zero _) (map_mul _)

theorem lemma75End : CompletionAsPowerSeriesQuotient.{u} := by
  intro O O'' R B C _ _ _ _ _ _ _ _ _ _ _ _ _ m D f hC hf hR ⟨e⟩
  have hff : Module.FaithfullyFlat O O'' := inferInstance
  have h1 : ((1 + m ^ 2 + D + m : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B + (m ^ 2 : ℕ) := by
    rw [← dim_ps, ← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, Nat.cast_add, ← hR]
    exact dim_ps_ge R m
  have h2 : ((1 + D + m : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B := by
    generalize ringKrullDim B = x at h1
    induction x using WithBot.recBotCoe with
    | bot =>
      rw [WithBot.bot_add] at h1
      exact absurd (le_bot_iff.mp h1) (WithBot.natCast_ne_bot _)
    | coe x =>
      induction x using ENat.recTopCoe with
      | top => exact le_top
      | coe x =>
        have h1' : 1 + m ^ 2 + D + m ≤ x + m ^ 2 := by exact_mod_cast h1
        have : 1 + D + m ≤ x := by omega
        exact_mod_cast this
  have h3 : ringKrullDim B ≤ ringKrullDim (B ⊗[O] O'') := ringKrullDim_le_of_faithfullyFlat₂ B _
  have h4 := ringKrullDim_le_of_surjective f hf
  rw [dim_ps] at h4
  rcases hC with hC | ⟨hd, hC⟩
  · rw [ringKrullDim_eq_bot_of_subsingleton (R := C), WithBot.bot_add] at h4
    exact absurd (le_bot_iff.mp ((h2.trans h3).trans h4)) (WithBot.natCast_ne_bot _)
  have h5 : ringKrullDim (MvPowerSeries (Fin m) C) = ((1 + D + m : ℕ) : WithBot ℕ∞) := by
    rw [dim_ps, hC, Nat.cast_add _ m]
  have hdom : IsDomain (MvPowerSeries (Fin m) C) := NoZeroDivisors.to_isDomain _
  have hinj := inj_of_dim f hf _ h5 (h2.trans h3)
  refine ⟨le_antisymm ?_ h2, ⟨hinj, hf⟩, ?_⟩
  · rw [← h5, dim_ps]; exact h3.trans h4
  have hB : IsDomain (B ⊗[O] O'') := (RingEquiv.ofBijective f ⟨hinj, hf⟩).symm.toMulEquiv.isDomain _
  have hz := ps_tensor_domain O O'' B (Fin (m ^ 2))
  let j : R →ₐ[O] MvPowerSeries (Fin (m ^ 2)) B :=
    e.toAlgHom.comp (IsScalarTower.toAlgHom O R (MvPowerSeries (Fin m) R))
  have hj : Function.Injective j :=
    e.injective.comp (fun a b h => by simpa [MvPowerSeries.algebraMap_apply] using h)
  let J := Algebra.TensorProduct.map j (AlgHom.id O O'')
  have hJ : Function.Injective J :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := O'') j.toLinearMap hj
  have hRn : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [ringKrullDim_eq_bot_of_subsingleton] at hR
    exact WithBot.natCast_ne_bot _ hR.symm
  have : NoZeroDivisors (R ⊗[O] O'') := hJ.noZeroDivisors J (map_zero _) (map_mul _)
  have : Nontrivial (R ⊗[O] O'') := inferInstance
  exact NoZeroDivisors.to_isDomain _

end ImprimitiveImage
end
section

namespace ImprimitiveImage

universe u

theorem imprimitive : Imprimitive.{u} := by
  intro F V Γ ι _ _ _ _ _ r m l t q _ ζ x φ J hl hm hV ht hmt hq hζ hx heig hφ hJ hΩ ⟨b, σ, hσ⟩
  have h1 := ((step1 F V Γ r m t q ζ x φ hV ht hmt hq (by omega) hζ hx heig hφ).2 b σ hσ).2
    ⟨0, by omega⟩ ⟨1, by omega⟩
  have h2 : σ φ = 1 := by
    refine hΩ σ fun v g hg => ?_
    suffices h : σ.comp (J v).subtype = 1 from DFunLike.congr_fun h ⟨g, hg⟩
    rcases hJ v with ⟨t', h1, h2, h3⟩ | ⟨e, h, P, s, ω, h1, h2, h3, h4, h5, h6⟩
    · exact step3Tame _ m t' _ h1 h2 h3
    · refine step3Wild F V (J v) (r.comp (J v).subtype) m l e h P s ω b _ hl h1 h2
        (fun g hg => ?_) (fun g => ?_) h5 h6 (fun g i => hσ g i)
      · obtain ⟨k, hk⟩ := h3 g hg
        exact ⟨k, by rw [← map_pow, hk, map_one]⟩
      · obtain ⟨a, ha, n, hn⟩ := h4 g
        exact ⟨a, ha, n, by rw [← map_pow, ← map_mul, ← hn]⟩
  rw [h2, Equiv.Perm.sameCycle_one] at h1
  simp at h1

theorem choiceI : AuxiliaryPrimeIndexChoice := by
  intro t₁ q₁ t₂ q₂ l _ _ _ _
  omega

theorem all : QuotientSameDimensionInjective.{u} ∧
    CompletionAsPowerSeriesQuotient.{u} ∧
    BlockTriangularReductionLattice.{u} ∧
    DiagonalConjugationFamily.{u} ∧
    UpperTriangularContractionFamily.{u} ∧
    ExistsSplitPrimeNotOneMod.{u} ∧
    ExistsPrimeConjugationFrobenius.{u} ∧
    RootOfUnityForcesEllTwo.{u} ∧
    SplitPrimesNonPowerResidue.{u} ∧
    ResidueCardOrderValuation.{u} ∧
    ReductionInducedFromUnramified.{u} ∧
    FrobeniusPermutesEigenlines.{u} ∧
    TameInertiaFixesLines.{u} ∧
    WildInertiaDigitBound.{u} ∧
    Height.{u} ∧
    Digits.{u} ∧
    Imprimitive.{u} ∧ AuxiliaryPrimeIndexChoice :=
  ⟨quotSameDim,
    lemma75End,
    lemma761,
    lemma762,
    prop72b,
    zP0,
    zP1,
    zEll,
    t94,
    residueCardOrderValuation_holds,
    reductionInducedFromUnramified_holds,
    step1,
    step3Tame,
    step3Wild,
    height,
    digits,
    imprimitive, choiceI⟩

end ImprimitiveImage

end
