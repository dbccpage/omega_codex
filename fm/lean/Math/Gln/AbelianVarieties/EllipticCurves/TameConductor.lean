import Gln.AbelianVarieties.EllipticCurves.ReductionOfIsogenies
import Gln.AbelianVarieties.EllipticCurves.HenselianValuation
import Gln.AbelianVarieties.EllipticCurves.RamificationGroups

namespace Map
open WeierstrassCurve Polynomial IsLocalRing Function
open scoped Classical

instance instIsAlgClosedResidueFieldSubtypeMemValuationSubringValuationSubring {F Γ : Type*} [Field F] [IsAlgClosed F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) : IsAlgClosed (ResidueField v.valuationSubring) :=
  IsMaxUnram.isAlgClosed (F := F) (w := v) fun θ _ _ => ⟨θ, rfl⟩

instance instHenselianLocalRingSubtypeMemValuationSubringValuationSubringOfIsAlgClosed {F Γ : Type*} [Field F] [IsAlgClosed F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) : HenselianLocalRing v.valuationSubring := ⟨fun f fm a h _ => by
  obtain ⟨θ, hθ, h⟩ := exists_root_near (w := v) (x := algebraMap _ F a) fm
    (aeval_algebraMap_apply F a f ▸ (Valuation.mem_maximalIdeal_iff _ _).1 h)
  let t : v.valuationSubring := ⟨θ, sub_add_cancel θ _ ▸ add_mem h.le a.2⟩
  exact ⟨t, Subtype.ext ((aeval_algebraMap_apply F t f).symm.trans hθ),
    (Valuation.mem_maximalIdeal_iff _ _).2 h⟩⟩

lemma card_torsion_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f : A →+ B}
    (hf : Surjective f) {ℓ : ℕ} (h₁ : ∀ a, f a = 0 → ℓ • a = 0 → a = 0)
    (h₂ : ∀ a, f a = 0 → ∃ b, f b = 0 ∧ ℓ • b = a) (hB : Surjective fun b : B => ℓ • b) :
    Nat.card {a : A // ℓ • a = 0} = Nat.card {b : B // ℓ • b = 0} ∧
      Surjective fun a : A => ℓ • a := by
  refine ⟨Nat.card_eq_of_bijective (fun a => ⟨f a, by rw [← map_nsmul, a.2, map_zero]⟩)
    ⟨fun a b e => Subtype.ext (sub_eq_zero.1 (h₁ _ ?_ ?_)), fun b => ?_⟩, fun a => ?_⟩
  · rw [map_sub, Subtype.mk.inj e, sub_self]
  · rw [nsmul_sub, a.2, b.2, sub_self]
  · obtain ⟨a, ha⟩ := hf b
    obtain ⟨c, hc, e⟩ := h₂ (ℓ • a) (by rw [map_nsmul, ha, b.2])
    exact ⟨⟨a - c, by rw [nsmul_sub, e, sub_self]⟩, Subtype.ext (by simp [ha, hc])⟩
  · obtain ⟨b, hb⟩ := hB (f a)
    obtain ⟨b, rfl⟩ := hf b
    obtain ⟨c, -, e⟩ := h₂ (a - ℓ • b) (by simp [← hb])
    exact ⟨b + c, by simp [e]⟩

lemma card_torsion_E₀ {F Γ : Type*} [Field F] [IsAlgClosed F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (W : WeierstrassCurve F) [W.IsElliptic] [W.IsIntegral v.integer] {ℓ : ℕ}
    (vℓ : v ℓ = 1) : Nat.card {P : E₀ W v // ℓ • P = 0} =
      ℓ ^ (if v W.Δ < 1 then if v W.c₄ < 1 then 0 else 1 else 2) ∧
      Surjective fun P : E₀ W v => ℓ • P := by
  obtain ⟨V, rfl⟩ : ∃ V : WeierstrassCurve v.valuationSubring, W = V.baseChange F :=
    ‹W.IsIntegral v.integer›.1
  have hg (r : v.valuationSubring) : residue _ r = 0 ↔ v (algebraMap _ F r) < 1 :=
    (residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff _ _)
  obtain ⟨red, hs, h₀, -⟩ := exists_red V (Valuation.valuationSubring.integers v) (residue _)
    residue_surjective rfl
  obtain ⟨hcard, hdiv⟩ := card_torsion_cubic (V.map (residue _)) (ℓ := ℓ)
    (by rw [← map_natCast (residue _), Ne, hg]; simp [vℓ])
  simpa only [hcard, baseChange, map_Δ, map_c₄, hg] using card_torsion_eq hs
    (fun a h h' => Subtype.ext (eq_zero_of_mem_E₁ v vℓ ((h₀ a).1 h) (congrArg Subtype.val h')))
    (fun a h => by
      obtain ⟨Q, hQ, e⟩ := exists_nsmul_eq_of_mem_E₁ v vℓ ((h₀ a).1 h)
      exact ⟨⟨Q, fun h => (h hQ).elim⟩, (h₀ _).2 hQ, Subtype.ext e⟩) hdiv

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation (AlgebraicClosure K) Γ}
  {A : ValuationSubring (AlgebraicClosure K)} (hA : ∀ x, x ∈ A ↔ w x ≤ 1)
  [((V.baseChange K).baseChange (AlgebraicClosure K)).IsIntegral w.integer]
include hA

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma ptMap_eq_of_mem_E₀ [(V.baseChange K).IsElliptic] {σ} (hσ : σ ∈ ramGroup K A 0) {m : ℕ} (hm : w m = 1)
    {P : Pt (V.baseChange K) (AlgebraicClosure K)} (hP : P ∈ E₀ _ w) (h : m • P = 0) :
    ptMap _ (σ : _ →ₐ[K] _) P = P := by
  rw [mem_ramGroup_zero hA] at hσ
  by_cases h₁ : P ∈ E₁ _ w
  · rw [eq_zero_of_mem_E₁ w hm h₁ h, map_zero]
  obtain ⟨h0, hx⟩ := (not_mem_E₁ w).1 h₁
  have e := hσ _ hx
  refine sub_eq_zero.1 (eq_zero_of_mem_E₁ w hm (sub_mem_E₁ w ((not_mem_E₁ w).2
    ⟨(map_ne_zero_iff _ (ptMap_injective _)).2 h0, ?_⟩) h₁ hP (by simpa) ?_) ?_)
  · simpa using add_mem e.le hx
  · simpa using hσ _ (yCoord_mem_integer w hx)
  · rw [nsmul_sub, ← map_nsmul, h, map_zero, sub_self]

variable [PerfectField (ResidueField R)] (hπ : Irreducible π) (hΔ : V.Δ ≠ 0) (hV : ¬Depth π V 12)
  (le1 : ∀ r : R, w (algebraMap R _ r) ≤ 1) (π1 : w (algebraMap R _ π) < 1)
include hπ hΔ hV le1 π1

lemma exists_nsmul_mem_E₀ : ∃ c ≠ 0, ∀ (P : Pt (V.baseChange K) (AlgebraicClosure K)) (m : ℕ),
    (m : K) ≠ 0 → m • P = 0 → (∀ σ ∈ ramGroup K A 0, ptMap _ (σ : _ →ₐ[K] _) P = P) →
      c • P ∈ E₀ _ w := by
  obtain ⟨L, O, f, _, hf, hf', _, _, rfl, hmax, harch⟩ := exists_strictHenselian_of hπ w le1 π1
  let _ : DecidableEq L := fun _ _ => Classical.propDecidable _
  obtain ⟨ι, ι₀, ι₁, ι₂, ι₃⟩ := exists_incl (W := (V.map f).baseChange L)
    (W' := (V.baseChange K).baseChange (AlgebraicClosure K)) (by
      ext <;> exact congrArg (algebraMap L _) (hf _))
  refine ⟨_, (index_good_ne_zero (L := L) hπ hΔ hV hf' hf).2, fun P m hm h hP => ?_⟩
  replace hP (σ : Gal(AlgebraicClosure K/L)) :=
    hP (σ.restrictScalars K) <| (mem_ramGroup_zero hA).2 fun x hx => by
      obtain ⟨a, ha⟩ := hmax.exists_sub_lt hx
      convert w.map_sub_lt (hmax.val_map_lt_one harch σ ha) ha using 2
      simp [show σ a = a from σ.commutes a]
  obtain ⟨hx, hy⟩ := isSeparable_of_torsion hm h
  obtain ⟨S, rfl⟩ := ι₃ P
    (hmax.mem_range harch (hx.tower_top L) fun σ => .inl (by simpa using congrArg xc (hP σ)))
    (hmax.mem_range harch (hy.tower_top L) fun σ => .inl (by simpa using congrArg yc (hP σ)))
  rw [← map_nsmul]
  have := (good L (V.map f)).nsmul_index_mem S
  generalize (good L (V.map f)).index • S = Q at this
  intro h hs
  obtain ⟨h0, hx⟩ := (not_mem_E₁ w).1 h
  have hy := yCoord_mem_integer w hx
  rw [ι₁] at hx
  rw [ι₂] at hy
  refine (not_mem_good' hf').2 ⟨mt (map_eq_zero_iff ι ι₀).2 h0, ⟨_, hx⟩, ⟨_, hy⟩, rfl, rfl, ?_⟩ this
  simp only [dvd_iff_residue hf', residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  simpa [veluGx, veluGy, ι₁, ι₂, hf] using! hs

omit hA in
theorem tameConductor_eq (hA : ∀ x, x ∈ A ↔ w x ≤ 1) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓk : (ℓ : ResidueField R) ≠ 0) : tameConductor (V.baseChange K) A ℓ =
      if ¬π ∣ V.Δ then 0 else if ¬π ∣ V.c₄ then 1 else 2 := by
  have hg (r : R) : w (algebraMap K _ (algebraMap R K r)) < 1 ↔ π ∣ r := by
    rw [← IsScalarTower.algebraMap_apply]
    refine ⟨fun h => (dvd_iff_residue hπ).2 ((residue_eq_zero_iff _).2 ?_), fun ⟨s, e⟩ => ?_⟩
    · rintro ⟨u, rfl⟩
      exact (small_mul w h (le1 ↑u⁻¹)).ne (by rw [← map_mul, u.mul_inv, map_one, map_one])
    · rw [e, map_mul]
      exact small_mul w π1 (le1 s)
  have wℓ : w ℓ = 1 := by
    simpa using (le1 ℓ).eq_of_not_lt (by simpa [dvd_iff_residue hπ, hℓk] using (hg ℓ).not)
  have := isElliptic_of_ne (K := K) hΔ
  obtain ⟨hcard, hdiv'⟩ := card_torsion_E₀ w ((V.baseChange K).baseChange (AlgebraicClosure K)) wℓ
  rw [tameConductor, show Nat.card _ = _ from .trans ?_ hcard, Nat.log_pow hℓ.one_lt]
  · simp only [baseChange, map_Δ, map_c₄, hg]
    split_ifs <;> norm_num
  obtain ⟨c, c0, hc⟩ := exists_nsmul_mem_E₀ hA hπ hΔ hV le1 π1
  have pow {t : ℕ → Pt (V.baseChange K) (AlgebraicClosure K)} (h : ∀ n, ℓ • t (n + 1) = t n) (a n) :
      ℓ ^ a • t (n + a) = t n := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, mul_nsmul', ← add_assoc, h, ih]
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)).trans
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun P => ℓ • P = 0).symm |>.trans
      (Nat.card_congr (Equiv.subtypeEquivRight fun P => by simp [Subtype.ext_iff])))
  refine ⟨fun ⟨t, t₀, t₁, ht, hσ⟩ => ?_, fun ⟨hP, h⟩ => ?_⟩
  · have h : ℓ • P = 0 := by rw [← t₁, ht, t₀]
    refine ⟨?_, h⟩
    obtain ⟨a, c', hc', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd c0 ℓ hℓ.ne_one
    have hr := hc (t (1 + a)) (ℓ ^ (1 + a)) (mod_cast pow_ne_zero _ fun h : (ℓ : K) = 0 => by
      simp [← map_natCast (algebraMap K (AlgebraicClosure K)), h] at wℓ)
      (by simpa [t₀] using! pow ht (1 + a) 0) fun σ h => hσ σ h _
    rw [mul_nsmul, pow ht, t₁] at hr
    exact AddSubgroup.zmultiples_le_of_mem hr (mem_zmultiples_nsmul_iff.2 <|
      (hℓ.coprime_iff_not_dvd.2 hc').symm.of_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero h))
  · choose s hs using hdiv'
    let t (n : ℕ) : Pt (V.baseChange K) (AlgebraicClosure K) :=
      n.casesOn 0 fun n => (s^[n] ⟨P, hP⟩).1
    have ht (n) : ℓ • t (n + 1) = t n := by
      cases n
      · exact h
      · simpa [t, iterate_succ_apply'] using congrArg Subtype.val (hs _)
    refine ⟨t, rfl, rfl, ht, fun σ hσ n => ptMap_eq_of_mem_E₀ hA hσ (m := ℓ ^ n) (by simp [wℓ]) ?_
      (by simpa using! pow ht n 0)⟩
    cases n
    · exact zero_mem _
    · exact Subtype.prop _

end Map
