import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
section
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace T
def PoincareDualityPairing₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (d : ℕ) {X : UnitarySimilitudeShimura.SmallScheme₃}
  (f : X ⟶ UnitarySimilitudeShimura.Sp κ), UnitarySimilitudeShimura.SP d f → EtaleCohomologyTheory.AllFin l X → ∀ {i j : ℕ}, i + j = 2 * d →
  ∃ b : (EtaleCohomologyTheory.W l).H X i →ₗ[ℚ_[l]] (EtaleCohomologyTheory.W l).H X j →ₗ[ℚ_[l]] ℚ_[l], (∀ x, (∀ y, b x y = 0) → x = 0) ∧
    ∀ (g : κ ≃+* κ) (γ : X ⟶ X) (c : ℤ_[l]), CategoryTheory.IsPullback γ f f (UnitarySimilitudeShimura.spectrumMap₂ g.toRingHom) →
      (∀ (n : ℕ) (ζ : κ), ζ ^ (l ^ n) = 1 → g ζ = ζ ^ (PadicInt.toZModPow n c : ZMod (l ^ n)).val) →
      ∀ x y, (c : ℚ_[l]) ^ d * b ((EtaleCohomologyTheory.W l).pull γ i x) ((EtaleCohomologyTheory.W l).pull γ j y) = b x y
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.TwistedPoincareDualityAnyRank
variable {l : ℕ} [Fact l.Prime] {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] {X Y : SmallScheme₂}
omit [IsAlgClosed κ] in
theorem hlk : (l : κ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
theorem subsingleton_cohomology_of_two_mul_lt₂ {f : X ⟶ Sp κ} {d : ℕ} (h : UnitarySimilitudeShimura.SP d f) (n i : ℕ) (hi : 2 * d < i) : Subsingleton (TorsionEtaleCohomology l X n i) := by
  cases n with
  | zero => exact TorsionEtaleCohomology.sub_zero i
  | succ n =>
    have hg := good_of_smoothProper (l := l) (R := κ) (hlk (l := l)).isUnit h n
    have := hg.cd (hlk (l := l) (κ := κ)) (one _ X) (i : ℤ) (by omega)
    exact (levelCohomologyEquiv (l := l) X (n + 1) i).injective.subsingleton
def tT0 (l : ℕ) [Fact l.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (d N : ℕ) : ∀ ⦃X : SmallScheme₂⦄ (_ : X ⟶ Sp κ),
    EtaleHypercohomology (done (ZMod (l ^ (N + 1))) X) (2 * d) →ₗ[ZMod (l ^ (N + 1))] ZMod (l ^ (N + 1)) :=
  (poincare_gal (Λ := ZMod (l ^ (N + 1))) (κ := κ) (hlk (l := l)) d).choose
theorem levelTrace_galois_twist_spec (l : ℕ) [Fact l.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (d N : ℕ) :
    (∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), Good (ZMod (l ^ (N + 1))) d f → Perfect (tT0 l κ d N f)) ∧
    ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), Good (ZMod (l ^ (N + 1))) d f → ∀ (σ : κ ≃+* κ) (γ : X ⟶ X),
      IsPullback γ f f (specMapOfRingHom₂ σ.toRingHom) → ∀ a : ℕ, (∀ ζ : κ, ζ ^ (l ^ (N + 1)) = 1 → σ ζ = ζ ^ a) →
      ∀ w : EtaleHypercohomology (done (ZMod (l ^ (N + 1))) X) (2 * d),
        (a : ZMod (l ^ (N + 1))) ^ d * tT0 l κ d N f ((DerivedArrowOver.u γ).act w _) = tT0 l κ d N f w :=
  have h := (poincare_gal (Λ := ZMod (l ^ (N + 1))) (κ := κ) (hlk (l := l)) d).choose_spec
  ⟨h.1, h.2.2⟩
def tS (d N : ℕ) (f : X ⟶ Sp κ) : TorsionEtaleCohomology l X (N + 1) (2 * d) →ₗ[ℤ_[l]] Zn l (N + 1) where
  toFun x := tT0 l κ d N f (levelCohomologyEquiv X (N + 1) (2 * d) x)
  map_add' x y := by rw [map_add, map_add]; rfl
  map_smul' r x := by rw [levelCohomologyEquiv_smul, map_smul]; rfl
theorem succLevelTrace_apply (d N : ℕ) (f : X ⟶ Sp κ) (x : TorsionEtaleCohomology l X (N + 1) (2 * d)) :
    tS d N f x = tT0 l κ d N f (levelCohomologyEquiv X (N + 1) (2 * d) x) := rfl
open Classical in
def tU (d N m : ℕ) (f : X ⟶ Sp κ) (y : TorsionEtaleCohomology l X m (2 * d)) : Zn l m :=
  if h : m ≤ N + 1 then (if hs : ∃ x, red X h _ x = y then Zn.r h (tS d N f hs.choose) else 0) else 0
theorem sub1 {d : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f) : ∀ n, Subsingleton (TorsionEtaleCohomology l X n (2 * d + 1)) :=
  fun n => subsingleton_cohomology_of_two_mul_lt₂ hf n _ (by omega)
theorem lowerLevelTrace_reduction {d N m : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f) (h : m ≤ N + 1) (x : TorsionEtaleCohomology l X (N + 1) (2 * d)) :
    tU d N m f (red X h _ x) = Zn.r h (tS d N f x) := by
  have hs : ∃ x', red X h _ x' = red X h _ x := ⟨x, rfl⟩
  unfold tU
  rw [dif_pos h, dif_pos hs]
  obtain ⟨z, hz⟩ := red_ker (2 * d) (sub1 hf) h (hs.choose - x) (by rw [map_sub, hs.choose_spec, sub_self])
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_smul, map_add, map_smul, pow_smul_zn_eq_zero, zero_add]
section
variable {d N m : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f)
include hf
theorem lowerLevelTrace_add (h : m ≤ N + 1) (y y' : TorsionEtaleCohomology l X m (2 * d)) :
    tU d N m f (y + y') = tU d N m f y + tU d N m f y' := by
  obtain ⟨x, rfl⟩ := red_surj (2 * d) (sub1 hf) h y
  obtain ⟨x', rfl⟩ := red_surj (2 * d) (sub1 hf) h y'
  rw [← map_add, lowerLevelTrace_reduction hf h, lowerLevelTrace_reduction hf h, lowerLevelTrace_reduction hf h, map_add, map_add]
theorem lowerLevelTrace_smul (h : m ≤ N + 1) (r : ℤ_[l]) (y : TorsionEtaleCohomology l X m (2 * d)) :
    tU d N m f (r • y) = r • tU d N m f y := by
  obtain ⟨x, rfl⟩ := red_surj (2 * d) (sub1 hf) h y
  rw [← map_smul, lowerLevelTrace_reduction hf h, lowerLevelTrace_reduction hf h, map_smul, map_smul]
end
open Classical in
def tT (l : ℕ) [Fact l.Prime] (d : ℕ) ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ) (m : ℕ) :
    TorsionEtaleCohomology l X m (2 * d) →ₗ[ℤ_[l]] Zn l m :=
  if hf : UnitarySimilitudeShimura.SP d f then
    { toFun := fun y => ultrafilterLimit₂ fun N => tU d N m f y
      map_add' := fun y y' => ultrafilterLimit_eq_of_eventually (((eventually_ge_atTopUltrafilter m).and ((ultrafilterLimit₂_spec fun N => tU d N m f y).and
        (ultrafilterLimit₂_spec fun N => tU d N m f y'))).mono fun N ⟨hN, h1, h2⟩ => by
          rw [lowerLevelTrace_add hf (by omega), h1, h2])
      map_smul' := fun r y => ultrafilterLimit_eq_of_eventually (((eventually_ge_atTopUltrafilter m).and
        (ultrafilterLimit₂_spec fun N => tU d N m f y)).mono fun N ⟨hN, h1⟩ => by
          rw [lowerLevelTrace_smul hf (by omega), h1]; rfl) }
  else 0
section
variable {d m : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f) (hfin : AllFin l X)
include hf
theorem tT_apply (y : TorsionEtaleCohomology l X m (2 * d)) : tT l d f m y = ultrafilterLimit₂ fun N => tU d N m f y := by
  rw [tT, dif_pos hf]; rfl
include hfin
theorem tT_ev (m : ℕ) : ∀ᶠ N in (atTopUltrafilter : Filter ℕ), ∃ h : m ≤ N + 1,
    ∀ x : TorsionEtaleCohomology l X (N + 1) (2 * d), tT l d f m (red X h _ x) = Zn.r h (tS d N f x) := by
  have := hfin m (2 * d)
  have hall : ∀ᶠ N in (atTopUltrafilter : Filter ℕ), ∀ y : TorsionEtaleCohomology l X m (2 * d), tU d N m f y = tT l d f m y :=
    Filter.eventually_all.2 fun y => by rw [tT_apply hf]; exact ultrafilterLimit₂_spec _
  refine ((eventually_ge_atTopUltrafilter m).and hall).mono fun N ⟨hN, h1⟩ => ⟨by omega, fun x => ?_⟩
  rw [← h1, lowerLevelTrace_reduction hf]
theorem tT_red (n m : ℕ) (e : m ≤ n) (x : TorsionEtaleCohomology l X n (2 * d)) :
    Zn.r e (tT l d f n x) = tT l d f m (red X e _ x) := by
  obtain ⟨N, ⟨h1, k1⟩, ⟨h2, k2⟩⟩ := ((tT_ev hf hfin n).and (tT_ev hf hfin m)).exists
  obtain ⟨x, rfl⟩ := red_surj (2 * d) (sub1 hf) h1 x
  rw [k1, red_red, k2, zn_r_r]
end
end DworkFamily.DworkGeometryAllRanks.TwistedPoincareDualityAnyRank
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.TwistedPoincareDualityAnyRank
variable {l : ℕ} [Fact l.Prime] {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] {X Y : SmallScheme₂}
theorem succLevelTrace_galois_pull {d N : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f) (g : κ ≃+* κ) (γ : X ⟶ X)
    (hγ : IsPullback γ f f (specMapOfRingHom₂ g.toRingHom)) (c : ℤ_[l])
    (hc : ∀ (n : ℕ) (ζ : κ), ζ ^ (l ^ n) = 1 → g ζ = ζ ^ (PadicInt.toZModPow n c : ZMod (l ^ n)).val)
    (x : TorsionEtaleCohomology l X (N + 1) (2 * d)) : c ^ d • tS d N f (ConstantSheafCohomology.pull γ _ _ x) = tS d N f x := by
  have key := (levelTrace_galois_twist_spec l κ d N).2 f (good_of_smoothProper (hlk (l := l)).isUnit hf N) g γ hγ _
    (hc (N + 1)) (levelCohomologyEquiv X (N + 1) (2 * d) x)
  have := neZero_prime_pow₄ (l := l) (N + 1)
  rw [ZMod.natCast_zmod_val, ← map_pow] at key
  rw [succLevelTrace_apply, succLevelTrace_apply, levelCohomologyEquiv_pull]
  exact key
theorem tT_gal {d : ℕ} (f : X ⟶ Sp κ) (hf : UnitarySimilitudeShimura.SP d f) (hfin : AllFin l X) (g : κ ≃+* κ) (γ : X ⟶ X)
    (hγ : IsPullback γ f f (specMapOfRingHom₂ g.toRingHom)) (c : ℤ_[l])
    (hc : ∀ (n : ℕ) (ζ : κ), ζ ^ (l ^ n) = 1 → g ζ = ζ ^ (PadicInt.toZModPow n c : ZMod (l ^ n)).val)
    (n : ℕ) (x : TorsionEtaleCohomology l X n (2 * d)) : c ^ d • tT l d f n (ConstantSheafCohomology.pull γ _ _ x) = tT l d f n x := by
  obtain ⟨N, h1, k1⟩ := (tT_ev hf hfin n).exists
  obtain ⟨x, rfl⟩ := red_surj (2 * d) (sub1 hf) h1 x
  have hp := ConstantSheafCohomology.pull_map γ (Zn.r h1) (2 * d) x
  change _ • tT l d f n (ConstantSheafCohomology.pull γ _ _ (red X h1 _ x)) = _
  rw [show ConstantSheafCohomology.pull γ (Zn l n) (2 * d) (red X h1 _ x) = red X h1 _ (ConstantSheafCohomology.pull γ _ _ x) from hp, k1, k1,
    ← map_smul, succLevelTrace_galois_pull hf g γ hγ c hc]
theorem eq_zero_of_succLevelTrace_mul_eq_zero {d : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f) (N : ℕ) (ρ : TorsionEtaleCohomology l X (N + 1) 0)
    (h : ∀ x : TorsionEtaleCohomology l X (N + 1) (2 * d), tS d N f (mulN (2 * d) (Nat.add_zero _) x ρ) = 0) : ρ = 0 := by
  have hperf := (levelTrace_galois_twist_spec l κ d N).1 f (good_of_smoothProper (hlk (l := l)).isUnit hf N)
  have : levelCohomologyEquiv X (N + 1) 0 ρ = 0 := by
    refine perf_inj hperf ((2 * d : ℕ) : ℤ) ((0 : ℕ) : ℤ) (by omega) _ fun w => ?_
    have := h ((levelCohomologyEquiv X (N + 1) (2 * d)).symm w)
    rw [succLevelTrace_apply, levelCohomologyEquiv_mul, AddEquiv.apply_symm_apply] at this
    exact this
  simpa using this
theorem tT_perf_core {d : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f) (hfin : AllFin l X) (M : ℕ) (r₀ : TorsionEtaleCohomology l X M 0)
    (hr : ∀ x₀ : TorsionEtaleCohomology l X M (2 * d), tT l d f M (mulN (2 * d) (Nat.add_zero _) x₀ r₀) = 0) : r₀ = 0 := by
  obtain ⟨N, hMN, hN⟩ := (tT_ev hf hfin M).exists
  obtain ⟨s, hs⟩ := exists_zn_r_section (l := l) hMN
  obtain ⟨r, hr'⟩ := (he0 X (Zn l (N + 1))).surjective ((he0 X (Zn l M) r₀).map s)
  have hv : ∀ p, he0 X (Zn l (N + 1)) r p = s (he0 X (Zn l M) r₀ p) := fun p => by rw [hr']; rfl
  have hred : red X hMN 0 r = r₀ := by
    apply (he0 X (Zn l M)).injective; ext q
    exact (he0_map (Zn.r hMN) r q).trans (by rw [hv, (hs _).1])
  have h0 : (l : ℤ_[l]) ^ (N + 1 - M) • r = 0 := eq_zero_of_succLevelTrace_mul_eq_zero hf N _ fun x => by
    rw [map_smul, map_smul]
    apply pow_smul_eq_zero_of_zn_r_eq_zero hMN
    rw [← hN, red_mul, hred]
    exact hr _
  apply (he0 X (Zn l M)).injective; ext q
  rw [map_zero]
  refine (hs _).2 ?_
  rw [← hv, ← LocallyConstant.smul_apply, ← map_smul, h0, map_zero]; rfl
theorem tT_perf {d : ℕ} (f : X ⟶ Sp κ) (hf : UnitarySimilitudeShimura.SP d f) (hfin : AllFin l X) (m : ℕ) :
    ∃ t' : EtaleHypercohomology (done (ZMod (l ^ (m + 1))) X) (2 * d) →ₗ[_] ZMod (l ^ (m + 1)),
      Perfect t' ∧ ∀ x, t' (levelCohomologyEquiv X (m + 1) (2 * d) x) = tT l d f (m + 1) x := by
  have := neZero_prime_pow₄ (l := l) (m + 1)
  let t' : EtaleHypercohomology (done (ZMod (l ^ (m + 1))) X) (2 * d) →ₗ[ZMod (l ^ (m + 1))] ZMod (l ^ (m + 1)) :=
    { toFun := fun w => tT l d f (m + 1) ((levelCohomologyEquiv X (m + 1) (2 * d)).symm w)
      map_add' := fun w w' => by rw [map_add, map_add]; rfl
      map_smul' := fun c w => by
        have hc : (PadicInt.toZModPow (m + 1) (c.val : ℤ_[l]) : ZMod (l ^ (m + 1))) = c := by
          rw [map_natCast, ZMod.natCast_zmod_val]
        have hs : (levelCohomologyEquiv X (m + 1) (2 * d)).symm (c • w) = (c.val : ℤ_[l]) • (levelCohomologyEquiv X (m + 1) (2 * d)).symm w := by
          apply (levelCohomologyEquiv X (m + 1) (2 * d)).injective
          rw [levelCohomologyEquiv_smul, hc, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        rw [hs, map_smul]
        exact congrArg (fun a : ZMod (l ^ (m + 1)) => HMul.hMul (β := ZMod (l ^ (m + 1))) a _) hc }
  refine ⟨t', perfect_of_inj (hlk (l := l) (κ := κ)) (good_of_smoothProper (hlk (l := l)).isUnit hf m) rfl t' ?_,
    fun x => ?_⟩
  · intro r hr
    have h0 := tT_perf_core hf hfin (m + 1) ((levelCohomologyEquiv X (m + 1) 0).symm r) fun x₀ => by
      have h1 := hr (levelCohomologyEquiv X (m + 1) (2 * d) x₀)
      have h2 : t' (levelCohomologyEquiv X (m + 1) (2 * d) (mulN (2 * d) (Nat.add_zero _) x₀ ((levelCohomologyEquiv X (m + 1) 0).symm r))) = 0 := by
        rw [levelCohomologyEquiv_mul, AddEquiv.apply_symm_apply]; exact h1
      change tT l d f (m + 1) ((levelCohomologyEquiv X (m + 1) (2 * d)).symm (levelCohomologyEquiv X (m + 1) (2 * d) _)) = 0 at h2
      rwa [AddEquiv.symm_apply_apply] at h2
    have := congrArg (levelCohomologyEquiv X (m + 1) 0) h0
    rwa [AddEquiv.apply_symm_apply, map_zero] at this
  · change tT l d f (m + 1) ((levelCohomologyEquiv X (m + 1) (2 * d)).symm (levelCohomologyEquiv X (m + 1) (2 * d) x)) = _
    rw [AddEquiv.symm_apply_apply]
section nd
variable {d : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f) (hfin : AllFin l X)
include hf hfin
theorem nondeg₂ {n i j : ℕ} (h : i + j = 2 * d) (y : TorsionEtaleCohomology l X n j) (hy : ∀ x : TorsionEtaleCohomology l X n i, tT l d f n (mulN _ h x y) = 0) :
    y = 0 := by
  cases n with
  | zero => exact (TorsionEtaleCohomology.sub_zero j).elim _ _
  | succ n =>
    obtain ⟨t', hp, ht'⟩ := tT_perf f hf hfin n
    have : levelCohomologyEquiv X (n + 1) j y = 0 := by
      refine perf_inj hp (i : ℤ) (j : ℤ) (by omega) _ fun w => ?_
      have := hy ((levelCohomologyEquiv X (n + 1) i).symm w)
      rw [← ht', levelCohomologyEquiv_mul, AddEquiv.apply_symm_apply] at this
      exact this
    simpa using this
theorem nondeg₁ {n i j : ℕ} (h : i + j = 2 * d) (x : TorsionEtaleCohomology l X n i) (hx : ∀ y : TorsionEtaleCohomology l X n j, tT l d f n (mulN _ h x y) = 0) :
    x = 0 := by
  refine nondeg₂ hf hfin (i := j) (j := i) (by omega) x fun y => ?_
  have := hx y
  rw [mulN_comm, map_smul] at this
  have h2 := congrArg (((-1 : ℤ_[l]) ^ (i * j)) • ·) this
  simp only [smul_zero, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h2
  rw [← h2]
end nd
end DworkFamily.DworkGeometryAllRanks.TwistedPoincareDualityAnyRank
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.TwistedPoincareDualityAnyRank
variable {l : ℕ} [Fact l.Prime] {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] {X : SmallScheme₂}
def tP {d : ℕ} (f : X ⟶ Sp κ) {i j : ℕ} (h : i + j = 2 * d) (n : ℕ) :
    IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X j →ₗ[ℤ_[l]] Zn l n :=
  ((mulN _ h).compl₁₂ (adicLimitEval X i n) (adicLimitEval X j n)).compr₂ (tT l d f n)
theorem tracePairing_apply₂ {d : ℕ} (f : X ⟶ Sp κ) {i j : ℕ} (h : i + j = 2 * d) (n : ℕ)
    (x : IntegralAdicCohomology l X i) (y : IntegralAdicCohomology l X j) : tP f h n x y = tT l d f n (mulN _ h (x.1 n) (y.1 n)) := rfl
theorem tracePairing_reduction {d : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f) (hfin : AllFin l X) {i j : ℕ}
    (h : i + j = 2 * d) (n m : ℕ) (e : m ≤ n) (x : IntegralAdicCohomology l X i) (y : IntegralAdicCohomology l X j) :
    Zn.r e (tP f h n x y) = tP f h m x y := by
  rw [tracePairing_apply₂, tracePairing_apply₂, tT_red hf hfin n m e, red_mul, x.2 n m e, y.2 n m e]
theorem poincare_pairing_galois_twist_aux {d : ℕ} {f : X ⟶ Sp κ} (hf : UnitarySimilitudeShimura.SP d f) (hfin : AllFin l X) {i j : ℕ} (h : i + j = 2 * d) :
    ∃ b : (W l).H X i →ₗ[ℚ_[l]] (W l).H X j →ₗ[ℚ_[l]] ℚ_[l], (∀ x, (∀ y, b x y = 0) → x = 0) ∧
      ∀ (g : κ ≃+* κ) (γ : X ⟶ X) (c : ℤ_[l]), IsPullback γ f f (UnitarySimilitudeShimura.spectrumMap₂ g.toRingHom) →
        (∀ (n : ℕ) (ζ : κ), ζ ^ (l ^ n) = 1 → g ζ = ζ ^ (PadicInt.toZModPow n c : ZMod (l ^ n)).val) →
        ∀ x y, (c : ℚ_[l]) ^ d * b ((W l).pull γ i x) ((W l).pull γ j y) = b x y := by
  obtain ⟨⟨B, b⟩, ⟨h1, h2⟩, -⟩ := exists_limit_pairing (tP (κ := κ) (l := l) f h) (tracePairing_reduction hf hfin h)
  simp only at h1 h2
  refine ⟨b, fun x hx => AllFin.nondeg hfin i j (fun n => (mulN _ h).compr₂ (tT l d f n))
    (fun n x hx => nondeg₁ hf hfin h x hx) B h1 _ h2 x hx, fun g γ c hγ hc x y => ?_⟩
  refine padic_bilinear_apply_eq_of_one_tmul (((c : ℚ_[l]) ^ d) • (b.comp ((W l).pull γ i)).compl₂ ((W l).pull γ j)) b
    (fun x y => ?_) x y
  change (c : ℚ_[l]) ^ d *
    b (1 ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull γ (Zn l n) i) x) (1 ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull γ (Zn l n) j) y) = _
  rw [h2, h2]
  have key : c ^ d * B ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull γ (Zn l n) i) x) ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull γ (Zn l n) j) y) = B x y := by
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [map_mul, h1, h1, tracePairing_apply₂, tracePairing_apply₂, IntegralAdicCohomology.pull_apply, IntegralAdicCohomology.pull_apply, ← pull_mulN]
    exact tT_gal f hf hfin g γ hγ c hc n _
  rw [← key, PadicInt.coe_mul, PadicInt.coe_pow]
end DworkFamily.DworkGeometryAllRanks.TwistedPoincareDualityAnyRank
namespace DworkFamily.DworkGeometryAllRanks
theorem poincare_duality_galois_twist_allRanks : T.PoincareDualityPairing₂ := by
  intro l _ κ _ _ _ d X f hf hfin i j h
  exact TwistedPoincareDualityAnyRank.poincare_pairing_galois_twist_aux hf hfin h
end DworkFamily.DworkGeometryAllRanks
end
end
