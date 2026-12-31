import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Constants
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.GoursatWithBounds
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.PartnerVarieties

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Filter Matrix PadicInt ProP.Family ProP.Family.Varieties ProP.Count ProP.Index ProP.Index.Package

namespace Partners
variable {l g : ℕ} [Fact l.Prime] {I : Type} {X : I → Mat g ℂ} (hl : l ≠ 2)

def jointAction (hX : ∀ i, IsPeriodMatrix (X i)) (D : Subgroup (ℂ ≃+* ℂ))
    (hD : ∀ σ ∈ D, ∀ i, IsConjugate σ (X i) (X i)) : D →* I → Mat (g + g) ℤ_[l] where
  toFun σ i := tate l (X i) σ
  map_one' := funext fun i => tate_eq hl (hX i) (isTateMatrix_one (hX i))
  map_mul' σ τ := funext fun i => tate_mul hl (hX i) (hD σ σ.2 i) (hD τ τ.2 i)

theorem exists_hasLeadingDigit_tate [DecidableEq I] (hX : ArePartners l X) (i : I) (w : Fin (g + g) → ZMod l) :
    ∃ σ, ∀ k, IsConjugate σ (X k) (X k) ∧
      HasLeadingDigit 2 (tate l (X k) σ) ((Pi.single i (rootVector w) : I → _) k) := by
  obtain ⟨v, rfl⟩ := (ZMod.ringHom_surjective (toZMod (p := l))).comp_left w
  obtain ⟨σ, h⟩ := hX.2 (fun k => (symplecticTransvection v (l ^ 2 * if k = i then 1 else 0)).map (toZModPow 3))
    fun k => map_one (toZModPow (p := l) 3) ▸ (hasMultiplier_symplecticTransvection _ _).map _
  refine ⟨σ, fun k => ⟨(h k).1, ?_⟩⟩
  obtain ⟨W, e⟩ := map_toZModPow_eq_iff.1 (h k).2
  obtain ⟨Z, e', hZ⟩ := hasLeadingDigit_transvection (c := 2) v (if k = i then 1 else 0)
  exact ⟨Z + (l : ℤ_[l]) • W, by rw [e, e']; module, by simp [hZ, Pi.single_apply]⟩

theorem single_mem_leadingTerms [DecidableEq I] (hX : ArePartners l X) (D : Subgroup (ℂ ≃+* ℂ))
    (hD : ∀ σ ∈ D, ∀ i, IsConjugate σ (X i) (X i)) {s : ℕ}
    (small : ∀ σ : ℂ ≃+* ℂ, ∃ k, 0 < k ∧ k ≤ s ∧ ∃ σ' ∈ D, ∀ c, IsAlgebraic ℚ c → σ' c = (σ ^ k) c)
    (i : I) (w : Fin (g + g) → ZMod l) :
    Pi.single i (rootVector w) ∈ leadingTerms (jointAction hl (fun i => (hX.1 i).1) D hD) ⊤ (2 + Nat.log l s) := by
  have prime : l.Prime := Fact.out
  obtain ⟨σ, hσ⟩ := exists_hasLeadingDigit_tate hX i w
  obtain ⟨k, pos, le, σ', mem, agree⟩ := small σ
  have power (x) : tate l (X x) σ' = tate l (X x) σ ^ k := by
    simpa [ProP.Count.shift] using shift_tate_mul_hom (τ := 1) (n := 0) hl (hX.1 x).1 (hX.1 x) (isHom_one _)
      (fun _ => by simpa using (hσ x).1) (fun _ => by simpa using hD σ' mem x) agree 0
  obtain ⟨e, q, coprime, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' l prime.ne_one
  refine leadingTerms_mono (a := 2 + e) _ le_rfl (by omega) (Nat.add_le_add_left
    (Nat.le_log_of_pow_le prime.one_lt ((Nat.le_of_dvd pos (dvd_mul_right _ _)).trans le)) 2) ?_
  rw [← Submodule.smul_mem_iff _ (mt (ZMod.natCast_eq_zero_iff q l).1 coprime), Nat.cast_smul_eq_nsmul]
  refine ⟨⟨σ', mem⟩, trivial, fun x => ?_⟩
  have := ((hσ x).2.pow_prime_pow le_rfl e).pow (by omega) q
  rwa [← pow_mul, ← power] at this

end Partners

open Partners in
theorem partnersAreIndependent {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) : PartnersAreIndependent ι := by
  classical
  intro l g _ S Ψ G₀ I J _ _ ⟨k₀⟩ X Ω hl hg hG₀ hX hΩ
  have defined (i) : IsVarietyOver S (X i) :=
    ⟨(hX.1 i).1, fun β β' => algebraicOver_mono S.empty_subset ((hX.1 i).2 β β')⟩
  obtain ⟨G, sub, hG, fixes⟩ := exists_superset ((eventually_all.2 fun i => eventually_isConjugate (defined i)).and
    (eventually_all.2 fun k => eventually_tate hl (hΩ k) 2)) hG₀
  let D j := decompositionGroup G (Ψ.map j)
  have hD (j σ) (h : σ ∈ D j) := fixes σ h.choose_spec.1
  let ρ j := jointAction hl (fun i => (hX.1 i).1) (D j) fun σ h => (hD j σ h).1
  let π j := jointAction hl (fun k => (hΩ k).1) (D j) fun σ h k => ((hD j σ h).2 k).1
  have weil {Y : Mat g ℂ} {σ} (h : IsPeriodMatrix Y) (k : IsConjugate σ Y Y) :=
    multiplier_of_isTateMatrix hl h h k (isTateMatrix_tate l h k)
  obtain ⟨bad, key⟩ := Ultrafilter.eventually_exists_iff.1 <| (constantFieldIsSmall ι S Ψ G hG).mono fun j small =>
    exists_finset_transvections (c := 2 + Nat.log l (Ψ.scale j)) (ρ j) (π j) hl hg
      (fun σ => (mem_level _).2 fun k => ((hD j σ σ.2).2 k).2) (Nat.le_add_right _ _)
      (fun σ i => ⟨_, k₀, weil (defined i).1 ((hD j σ σ.2).1 i), weil (hΩ k₀).1 ((hD j σ σ.2).2 k₀).1⟩)
      (single_mem_leadingTerms hl hX (D j) _ small)
  refine ⟨bad, 4, key.exists.elim fun _ h => h.1, fun K _ => ?_⟩
  obtain ⟨m, pos, fixesField⟩ := Periods.exists_pow_fixes K
  obtain ⟨e, associated⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (Nat.cast_ne_zero.2 pos.ne') (irreducible_p (p := l))
  obtain ⟨q, hq⟩ := associated.dvd
  filter_upwards [key, Ψ.tendsto_scale.eventually_gt_atTop (l ^ (e + 6))] with j key large
  refine ⟨e + 3 * (2 + Nat.log l (Ψ.scale j)), ?_, fun v a N => ?_⟩
  · calc _ = l ^ (e + 6) * (l ^ Nat.log l (Ψ.scale j)) ^ 3 := by ring
      _ ≤ Ψ.scale j * Ψ.scale j ^ 3 := by gcongr; exact Nat.pow_log_le_self _ large.ne_bot
      _ = _ := by ring
  obtain ⟨σ, hσ, h⟩ := key.2 v (q * a ·) N
  refine ⟨(σ ^ m).1, decompositionSet_anti sub (σ ^ m).2, fixesField σ, (mem_level _).1 (pow_mem hσ m), fun i hi => ?_⟩
  change (ρ j (σ ^ m) i).map _ = _
  rw [map_pow, Pi.pow_apply, Matrix.map_pow, h i hi, ← Matrix.map_pow, symplecticTransvection_pow, pow_add _ e, hq]
  congr 2
  ring

end MainClauses.AnabelianReciprocity.ProP.Two.Count
