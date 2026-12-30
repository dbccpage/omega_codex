import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.Statements
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.NonAbelianNotEisenstein
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.EisensteinPointNullSeq
open ArtinGalois.Fam ArtinGaloisProofs.F8E_7a
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat IsFrob Rep)

variable {B : Base} {D : Datum B} {c : Coef B}

lemma eis_sys (ho : CoefficientRingProperties) (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hle : ∀ t, ‖f t‖ ≤ 1) (S : RamanujanSelberg.RealIsobaricSum D.K)
    (hN : S.rank = D.N) (i0 : Fin S.r) (ρ : Rep B.p 1)
    (hρev : ∀ᶠ w in cofinite, ∃ b, RamanujanSelberg.Sat w (S.f i0).φ b ∧
      ∀ (P : Ideal Zb) (g : AbsGaloisRat), P.IsMaximal → P.under (𝓞 D.K) = w.asIdeal → IsFrob D.K P g →
        B.iC ((ρ g⁻¹).val 0 0) = (b.map fun z => z * ((RamanujanSelberg.q w ^ (-S.x i0) : ℝ) : ℂ)).prod)
    (heig : ∀ᶠ w in cofinite, ∀ (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w),
      ∃ a : Multiset ℂ, S.HasIsobaricSatakeParameters w a ∧ ∀ i, 0 < i → i ≤ D.N →
        f (T D c n ⟨w, hw⟩ i) = B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (D.N - i)) * a.esymm i)) :
    ∀ᶠ w in cofinite, ∃ b : Fin S.r → Multiset ℂ, (∀ i, (b i).card = (S.f i).n) ∧
      levelPointPolynomialSystem n f w = hp B (∑ i, sh S w i (b i)) ∧ (∀ k, ‖(levelPointPolynomialSystem n f w).coeff k‖ ≤ 1) ∧ IsGaloisAvatarAt S i0 ρ w (b i0) := by
  filter_upwards [heig, hρev, (in_finite (D := D) n).compl_mem_cofinite] with w hw hb hin
  replace hin : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := hin
  obtain ⟨a, ⟨b, hbs, rfl⟩, hf⟩ := hw hin
  obtain ⟨b0, hb0, hb0'⟩ := hb
  refine ⟨b, fun i => (hbs i).1, ?_, ?_, isGaloisAvatarAt_congr_satake hb0 (hbs _) hb0'⟩
  · set a := ∑ i, sh S w i (b i) with ha
    have hca : a.card = D.N := by
      rw [ha, Multiset.card_sum, ← hN]
      exact Finset.sum_congr rfl fun i _ => (Multiset.card_map _ _).trans (hbs i).1
    have hs0 : B.iC.symm (Real.sqrt (RamanujanSelberg.q w) : ℂ) ≠ 0 := by
      rw [_root_.map_ne_zero, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
      exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
    set s := B.iC.symm (Real.sqrt (RamanujanSelberg.q w) : ℂ) with hsd
    have hs2 : ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p) = s ^ 2 := by
      rw [hsd, ← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ RamanujanSelberg.q w from Nat.cast_nonneg _)]
      simp [RamanujanSelberg.q]
    have hq : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) := by
      have hO : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : c.O) := by
        obtain ⟨⟨_, _, -, -, hu, -⟩, -⟩ := ho B c
        refine (hu _).2 ?_
        rw [SubringClass.coe_natCast, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
        exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (not_dvd w hin))
      simpa using (hO.map (algebraMap c.O (WeightIwasawaAlgebra D c))).map
        ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)))
    ext k
    rw [hp_eq, coeff_eulerPolynomial_eq_esymm, ← RingEquiv.coe_toRingHom, esymm_map, RingEquiv.coe_toRingHom, levelPointPolynomialSystem, dif_pos hin,
      coeff_map, LevelHeckePolynomial, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    rcases Nat.lt_or_ge k (D.N + 1) with hk | hk
    · rw [if_pos hk, map_mul, map_mul, map_pow, map_neg, map_one, mul_assoc]
      congr 1
      have hz : f (ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) (((k * (k - 1) / 2 : ℕ) : ℤ) - ((k * B.b : ℕ) : ℤ)))
          = (s ^ 2) ^ (((k * (k - 1) / 2 : ℕ) : ℤ) - ((k * B.b : ℕ) : ℤ)) := by
        obtain ⟨u, hu⟩ := hq
        rw [ringZPow, ← hs2, ← map_natCast f, ← hu]
        split_ifs with he
        · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg he]
        · rw [Ring.inverse_unit, map_pow, map_units_inv, inv_pow, ← zpow_natCast, ← _root_.zpow_neg,
            Int.toNat_of_nonneg (by omega), neg_neg]
      rw [hz]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [T, Multiset.esymm]
      · rw [hf k hk0 (by omega), map_mul, map_pow, ← hsd, ← mul_assoc, show D.N = 2 * B.b + 1 from B.hp,
          coef_id hs0 (Nat.le_of_lt_succ (B.hp ▸ hk : k < 2 * B.b + 1 + 1)), one_mul]
    · rw [if_neg (by omega), map_zero, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega)]
      simp
  · intro k
    rw [levelPointPolynomialSystem, dif_pos hin, coeff_map]
    exact hle _

lemma map_eisensteinInvariant_of_roots (he : ExistsEisensteinPolynomial) {N : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (H : R[X]) (α : Fin N → S)
    (h : H.map f = ∏ j, (1 - C (α j) * X)) : f (Eof N H) = ProperSubsetEulerProduct α := by
  rw [← (Classical.epsilon_spec (p := IsEisensteinPolynomial N) (he N)) S α, ← h, Eof, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_comp_left, Subsingleton.elim (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
  congr 1
  funext i
  exact (coeff_map f i).symm

lemma exists_fun {β : Type} {N : ℕ} (A : Multiset β) (h : A.card = N) :
    ∃ α : Fin N → β, Finset.univ.val.map α = A := by
  induction A using Quotient.inductionOn with
  | h l =>
    have hl : l.length = N := h
    subst hl
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

theorem eis [CanP] : ArtinGalois.Fam.F8E_7c.EisensteinPointVanishing := by
  intro ho he hn B D c n f w hle ⟨S, hr, hN, hρs, heig⟩ hw
  obtain ⟨ρ, hρ, hρev⟩ := hρs ⟨0, by omega⟩
  have hev := eis_sys ho n f hle S hN ⟨0, by omega⟩ ρ hρev heig
  have hna := core hn S hr hN ⟨0, by omega⟩ ρ hρ (levelPointPolynomialSystem n f) hev
  have hT : Tendsto w atTop cofinite := Nat.cofinite_eq_atTop ▸ hw.1.tendsto_cofinite
  let Q : ℕ → (Fin D.N → Ql B.p) → Prop := fun m α => levelPointPolynomialSystem n f (w m) = ∏ j, (1 - C (α j) * X)
  have hQ : ∀ᶠ m in atTop, ∃ α, Q m α := by
    filter_upwards [hT.eventually hev] with m hb
    obtain ⟨b, hc, hH, -, -⟩ := hb
    obtain ⟨α, hα⟩ := exists_fun (N := D.N) ((∑ i, sh S (w m) i (b i)).map B.iC.symm) (by
      rw [Multiset.card_map, Multiset.card_sum, ← hN]
      exact Finset.sum_congr rfl fun i _ => (Multiset.card_map _ _).trans (hc i))
    refine ⟨α, ?_⟩
    show _ = _
    rw [hH, hp_eq, ← hα, Multiset.map_map]
    rfl
  let α : ℕ → Fin D.N → Ql B.p := fun m => Classical.epsilon (Q m)
  have hα : ∀ᶠ m in atTop, Q m (α m) := hQ.mono fun m hm => Classical.epsilon_spec hm
  have h0 : Tendsto (fun m => ProperSubsetEulerProduct (α m)) atTop (𝓝 0) := by
    by_contra h
    exact hna ⟨w, α, hw, hα, h⟩
  refine h0.congr' ?_
  filter_upwards [hα, hT.eventually (in_finite (D := D) n).compl_mem_cofinite] with m hm hin
  have hin' : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w m) := hin
  rw [ArtinGalois.Fam.F8E_7c.aE, dif_pos hin']
  refine (map_eisensteinInvariant_of_roots he f _ _ ?_).symm
  have e := (dif_pos hin').symm.trans hm
  exact e

end ArtinGaloisProofs.EisensteinPointNullSeq

theorem ArtinGalois.Fam.F8E_7c.universalEisensteinPointVanishing_holds : ArtinGalois.Fam.F8E_7c.UniversalEisensteinPointVanishing := by
  unfold ArtinGalois.Fam.F8E_7c.UniversalEisensteinPointVanishing
  exact fun {_} => ArtinGaloisProofs.EisensteinPointNullSeq.eis
