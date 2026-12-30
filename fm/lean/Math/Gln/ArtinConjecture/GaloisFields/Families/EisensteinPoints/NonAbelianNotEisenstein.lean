import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8E_7a
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat IsFrob Rep)

variable {B : Base} {D : Datum B}

abbrev sh (S : RamanujanSelberg.RealIsobaricSum D.K) (w : RamanujanSelberg.Pl D.K) (i : Fin S.r) (b : Multiset ℂ) : Multiset ℂ :=
  b.map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-S.x i) : ℝ) : ℂ)

def IsGaloisAvatarAt (S : RamanujanSelberg.RealIsobaricSum D.K) (i : Fin S.r) (ρ : Rep B.p 1) (w : RamanujanSelberg.Pl D.K) (b : Multiset ℂ) : Prop :=
  ∀ (P : Ideal Zb) (g : AbsGaloisRat), P.IsMaximal → P.under (𝓞 D.K) = w.asIdeal → IsFrob D.K P g →
    B.iC ((ρ g⁻¹).val 0 0) = (sh S w i b).prod

lemma hp_eq (a : Multiset ℂ) : hp B a = ((a.map B.iC.symm).map fun z => 1 - C z * X).prod := by
  rw [hp, Multiset.map_map]; rfl

lemma esymm_map {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (a : Multiset R) (k : ℕ) :
    (a.map g).esymm k = g (a.esymm k) := by
  simp [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map, map_multiset_prod]

lemma sat_prod {n : ℕ} {φ : RamanujanSelberg.G D.K n → ℂ} (hφ : φ ≠ 0) {w : RamanujanSelberg.Pl D.K} {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat w φ a) (hb : RamanujanSelberg.Sat w φ b) : a.prod = b.prod := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hφ
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer D.K
  have h0 : (algebraMap D.K (w.adicCompletion D.K) π) ≠ 0 := fun h => by
    rw [map_eq_zero] at h; rw [h, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  have hu : RamanujanSelberg.Unif w (Units.mk0 _ h0) := by
    show Valued.v (algebraMap D.K (w.adicCompletion D.K) π) = _
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w π).trans hπ
  have e : a.esymm n = b.esymm n := by
    have := (ha.2.2 _ hu n le_rfl g).symm.trans (hb.2.2 _ hu n le_rfl g)
    simpa [hg, show φ g ≠ 0 from hg] using this
  calc a.prod = a.esymm n := by simp [Multiset.esymm, ← ha.1]
    _ = b.esymm n := e
    _ = b.prod := by simp [Multiset.esymm, ← hb.1]

lemma isGaloisAvatarAt_congr_satake {S : RamanujanSelberg.RealIsobaricSum D.K} {i : Fin S.r} {ρ : Rep B.p 1} {w : RamanujanSelberg.Pl D.K} {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat w (S.f i).φ a) (hb : RamanujanSelberg.Sat w (S.f i).φ b) (h : IsGaloisAvatarAt S i ρ w a) : IsGaloisAvatarAt S i ρ w b := by
  intro P g h1 h2 h3
  rw [h P g h1 h2 h3]
  simp only [sh, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', ha.1, hb.1,
    sat_prod (S.f i).cusp.ne ha hb]

lemma core (hn : Null_ex) (S : RamanujanSelberg.RealIsobaricSum D.K) (hr : 2 ≤ S.r) (hN : S.rank = D.N) (i0 : Fin S.r) (ρ : Rep B.p 1)
    (hρ : DworkFamily.St.IsRep D.K ρ) (H : RamanujanSelberg.Pl D.K → (Ql B.p)[X])
    (h : ∀ᶠ w in cofinite, ∃ b : Fin S.r → Multiset ℂ, (∀ i, (b i).card = (S.f i).n) ∧
      H w = hp B (∑ i, sh S w i (b i)) ∧ (∀ k, ‖(H w).coeff k‖ ≤ 1) ∧ IsGaloisAvatarAt S i0 ρ w (b i0)) :
    ¬ NonAbS D.N H := by
  rintro ⟨w, α, hw, hα, hE⟩
  refine hE ?_
  choose P g hPg using fun m => exists_lies (w m)
  have ht := (hn B.p D.K).1 ρ w P g hρ hw fun m => hPg m
  have hz : Tendsto (fun m => ‖1 - (ρ (g m)⁻¹).val 0 0‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : Ql B.p))).sub ht).norm
  refine squeeze_zero_norm' ?_ hz
  have hev : ∀ᶠ m in (atTop : Filter ℕ), ∃ b : Fin S.r → Multiset ℂ, (∀ i, (b i).card = (S.f i).n) ∧
      H (w m) = hp B (∑ i, sh S (w m) i (b i)) ∧ (∀ k, ‖(H (w m)).coeff k‖ ≤ 1) ∧ IsGaloisAvatarAt S i0 ρ (w m) (b i0) := by
    rw [← Nat.cofinite_eq_atTop]; exact hw.1.tendsto_cofinite.eventually h
  filter_upwards [hα, hev] with m hm hb
  obtain ⟨b, hc, hH, hint, hav⟩ := hb
  let A : Fin S.r → Multiset (Ql B.p) := fun i => (sh S (w m) i (b i)).map B.iC.symm
  have hA : (∑ i, sh S (w m) i (b i)).map B.iC.symm = ∑ i, A i :=
    map_sum (Multiset.mapAddMonoidHom B.iC.symm) _ _
  have hcA : ∀ i, (A i).card = (S.f i).n := fun i => by simp [A, hc]
  have hcs : (∑ i, A i).card = D.N := by
    rw [Multiset.card_sum, ← hN]; exact Finset.sum_congr rfl fun i _ => hcA i
  have hp1 : ((Finset.univ.val.map (α m)).map fun z => 1 - C z * X).prod = H (w m) := by
    rw [hm, Multiset.map_map]; rfl
  have he : Finset.univ.val.map (α m) = ∑ i, A i := mult_ext (by simp [hcs]) (by
    rw [hp1, hH, hp_eq, hA])
  obtain ⟨J, -, hJ⟩ := exists_sub Finset.univ (α m) (A i0)
    (he ▸ Finset.single_le_sum (fun i _ => Multiset.zero_le (A i)) (Finset.mem_univ i0))
  have hJc : J.card = (S.f i0).n := by rw [← hcA i0, ← hJ]; simp
  have hlt : (S.f i0).n < D.N := by
    obtain ⟨i1, hi1⟩ : ∃ i1 : Fin S.r, i1 ≠ i0 := by
      have : Nontrivial (Fin S.r) := Fin.nontrivial_iff_two_le.2 hr
      exact exists_ne i0
    rw [← hN, RamanujanSelberg.RealIsobaricSum.rank]
    exact Finset.single_lt_sum (f := fun i => (S.f i).n) hi1 (Finset.mem_univ _) (Finset.mem_univ _) (S.f i1).pos
      fun _ _ _ => Nat.zero_le _
  have hint' : ∀ i, ‖α m i‖ ≤ 1 := fun i =>
    norm_le_one_of_eulerPolynomial_coeff_le _ (fun k => hp1 ▸ hint k) _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  refine (norm_eisensteinProduct_le_factor (α m) hint' J ?_ ?_).trans (le_of_eq ?_)
  · rintro rfl; have := (S.f i0).pos; simp at hJc; omega
  · rintro rfl; simp at hJc; omega
  · congr 2
    show (J.val.map (α m)).prod = _
    rw [hJ, ← map_multiset_prod, ← hav (P m) (g m) (hPg m).1.1 (hPg m).1.2 (hPg m).2, RingEquiv.symm_apply_apply]

lemma l7s (hn : Null_ex) : L7s := by
  intro B D S H hr hN hS h
  obtain ⟨ρ, hρ, hev⟩ := (hS ⟨0, by omega⟩).2
  refine core hn S hr hN ⟨0, by omega⟩ ρ hρ H ?_
  filter_upwards [h, hev] with w hw he
  obtain ⟨⟨a, ⟨b, hb, rfl⟩, hH⟩, hint⟩ := hw
  exact ⟨b, fun i => (hb i).1, hH, hint, fun P g h1 h2 h3 => he P g _ h1 h2 h3 (hb _)⟩

lemma in_finite (n : ℕ) : {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}.Finite := by
  have hf : (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n : Set (RamanujanSelberg.Pl D.F)).Finite := by
    refine D.S0.finite_toSet.union ?_
    unfold Datum.AuxiliaryPlaceSet₂
    split
    · exact Set.finite_empty
    · exact Set.finite_range _
  have e : {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} = ⋃ v ∈ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n : Set (RamanujanSelberg.Pl D.F)), {w | PlaceLiesAbove w v} := by
    ext w; simp [Datum.LiesAbovePlaceSet₂]
  rw [e]
  refine hf.biUnion fun v _ => ?_
  have hm : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hI : Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 D.K)} ≠ 0 := by simpa using hm
  refine (Ideal.finite_factors hI).subset fun w hw => Ideal.dvd_span_singleton.2 ?_
  obtain ⟨P, -, h1, h2⟩ := hw
  have := Ideal.absNorm_mem v.asIdeal
  generalize Ideal.absNorm v.asIdeal = k at this ⊢
  rw [← h2, Ideal.mem_comap, map_natCast] at this
  rw [← h1, Ideal.mem_comap, map_natCast]
  exact this

lemma not_dvd {n : ℕ} (w : RamanujanSelberg.Pl D.K) (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) :
    ¬ B.p ∣ Ideal.absNorm w.asIdeal := by
  intro hd
  have hpp : B.p.Prime := Fact.out
  have := w.isMaximal
  let F := 𝓞 D.K ⧸ w.asIdeal
  let _ : Field F := Ideal.Quotient.field _
  have : Finite F := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ := Fintype.ofFinite F
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hd
  have h0 : (B.p : F) = 0 := by
    have := (prime_dvd_char_iff_dvd_card (R := F) B.p).2 hd
    exact (ringChar.spec F B.p).2 ((Nat.prime_dvd_prime_iff_eq hpp (CharP.char_is_prime F _)).1 this).symm.dvd
  have hmem : (B.p : 𝓞 D.K) ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact h0
  obtain ⟨P, f, ⟨hP, hu⟩, -⟩ := exists_lies w
  have hPp : (B.p : Zb) ∈ P := by
    rw [← hu] at hmem; exact (CharactersWithLocalConditions.nat_mem_under D.K P _).1 hmem
  have := hP
  exact hw ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.F P, Or.inl (D.hS0 _ ((CharactersWithLocalConditions.nat_mem_under D.F P _).2 hPp)), P, hP, hu, rfl⟩

lemma coef_id {s : Ql B.p} (hs : s ≠ 0) {i : ℕ} (hi : i ≤ 2 * B.b + 1) :
    (s ^ 2) ^ (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) * s ^ (i * (2 * B.b + 1 - i)) = 1 := by
  have e : 2 * (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) + ((i * (2 * B.b + 1 - i) : ℕ) : ℤ) = 0 := by
    have h2 : 2 * ((i * (i - 1) / 2 : ℕ) : ℤ) = ((i * (i - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self i).two_dvd
    rcases i with _ | i
    · simp
    · rw [mul_sub, h2, Nat.add_sub_cancel, Nat.cast_mul (i + 1) (2 * B.b + 1 - (i + 1)), Nat.cast_sub hi]
      push_cast; ring
  rw [← zpow_natCast s 2, ← _root_.zpow_mul, ← zpow_natCast s (i * _), ← zpow_add₀ hs, Nat.cast_ofNat, e, zpow_zero]

lemma l7a (ho : CoefficientRingProperties) (hn : Null_ex) : L7a := by
  intro B D c H Cc _ n χ f _ hμ hev hocc hna ⟨S, hr, hN, hρs, heig⟩
  obtain ⟨ρ, hρ, hρev⟩ := hρs ⟨0, by omega⟩
  refine core hn S hr hN ⟨0, by omega⟩ ρ hρ (levelPointPolynomialSystem n f) ?_ hna
  filter_upwards [heig, hρev, (in_finite (D := D) n).compl_mem_cofinite] with w hw hb hin
  replace hin : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := hin
  obtain ⟨a, ⟨b, hbs, rfl⟩, hf⟩ := hw hin
  obtain ⟨b0, hb0, hb0'⟩ := hb
  have hle : ∀ t, ‖f t‖ ≤ 1 := norm_le_one_of_occurs_finiteOrder Cc hμ hev hocc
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

end ArtinGaloisProofs.F8E_7a

theorem ArtinGalois.Fam.not_eisenstein_of_nonAbelian_occurring : ArtinGalois.Fam.EisensteinLocusFirstImplication :=
  fun ho _ hn => ⟨ArtinGaloisProofs.F8E_7a.l7s hn, ArtinGaloisProofs.F8E_7a.l7a ho hn⟩
