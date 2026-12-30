import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.FrobeniusPowers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.GoodPlace
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Tempered
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField DworkFamily.St Polynomial
namespace ArtinAllFieldsProofs.DeterminantChebotarev

variable {p : ℕ} [Fact p.Prime]

theorem exists_normal (k : Fld) [NumberField k] (U : Set AbsGaloisRat) (hU : U ∈ nhds (1 : AbsGaloisRat)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ k ≤ N ∧ CharactersWithLocalConditions.GalOver ⊥ N ∧ (N.fixingSubgroup : Set AbsGaloisRat) ⊆ U := by
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU
  haveI := hE
  haveI : FiniteDimensional ℚ k := inferInstance
  refine ⟨IntermediateField.normalClosure ℚ (E ⊔ k : Fld) Qb, inferInstance, ?_, ⟨bot_le, ?_⟩, ?_⟩
  · exact le_sup_right.trans (IntermediateField.le_normalClosure _)
  · intro g _ h hh
    have hn : (IntermediateField.normalClosure ℚ (E ⊔ k : Fld) Qb).fixingSubgroup.Normal := inferInstance
    exact hn.conj_mem h hh g
  · exact (SetLike.coe_subset_coe.2 <| IntermediateField.fixingSubgroup_antitone
      (le_sup_left.trans (IntermediateField.le_normalClosure _))).trans hEU

theorem factor_mem {R : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime) {M : ℕ} (hM : M ≠ 0)
    (h : (M : R) ∈ P) : ∃ l ∈ M.primeFactors, (l : R) ∈ P := by
  induction M using Nat.recOnMul with
  | zero => exact absurd rfl hM
  | one => exact absurd ((P.eq_top_iff_one).2 (by simpa using h)) hP.ne_top
  | prime l hl => exact ⟨l, by simp [hl.primeFactors], h⟩
  | mul a b iha ihb =>
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 hM
    rw [Nat.cast_mul] at h
    rw [Nat.primeFactors_mul ha hb]
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨l, hl, h'⟩ := iha ha h
      exact ⟨l, Finset.mem_union_left _ hl, h'⟩
    · obtain ⟨l, hl, h'⟩ := ihb hb h
      exact ⟨l, Finset.mem_union_right _ hl, h'⟩

theorem card_le_of_pow_eq {R : Type*} [CommRing R] [IsDomain R] {q : ℕ} (hq : 1 < q) (T : Finset R)
    (hT : ∀ t ∈ T, t ^ q = t) : T.card ≤ q := by
  classical
  have hd : (X ^ q - X : R[X]).natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  have hne : (X ^ q - X : R[X]) ≠ 0 := fun h => by simp [h] at hd; omega
  have hsub : T ⊆ (X ^ q - X : R[X]).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, hT t ht, sub_self]
  exact ((Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))).trans_eq hd

theorem deg_one (k : Fld) [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal) {φ : AbsGaloisRat}
    (hF : CharactersWithLocalConditions.IsFrob ⊥ P φ) (hk : φ ∈ Gal k) :
    WeilDeligneTheory.IsDeg k P φ 1 ∧ P.under (𝓞 k) ≠ ⊥ ∧
      ∀ x : 𝓞 k, ∃ y : 𝓞 k, (∀ σ : k ≃+* k, σ (y : k) = y) ∧ x - y ∈ P.under (𝓞 k) := by
  classical
  haveI := hP.isPrime
  obtain ⟨-, hfr⟩ := hF
  set q : ℕ := Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) with hq
  have hq0 : q ≠ 0 := by
    intro h0
    have := hfr 0
    rw [h0, smul_zero, pow_zero, zero_sub, neg_mem_iff] at this
    exact hP.ne_top ((P.eq_top_iff_one).2 this)
  have fixed : ∀ (F : Fld), φ ∈ IntermediateField.fixingSubgroup F → ∀ x : 𝓞 F,
      Ideal.Quotient.mk (P.under (𝓞 F)) x ^ q = Ideal.Quotient.mk (P.under (𝓞 F)) x := by
    intro F hF' x
    have h1 := hfr (algebraMap (𝓞 F) Zb x)
    have h2 : φ • algebraMap (𝓞 F) Zb x = algebraMap (𝓞 F) Zb x :=
      Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hF' _ (x : F).2)
    rw [h2] at h1
    rw [← map_pow, Ideal.Quotient.eq, Ideal.under, Ideal.mem_comap, map_sub, map_pow, ← neg_mem_iff, neg_sub]
    exact h1
  let i : 𝓞 (⊥ : Fld) →+* 𝓞 k :=
    RingOfIntegers.mapRingHom (IntermediateField.inclusion (bot_le : (⊥ : Fld) ≤ k))
  have hi : P.under (𝓞 (⊥ : Fld)) = (P.under (𝓞 k)).comap i := rfl
  let f := Ideal.quotientMap (P.under (𝓞 k)) i (le_of_eq hi)
  have hinj : Function.Injective f := Ideal.quotientMap_injective' (le_of_eq hi.symm)
  haveI : Finite (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) := Nat.finite_of_card_ne_zero hq0
  haveI : Fintype (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) := Fintype.ofFinite _
  haveI : (P.under (𝓞 (⊥ : Fld))).IsPrime := inferInstance
  haveI : (P.under (𝓞 k)).IsPrime := inferInstance
  have hq1 : 1 < q := by
    rw [hq, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hφ0 : φ ∈ IntermediateField.fixingSubgroup (⊥ : Fld) := by simp
  have hsurj : Function.Surjective f := by
    intro z
    by_contra hz
    push_neg at hz
    set T : Finset (𝓞 k ⧸ P.under (𝓞 k)) := insert z (Finset.univ.image f) with hT
    have hTc : T.card = q + 1 := by
      rw [hT, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj, Finset.card_univ, hq,
        Nat.card_eq_fintype_card]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hz
    have := card_le_of_pow_eq hq1 T fun t _ => by
      obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
      exact fixed k hk t'
    rw [hTc] at this
    omega
  have hcard : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = q := (Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩).symm
  refine ⟨⟨hk, 1, 0, by simp, fun x => ?_⟩, ?_, fun x => ?_⟩
  · rw [show GaloisComparison.qq k P = q from hcard]
    simpa using hfr x
  · intro h0
    haveI := Nat.finite_of_card_ne_zero (hcard.trans_ne hq0)
    rw [h0] at this
    haveI := this
    exact not_finite (𝓞 k ⧸ (⊥ : Ideal (𝓞 k))) |>.elim
  · obtain ⟨z, hz⟩ := hsurj (Ideal.Quotient.mk _ x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨i y, fun σ => ?_, Ideal.Quotient.eq.1 (hz.symm.trans (Ideal.quotientMap_mk (H := le_of_eq hi)))⟩
    obtain ⟨t, ht⟩ := IntermediateField.mem_bot.1 (y : (⊥ : Fld)).2
    have e : ((i y : 𝓞 k) : k) = algebraMap ℚ k t := Subtype.ext ht.symm
    rw [e, eq_ratCast, map_ratCast]

theorem exists_moved (k : Fld) [NumberField k] [IsCMField k] :
    ∃ a b : 𝓞 k, (b : k) = IsCMField.complexConj k (a : k) ∧ a - b ≠ 0 := by
  by_contra hne
  push_neg at hne
  apply IsCMField.complexConj_ne_one k
  ext x
  obtain ⟨u, w, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 k) x
  have fx : ∀ a : 𝓞 k, IsCMField.complexConj k (a : k) = a := by
    intro a
    have hb : IsIntegral ℤ (IsCMField.complexConj k (a : k)) :=
      (RingOfIntegers.isIntegral_coe a).map ((IsCMField.complexConj k : k →+* k).toIntAlgHom)
    exact (congrArg ((↑) : 𝓞 k → k) (sub_eq_zero.1 (hne a ⟨_, hb⟩ rfl))).symm
  rw [AlgEquiv.one_apply, map_div₀]
  exact congrArg Subtype.val (congrArg₂ (· / ·) (fx u) (fx w))

theorem triv_sum (b : ℕ) : ∑ j ∈ Finset.range (2 * b + 1), ((b : ℤ) - j) = 0 := by
  have h : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, ((b : ℤ) - j) = m * (2 * b - m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have := h (2 * b + 1)
  push_cast at this
  linarith

theorem triv_prod (b : ℕ) (q : ℂ) (hq : q ≠ 0) :
    ((Multiset.range (2 * b + 1)).map fun j => q ^ ((b : ℤ) - j)).prod = 1 := by
  have h : ∀ m : ℕ, ∏ j ∈ Finset.range m, q ^ ((b : ℤ) - j) = q ^ (∑ j ∈ Finset.range m, ((b : ℤ) - j)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, zpow_add₀ hq]
  have := h (2 * b + 1)
  rw [triv_sum, zpow_zero] at this
  simpa [Finset.prod] using this

theorem norm_mul_sub_one {x y : Ql p} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = ((x - 1) * (y - 1) + (x - 1)) + (y - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hy)
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rw [norm_mul]
  calc ‖x - 1‖ * ‖y - 1‖ ≤ ‖x - 1‖ * 1 := by gcongr
    _ < 1 := by rwa [mul_one]

theorem det_pro_p (k : Fld) [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form k)
    (r : Rep p f.n) (hbel : ArtinGalois.Aut.Belongs ι f r) (S : Set (RamanujanSelberg.Pl k)) (hS : S.Finite)
    (hsat : ∀ v, v ∉ S → ArtinGalois.FieldTowers.IsSplitPlace k v → (p : 𝓞 k) ∉ v.asIdeal →
      ∃ a, RamanujanSelberg.Sat v f.φ a ∧ ‖ι.symm a.prod - 1‖ < 1) :
    ∀ g ∈ Gal k, ‖(r g).val.det - 1‖ < 1 := by
  classical
  obtain ⟨hsph, hrep, -, hloc⟩ := hbel
  obtain ⟨hmul, hcont⟩ := hrep
  set d : AbsGaloisRat → Ql p := fun g => (r g).val.det with hd
  have hdc : ContinuousOn d (Gal k : Set AbsGaloisRat) := continuous_id.matrix_det.comp_continuousOn hcont
  have hd1 : d 1 = 1 := by
    have h1 := hmul 1 (one_mem _) 1 (one_mem _)
    rw [mul_one, left_eq_mul] at h1
    simp [hd, h1]
  have hopen : IsOpen (Gal k : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen k
  have hU : (Gal k : Set AbsGaloisRat) ∩ d ⁻¹' Metric.ball (1 : Ql p) 1 ∈ nhds (1 : AbsGaloisRat) :=
    (hdc.isOpen_inter_preimage hopen Metric.isOpen_ball).mem_nhds ⟨one_mem _, by simp [hd1]⟩
  obtain ⟨N, hN, hkN, hgal, hNU⟩ := exists_normal k _ hU
  obtain ⟨a, b, hab, hne⟩ := exists_moved k
  set M : ℕ := p * Ideal.absNorm (Ideal.span {a - b}) * ∏ v ∈ hS.toFinset, Ideal.absNorm v.asIdeal with hM
  have hM0 : M ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero ?_) (Finset.prod_ne_zero_iff.2 fun v _ => ?_)
    · simpa [Ideal.absNorm_eq_zero_iff] using hne
    · simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot
  intro g hg
  obtain ⟨P, hP, hPB, -, φ, hφ, hφg⟩ := ArtinSoluble.X.d8.Chebotarev_holds ⊥ N hN hgal g⁻¹
    (by show g⁻¹ ∈ IntermediateField.fixingSubgroup ⊥; simp) M.primeFactors
    fun l hl => Nat.prime_of_mem_primeFactors hl
  have hMP : (M : Zb) ∉ P := fun h => by
    obtain ⟨l, hl, hlP⟩ := factor_mem hP.isPrime hM0 h
    exact hPB l hl hlP
  have hφk : φ ∈ Gal k := by
    have h1 : φ⁻¹ * g⁻¹ ∈ Gal k := IntermediateField.fixingSubgroup_antitone hkN hφg
    have h2 := mul_mem h1 hg
    rw [inv_mul_cancel_right] at h2
    exact inv_mem_iff.1 h2
  obtain ⟨hdeg1, hw0, hres⟩ := deg_one k hP hφ hφk
  have hMw : (M : 𝓞 k) ∉ P.under (𝓞 k) := fun h => hMP (by
    rwa [Ideal.under, Ideal.mem_comap, map_natCast] at h)
  haveI := hP.isPrime
  set v : RamanujanSelberg.Pl k := ⟨P.under (𝓞 k), inferInstance, hw0⟩ with hv
  have dvdmem : ∀ n : ℕ, n ∣ M → (n : 𝓞 k) ∉ v.asIdeal := fun n ⟨c, hc⟩ h => hMw (by
    rw [hc, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ h)
  have hpv : (p : 𝓞 k) ∉ v.asIdeal := dvdmem p ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hvS : v ∉ S := fun h => dvdmem _ ((Finset.dvd_prod_of_mem _ (hS.mem_toFinset.2 h)).trans
    (dvd_mul_left _ _)) (Ideal.absNorm_mem _)
  have hsplit : ArtinGalois.FieldTowers.IsSplitPlace k v := by
    intro w' hw' e
    subst e
    obtain ⟨y, hyfix, hy⟩ := hres a
    have hb : b - y ∈ v.asIdeal := (hw' (a - y) (b - y) (by
      push_cast [map_sub]; rw [← hab]
      exact congrArg _ (hyfix (IsCMField.complexConj k).toRingEquiv).symm)).1 hy
    have hd' : a - b ∈ v.asIdeal := by
      have := v.asIdeal.sub_mem hy hb
      simpa using this
    have hle : Ideal.span {a - b} ≤ v.asIdeal := by rwa [Ideal.span_le, Set.singleton_subset_iff]
    exact dvdmem _ ((dvd_mul_left _ _).trans (dvd_mul_right _ _)) (hle (Ideal.absNorm_mem _))
  obtain ⟨s, hs, hsn⟩ := hsat v hvS hsplit hpv
  obtain ⟨a', ε, rc, hL⟩ := ArtinGaloisProofs.l3b.llc.2.2.1
  obtain ⟨σ, hσ⟩ := ArtinGalois.TopN3.nLocEx2_holds ArtinSoluble.X.d8.X2_holds ArtinSoluble.X.d8.Lent2_holds k f.n f.φ v f.cusp hsph
  obtain ⟨hVU, hroots⟩ := ArtinGalois.TopN3.nSatRec2_holds ArtinSoluble.X.d8.X2_holds ArtinSoluble.X.d8.Lent2_holds k f.n f.φ v s f.cusp hsph hs
    a' ε rc hL (rc _ _ σ) ⟨σ, hσ, ArtinGaloisProofs.UnipotentCharpolySatake.iso_refl _⟩
  obtain ⟨i, θ, hov, himg, hdeg, -⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.model k v P hP rfl
  have e1 := ArtinGaloisProofs.BaseChangeSatake.frob_pow hP θ himg hdeg hVU hroots ((hloc a' ε rc hL v σ i hσ hov).1 hpv)
    (f := 1) (by exact_mod_cast hdeg1)
  have e2 : d φ⁻¹ = ι.symm s.prod := by
    show (r φ⁻¹).val.det = _
    rw [Matrix.det_eq_prod_roots_charpoly, e1, Polynomial.map_multiset_prod, Multiset.map_map]
    have e3 : (s.map (Polynomial.map ι.symm.toRingHom ∘ fun z => X - C (z ^ 1))) =
        (s.map fun z => ι.symm z).map fun z => X - C z := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => by simp
    rw [e3, roots_multiset_prod_X_sub_C, map_multiset_prod]
  have hn : (φ⁻¹ * g⁻¹)⁻¹ ∈ N.fixingSubgroup := inv_mem hφg
  obtain ⟨hnk, hnd⟩ := hNU hn
  have hgeq : g = (φ⁻¹ * g⁻¹)⁻¹ * φ⁻¹ := by group
  rw [hgeq, hmul _ hnk _ (inv_mem hφk), Units.val_mul, Matrix.det_mul]
  refine norm_mul_sub_one ?_ (by rw [show (r φ⁻¹).val.det = _ from e2]; exact hsn)
  simpa [Metric.mem_ball, dist_eq_norm, hd] using hnd

end ArtinAllFieldsProofs.DeterminantChebotarev
