import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.EtaleCohomology
import Gln.Functoriality.SmallRank.Schemes.TopForms.LogarithmicDerivations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Main
section

open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge NumberField IsDedekindDomain UnitarySimilitudeShimura
namespace PerfectRingCohomology.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem isUnit_padicComplexInteger_iff_norm_eq_one (x : PadicComplexIntegers₃ p) : IsUnit x ↔ ‖(x : ℂ_[p])‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : ((u : PadicComplexIntegers₃ p) : ℂ_[p]) * ((u⁻¹ : (PadicComplexIntegers₃ p)ˣ) : PadicComplexIntegers₃ p) = 1 := by
      rw [← MulMemClass.coe_mul, u.mul_inv]; rfl
    have h2 := congrArg norm h
    rw [norm_mul, norm_one] at h2
    have a := (mem_padicComplexInt_iff_norm_le_one₃ _).1 (u : PadicComplexIntegers₃ p).2
    have b := (mem_padicComplexInt_iff_norm_le_one₃ _).1 ((u⁻¹ : (PadicComplexIntegers₃ p)ˣ) : PadicComplexIntegers₃ p).2
    nlinarith [norm_nonneg ((u : PadicComplexIntegers₃ p) : ℂ_[p]), norm_nonneg (((u⁻¹ : (PadicComplexIntegers₃ p)ˣ) : PadicComplexIntegers₃ p) : ℂ_[p])]
  · intro h
    have h0 : (x : ℂ_[p]) ≠ 0 := fun e => by simp [e] at h
    exact isUnit_iff_exists_inv.2 ⟨⟨(x : ℂ_[p])⁻¹, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [norm_inv, h, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ h0)⟩
theorem away : IsLocalization.Away (p : PadicComplexIntegers₃ p) ℂ_[p] := by
  refine ⟨?_, fun z => ?_, fun {x y} h => ⟨1, by rw [Subtype.ext (show (x : ℂ_[p]) = y from h)]⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa using (IsUnit.mk0 _ (p_ne_zero (p := p))).pow n
  · obtain ⟨n, hn⟩ : ∃ n, ‖z‖ * ‖(p : ℂ_[p])‖ ^ n ≤ 1 := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt (p := p))).const_mul
        ‖z‖).eventually (ge_mem_nhds (show ‖z‖ * 0 < 1 by simp))
      exact this.exists
    exact ⟨⟨⟨z * p ^ n, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [norm_mul, norm_pow])⟩, ⟨_, n, rfl⟩⟩, by simp⟩
def eC : Localization.Away (p : PadicComplexIntegers₃ p) ≃+* ℂ_[p] :=
  haveI := away (p := p)
  (IsLocalization.algEquiv (Submonoid.powers (p : PadicComplexIntegers₃ p)) _ ℂ_[p]).toRingEquiv
theorem localization_equiv_algebraMap (a : PadicComplexIntegers₃ p) : eC (algebraMap _ _ a) = (a : ℂ_[p]) :=
  haveI := away (p := p)
  (IsLocalization.algEquiv (Submonoid.powers (p : PadicComplexIntegers₃ p)) _ ℂ_[p]).commutes a
theorem eC_locG_eq_sigmaC_eC (g : Γ p) (x) : eC (EtaleSheafToFunctor.galoisActionAwayP g x) = σC g (eC x) := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : PadicComplexIntegers₃ p))
    (j := eC.toRingHom.comp (EtaleSheafToFunctor.galoisActionAwayP g)) (k := (σC g).comp eC.toRingHom) (RingHom.ext fun a => ?_)) x
  change eC (EtaleSheafToFunctor.galoisActionAwayP g (algebraMap _ _ a)) = σC g (eC (algebraMap _ _ a))
  rw [EtaleSheafToFunctor.galoisActionAwayP, IsLocalization.Away.lift_eq, RingHom.comp_apply, localization_equiv_algebraMap, localization_equiv_algebraMap]; rfl
def algClosureToIntegersInvertP (j : Qb →+* Qp p) : Qb →+* Localization.Away (p : PadicComplexIntegers₃ p) :=
  (eC (p := p)).symm.toRingHom.comp ((algebraMap (Qp p) ℂ_[p]).comp j)
theorem eC_jO_eq_coe (j : Qb →+* Qp p) (x) : eC (algClosureToIntegersInvertP j x) = (j x : ℂ_[p]) := (eC (p := p)).apply_symm_apply _
theorem jO_comp_res_eq_locG_comp_jO (j : Qb →+* Qp p) (g : Γ p) :
    (algClosureToIntegersInvertP j).comp (res j g : Qb →+* Qb) = (EtaleSheafToFunctor.galoisActionAwayP g).comp (algClosureToIntegersInvertP j) := by
  ext x
  apply (eC (p := p)).injective
  change eC (algClosureToIntegersInvertP j (res j g x)) = eC (EtaleSheafToFunctor.galoisActionAwayP g (algClosureToIntegersInvertP j x))
  rw [eC_locG_eq_sigmaC_eC, eC_jO_eq_coe, eC_jO_eq_coe, res_spec, σC_coe]

instance nf (k : Fld) [FiniteDimensional ℚ k] : NumberField k := {}
variable {k : Fld} [FiniteDimensional ℚ k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
  {j : Qb →+* Qp p} (hj : Ind j v.P)
include hj
theorem norm_one (s : w.asIdeal.primeCompl) : ‖j ((s.1 : k) : Qb)‖ = 1 := by
  have h1 := LarsenPink.norm_j j (algebraMap (𝓞 k) Zb s.1)
  have h2 : ¬ ‖j (algebraMap (𝓞 k) Zb s.1 : Zb)‖ < 1 := fun h => s.2 (by
    exact v.ov.ge ((hj _).2 h))
  exact le_antisymm h1 (not_lt.1 h2)
theorem norm_le (a : LocalizedIntegers w) : ‖j (LocalizedIntegers.toQ w a)‖ ≤ 1 := by
  obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj w.asIdeal.primeCompl a
  have := congrArg (fun z => ‖j (LocalizedIntegers.toQ w z)‖) h
  simp only [map_mul, norm_mul, T.toQ_alg, norm_one v hj, mul_one] at this
  rw [this]; exact LarsenPink.norm_j j (algebraMap (𝓞 k) Zb b)
def io : LocalizedIntegers w →+* PadicComplexIntegers₃ p := ((algebraMap (Qp p) ℂ_[p]).comp (j.comp (LocalizedIntegers.toQ w))).codRestrict _ fun a =>
  (mem_padicComplexInt_iff_norm_le_one₃ _).2 ((PadicComplex.norm_extends _ _).trans_le (norm_le v hj a))
theorem integral_base_map_coe (a) : (io v hj a : ℂ_[p]) = (j (LocalizedIntegers.toQ w a) : Qp p) := rfl
def emb : EtaleSheafToFunctor.Emb (io v hj) (LocalizedIntegers.toQ w) where
  j := algClosureToIntegersInvertP j
  h := RingHom.ext fun a => (eC (p := p)).injective
    ((eC_jO_eq_coe j (LocalizedIntegers.toQ w a)).trans ((integral_base_map_coe v hj a).symm.trans (localization_equiv_algebraMap (io v hj a)).symm))
theorem fix_eq : Fix (io v hj) = localGaloisComap j k v.P := by
  rw [((PadicHodge.trans p).op _ j k hj inferInstance).2.1]
  ext g
  have e : ∀ a, σO g (io v hj a) = io v hj a ↔ res j g (LocalizedIntegers.toQ w a) = LocalizedIntegers.toQ w a := fun a => by
    rw [Subtype.ext_iff, ← j.injective.eq_iff, res_spec]
    change σC g (j (LocalizedIntegers.toQ w a) : Qp p) = (j (LocalizedIntegers.toQ w a) : Qp p) ↔ _
    rw [σC_coe]
    exact (algebraMap (Qp p) ℂ_[p]).injective.eq_iff
  change (∀ a, _) ↔ res j g ∈ k.fixingSubgroup
  simp only [e, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx => ?_, fun h a => h _ (LocalizedIntegers.toK w a).2⟩
  obtain ⟨a, b, hb, e'⟩ := IsFractionRing.div_surjective (A := 𝓞 k) (⟨x, hx⟩ : k)
  have ha := h (algebraMap _ _ a)
  have hb' := h (algebraMap _ _ b)
  rw [T.toQ_alg] at ha hb'
  have : x = ((a : k) : Qb) / ((b : k) : Qb) := (congrArg Subtype.val e').symm
  rw [this, map_div₀, ha, hb']
theorem base : Base (io v hj) where
  dom := inferInstance
  dvr := ⟨inferInstance, IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k)
    w.ne_bot _⟩
  inj a b h := T.toQ_inj w (j.injective ((algebraMap (Qp p) ℂ_[p]).injective (congrArg Subtype.val h)))
  loc a h := by
    obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.surj w.asIdeal.primeCompl a
    have h1 : ‖j (LocalizedIntegers.toQ w a)‖ = 1 := (PadicComplex.norm_extends _ _).symm.trans ((isUnit_padicComplexInteger_iff_norm_eq_one _).1 h)
    have := congrArg (fun z => ‖j (LocalizedIntegers.toQ w z)‖) e
    simp only [map_mul, norm_mul, T.toQ_alg, norm_one v hj, mul_one, h1] at this
    have hb : b ∈ w.asIdeal.primeCompl := fun hb => by
      have hb' : b ∈ w.asIdeal := hb
      exact ((hj _).1 (v.ov.le hb')).ne this.symm
    exact isUnit_of_mul_isUnit_left (e ▸ IsLocalization.map_units (LocalizedIntegers w) ⟨b, hb⟩)
  fin := by
    have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) w.ne_bot (LocalizedIntegers w)
    have hp : (p : LocalizedIntegers w) ≠ 0 := fun h => (Fact.out : p.Prime).ne_zero (by
      simpa using congrArg (LocalizedIntegers.toQ w) h)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (s := Ideal.span {(p : LocalizedIntegers w)}) (by simpa using hp) hϖ
    rw [hn, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
    have := w.isMaximal
    have : Finite (𝓞 k ⧸ w.asIdeal ^ n) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ w.ne_bot)
    exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdealPow w.asIdeal (LocalizedIntegers w) n).toEquiv
  alg a := ⟨_, rfl⟩
  op := by rw [fix_eq]; exact ((PadicHodge.trans p).op _ j k hj inferInstance).1
end
end PerfectRingCohomology.Z
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
  NumberField IsDedekindDomain UnitarySimilitudeShimura
namespace PerfectRingCohomology.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem prime_pow_smul_etaleCohomologyModPower (X : SmallScheme₃) (i n : ℕ) (x : EtaleCohomologyModPower p X i n) : (p : ℤ_[p]) ^ n • x = 0 := by
  have h0 : (p : ℤ_[p]) ^ n • 𝟙 (EtaleSheafToFunctor.ZModPowModule p n) = 0 := by
    ext a
    change PadicInt.toZModPow n ((p : ℤ_[p]) ^ n) * (show ZMod (p ^ n) from a) = 0
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have h1 : (p : ℤ_[p]) ^ n • 𝟙 (cZ p X n) = 0 := by
    have : (EtaleCohomologyTheory.cst ℤ_[p] X).Additive := by
      have := (EtaleCohomologyTheory.cstAdj ℤ_[p] X).isLeftAdjoint
      have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (EtaleCohomologyTheory.cst ℤ_[p] X)
      exact Functor.additive_of_preservesBinaryBiproducts _
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h0 ⊢
    rw [← (EtaleCohomologyTheory.cst ℤ_[p] X).map_id, ← Functor.map_nsmul, h0, Functor.map_zero]
  rw [← Ext.comp_mk₀_id x, ← Ext.comp_smul, ← Ext.mk₀_smul, h1, Ext.mk₀_zero, Ext.comp_zero]
theorem etaleCohomologyModPower_pullback_smul {X Y : SmallScheme₃} (a : X ⟶ Y) {i n : ℕ} (c : ℤ_[p]) (x : EtaleCohomologyModPower p Y i n) :
    EtaleCohomologyModPower.pb a (c • x) = c • EtaleCohomologyModPower.pb a x := by
  simp only [EtaleCohomologyModPower.pb]
  rw [Functor.mapExactFunctor_smul, Ext.smul_comp, Ext.comp_smul]
theorem cyc_ker {N N' : Type*} [AddCommGroup N] [Module ℤ_[p] N] [AddCommGroup N'] [Module ℤ_[p] N']
    (α : N →ₗ[ℤ_[p]] N') (t η : N) (ht : ∀ x, ∃ a : ℤ_[p], x = a • t) {n c : ℕ}
    (hn : (p : ℤ_[p]) ^ n • t = 0) (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k • α η = 0 → n ≤ k + c) (z : N)
    (hz : α z = 0) : (p : ℤ_[p]) ^ c • z = 0 := by
  obtain ⟨a, rfl⟩ := ht z
  obtain ⟨b, rfl⟩ := ht η
  by_cases ha : a = 0
  · simp [ha]
  have e := PadicInt.unitCoeff_spec ha
  set u := PadicInt.unitCoeff ha
  set v := a.valuation
  have h1 : (p : ℤ_[p]) ^ v • α t = 0 := by
    rw [map_smul, e, mul_smul] at hz
    exact (u.isUnit.smul_eq_zero).1 hz
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (h v (by rw [map_smul, smul_comm, h1, smul_zero]))
  rw [e, smul_smul, mul_left_comm, ← pow_add, add_comm c, hm, pow_add, mul_comm (_ ^ n), mul_smul,
    mul_smul, hn, smul_zero, smul_zero]

variable {W : Coh p} (hW : EtIn W) {α : AlT p} (ho : IsCompatibleComparison α) (ht : TopClassCompatible α)
  {k : Fld} [FiniteDimensional ℚ k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
  {j : Qb →+* Qp p} (hj : Ind j v.P) {X : SmallScheme₃} (f : X ⟶ Sp (LocalizedIntegers w)) {d : ℕ} (hf : SP d f)
include hW ho ht hf
theorem ker_top : ∃ c : ℕ, ∀ n z, α f (emb v hj) (d + d) n z = 0 → (p : ℤ_[p]) ^ c • z = 0 := by
  classical
  obtain ⟨k₁, -, _, w₁, v₁, ψ, hP, hψ, I, _, V, hcov, hdis, hV⟩ := T.normalDomainExtensionAtPlace_holds k w v f d hf
  have hj₁ : Ind j v₁.P := hP ▸ hj
  let f₁ := pullback.snd f (spectrumMap₂ ψ)
  have hs : spectrumMap₂ (LocalizedIntegers.toQ w₁) ≫ spectrumMap₂ ψ = spectrumMap₂ (LocalizedIntegers.toQ w) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  choose c hc using fun i => ht ((V i).ι ≫ f₁) (emb v₁ hj₁) d (base v₁ hj₁) (hV i).1 (hV i).2.1
  let a : ∀ i, bc ((V i).ι ≫ f₁) (LocalizedIntegers.toQ w₁) ⟶ bc f (LocalizedIntegers.toQ w) := fun i =>
    pullback.lift (pullback.fst _ _ ≫ (V i).ι ≫ pullback.fst f (spectrumMap₂ ψ)) (pullback.snd _ _) (by
      rw [← hs, ← pullback.condition_assoc (f := (V i).ι ≫ f₁)]
      simp only [Category.assoc]
      rw [pullback.condition (f := f)])
  let b : bc f (LocalizedIntegers.toQ w) ⟶ pullback f (spectrumMap₂ ψ) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spectrumMap₂ (LocalizedIntegers.toQ w₁)) (by
      rw [Category.assoc, hs, pullback.condition])
  have hb : IsPullback b (pullback.snd _ _) f₁ (spectrumMap₂ (LocalizedIntegers.toQ w₁)) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f (spectrumMap₂ ψ)) (h₂₂ := spectrumMap₂ ψ) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, hs]; exact IsPullback.of_hasPullback _ _
  have ha : ∀ i, IsPullback (pullback.fst _ _) (a i) (V i).ι b := fun i => by
    refine IsPullback.of_bot (v₂₁ := pullback.snd _ _) (v₂₂ := f₁) ?_ ?_ hb
    · rw [pullback.lift_snd]; exact IsPullback.of_hasPullback _ _
    · apply pullback.hom_ext
      · simp only [a, b, Category.assoc, pullback.lift_fst]
      · simp only [a, b, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        exact pullback.condition
  have hr : ∀ i x, x ∈ Set.range (a i) ↔ b x ∈ V i := fun i x => by
    rw [← (ha i).isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp,
      Function.Surjective.range_comp (ha i).isoPullback.hom.surjective, Scheme.Pullback.range_snd,
      Scheme.Opens.range_ι]
    rfl
  refine ⟨∑ i, c i, fun n z hz => hW.sum I _ a (fun i => ?_) (fun x => ?_) _ _ _ fun i => ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) (ha i) inferInstance
  · have : b x ∈ ⨆ i, V i := hcov ▸ trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 this
    refine ⟨i, (hr i x).2 hi, fun i' hi' => by_contra fun ne => ?_⟩
    have : b x ∈ V i' ⊓ V i := ⟨(hr i' x).1 hi', hi⟩
    rw [hdis _ _ ne] at this
    exact this
  · have h0 := ho.fn f ((V i).ι ≫ f₁) (emb v hj) (emb v₁ hj₁) ψ ((V i).ι ≫ pullback.fst f (spectrumMap₂ ψ)) (a i)
      (RingHom.ext fun x => Subtype.ext (congrArg (fun y => ((j y : Qp p) : ℂ_[p]))
        (RingHom.congr_fun hψ x))) rfl (by simp [f₁, pullback.condition]) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) _ n z hz
    obtain ⟨t, ht'⟩ := hW.cyc (pullback.snd ((V i).ι ≫ f₁) (spectrumMap₂ (LocalizedIntegers.toQ w₁))) d
      (T.smooth_projective_base_change _ _ _ _ d (IsPullback.of_hasPullback _ _) (hV i).1) (hV i).2.2 n
    obtain ⟨η, hη⟩ := hc i n
    have := cyc_ker _ t η ht' (prime_pow_smul_etaleCohomologyModPower _ _ _ _) hη _ h0
    rw [etaleCohomologyModPower_pullback_smul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), pow_add, mul_comm, mul_smul, this,
      smul_zero]
theorem ker_all : ∃ c : ℕ, ∀ i ≤ d + d, ∀ n z, α f (emb v hj) i n z = 0 → (p : ℤ_[p]) ^ c • z = 0 := by
  obtain ⟨c, hc⟩ := ker_top hW ho ht v hj f hf
  refine ⟨c, fun i hi n z hz => hW.nd (pullback.snd f (spectrumMap₂ (LocalizedIntegers.toQ w))) d
    (T.smooth_projective_base_change _ _ _ _ d (IsPullback.of_hasPullback _ _) hf) i (d + d - i) n (by omega) _ fun y => ?_⟩
  rw [Ext.smul_comp]
  exact hc n _ (ho.mul f _ i n z _ _ _ y hz)
end
end PerfectRingCohomology.Z
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
  NumberField IsDedekindDomain UnitarySimilitudeShimura
open scoped Matrix Classical
namespace PerfectRingCohomology.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem gal_mul {R : Type} [CommRing R] {X : SmallScheme₃} (f : X ⟶ Sp R) (φ : R →+* Qb) (a b : Qb →+* Qb)
    (ha : a.comp φ = φ) (hb : b.comp φ = φ) : galMap f φ a ≫ galMap f φ b = galMap f φ (a.comp b) := by
  have h : (a.comp b).comp φ = φ := by rw [RingHom.comp_assoc, hb, ha]
  rw [galMap, galMap, galMap, dif_pos ha, dif_pos hb, dif_pos h]
  apply pullback.hom_ext
  · simp only [pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
  · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem gal_one {R : Type} [CommRing R] {X : SmallScheme₃} (f : X ⟶ Sp R) (φ : R →+* Qb) :
    galMap f φ (RingHom.id _) = 𝟙 _ := by
  rw [galMap, dif_pos (RingHom.id_comp φ)]
  apply pullback.hom_ext
  · simp only [pullback.map, pullback.lift_fst, Category.comp_id, Category.id_comp]
  · simp only [pullback.map, pullback.lift_snd, Category.id_comp]
    exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _)
def mat {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {r : ℕ} (b : Module.Basis (Fin r) ℚ_[p] V)
    (W : Γ p → Module.End ℚ_[p] V) : LRep p r := fun g =>
  if h : IsUnit ((LinearMap.toMatrix b b (W g)).map (algebraMap ℚ_[p] (Qp p))) then h.unit else 1
theorem mat_val {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {r : ℕ} (b : Module.Basis (Fin r) ℚ_[p] V)
    (W : Γ p → Module.End ℚ_[p] V) {g : Γ p} (h : IsUnit (W g)) :
    (mat b W g).val = (LinearMap.toMatrix b b (W g)).map (algebraMap ℚ_[p] (Qp p)) := by
  have : IsUnit ((LinearMap.toMatrix b b (W g)).map (algebraMap ℚ_[p] (Qp p))) :=
    (h.map (LinearMap.toMatrixAlgEquiv b)).map (algebraMap ℚ_[p] (Qp p)).mapMatrix
  rw [mat, dif_pos this]; rfl
theorem isCrystallineWithWeights_Icc_of_duality {V V' : Type} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup V'] [Module ℚ_[p] V']
    {r r' : ℕ} (b : Module.Basis (Fin r) ℚ_[p] V) (b' : Module.Basis (Fin r') ℚ_[p] V')
    (W : Γ p → Module.End ℚ_[p] V) (W' : Γ p → Module.End ℚ_[p] V') (H : Subgroup (Γ p)) (d : ℕ)
    (hu : ∀ g ∈ H, IsUnit (W g)) (hu' : ∀ g ∈ H, IsUnit (W' g))
    (β : V →ₗ[ℚ_[p]] V' →ₗ[ℚ_[p]] ℚ_[p]) (hβ : ∀ x, (∀ y, β x y = 0) → x = 0)
    (he : ∀ g ∈ H, ∀ x y, (epsL g : Qp p) ^ d * algebraMap ℚ_[p] (Qp p) (β (W g x) (W' g y)) =
      algebraMap _ _ (β x y))
    (h : IsCrystallineWithWeights H (mat b W) (Set.Ici 0)) (h' : IsCrystallineWithWeights H (mat b' W') (Set.Ici 0)) :
    IsCrystallineWithWeights H (mat b W) (Set.Icc 0 d) := by
  let τ : LRep p r' := fun g =>
    Matrix.GeneralLinearGroup.scalar _ (epsL g ^ (-d : ℤ)) * PadicHodge.W.inverseTransposeGL (mat b' W' g)
  have hτ : ∀ g, (τ g).val = ((epsL g ^ (-d : ℤ) : (Qp p)ˣ) : Qp p) • (mat b' W' g)⁻¹.valᵀ := fun g => by
    simp only [τ, Units.val_mul]
    exact (Matrix.smul_eq_diagonal_mul _ _).symm
  refine PhiModuleAlgebra.box h (PhiModuleAlgebra.sub _ _ H τ _ _ (Matrix.toLin'
    (((LinearMap.toMatrix₂ b b' β).map (algebraMap ℚ_[p] (Qp p)))ᵀ)) ?_ (fun g hg x => ?_)
    (PhiModuleAlgebra.dTw _ H _ τ _ (-d) (fun g _ => hτ g) h'))
  · have inj : Function.Injective (Matrix.toLin' (LinearMap.toMatrix₂ b b' β)ᵀ) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have : b.equivFun.symm x = 0 := hβ _ fun y => by
        have e : β (b.equivFun.symm x) = 0 := b'.ext fun l => by
          simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hx l
        rw [e]; rfl
      exact b.equivFun.symm.map_eq_zero_iff.1 this
    obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 inj)
    have e : LinearMap.toMatrix' l * (LinearMap.toMatrix₂ b b' β)ᵀ = 1 := by
      rw [← LinearMap.toMatrix'_toLin' (LinearMap.toMatrix₂ b b' β)ᵀ, ← LinearMap.toMatrix'_comp, hl,
        LinearMap.toMatrix'_id]
    refine Function.LeftInverse.injective
      (g := Matrix.toLin' ((LinearMap.toMatrix' l).map (algebraMap ℚ_[p] (Qp p)))) fun x => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_map,
      ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  · set B := (LinearMap.toMatrix₂ b b' β).map (algebraMap ℚ_[p] (Qp p))
    have key : (epsL g : Qp p) ^ d • ((mat b W g).valᵀ * B * (mat b' W' g).val) = B := by
      rw [mat_val b W (hu g hg), mat_val b' W' (hu' g hg), ← Matrix.transpose_map, ← Matrix.map_mul,
        ← Matrix.map_mul, ← LinearMap.toMatrix₂_compl₁₂]
      ext i l
      simpa [B] using he g hg (b i) (b' l)
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hτ]
    congr 1
    conv_rhs => rw [← key]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      Units.mul_inv, Matrix.transpose_one, Matrix.one_mul]
    simp

variable {W : Coh p} (hC : WeilCoh W) (hW : EtIn W) {α : AlT p} (ho : IsCompatibleComparison α) (ht : TopClassCompatible α)
  {k : Fld} [FiniteDimensional ℚ k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
  {j : Qb →+* Qp p} (hj : Ind j v.P) {X : SmallScheme₃} (f : X ⟶ Sp (LocalizedIntegers w)) {d : ℕ} (hf : SP d f)
include hj
theorem fix_res {g : Γ p} (hg : g ∈ localGaloisComap j k v.P) :
    (res j g : Qb →+* Qb).comp (LocalizedIntegers.toQ w) = LocalizedIntegers.toQ w :=
  RingHom.ext fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.2 _ (LocalizedIntegers.toK w a).2
include hC
theorem unit_gal (i : ℕ) {g : Γ p} (hg : g ∈ localGaloisComap j k v.P) :
    IsUnit (W.gal f (LocalizedIntegers.toQ w) i (res j g)) := by
  have h : ∀ a ∈ localGaloisComap j k v.P, ∀ b ∈ localGaloisComap j k v.P, a * b = 1 →
      W.gal f (LocalizedIntegers.toQ w) i (res j a) * W.gal f (LocalizedIntegers.toQ w) i (res j b) = 1 := fun a ha b hb e => by
    have e' : (res j a : Qb →+* Qb).comp (res j b : Qb →+* Qb) = RingHom.id _ := RingHom.ext fun x => by
      change (res j a * res j b) x = x
      rw [← map_mul, e, map_one]; rfl
    rw [Coh.gal, Coh.gal, Module.End.mul_eq_comp, ← hC.pull_comp,
      gal_mul _ _ _ _ (fix_res v hj ha) (fix_res v hj hb), e', gal_one, hC.pull_id]; rfl
  exact ⟨⟨_, _, h g hg g⁻¹ (inv_mem hg) (mul_inv_cancel g), h g⁻¹ (inv_mem hg) g hg (inv_mul_cancel g)⟩,
    rfl⟩
include hW ho ht hf
theorem isCrystallineWithWeights_Ici_zero (h3 : T.ComparisonDataExists p) (hR : T.SmoothProperCrystallineComparison p) (hA : T.CrystallineOfEmbeddingInEtaleCohomology.{0} p) (i : ℕ) (hi : i ≤ d + d) {r : ℕ}
    (b : Module.Basis (Fin r) ℚ_[p] (W.H (bc f (LocalizedIntegers.toQ w)) i)) :
    IsCrystallineWithWeights (localGaloisComap j k v.P) (mat b fun g => W.gal f (LocalizedIntegers.toQ w) i (res j g)) (Set.Ici 0) := by
  obtain ⟨q, hq, hp⟩ := hW.real
  obtain ⟨c, hc⟩ := ker_all hW ho ht v hj f hf
  choose ν hν hν' using fun (g : Fix (io v hj)) y =>
    hp (galMap f (LocalizedIntegers.toQ w) (res j g.1 : Qb →+* Qb)) i y
  have e := fix_eq v hj
  rw [← e]
  refine hA (io v hj) f i (base v hj) (h3 _ f d (base v hj) hf) (hR _ f d (base v hj) hf) _ r b _ _
    (EtaleCohomologyLimit p _ i) (q _ i) ν (fun n => α f (emb v hj) i n ∘ₗ LinearMap.proj n ∘ₗ (EtaleCohomologyLimit p _ i).subtype)
    (fun g hg => mat_val b _ (unit_gal hC v hj f i (e ▸ hg))) (hq _ i) hν' (fun n m h x => ?_)
    (fun g n x => ?_) (fun x s hx => ?_)
  · exact (ho.red f _ i n m h _).trans (congrArg _ (x.2 n m h))
  · exact (congrArg _ (hν g x n)).trans
      (ho.eqv f _ g _ (fix_res v hj (e ▸ g.2)) (jO_comp_res_eq_locG_comp_jO j g.1) i n _)
  · have h0 : ((p : ℤ_[p]) ^ c * p ^ s) • x = 0 := Subtype.ext (funext fun n => by
      change ((p : ℤ_[p]) ^ c * p ^ s) • x.1 n = 0
      rw [mul_smul]
      exact hc i hi n _ ((map_smul _ _ _).trans (hx n)))
    have h1 := congrArg (q _ i) h0
    rw [map_smulₛₗ, map_zero] at h1
    refine (smul_eq_zero.1 h1).resolve_left ?_
    simp [(Fact.out : p.Prime).ne_zero]
end
theorem cris_of (h3 : ∀ p [Fact p.Prime], T.ComparisonDataExists p) (hR : ∀ p [Fact p.Prime], T.SmoothProperCrystallineComparison p)
    (hA : ∀ p [Fact p.Prime], T.CrystallineOfEmbeddingInEtaleCohomology.{0} p) (hα : ∀ p [Fact p.Prime], T.ExistsCompatibleComparison p) : T.Cris := by
  intro p _ W hC hW k _ w v X f d i N r hf hp hr hs
  obtain ⟨α, ho, ht⟩ := hα p
  have hf' := T.smooth_projective_base_change _ _ _ _ d (IsPullback.of_hasPullback f (spectrumMap₂ (LocalizedIntegers.toQ w))) hf
  refine PhiModuleAlgebra.end' _ k v.P _ d N r ⟨inferInstance, v.max, hp, hr⟩ (fun j hj => ?_) hs
  have fin := (hC.fin _ d hf').1
  refine ⟨_, Module.finBasis ℚ_[p] _, mat (Module.finBasis ℚ_[p] _) fun g => W.gal f (LocalizedIntegers.toQ w) i (res j g),
    fun g hg => mat_val _ _ (unit_gal hC v hj f i hg), ?_⟩
  have main : ∀ i ≤ d + d, IsCrystallineWithWeights (localGaloisComap j k v.P) (mat (Module.finBasis ℚ_[p] _)
      fun g => W.gal f (LocalizedIntegers.toQ w) i (res j g)) (Set.Icc 0 d) := fun i hi => by
    obtain ⟨β, h1, h2⟩ := hW.dual k w f d i (d + d - i) hf (by omega)
    exact isCrystallineWithWeights_Icc_of_duality _ (Module.finBasis ℚ_[p] _) _ (fun g => W.gal f (LocalizedIntegers.toQ w) (d + d - i) (res j g)) _ d
      (fun g hg => unit_gal hC v hj f _ hg) (fun g hg => unit_gal hC v hj f _ hg) β h1
      (fun g hg x y => by rw [← eps_res j g]; exact h2 _ hg.2 x y)
      (isCrystallineWithWeights_Ici_zero hC hW ho ht v hj f hf (h3 p) (hR p) (hA p) i hi _)
      (isCrystallineWithWeights_Ici_zero hC hW ho ht v hj f hf (h3 p) (hR p) (hA p) _ (Nat.sub_le _ _) _)
  rcases le_or_gt i (d + d) with hi | hi
  · exact main i hi
  · have := hW.van _ d hf' i hi
    have h0 : Module.finrank ℚ_[p] (W.H (bc f (LocalizedIntegers.toQ w)) i) = 0 := Module.finrank_zero_of_subsingleton
    have : IsEmpty (Fin (Module.finrank ℚ_[p] (W.H (bc f (LocalizedIntegers.toQ w)) i))) := h0 ▸ inferInstance
    exact PhiModuleAlgebra.sub _ _ _ _ _ _ 0 (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => by simp)
      (main 0 (Nat.zero_le _))
end PerfectRingCohomology.Z
end
