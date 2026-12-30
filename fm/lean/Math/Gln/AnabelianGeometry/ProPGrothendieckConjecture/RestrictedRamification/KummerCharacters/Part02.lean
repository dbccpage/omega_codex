import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.UnitsNearOne
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.FrobeniusData

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable {p m : ℕ} [Fact p.Prime] {K N : Type} [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N]
theorem exists_numberField_fixingSubgroup_eq {V : Subgroup (N ≃ₐ[K] N)} [V.Normal] (o : IsOpen (V : Set (N ≃ₐ[K] N))) : ∃ (L : IntermediateField K N) (_ : NumberField L), L.fixingSubgroup = V ∧ IsGalois K L ∧ IsAlgClosure L N := by
  have u : (IntermediateField.fixedField V).fixingSubgroup = V := InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen o⟩
  have := (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField V)).1 (by rw [u]; exact o)
  exact ⟨_, .of_module_finite K _, u, IsGalois.of_fixedField_normal_subgroup V, IsAlgClosure.isAlgClosed K, inferInstance⟩
omit [NumberField K] in
theorem comp_rs_mem_ch (L : IntermediateField K N) {n l} (o : l ∈ ContinuousCharactersModN n (N ≃ₐ[K] N)) : l.comp (rs L) ∈ ContinuousCharactersModN n (N ≃ₐ[L] N) := o.preimage (continuous_algEquiv_of_eventually_eq₂ (rs L) fun t y => eventually_algEquiv_apply_eq₃ t y)
variable (m) in
def ContainsInertiaOutside (V : Subgroup (N ≃ₐ[K] N)) : Prop := ∀ q : Ideal (𝓞 N), q.IsMaximal → (m : 𝓞 N) ∉ q → q.inertia (N ≃ₐ[K] N) ≤ V
variable (rm : ReciprocityAllExponents) (rg : IdealsRepresentElements) (p2 : p ≠ 2) (pm : p ∣ m) (m0 : m ≠ 0) (z : ∃ ζ : K, IsPrimitiveRoot ζ p) {φ ω l : (N ≃ₐ[K] N) →* Multiplicative (ZMod p)} (oφ : φ ∈ ContinuousCharactersModN p _) (oω : ω ∈ ContinuousCharactersModN p _) (ol : l ∈ ContinuousCharactersModN p _)
  (uφ : ContainsInertiaOutside m φ.ker) (uω : ContainsInertiaOutside m ω.ker) (ul : ContainsInertiaOutside m l.ker) {a b t : N ≃ₐ[K] N} (a1 : φ a ≠ 1) (a2 : ω a = 1) (t1 : φ t = 1) (t2 : ω t ≠ 1) (b2 : ω b = 1) {Q : (N → N) → Prop}
  (hQ : ∀ (L : Type) [Field L] [NumberField L] [Algebra L N] [IsAlgClosure L N], (∀ g ∈ φ.ker ⊓ ω.ker, ∀ y, g (algebraMap L N y) = algebraMap L N y) → ∀ j, ∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[L] N), ∀ d, Fd m ψ d → ∀ g : N ≃ₐ[L] N, Q g → ψ g = 1)
include rm rg p2 pm m0 z oφ oω ol uφ ul a1 a2 t1 t2 b2 hQ
include uω in
theorem character_eq_one_of_commutator (n2 : N2) (lw : Lw p m ⊤ ω.ker) (b1 : φ b = 1) (c : Q ⇑(a * b * a⁻¹ * b⁻¹)) : l b = 1 := by
  obtain ⟨L, _, e, _, _⟩ := exists_numberField_fixingSubgroup_eq (V := φ.ker ⊓ ω.ker) ((show IsOpen (φ.ker : Set (N ≃ₐ[K] N)) from oφ).inter (show IsOpen (ω.ker : Set (N ≃ₐ[K] N)) from oω))
  have hL : ∀ g : N ≃ₐ[K] N, (∀ y, g (algebraMap L N y) = algebraMap L N y) ↔ g ∈ φ.ker ⊓ ω.ker := fun g => by rw [← e, IntermediateField.mem_fixingSubgroup_iff]; exact Subtype.forall
  obtain ⟨d, fd⟩ := ((frobeniusExistence_holds K N).2 _ m l).2 ul
  obtain ⟨k, k0, ry⟩ := exists_character_eq_on_ray_class (rm p m K N p2 pm m0 z 1) ol fd
  obtain ⟨cm, s1, s2, bj⟩ := commute_pow_eq_one_and_bijective_pow_mul_pow hL a1 a2 t1 t2 rfl rfl
  obtain ⟨s, ks, lp⟩ := unitsNearOne_lp hL m0 lw le_top ⟨trivial, a2⟩ t1 rfl rfl (fun g i => ((bijective_pow_fin_of_ne_one a1).2 (φ g)).elim fun n w => ⟨n.1, by
    rw [← mul_inv_eq_one]; simp only [zpow_natCast, ← map_pow, ← map_inv, ← map_mul]; exact (restrictNormalHom_eq_one_iff hL).2 (by simp [← w, a2, show ω g = 1 from i.2])⟩) cm s2 (k + 1)
  obtain ⟨r1, r2⟩ := rg p m L N p2 pm m0 (z.elim fun ζ h => ⟨_, h.map_of_injective (algebraMap K L).injective⟩)
  obtain ⟨j, r2⟩ := ((Filter.tendsto_add_atTop_nat 1).eventually (r2 s)).exists
  obtain ⟨ι, i⟩ := exists_injective_zmod_to_zmod_pow p j
  obtain ⟨b, rfl⟩ := (range_galoisRestrictScalars L).ge (e.ge ⟨b1, b2⟩)
  obtain ⟨I, ci, rd⟩ := r1 (j + 1) b
  generalize hσ : AlgEquiv.restrictNormalHom L a = σ at *
  have := smulCommClass_galois_ringOfIntegers K L
  have sa : ∀ y, a (algebraMap L N y) = algebraMap L N (σ y) := fun y => hσ ▸ (a.restrictNormal_commutes L y).symm
  have sb : ∀ I : Ideal (𝓞 L), I ≠ ⊥ → σ • I ≠ ⊥ := fun I h => (smul_ne_zero_iff_ne σ).2 h
  obtain ⟨u, x, y, v, w⟩ := r2 I (σ • I) ci (idealCoprime_iff.2 ⟨sb I ci.1, fun q h f n => (idealCoprime_iff.1 ci).2 _ (place_smul₅ σ⁻¹ ⟨h, n⟩).1 (Ideal.pointwise_smul_subset_iff.1 f) (place_smul₅ σ⁻¹ ⟨h, n⟩).2⟩) fun ψ o d f => by
    let cj : (N ≃ₐ[L] N) →* (N ≃ₐ[L] N) := .mk' (fun g => { (a * rs L g * a⁻¹).toRingEquiv with commutes' := (hL _).2 (Subgroup.Normal.conj_mem inferInstance _ ((hL _).1 g.commutes) a) })
      fun g g' => AlgEquiv.ext fun y => congrArg (fun t => a (g t)) (a.symm_apply_apply _).symm
    have := rd (ψ.comp cj) (o.preimage (continuous_algEquiv_of_eventually_eq₂ cj fun g y => (eventually_algEquiv_apply_eq₃ g (a.symm y)).mono fun _ => congrArg a)) (fun q => om d (σ • q)) fun g q h n fb => by
      have h' : (a • q).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ _ a)
      beta_reduce
      rw [← comap_smul_algebraMap sa, om_of_isMaximal _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)]
      refine f _ _ h' (fun i => n (inv_smul_smul a q ▸ (place_smul₅ a⁻¹ ⟨h', i⟩).2)) fun y => ?_
      rw [comap_smul_algebraMap sa, ← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_smul, Ideal.absNorm_relNorm, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', show cj g • y = a • g • a⁻¹ • y from rfl, inv_smul_smul]
      exact fb _
    rw [idealExtension_eq_of_map_mul _ (by rw [← Ideal.one_eq_top, smul_one, Ideal.one_eq_top, idealExtension_top₂]) (fun I J h h' => by rw [smul_mul', idealExtension_mul₂ _ (sb I h) (sb J h')]) ci.1] at this
    rw [this, rd ψ o d f, eq_comm, ← mul_inv_eq_one, ← map_inv, MonoidHom.comp_apply, ← map_mul]
    exact hQ L (fun g i => (hL g).2 i) _ ψ o d f _ c
  obtain ⟨u', C, v', cc, w'⟩ := n2 p m s k K L _ _ Fact.out p2 pm m0 k0 (by omega) cm s1 s2 bj lp (fun q h n => by
    obtain ⟨w, h', rfl⟩ := exists_isMaximal_comap_eq L N q
    exact eq_bot_iff.2 ((NumberFieldCase₂.inertia_comap_le_map_restrictNormalHom w).trans (Subgroup.map_le_iff_le_comap.2 fun g i => (restrictNormalHom_eq_one_iff hL).2 ⟨uφ w h' (by simpa using n) i, uω w h' (by simpa using n) i⟩))) _ (idealCoprime_pow ci u) ⟨x, y, smul_pow' σ I u ▸ w⟩
  have nf := normFrobeniusCompatibility_of frobeniusExistence_holds K N L _ m (ι.comp l) (fun q => ι (d q)) fun g q a b c => congrArg ι (fd g q a b c)
  have := ry _ _ (pow_ne_zero _ (mt Ideal.relNorm_eq_bot_iff.1 (idealCoprime_pow ci u).1)) (idealCoprime_pow cc p).1 w'
  rw [map_pow, idealExtension_pow, idealExtension_pow, idealExtension_pow, multiplicative_zmod_pow_self, i ((idealExtension_map ι d _).symm.trans ((nf.2 I ci.1).symm.trans (rd _ (comp_rs_mem_ch L (hom_comp_mem_continuousCharactersModN ι ol)) _ nf.1)))] at this
  exact zmod_eq_one_of_pow_eq_one_of_not_dvd v (zmod_eq_one_of_pow_eq_one_of_not_dvd v' this)
theorem character_eq_of_pow_mul_pow_inv (n1 : N1) (tf : TransferIsIdealExtension) (lw : Lw p m φ.ker ω.ker) (b1 : b = 1 ∨ φ b ≠ 1) (c : Q ⇑(a ^ p * (b ^ p)⁻¹)) : l a = l b := by
  obtain ⟨F, _, e, _, _⟩ := exists_numberField_fixingSubgroup_eq (V := ω.ker) oω
  obtain ⟨L, _, e', _, _⟩ := exists_numberField_fixingSubgroup_eq (V := (φ.comp (rs F)).ker) (comp_rs_mem_ch F oφ)
  have hL : ∀ g : N ≃ₐ[K] N, (∀ y, g (algebraMap L N y) = algebraMap L N y) ↔ g ∈ φ.ker ⊓ ω.ker := fun g => ⟨fun h => by
    have i := (IntermediateField.mem_fixingSubgroup_iff F g).2 fun y v => h (algebraMap F L ⟨y, v⟩)
    obtain ⟨g, rfl⟩ := (range_galoisRestrictScalars F).ge i
    exact ⟨e'.le ((IntermediateField.mem_fixingSubgroup_iff L g).2 fun y v => h ⟨y, v⟩), e.le i⟩, fun h y => by
    obtain ⟨g, rfl⟩ := (range_galoisRestrictScalars F).ge (e.ge h.2)
    exact (IntermediateField.mem_fixingSubgroup_iff L g).1 (e'.ge h.1) y y.2⟩
  have : IsScalarTower K L N := .of_algebraMap_eq fun _ => rfl
  have : IsGalois K L := (InfiniteGalois.normal_iff_isGalois (L.restrictScalars K)).1 (by
    rw [show (L.restrictScalars K).fixingSubgroup = φ.ker ⊓ ω.ker from Subgroup.ext fun g => ((IntermediateField.mem_fixingSubgroup_iff _ g).trans Subtype.forall').trans (hL g)]; infer_instance)
  obtain ⟨d, fd⟩ := ((frobeniusExistence_holds K N).2 _ m l).2 ul
  obtain ⟨k, k0, ry⟩ := exists_character_eq_on_ray_class (rm p m K N p2 pm m0 z 1) ol fd
  obtain ⟨cm, s1, s2, bj⟩ := commute_pow_eq_one_and_bijective_pow_mul_pow hL a1 a2 t1 t2 rfl rfl
  obtain ⟨s, ks, lp⟩ := unitsNearOne_lp hL m0 lw le_rfl (one_mem _) t1 (map_one _).symm rfl (fun g i => by rw [(restrictNormalHom_eq_one_iff hL).2 i]; exact one_mem _) (.one_left _) s2 k
  obtain ⟨j, r2⟩ := ((Filter.tendsto_add_atTop_nat 1).eventually ((rg p m L N p2 pm m0 (z.elim fun ζ h => ⟨_, h.map_of_injective (algebraMap K L).injective⟩)).2 s)).exists
  obtain ⟨ι, i⟩ := exists_injective_zmod_to_zmod_pow p j
  obtain ⟨a, rfl⟩ := (range_galoisRestrictScalars F).ge (e.ge a2)
  obtain ⟨b, rfl⟩ := (range_galoisRestrictScalars F).ge (e.ge b2)
  obtain ⟨I, ci, rd⟩ := (rg p m F N p2 pm m0 (z.elim fun ζ h => ⟨_, h.map_of_injective (algebraMap K F).injective⟩)).1 (j + 1) (a * b⁻¹)
  have mb : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map (algebraMap _ (𝓞 L)) ≠ ⊥ := fun I => mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).1
  have fi : L.fixingSubgroup.FiniteIndex := e' ▸ inferInstance
  obtain ⟨u, x, y, v, w⟩ := r2 (I.map (algebraMap _ _)) ⊤ ⟨mb I ci.1, by simpa [Ideal.map_sup, Ideal.map_span, Ideal.map_top] using congrArg (Ideal.map (algebraMap _ (𝓞 L))) ci.2⟩ (idealCoprime_top m) fun ψ o d f => by
    have := rd _ (transfer_mem_continuousCharactersModN _ L.fixingSubgroup_isOpen (o.preimage (continuous_algEquiv_of_eventually_eq₂ L.fixingSubgroupEquiv fun g y => (continuous_subtype_val.tendsto g).eventually (eventually_algEquiv_apply_eq₃ g.1 y)))) _ (tf m F N _ L ψ d (fun q h n g i => e'.ge (uφ q h n i)) f)
    rw [idealExtension_eq_of_map_mul _ (by rw [Ideal.map_top, idealExtension_top₂]) (fun I J h h' => by rw [Ideal.map_mul, idealExtension_mul₂ _ (mb I h) (mb J h')]) ci.1] at this
    have k : ∀ g : N ≃ₐ[F] N, g ^ p ∈ L.fixingSubgroup := fun g => e'.ge ((map_pow _ _ _).trans (multiplicative_zmod_pow_self _))
    rw [this, idealExtension_top₂, map_mul, map_inv, transfer_eq_apply_pow _ e' _ a1 ⟨_, k a⟩ rfl, show MonoidHom.transfer _ b = _ from b1.elim (fun i => by
      obtain rfl : b = 1 := AlgEquiv.ext fun y => (DFunLike.congr_fun i y :)
      rw [map_one]; exact ((congrArg _ (Subtype.ext (one_pow p))).trans (map_one _)).symm) fun i => transfer_eq_apply_pow _ e' _ i ⟨_, k b⟩ rfl, ← map_inv, ← map_mul]
    rw [← map_pow, ← map_pow, ← map_inv, ← map_mul] at c
    exact hQ L (fun g i => (hL g).2 i) _ ψ o d f _ c
  have fr : Module.finrank (𝓞 F) (𝓞 L) = p := by
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, IntermediateField.finrank_eq_fixingSubgroup_index, e', Subgroup.index_ker,
      MonoidHom.range_eq_top.2 fun g => ((bijective_pow_fin_of_ne_one a1).2 g).elim fun n h => ⟨a ^ n.1, (map_pow _ _ _).trans h⟩]
    simp
  obtain ⟨u', v', w'⟩ := n1 p m s k K L _ _ Fact.out p2 pm m0 k0 ks cm s1 s2 bj lp ((I ^ u).map (algebraMap _ _)) (Ideal.relNorm (𝓞 K) (I ^ u))
    (by rw [Ideal.pointwise_smul_def, Ideal.map_map]; exact congrArg (Ideal.map · _) (RingHom.ext fun y => FaithfulSMul.algebraMap_injective _ (𝓞 N) ((algebraMap_restrictNormalHom_smul _ _).trans (RingOfIntegers.ext (a.commutes y)))))
    (by rw [← Ideal.relNorm_relNorm (𝓞 K) (𝓞 F) (Ideal.map _ _), Ideal.relNorm_algebraMap, fr, map_pow _ _ p]) ⟨x, y, by simpa only [Ideal.map_pow, Ideal.top_pow] using w⟩
  have nf := normFrobeniusCompatibility_of frobeniusExistence_holds K N F _ m (ι.comp l) (fun q => ι (d q)) fun g q a b c => congrArg ι (fd g q a b c)
  have := ry _ _ (pow_ne_zero _ (mt Ideal.relNorm_eq_bot_iff.1 (idealCoprime_pow ci u).1)) top_ne_bot w'
  rw [map_pow, idealExtension_pow, idealExtension_pow, idealExtension_top₂, i ((idealExtension_map ι d _).symm.trans ((nf.2 I ci.1).symm.trans (rd _ (comp_rs_mem_ch F (hom_comp_mem_continuousCharactersModN ι ol)) _ nf.1)))] at this
  simpa [mul_inv_eq_one] using zmod_eq_one_of_pow_eq_one_of_not_dvd v (zmod_eq_one_of_pow_eq_one_of_not_dvd v' this)
end
end ProPGrothendieck.RestrictedRamification
