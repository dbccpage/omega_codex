import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowersGenerate
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open NumberField ProPGrothendieck.MeasureValuedCocycles IntermediateField
section
variable {L N : Type} [Field L] [NumberField L] [Field N] [Algebra L N]

theorem mem_Ur_iff_inertia_fixes (S : Set (Ideal (𝓞 L))) (E : IntermediateField L N) (x : N) : x ∈ MaxUnramifiedOutside S E ↔ ∀ w : Ideal (𝓞 N), w.IsMaximal →
    w.comap (algebraMap (𝓞 L) (𝓞 N)) ∉ S → ∀ g ∈ w.inertia (N ≃ₐ[L] N), g ∈ E.fixingSubgroup → g x = x := by
  rw [MaxUnramifiedOutside, mem_fixedField_iff]
  change _ ≤ MulAction.stabilizer (N ≃ₐ[L] N) x ↔ _
  rw [iSup₂_le_iff]
  exact ⟨fun h w m s g a b => h w ⟨m, s⟩ ⟨a, b⟩, fun h w m g a => h w m.1 m.2 g a.1 a.2⟩

omit [NumberField L] in
theorem mem_iSup_fixedField_iff_of_antitone (D : ℕ → Subgroup (N ≃ₐ[L] N)) (h : Antitone D) (x : N) : x ∈ ⨆ n, fixedField (D n) ↔ ∃ n, ∀ g ∈ D n, g x = x := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed (Monotone.directed_le fun a b c => fixedField_le (h c)), Set.mem_iUnion]
  simp only [SetLike.mem_coe, mem_fixedField_iff]

theorem exists_mem_fixingSubgroup_conj_ringEquiv (E : IntermediateField L N) (σ : N ≃+* N) (h : ∀ m ∈ E, σ m ∈ E) (g : N ≃ₐ[L] N) (a : g ∈ E.fixingSubgroup) :
    ∃ k ∈ E.fixingSubgroup, ∀ x, σ (k x) = g (σ x) := by
  have a' := (mem_fixingSubgroup_iff _ _).1 a
  refine ⟨.ofRingEquiv (f := (σ.trans g.toRingEquiv).trans σ.symm) fun y => ?_, (mem_fixingSubgroup_iff _ _).2 fun y b => ?_, fun x => by simp⟩
  · simp [a' _ (h _ (E.algebraMap_mem y))]
  · simp [a' _ (h _ b)]

theorem ringEquiv_mem_maxUnramifiedOutside (S : Set (Ideal (𝓞 L))) (E : IntermediateField L N) (σ : N ≃+* N) (h : ∀ m ∈ E, σ m ∈ E)
    (s : ∀ w : Ideal (𝓞 N), (w.comap (RingOfIntegers.mapRingEquiv σ)).comap (algebraMap (𝓞 L) (𝓞 N)) ∈ S → w.comap (algebraMap (𝓞 L) (𝓞 N)) ∈ S)
    (x : N) (a : x ∈ MaxUnramifiedOutside S E) : σ x ∈ MaxUnramifiedOutside S E := by
  rw [mem_Ur_iff_inertia_fixes] at a ⊢
  intro w m b g c d
  obtain ⟨k, e, f⟩ := exists_mem_fixingSubgroup_conj_ringEquiv E σ h g d
  rw [← f, a _ (Ideal.comap_isMaximal_of_surjective _ (RingOfIntegers.mapRingEquiv σ).surjective) (mt (s w) b) k (fun y => ?_) e]
  have := c (RingOfIntegers.mapRingEquiv σ y)
  change _ ∈ w at this
  change _ ∈ w.comap _
  rw [Ideal.mem_comap]
  convert this using 1
  rw [map_sub]
  congr 1
  exact Subtype.ext (f y)

variable [IsAlgClosure L N]

theorem isGalois_of_stable₂ (T : IntermediateField L N) (h : ∀ g : N ≃ₐ[L] N, ∀ x ∈ T, g x ∈ T) : IsGalois L T :=
  (InfiniteGalois.normal_iff_isGalois T).1 ⟨fun k a g => (mem_fixingSubgroup_iff _ _).2 fun x b => by
    simp [(mem_fixingSubgroup_iff _ _).1 a _ (h g.symm x b), AlgEquiv.aut_inv]⟩

theorem map_mem_of_isGalois (T : IntermediateField L N) [IsGalois L T] (g : N ≃ₐ[L] N) (x : N) (a : x ∈ T) : g x ∈ T := by
  have := g.restrictNormal_commutes T ⟨x, a⟩
  change _ = g x at this
  exact this ▸ (g.restrictNormal T ⟨x, a⟩).2

theorem isGalois_Ur (S : Set (Ideal (𝓞 L))) (E : IntermediateField L N) [IsGalois L E] : IsGalois L (MaxUnramifiedOutside S E) :=
  isGalois_of_stable₂ _ fun g => ringEquiv_mem_maxUnramifiedOutside S E g.toRingEquiv (map_mem_of_isGalois E g) fun w a => by
    convert a using 1
    ext y
    simp only [Ideal.mem_comap]
    rw [show RingOfIntegers.mapRingEquiv g.toRingEquiv (algebraMap (𝓞 L) (𝓞 N) y) = algebraMap (𝓞 L) (𝓞 N) y from Subtype.ext (g.commutes y)]

theorem fixingSubgroup_le_of_isClosed (M : IntermediateField L N) (K : Subgroup (N ≃ₐ[L] N)) (c : IsClosed (K : Set (N ≃ₐ[L] N))) (h : ∀ x, (∀ g ∈ K, g x = x) → x ∈ M) :
    M.fixingSubgroup ≤ K := by
  have := InfiniteGalois.fixingSubgroup_fixedField ⟨K, c⟩
  exact (fixingSubgroup_le (K1 := fixedField K) fun x a => h x ((mem_fixedField_iff _ _).1 a)).trans this.le

theorem exists_mem_stabilizer_le_openSubgroup (M : IntermediateField L N) (U : OpenSubgroup (N ≃ₐ[L] N)) (h : M.fixingSubgroup ≤ U) : ∃ x ∈ M, ∀ g : N ≃ₐ[L] N, g x = x → g ∈ U := by
  obtain ⟨F, _, e⟩ := exists_finiteDimensional_fixingSubgroup_eq U.toSubgroup U.isOpen
  obtain ⟨x, hx⟩ := Field.exists_primitive_element L F
  have f : F = L⟮x.1⟯ := by rw [← lift_adjoin_simple, hx, lift_top]
  refine ⟨x, ?_, fun g a => ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup M, mem_fixedField_iff]
    exact fun g a => (mem_fixingSubgroup_iff _ _).1 (e.ge (h a)) _ x.2
  · refine e.le ((le_iff_le (MulAction.stabilizer (N ≃ₐ[L] N) x.1) F).1 (f.le.trans ?_) a)
    exact adjoin_simple_le_iff.2 fun t => t.2

theorem exists_finite_galois_closure_minimal (x : N) : ∃ F : IntermediateField L N, FiniteDimensional L F ∧ IsGalois L F ∧ x ∈ F ∧ ∀ T : IntermediateField L N, IsGalois L T → x ∈ T → F ≤ T := by
  have : FiniteDimensional L L⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  exact ⟨normalClosure L L⟮x⟯ N, inferInstance, inferInstance, le_normalClosure _ (mem_adjoin_simple_self L x),
    fun T _ a => normalClosure_le_iff_of_normal.2 (adjoin_simple_le_iff.2 a)⟩

theorem derivedSeries_eq_bot_iff_le_fixingSubgroup (F : IntermediateField L N) [IsGalois L F] (n : ℕ) : derivedSeries (F ≃ₐ[L] F) n = ⊥ ↔ derivedSeries (N ≃ₐ[L] N) n ≤ F.fixingSubgroup := by
  rw [← map_derivedSeries_eq (AlgEquiv.restrictNormalHom_surjective N), Subgroup.map_eq_bot_iff, F.restrictNormalHom_ker]

theorem mem_So_iff_derivedSeries_fixes (M : IntermediateField L N) [IsGalois L M] (x : N) : x ∈ SolublePart M ↔ x ∈ M ∧ ∃ n, ∀ g ∈ derivedSeries (N ≃ₐ[L] N) n, g x = x := by
  constructor
  · rw [← mem_iSup_fixedField_iff_of_antitone _ (antitone_nat_of_succ_le fun n => Subgroup.commutator_le_left _ _)]
    refine fun a => (show SolublePart M ≤ M ⊓ _ from sSup_le fun F ⟨b, _, _, n, c⟩ => le_inf b (le_iSup_of_le n ?_)) a
    exact (le_iff_le _ _).2 ((derivedSeries_eq_bot_iff_le_fixingSubgroup F n).1 c)
  · rintro ⟨a, n, b⟩
    obtain ⟨F, _, _, c, d⟩ := exists_finite_galois_closure_minimal (L := L) x
    have := derivedSeries_normal (N ≃ₐ[L] N) n
    exact (show F ≤ SolublePart M from le_sSup ⟨d M inferInstance a, inferInstance, inferInstance, n,
      (derivedSeries_eq_bot_iff_le_fixingSubgroup F n).2 ((le_iff_le _ _).1 (d _ inferInstance ((mem_fixedField_iff _ _).2 b)))⟩) c

theorem relfinrank_eq_relIndex_fixingSubgroup {E F : IntermediateField L N} [FiniteDimensional L E] (h : E ≤ F) : E.relfinrank F = F.fixingSubgroup.relIndex E.fixingSubgroup := by
  have a := finrank_bot_mul_relfinrank h
  rw [finrank_eq_fixingSubgroup_index N F, ← Subgroup.relIndex_mul_index (fixingSubgroup_le h), ← finrank_eq_fixingSubgroup_index N E, mul_comm] at a
  exact mul_right_cancel₀ Module.finrank_pos.ne' a

theorem mem_Pp_iff_pow_prime_pow_fixes (p : ℕ) [Fact p.Prime] (E M : IntermediateField L N) [FiniteDimensional L E] [IsGalois L E] [IsGalois L M] (h : E ≤ M) (x : N) :
    x ∈ PPartOver p E M ↔ x ∈ M ∧ ∃ n, ∀ g ∈ E.fixingSubgroup, (g ^ p ^ n) x = x := by
  let D : ℕ → Subgroup (N ≃ₐ[L] N) := fun n => Subgroup.closure ((· ^ p ^ n) '' E.fixingSubgroup)
  have d : ∀ n y, (∀ g ∈ D n, g y = y) ↔ ∀ g ∈ E.fixingSubgroup, (g ^ p ^ n) y = y := fun n y =>
    (Subgroup.closure_le (MulAction.stabilizer (N ≃ₐ[L] N) y)).trans Set.forall_mem_image
  have en := (InfiniteGalois.normal_iff_isGalois E).2 inferInstance
  constructor
  · simp only [← d]
    rw [← mem_iSup_fixedField_iff_of_antitone D (antitone_nat_of_succ_le fun n => (Subgroup.closure_le _).2 (by
      rintro _ ⟨g, a, rfl⟩
      exact Subgroup.subset_closure ⟨g ^ p, pow_mem a p, by simp only [← pow_mul, pow_succ']⟩))]
    refine fun a => (show PPartOver p E M ≤ M ⊓ _ from sSup_le fun F ⟨b, c, _, n, e⟩ => le_inf c (le_iSup_of_le n ?_)) a
    have := (InfiniteGalois.normal_iff_isGalois F).2 inferInstance
    refine (le_iff_le _ _).2 ((Subgroup.closure_le _).2 ?_)
    rintro _ ⟨g, a, rfl⟩
    rw [relfinrank_eq_relIndex_fixingSubgroup b] at e
    exact e ▸ Subgroup.pow_relIndex_mem _ a
  · rintro ⟨a, n, b⟩
    obtain ⟨F, _, _, c, f⟩ := exists_finite_galois_closure_minimal (L := L) x
    have : IsGalois L (fixedField (D n)) := isGalois_of_stable₂ _ fun g y t => by
      rw [mem_fixedField_iff, d] at t ⊢
      intro k u
      have := t _ (en.conj_mem' k u g)
      rw [show (g⁻¹ * k * g) ^ p ^ n = g⁻¹ * k ^ p ^ n * g by simpa using conj_pow (a := g⁻¹) (b := k) (i := p ^ n)] at this
      simpa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] using this
    have u := (le_iff_le _ _).1 (f _ this ((mem_fixedField_iff _ _).2 ((d n x).2 b)))
    have : IsGalois L ↥(E ⊔ F) := inferInstance
    refine (show E ⊔ F ≤ PPartOver p E M from le_sSup ⟨le_sup_left, sup_le h (f M inferInstance a), this, ?_⟩) ((le_sup_right : F ≤ E ⊔ F) c)
    have := (InfiniteGalois.normal_iff_isGalois _).2 this
    have v : (E ⊔ F).fixingSubgroup.relIndex E.fixingSubgroup ≠ 0 := by
      rw [← relfinrank_eq_relIndex_fixingSubgroup le_sup_left]
      intro z
      have := finrank_bot_mul_relfinrank (le_sup_left : E ≤ E ⊔ F)
      rw [z, mul_zero] at this
      exact Module.finrank_pos.ne this
    rw [relfinrank_eq_relIndex_fixingSubgroup le_sup_left]
    have := Nat.finite_of_card_ne_zero v
    refine IsPGroup.iff_card.1 fun y => ⟨n, ?_⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, fixingSubgroup_sup]
    exact ⟨pow_mem y.2 _, u (Subgroup.subset_closure ⟨y, y.2, rfl⟩)⟩

variable {p : ℕ} [Fact p.Prime] {S : Set (Ideal (𝓞 L))}

theorem natCast_not_mem_of_comap_not_mem (s : ContainsPrimesAboveP p S) {w : Ideal (𝓞 N)} (m : w.IsMaximal) (a : w.comap (algebraMap (𝓞 L) (𝓞 N)) ∉ S) : (p : 𝓞 N) ∉ w := fun b =>
  a (s _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w) (by rwa [Ideal.mem_comap, map_natCast]))

theorem exists_primitiveRoot_mem_So_Ur (s : ContainsPrimesAboveP p S) : ∃ ζ ∈ SolublePart (MaxUnramifiedOutside S (⊥ : IntermediateField L N)), IsPrimitiveRoot ζ p := by
  have := IsAlgClosure.isAlgClosed L (K := N)
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap L N).injective
  have pp : p.Prime := Fact.out
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot N p
  have := isGalois_Ur S (⊥ : IntermediateField L N)
  refine ⟨ζ, (mem_So_iff_derivedSeries_fixes _ _).2 ⟨(mem_Ur_iff_inertia_fixes _ _ _).2 fun w m a g b _ => ?_, 1, fun g b => ?_⟩, z⟩
  · obtain ⟨y, rfl, e⟩ := exists_ringOfIntegers_coe_eq_rootOfUnity pp.ne_zero z.pow_eq_one
    exact congrArg Subtype.val (rootOfUnity_eq_of_sub_mem_prime m.isPrime pp.ne_zero (natCast_not_mem_of_comap_not_mem s m a) (by rw [← smul_pow', e, smul_one]) e (b y))
  · have : Fact (1 < p) := ⟨pp.one_lt⟩
    rw [← z.autToPow_spec L g, show z.autToPow L g = 1 from Abelianization.commutator_subset_ker _ b, Units.val_one, ZMod.val_one, pow_one]

theorem map_mem_of_mem_fixingSubgroup_of_le_Ur (s : ContainsPrimesAboveP p S) {E T : IntermediateField L N} (h : T ≤ MaxUnramifiedOutside S E) (U : OpenSubgroup (N ≃ₐ[L] N)) (z : U →* Multiplicative ℤ_[p]) (c : Continuous z)
    (u : T.fixingSubgroup ≤ U) (A : Subgroup (Multiplicative ℤ_[p])) (a : IsClosed (A : Set (Multiplicative ℤ_[p])))
    (f : ∀ x ∈ MaxUnramifiedOutside S E, (∀ g ∈ (A.comap z).map U.toSubgroup.subtype, g x = x) → x ∈ T) (g : U) (b : g.1 ∈ T.fixingSubgroup) : z g ∈ A := by
  obtain ⟨k, d, e⟩ := fixingSubgroup_le_of_isClosed T ((A.comap z).map U.toSubgroup.subtype) (U.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (a.preimage c))
    (fun x t => f x ((mem_Ur_iff_inertia_fixes _ _ _).2 fun w m r k i j => by
      have v : k ∈ U := u ((mem_fixingSubgroup_iff _ _).2 fun y l => (mem_Ur_iff_inertia_fixes _ _ _).1 (h l) w m r k i j)
      refine t k ⟨⟨k, v⟩, ?_, rfl⟩
      change z ⟨k, v⟩ ∈ A
      rw [places_lemma_seven_holds p L N U z w c m (natCast_not_mem_of_comap_not_mem s m r) ⟨k, v⟩ i]
      exact A.one_mem) t) b
  obtain rfl : k = g := Subtype.ext e
  exact d

theorem So_le_self (M : IntermediateField L N) : SolublePart M ≤ M := sSup_le fun _ a => a.1

theorem Cl_Ur_bot (s : ContainsPrimesAboveP p S) : IsCharacterClosedField p (MaxUnramifiedOutside S (⊥ : IntermediateField L N)) := by
  obtain ⟨ζ, a, b⟩ := exists_primitiveRoot_mem_So_Ur (N := N) s
  exact ⟨⟨ζ, So_le_self _ a, b⟩, fun U z c u g t => map_mem_of_mem_fixingSubgroup_of_le_Ur s le_rfl U z c u ⊥ isClosed_singleton (fun _ a _ => a) g t⟩

theorem Cl_So_Ur_bot (s : ContainsPrimesAboveP p S) : IsCharacterClosedField p (SolublePart (MaxUnramifiedOutside S (⊥ : IntermediateField L N))) := by
  have := isGalois_Ur S (⊥ : IntermediateField L N)
  refine ⟨exists_primitiveRoot_mem_So_Ur s, fun U z c u g t => map_mem_of_mem_fixingSubgroup_of_le_Ur s (So_le_self _) U z c u ⊥ isClosed_singleton (fun x a b => ?_) g t⟩
  obtain ⟨y, d, e⟩ := exists_mem_stabilizer_le_openSubgroup _ U u
  obtain ⟨-, n, f⟩ := (mem_So_iff_derivedSeries_fixes _ _).1 d
  refine (mem_So_iff_derivedSeries_fixes _ _).2 ⟨a, n + 1, fun k i => b k ((Subgroup.commutator_le.2 fun v hv w hw => ?_ : derivedSeries _ (n + 1) ≤ _) i)⟩
  let v' : U := ⟨v, e v (f v hv)⟩
  let w' : U := ⟨w, e w (f w hw)⟩
  refine ⟨v' * w' * v'⁻¹ * w'⁻¹, show z _ = 1 from ?_, rfl⟩
  simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]

theorem le_maxUnramifiedOutside (S : Set (Ideal (𝓞 L))) (E : IntermediateField L N) : E ≤ MaxUnramifiedOutside S E := fun x a => (mem_Ur_iff_inertia_fixes _ _ _).2 fun _ _ _ _ _ b => (mem_fixingSubgroup_iff _ _).1 b x a

theorem Cl_Pp_Ur (s : ContainsPrimesAboveP p S) (E : IntermediateField L N) [FiniteDimensional L E] [IsGalois L E] (h : ∃ ζ ∈ E, IsPrimitiveRoot ζ p) : IsCharacterClosedField p (PPartOver p E (MaxUnramifiedOutside S E)) := by
  have := isGalois_Ur S E
  have H := mem_Pp_iff_pow_prime_pow_fixes p E _ (le_maxUnramifiedOutside S E)
  obtain ⟨ζ, a, b⟩ := h
  refine ⟨⟨ζ, (H _).2 ⟨le_maxUnramifiedOutside S E a, 0, fun g c => by simpa using (mem_fixingSubgroup_iff _ _).1 c ζ a⟩, b⟩, fun U z c u g t => ?_⟩
  obtain ⟨y, d, e⟩ := exists_mem_stabilizer_le_openSubgroup _ U u
  obtain ⟨-, n, f⟩ := (H _).1 d
  have : ∀ k : ℕ, (z g).toAdd ∈ Ideal.span {(p : ℤ_[p]) ^ k} := fun k =>
    map_mem_of_mem_fixingSubgroup_of_le_Ur s (fun x a => ((H x).1 a).1) U z c u (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup (by
      have : IsClosed {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-k : ℤ)} := isClosed_le continuous_norm continuous_const
      simp only [PadicInt.norm_le_pow_iff_mem_span_pow] at this
      exact this) (fun x a b => (H x).2 ⟨a, n + k, fun v i => b _ ⟨(⟨_, e _ (f v i)⟩ : U) ^ p ^ k, by
        change (z (_ ^ p ^ k)).toAdd ∈ Ideal.span {(p : ℤ_[p]) ^ k}
        rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), by rw [pow_add, pow_mul]; rfl⟩⟩) g t
  refine toAdd_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun k => ?_)
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact this k

theorem isGalois_So (M : IntermediateField L N) [IsGalois L M] : IsGalois L (SolublePart M) := isGalois_of_stable₂ _ fun g x a => by
  obtain ⟨b, n, c⟩ := (mem_So_iff_derivedSeries_fixes _ _).1 a
  refine (mem_So_iff_derivedSeries_fixes _ _).2 ⟨map_mem_of_isGalois M g x b, n, fun k d => ?_⟩
  simpa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] using c _ ((derivedSeries_normal _ n).conj_mem' k d g)

theorem map_mem_Pp_Ur (E : IntermediateField L N) [FiniteDimensional L E] [IsGalois L E] (σ : N ≃+* N) (h : ∀ m ∈ E, σ m ∈ E) (s : ∀ x ∈ MaxUnramifiedOutside S E, σ x ∈ MaxUnramifiedOutside S E)
    (x : N) (a : x ∈ PPartOver p E (MaxUnramifiedOutside S E)) : σ x ∈ PPartOver p E (MaxUnramifiedOutside S E) := by
  have := isGalois_Ur S E
  rw [mem_Pp_iff_pow_prime_pow_fixes p E _ (le_maxUnramifiedOutside S E)] at a ⊢
  obtain ⟨b, n, c⟩ := a
  refine ⟨s x b, n, fun g d => ?_⟩
  obtain ⟨k, e, f⟩ := exists_mem_fixingSubgroup_conj_ringEquiv E σ h g d
  have : ∀ (i : ℕ) y, σ ((k ^ i) y) = (g ^ i) (σ y) := fun i => by
    induction i with
    | zero => simp
    | succ i t => intro y; simp only [pow_succ', AlgEquiv.mul_apply, f, t]
  rw [← this, c k e]

theorem Rl_of_real_embedding (M : IntermediateField L N) [IsGalois L M] (h : Nonempty (L →+* ℝ)) : IsNormalOverRealSubfield M :=
  ⟨⊤, h.some.comp (⊤ : Subfield L).subtype, fun σ a => map_mem_of_isGalois M (.ofRingEquiv (f := σ) fun x => a x trivial)⟩

theorem P3_of_ringHom {A B : Type} [Field A] [Field B] (f : A →+* B) (h : P3 p A) : P3 p B := by
  obtain ⟨w, a, b⟩ := h
  let _ := f.toAlgebra
  have : ∀ i, ∃ q : Ideal (𝓞 B), q.IsMaximal ∧ q.comap (algebraMap (𝓞 A) (𝓞 B)) = w i := fun i => by
    have := (b i).1
    exact Ideal.exists_ideal_over_maximal_of_isIntegral (w i) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (RingOfIntegers.algebraMap.injective A B)]; exact bot_le)
  choose q c d using this
  refine ⟨q, fun i j e => a (by rw [← d, e, d]), fun i => ⟨c i, ?_⟩⟩
  have := (b i).2
  rwa [← d, Ideal.mem_comap, map_natCast] at this

theorem P3_So_Ur_of_HC (s : ContainsPrimesAboveP p S) (h : SolubleExtensionThreePlaces p) : P3 p (SolublePart (MaxUnramifiedOutside S (⊥ : IntermediateField L N))) := by
  have := IsAlgClosure.isAlgClosed L (K := N)
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap L N).injective
  have : IsAlgClosure ℚ N := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ L N⟩
  have := isGalois_Ur S (⊥ : IntermediateField L N)
  have := isGalois_Ur {v | (p : 𝓞 ℚ) ∈ v} (⊥ : IntermediateField ℚ N)
  let r : (N ≃ₐ[L] N) →* (N ≃ₐ[ℚ] N) := .mk' (AlgEquiv.restrictScalars ℚ) fun _ _ => rfl
  refine P3_of_ringHom (Subfield.inclusion (S := (SolublePart (MaxUnramifiedOutside {v | (p : 𝓞 ℚ) ∈ v} (⊥ : IntermediateField ℚ N))).toSubfield) (T := (SolublePart (MaxUnramifiedOutside S (⊥ : IntermediateField L N))).toSubfield) fun x a => ?_) (h N)
  obtain ⟨b, n, c⟩ := (mem_So_iff_derivedSeries_fixes _ _).1 a
  refine (mem_So_iff_derivedSeries_fixes _ _).2 ⟨(mem_Ur_iff_inertia_fixes _ _ _).2 fun w m d g e _ => (mem_Ur_iff_inertia_fixes _ _ _).1 b w m (fun t => natCast_not_mem_of_comap_not_mem s m d ?_) (r g) e (by simp), n, fun g d => c (r g) (map_derivedSeries_le_derivedSeries r n ⟨g, d, rfl⟩)⟩
  rwa [Set.mem_ofPred_eq, Ideal.mem_comap, map_natCast] at t
end

theorem conjugation_by_automorphism_statement_holds : RestrictedRamificationStatement := by
  intro p _ L N _ _ _ _ _ _ S s
  have := isGalois_Ur S (⊥ : IntermediateField L N)
  have := isGalois_So (MaxUnramifiedOutside S (⊥ : IntermediateField L N))
  refine ⟨?_, fun E _ _ z => ?_⟩
  · rintro M (rfl | rfl)
    · exact ⟨inferInstance, Cl_Ur_bot s, Rl_of_real_embedding _, fun h => P3_of_ringHom (inclusion (So_le_self _)).toRingHom (P3_So_Ur_of_HC s h)⟩
    · exact ⟨inferInstance, Cl_So_Ur_bot s, Rl_of_real_embedding _, P3_So_Ur_of_HC s⟩
  · have := isGalois_Ur S E
    refine ⟨isGalois_of_stable₂ _ fun g => map_mem_Pp_Ur E g.toRingEquiv (map_mem_of_isGalois E g) (map_mem_of_isGalois _ g), Cl_Pp_Ur s E z, fun a b =>
      ⟨(algebraMap ℚ L).fieldRange, (algebraMap ℚ ℝ).comp (algebraMap ℚ L).rangeRestrictFieldEquiv.symm.toRingHom, fun σ _ => map_mem_Pp_Ur E σ (a σ) (ringEquiv_mem_maxUnramifiedOutside S E σ (a σ) fun w t => b _ t _ ?_)⟩⟩
    ext n
    simp [Ideal.mem_comap]
end ProPGrothendieck.NumberFieldCase₂
