import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters.InvariantCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part03

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open IntermediateField ProPGrothendieck.FinitelyGeneratedFields

def inertiaTrivialCharacterOrder : Prop := ∀ (K : Type) [Field K] [CharZero K], (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∃ F : Subfield K, (∃ s : Finset F, Subfield.closure (s : Set F) = ⊤) ∧ Module.Finite F K ∧
    ∀ (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (p : ℕ) [Fact p.Prime], Odd p →
      ∀ ψ : Gal(Ω/F) →* ℤ_[p]ˣ, Continuous ψ →
        (∃ (ι : algebraicClosure F Ω →+* PadicAlgCl p), ∃ U ∈ nhds (1 : Gal(Ω/F)), ∀ s ∈ U, IsInducedByPadicInertia F ι s → s ∈ ψ.ker) →
        ψ ^ (p - 1) = 1

example : inertiaTrivialCharacterOrder ↔ Z1 := by
  refine forall₃_congr fun K _ _ => imp_congr_right fun _ => exists_congr fun F => ⟨fun ⟨a, b, c⟩ => ⟨b, a, ?_⟩, fun ⟨a, b, c⟩ => ⟨b, a, ?_⟩⟩
  · intro p hp Ω _ _ _ ψ ι h2 hψ H s
    exact DFunLike.congr_fun (c Ω p (hp.out.odd_of_ne_two h2) ψ hψ ⟨ι, _, H, fun _ h => h⟩) s
  · intro Ω _ _ _ p _ h2 ψ hψ ⟨ι, U, hU, H⟩
    exact MonoidHom.ext (c p Ω ψ ι (by rintro rfl; exact absurd h2 (by decide)) hψ (Filter.mem_of_superset hU H))

def SmallExponentsFrobeniusBoundFails : Prop := ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ (K : Type) [Field K] [CharZero K],
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω],
  ∃ I : Finset (algebraicClosure K Ω →+* PadicAlgCl p), ∀ η : Gal(Ω/K) →* ℤ_[p]ˣ, Continuous η →
    ∀ w : (algebraicClosure K Ω →+* PadicAlgCl p) → ℕ,
    (∃ U ∈ nhds (1 : Gal(Ω/K)), ∀ s ∈ U, ∀ ι ∈ I, IsInducedByPadicInertia K ι s → η s = cyclotomicCharacter Ω p s.toRingEquiv ^ w ι) →
    ∀ b : ℕ, (∀ ι ∈ I, 2 * w ι < b) → ∀ (T : Finset (algebraicClosure K Ω)), ∀ U ∈ nhds (1 : Gal(Ω/K)),
      ∃ s ∈ U, ∃ (q : ℕ) (_ : Fact q.Prime) (j : algebraicClosure K Ω →+* PadicAlgCl q) (n : ℕ), q ≠ p ∧ (∀ c ∈ T, ‖j c‖ ≤ 1) ∧
        FinitelyGeneratedFields.Fr K j n s ∧ ∀ f : Polynomial ℤ, Polynomial.aeval ((η s)⁻¹ : ℤ_[p]ˣ).val f = 0 →
          ∃ z : ℂ, Polynomial.aeval z f = 0 ∧ 1 < ‖z‖ ^ 2 * (q : ℝ) ^ (n * b)

example : SmallExponentsFrobeniusBoundFails ↔ LineCharacterEmbeddingsProperty := by
  constructor
  · intro h K Ω _ _ _ _ _ hK p hp h2
    refine (h p (hp.out.odd_of_ne_two h2) K hK Ω).imp fun I H η T b w hη h1 h3 => ?_
    by_contra! hn
    obtain ⟨s, hs, q, _, j, n, a1, a2, a3, a4⟩ := H η hη w ⟨_, (Filter.eventually_all_finset I).2 h3, fun _ h => h⟩ b hn T _ h1
    obtain ⟨f, f1, f2⟩ := hs q j n a1 a2 a3
    obtain ⟨z, z1, z2⟩ := a4 f (map_inv η s ▸ f2)
    have := f1 z z1
    push_cast at this
    rw [pow_mul] at z2
    exact absurd this z2.not_ge
  · intro h p hp h2 K _ _ hK Ω _ _ _
    refine (h K Ω hK p (by rintro rfl; exact absurd h2 (by decide))).imp fun I H η hη w ⟨W, hW, h3⟩ b hb T U hU => ?_
    by_contra! hn
    obtain ⟨ι, hι, e⟩ := H η T b w hη (Filter.mem_of_superset hU fun s hs q _ j n a1 a2 a3 => by
      obtain ⟨f, f1, f2⟩ := hn s hs q _ j n a1 a2 a3
      refine ⟨f, fun z hz => ?_, (map_inv η s).symm ▸ f1⟩
      push_cast
      rw [← pow_mul]
      exact f2 z hz) fun ι hι => Filter.mem_of_superset hW fun s hs => h3 s hs ι hι
    exact absurd e (hb ι hι).not_ge

def characterOrderAtClosure (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] : Prop :=
  ∀ (ψ : (Ω ≃ₐ[F] Ω) →* ℤ_[p]ˣ) (ι : Ω →+* PadicAlgCl p), Continuous ψ →
    (∀ (s : Ω ≃ₐ[F] Ω) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      (∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1) → (∀ x, ι (s x) = σ (ι x)) → ψ s ^ (p - 1) = 1) →
    ∀ s, ψ s ^ (p - 1) = 1

theorem norm_pow_apply_sub_lt_one₂ {p : ℕ} [Fact p.Prime] (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (h : ∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1) (n : ℕ) :
    ∀ z, ‖z‖ ≤ 1 → ‖(σ ^ n) z - z‖ < 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    intro z hz
    have := IsUltrametricDist.norm_add_le_max ((σ ^ k) (σ z) - σ z) (σ z - z)
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt (ih _ ((norm_algEquiv_padicAlgCl p σ z).le.trans hz)) (h z hz))

theorem map_pow_apply_of_intertwining {F Ω E C : Type} [Field F] [Field Ω] [Algebra F Ω] [Field E] [Field C] [Algebra E C] (ι : Ω →+* C)
    (s : Ω ≃ₐ[F] Ω) (σ : C ≃ₐ[E] C) (h : ∀ x, ι (s x) = σ (ι x)) (n : ℕ) (x : Ω) : ι ((s ^ n) x) = (σ ^ n) (ι x) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, ih]

theorem torsion_padicInt_unit_pow_sub_one_eq_one_of_pow_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {u : ℤ_[p]ˣ} {n : ℕ} (hn : n ≠ 0) (h : u ^ n = 1) : u ^ (p - 1) = 1 :=
  by_contra fun e => (ab p ℂ u hp e).1 n hn h

theorem characterOrderAtClosure_of_range_eq (p : ℕ) [Fact p.Prime] {E E' Ω : Type} [Field E] [Field E'] [Field Ω] [Algebra E Ω]
    [Algebra E' Ω] [Algebra.IsAlgebraic E Ω] (h : ∀ a, ∃ b, algebraMap E Ω b = algebraMap E' Ω a)
    (h' : ∀ a, ∃ b, algebraMap E' Ω b = algebraMap E Ω a) (H : characterOrderAtClosure p E Ω) : characterOrderAtClosure p E' Ω := fun ψ ι hψ hI s =>
  H (ψ.comp (galoisHomOfBaseChange h)) ι (hψ.comp (continuous_monoidHom_galois_of_eventually_fixes _ fun x => eventually_nhds_one_algEquiv_apply_eq x)) (fun t σ h1 h2 => hI (galoisHomOfBaseChange h t) σ h1 h2) (galoisHomOfBaseChange h' s)

theorem characterOrderAtClosure_transcendental (p : ℕ) [hq : Fact p.Prime] {F Ω : Type} [Field F] [CharZero F]
    [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (t : Ω) (ht : Transcendental F t)
    [Algebra.IsAlgebraic F⟮t⟯ Ω] (hF : IsFinitelyGeneratedField F) (hp : p ≠ 2)
    (hZ : characterOrderAtClosure p F (algebraicClosure F Ω)) : characterOrderAtClosure p F⟮t⟯ Ω := by
  intro ψ ι hψ H
  set A := algebraicClosure F Ω with hAdef
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure F⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  have hle : F⟮t⟯ ≤ A⟮t⟯.restrictScalars F := adjoin_simple_le_iff.2 (mem_adjoin_simple_self A t)
  have : Algebra.IsAlgebraic A⟮t⟯ Ω :=
    isAlgebraic_of_algebraMap_comp_eq (E := F⟮t⟯) A⟮t⟯ ((F⟮t⟯.val.toRingHom).codRestrict A⟮t⟯ fun x => hle x.2) fun _ => rfl
  have htA : Transcendental A t := ht.algebraicClosure
  let r : (Ω ≃ₐ[F⟮t⟯] Ω) →* (A ≃ₐ[F] A) := (AlgEquiv.restrictNormalHom A).comp
    (galoisHomOfBaseChange fun a => ⟨algebraMap F F⟮t⟯ a, rfl⟩)
  have hr : ∀ s (x : A), (r s x : Ω) = s x := fun s x => AlgEquiv.restrictNormal_commutes _ A x
  have hc : Continuous r := continuous_monoidHom_galois_of_eventually_fixes r fun x =>
    (eventually_nhds_one_algEquiv_apply_eq (E := F⟮t⟯) (x : Ω)).mono fun g hg => Subtype.ext ((hr g x).trans hg)
  have hs : Function.Surjective r := fun s₀ => by
    obtain ⟨ι, h1, h2⟩ := exists_ringHom_extension_transcendental_eq t htA ((algebraMap A Ω).comp s₀.toRingEquiv.toRingHom) t
      fun a ha => htA (ha ▸ isAlgebraic_algebraMap (s₀ a))
    obtain ⟨s, h3⟩ := exists_algEquiv_comp_eq_of_eq_on_base (E := F⟮t⟯) (RingHom.id Ω) ι (ringHom_eq_on_adjoin_simple₂ t _ _ (fun a =>
      (h1 (algebraMap F A a)).trans (congrArg (algebraMap A Ω) (s₀.commutes a))) h2)
    exact ⟨s, AlgEquiv.ext fun x => Subtype.ext ((hr s x).trans ((h3 x).trans (h1 x)))⟩
  have hk : r.ker ≤ (ψ ^ (p - 1)).ker := fun s hs => by
    refine zg_holds F Ω F⟮t⟯ (Cv_adjoin_of_transcendental t ht) hF t rfl p ψ hp hψ s ?_
    refine (_root_.mem_fixingSubgroup_iff _).2 fun x hx => ?_
    have := hr s ⟨x, mem_algebraicClosure_iff.2 hx⟩
    rw [MonoidHom.mem_ker.1 hs] at this
    exact this.symm
  let χ := r.liftOfSurjective hs ⟨_, hk⟩
  have hχ : ∀ s, χ (r s) = ψ s ^ (p - 1) := fun s => MonoidHom.liftOfRightInverse_comp_apply ..
  have hχc : Continuous χ := by
    rw [(Topology.IsQuotientMap.of_surjective_continuous hs hc).continuous_iff]
    exact (hψ.pow (p - 1)).congr fun s => (hχ s).symm
  have key := hZ χ (ι.comp (algebraMap A Ω)) hχc fun s₀ σ h1 h2 => by
    obtain ⟨s, -, n, hn, h5⟩ := exists_galois_near_one_compat_pow F⟮t⟯ Ω (isFinitelyGeneratedField_adjoin_simple hF t) p ι _ Filter.univ_mem σ
    have h7 : r s = s₀ ^ n := AlgEquiv.ext fun x => (ι.comp (algebraMap A Ω)).injective (by
      rw [map_pow_apply_of_intertwining _ s₀ σ h2]
      exact (congrArg ι (hr s x)).trans (h5 x))
    refine torsion_padicInt_unit_pow_sub_one_eq_one_of_pow_eq_one hp (n := n) (by omega) ?_
    rw [← map_pow, ← h7, hχ, H s _ (norm_pow_apply_sub_lt_one₂ σ h1 n) h5]
  intro s
  have h0 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq.out.one_lt
  refine torsion_padicInt_unit_pow_sub_one_eq_one_of_pow_eq_one hp (mul_ne_zero h0 h0) ?_
  rw [pow_mul, ← hχ, key]

def characterOrderAllClosures (F : Type) [Field F] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω], p ≠ 2 → characterOrderAtClosure p F Ω

theorem characterOrderAllClosures_of_ringEquiv_rat {F : Type} [Field F] (e : ℚ ≃+* F) : characterOrderAllClosures F := by
  intro p _ Ω _ _ _ hp ψ ι hψ H
  refine (characterFiniteOfFiniteOnInertia_iff_closureEmbedding F).1 (characterFiniteOfFiniteOnInertia_of_ringEquiv e (zq cj km tm ab fb (mk cj) (dl cj))) p Ω hp ψ hψ fun ι' s σ h1 h2 => ?_
  obtain ⟨g, hg⟩ := exists_algEquiv_comp_eq_of_eq_on_base (E := F) ι ι' fun a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    exact RingHom.congr_fun (Subsingleton.elim ((ι'.comp (algebraMap F Ω)).comp e.toRingHom)
      ((ι.comp (algebraMap F Ω)).comp e.toRingHom)) a
  have := H (g * s * g⁻¹) σ h1 fun x => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg, h2, ← hg]
    exact congrArg (fun y => σ (ι y)) (g.apply_symm_apply x)
  rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this

theorem characterOrderAllClosures_simple_transcendental {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (t : E) (hF : IsFinitelyGeneratedField F) (ht : Transcendental F t)
    (htop : F⟮t⟯ = ⊤) (hZ : characterOrderAllClosures F) : characterOrderAllClosures E := by
  intro p _ Ω _ _ _ hp
  let : Algebra F Ω := ((algebraMap E Ω).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have hL : F⟮algebraMap E Ω t⟯ = (IsScalarTower.toAlgHom F E Ω).fieldRange := by
    rw [AlgHom.fieldRange_eq_map, ← htop, adjoin_map, Set.image_singleton]
    rfl
  have hm : ∀ a, algebraMap E Ω a ∈ F⟮algebraMap E Ω t⟯ := fun a => hL ▸ ⟨a, rfl⟩
  have : Algebra.IsAlgebraic F⟮algebraMap E Ω t⟯ Ω := isAlgebraic_of_algebraMap_comp_eq (E := E) _ ((algebraMap E Ω).codRestrict _ hm) fun _ => rfl
  refine characterOrderAtClosure_of_range_eq p (fun a => ⟨⟨_, hm a⟩, rfl⟩) (fun a => hL.le a.2) (characterOrderAtClosure_transcendental p (algebraMap E Ω t) ?_ hF hp (hZ p _ hp))
  exact (transcendental_algebraMap_iff (algebraMap E Ω).injective).2 ht

theorem characterOrderAllClosures_of_simple_transcendental {K : Type} [Field K] [CharZero K] (F E : Subfield K) (hle : F ≤ E) (x : E) (hF : IsFinitelyGeneratedField F)
    (hx : Transcendental F x.1) (H : ∀ S : Subfield E, (∀ y : E, y.1 ∈ F → y ∈ S) → x ∈ S → ∀ y, y ∈ S)
    (h : characterOrderAllClosures F) : characterOrderAllClosures E := by
  let := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine characterOrderAllClosures_simple_transcendental x hF ((transcendental_algebraMap_iff (A := K) Subtype.val_injective).1 hx) ?_ h
  exact eq_top_iff.2 fun y _ => H F⟮x⟯.toSubfield (fun z hz => F⟮x⟯.algebraMap_mem ⟨z.1, hz⟩) (mem_adjoin_simple_self F x) y

theorem exists_characterOrderAllClosures_isIntegral {K : Type} [Field K] [CharZero K] (s : Finset K) :
    ∃ T : Finset K, characterOrderAllClosures (Subfield.closure (T : Set K)) ∧ ∀ x ∈ s, IsIntegral (Subfield.closure (T : Set K)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_, by simp⟩
    rw [Finset.coe_empty, Subfield.closure_empty, Subfield.bot_eq_of_charZero]
    exact characterOrderAllClosures_of_ringEquiv_rat (algebraMap ℚ K).rangeRestrictFieldEquiv
  | insert x s _ ih =>
    obtain ⟨T, h1, h2⟩ := ih
    by_cases hx : IsAlgebraic (Subfield.closure (T : Set K)) x
    · exact ⟨T, h1, Finset.forall_mem_insert _ _ _ |>.2 ⟨hx.isIntegral, h2⟩⟩
    · refine ⟨insert x T, ?_⟩
      rw [Finset.coe_insert]
      refine ⟨characterOrderAllClosures_of_simple_transcendental _ _ (Subfield.closure_mono (Set.subset_insert _ _)) ⟨x, Subfield.subset_closure (Set.mem_insert _ _)⟩
        (isFinitelyGeneratedField_subfieldClosure T) hx (fun S a1 a2 => mem_subfield_of_closure_generators_mem _ S ?_) h1, Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun y hy => ?_⟩⟩
      · rintro z (h3 | h3)
        · rwa [show z = ⟨x, Subfield.subset_closure (Set.mem_insert _ _)⟩ from Subtype.ext h3]
        · exact a1 z (Subfield.subset_closure h3)
      · exact isIntegral_algebraMap (x := (⟨x, Subfield.subset_closure (Set.mem_insert _ _)⟩ :
          Subfield.closure (insert x (T : Set K))))
      · exact IsIntegral.map_of_comp_eq
          (Subfield.inclusion (Subfield.closure_mono (Set.subset_insert _ _))) (RingHom.id K) rfl (h2 y hy)

theorem z1_holds₂ : Z1 := by
  intro K _ _ ⟨s, hs⟩
  obtain ⟨T, h1, h2⟩ := exists_characterOrderAllClosures_isIntegral s
  refine ⟨_, ?_, isFinitelyGeneratedField_subfieldClosure T, fun p _ Ω _ _ _ ψ ι hp hψ H => ?_⟩
  · have h3 := finiteDimensional_adjoin (S := (s : Set K)) h2
    have h4 : adjoin (Subfield.closure (T : Set K)) (s : Set K) = ⊤ := eq_top_iff.2 fun x _ =>
      (Subfield.closure_le (t := (adjoin (Subfield.closure (T : Set K)) (s : Set K)).toSubfield)).2
        (subset_adjoin _ _) (hs.ge (Subfield.mem_top x))
    rw [h4] at h3
    exact topEquiv.toLinearEquiv.finiteDimensional
  · let i : Ω →+* algebraicClosure (Subfield.closure (T : Set K)) Ω := (RingHom.id Ω).codRestrict _ fun x =>
      mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic x)
    refine h1 p Ω hp ψ (ι.comp i) hψ fun g σ a1 a2 => ?_
    obtain ⟨g', hU, n, hn, h5⟩ := exists_galois_near_one_compat_pow _ Ω (isFinitelyGeneratedField_subfieldClosure T) p (ι.comp i) _ H σ
    obtain rfl : g' = g ^ n := AlgEquiv.ext fun x => (ι.comp i).injective (by rw [h5, map_pow_apply_of_intertwining _ g σ a2])
    refine torsion_padicInt_unit_pow_sub_one_eq_one_of_pow_eq_one hp (n := n) (by omega) ?_
    rw [← map_pow]
    refine hU ⟨σ ^ n, norm_pow_apply_sub_lt_one₂ σ a1 n, fun x y e => ?_⟩
    have := h5 x
    rw [← e] at this
    exact this

theorem exists_rat_closure_embedding_character (p : ℕ) [Fact p.Prime] : IsFinitelyGeneratedField ℚ ∧ ∃ (ι : algebraicClosure ℚ (AlgebraicClosure ℚ) →+* PadicAlgCl p)
    (ψ : Gal(AlgebraicClosure ℚ/ℚ) →* ℤ_[p]ˣ), Continuous ψ ∧ ∀ᶠ s : Gal(AlgebraicClosure ℚ/ℚ) in nhds 1, IsInducedByPadicInertia ℚ ι s → ψ s = 1 :=
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ (AlgebraicClosure ℚ)) := algebraicClosure.isAlgebraic ℚ _
  ⟨isFinitelyGeneratedField_rat, (IsAlgClosed.lift : algebraicClosure ℚ (AlgebraicClosure ℚ) →ₐ[ℚ] PadicAlgCl p).toRingHom, 1, continuous_const,
    Filter.Eventually.of_forall fun _ _ => rfl⟩

end ProPGrothendieck.FreeGroupTowers
