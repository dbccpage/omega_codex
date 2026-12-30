import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function IntermediateField ProPGrothendieck.CurveTowers
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_forall_pow_mul_of_eventually_nhds_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (x : G) {R : G → Prop} (h : ∀ᶠ y in 𝓝 1, R y) : ∃ n ≠ 0, ∀ m : ℕ, R (x ^ (n * m)) := by
  obtain ⟨U, u, o, m⟩ := mem_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := N.isNormal'
  exact ⟨N.toSubgroup.index, Subgroup.index_ne_zero_of_finite, fun m => u (hN (pow_mul x _ m ▸ pow_mem (N.toSubgroup.pow_index_mem x) m))⟩
theorem exists_ringEquiv_extending_fixing_transcendenceBasis {k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {t : I → Ω} (ht : IsTranscendenceBasis k t) (σ : k ≃+* k) :
    ∃ s : Ω ≃+* Ω, (∀ i, s (t i) = t i) ∧ ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis t ht
  let a := ht.1.aevalEquiv
  let e := (a.symm.toRingEquiv.trans (MvPolynomial.mapEquiv _ σ)).trans a.toRingEquiv
  have h : ∀ f, IsAlgClosure.equivOfEquiv Ω Ω e (MvPolynomial.aeval t f) = MvPolynomial.aeval t (MvPolynomial.map (σ : k →+* k) f) := fun f => by
    rw [← ht.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← ht.1.algebraMap_aevalEquiv]
    simp [e, a]
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun i => ?_, fun c => ?_⟩
  · simpa using h (.X i)
  · simpa using h (.C c)
section
variable {K Ω C F : Type} [Field K] [Field Ω] [Algebra K Ω] [Field C] [Field F] [Algebra C F] (ι : Ω →+* C) (u : F)
def isLiftFixingParameter (γ : RingAut F) (s : Ω ≃ₐ[K] Ω) : Prop := γ u = u ∧ ∃ g : RingAut C, (∀ c, γ (algebraMap _ F c) = algebraMap _ F (g c)) ∧ ∀ y, ι (s y) = g (ι y)
variable {u}
theorem exists_isLiftFixingParameter [CharZero K] [IsAlgClosure K Ω] [IsAlgClosed C] [IsAlgClosed F] (tr : Transcendental C u) (al : Algebra.IsAlgebraic C⟮u⟯ F) :
    (∀ S : Finset F, ∀ᶠ s : Ω ≃ₐ[K] Ω in 𝓝 1, ∃ γ, isLiftFixingParameter ι u γ s ∧ ∀ z ∈ S, γ z = z) ∧ ∀ s : Ω ≃ₐ[K] Ω, ∃ γ, isLiftFixingParameter ι u γ s ∧ ∀ S : Finset F, ∃ n ≠ 0, ∀ m : ℕ, ∀ z ∈ S, (γ ^ (n * m)) z = z := by
  let _ := ι.toAlgebra
  let _ := (ι.comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω C := .of_algebraMap_eq fun _ => rfl
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have : IsGalois K Ω := {}
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K C
  have hB' := (Algebra.IsAlgebraic.isTranscendenceBasis_iff K Ω).1 hB
  let k := adjoin K (Set.range ((↑) : B → C))
  have ak : Algebra.IsAlgebraic k C := hB.isAlgebraic_field
  have := k1_g0 ak
  have : IsGalois k⟮u⟯ F := by
    let T := algebraicClosure k⟮u⟯ F
    have le : C⟮u⟯ ≤ T.toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap.tower_top _) :=
      adjoin_simple_le_iff.2 (T.algebraMap_mem ⟨u, mem_adjoin_simple_self k u⟩)
    have : Algebra.IsAlgebraic T F := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := C⟮u⟯) z).tower_top_of_subalgebra_le (A := C⟮u⟯.toSubalgebra) le⟩
    exact k1_g0 (Algebra.IsAlgebraic.trans _ T _)
  let j := MulSemiringAction.toRingAut (F ≃ₐ[k⟮u⟯] F) F
  have ex : ∀ δ : F ≃ₐ[k⟮u⟯] F, ∃ s : Ω ≃ₐ[K] Ω, isLiftFixingParameter ι u (j δ) s := fun δ =>
    ⟨(((δ.restrictScalars k).restrictNormal C).restrictScalars K).restrictNormal Ω, δ.commutes ⟨u, mem_adjoin_simple_self k u⟩, ((δ.restrictScalars k).restrictNormal C).toRingEquiv,
      fun c => ((δ.restrictScalars k).restrictNormal_commutes C c).symm, fun y => (((δ.restrictScalars k).restrictNormal C).restrictScalars K).restrictNormal_commutes Ω y⟩
  choose ρ hρ using ex
  let i := (algebraMap C F).comp ι
  have h1 : ∀ δ y, i (ρ δ y) = δ (i y) := fun δ y => by
    obtain ⟨-, g, a, b⟩ := hρ δ
    exact (congrArg (algebraMap C F) (b y)).trans (a _).symm
  let ρ' : (F ≃ₐ[k⟮u⟯] F) →* (Ω ≃ₐ[K] Ω) := .mk' ρ fun a b => AlgEquiv.ext fun y => i.injective (by rw [h1, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, h1])
  have c : Continuous ρ' := e1_cont _ fun t z => ((e1_gal (i z)).eventually_eq t).mono fun s o => i.injective ((h1 _ _).trans (o.trans (h1 _ _).symm))
  have su : Surjective ρ' := fun s => by
    obtain ⟨g, g1, g2⟩ := exists_ringEquiv_extending_fixing_transcendenceBasis hB' s.toRingEquiv
    obtain ⟨γ, a, b⟩ := (AbsoluteGenusZero.ex_holds C F g).2 u u tr tr
    have gk : ∀ c : k, g c = c := fun c => em_eq (k := K) g.toRingHom (.id C) (fun c => (g2 (algebraMap K Ω c)).trans (congrArg ι (s.commutes c))) (by rintro _ ⟨x, rfl⟩; exact g1 x) c.2
    refine ⟨.ofRingEquiv (f := γ) fun z => em_eq (k := k) γ.toRingHom (.id F) (fun c => (b c).trans (congrArg _ (gk c))) (by rintro _ rfl; exact a) z.2, AlgEquiv.ext fun y => i.injective ((h1 _ _).trans ?_)⟩
    exact (b _).trans (congrArg _ (g2 y))
  have nb : ∀ S : Finset F, ∀ᶠ δ : F ≃ₐ[k⟮u⟯] F in 𝓝 1, ∀ z ∈ S, δ z = z := fun S => (eventually_all_finset S).2 fun z _ => (e1_gal z).eventually_eq 1
  refine ⟨fun S => ?_, fun s => ?_⟩
  · have := (ρ'.isOpenMap_of_sigmaCompact su c).image_mem_nhds (nb S)
    rw [map_one] at this
    exact mem_of_superset this (by rintro _ ⟨δ, a, rfl⟩; exact ⟨_, hρ δ, a⟩)
  · obtain ⟨δ, rfl⟩ := su s
    exact ⟨_, hρ δ, fun S => (exists_forall_pow_mul_of_eventually_nhds_one δ (nb S)).imp fun n o => ⟨o.1, fun m z a => map_pow j δ _ ▸ o.2 m z a⟩⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}
theorem ms_add_pow_mul_of_le {e t : Fin h → ℕ} {c c' : ℕ} (le : c ≤ c') {R : (PadicCoordinateGroup p h →* ℂ_[p]) → Prop} (m : CharacterFamilyCondition e c R) : CharacterFamilyCondition (fun i => e i + p ^ c * t i) c' R := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  intro θ 𝓖 a b
  let φ : ℕ × (Fin h → ℕ) → ℕ × (Fin h → ℕ) := fun z => (z.1, fun i => t i + p ^ d * z.2 i)
  have := b.1
  refine (eventually_map.1 (m θ (𝓖.map φ) a ⟨inferInstance, fun Q i N q => b.2 (Q ∘ φ) i N fun s A l => ?_⟩)).mono fun z o ω w v => o ω w fun i => by
    rw [v i]
    congr 1
    simp only [φ]
    ring
  refine (q (φ (0, s)).2 (A.image fun x => t i + p ^ d * x) (by
    rwa [Finset.card_image_of_injective _ fun x y o => Nat.eq_of_mul_eq_mul_left (pow_pos hp.1.pos d) (Nat.add_left_cancel o)])).mono fun m ⟨_, w, o⟩ => ?_
  obtain ⟨x, w', rfl⟩ := Finset.mem_image.1 w
  refine ⟨x, w', (congrArg (fun y => Q (m, y)) (funext fun k => ?_)).mp o⟩
  by_cases r : k = i
  · subst r
    simp [φ]
  · simp [φ, r]
omit hp in
theorem bl_add_pow_mul_of_lt {a : Fin 2 → Fin h → ℤ} {v c : ℕ} {e : Fin h → ℕ} (t : Fin h → ℕ) (l : v < c) (b : IntegerPairExponentCondition p a v e) : IntegerPairExponentCondition p a v fun i => e i + p ^ c * t i := by
  have s : ∀ k, ∑ i, a k i * ((e i + p ^ c * t i : ℕ) : ℤ) = (p : ℤ) ^ c * ∑ i, a k i * t i + ∑ i, a k i * e i := fun k => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  refine ⟨fun k o => b.1 k ((dvd_add_right ((dvd_pow_self _ (by omega)).mul_right _)).1 (s k ▸ o)), ?_⟩
  simp only [s]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, emultiplicity_add_of_gt, b.2]
  rw [b.2]
  exact lt_of_lt_of_le (by exact_mod_cast l) (le_emultiplicity_of_pow_dvd (dvd_mul_right _ _))
theorem severalTripodsClaim_of_lemmas (id : FirstTripodClaim) (k0 : K0) (ks : LinePreservedNearOne) : SeveralTripodsClaim := by
  classical
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 gn lx ι h O l I _ Y R a fr fq
  choose F f1 f2 f3 u r fd using fun i => k0 p g n K Ω P E X p2 gn ι (Y i)
  obtain ⟨v, ⟨e₀, b₀⟩, hv⟩ := (fq.and_eventually (eventually_all.2 fun i => ks p g n K Ω P E X p2 gn ι (Y i) _ O l (R i) (a i) (fr i) lx (F i) (u i) (r i) (fd i))).exists
  have st : ∀ s : Finset I, ∃ e c, v < c ∧ (∀ i, IntegerPairExponentCondition p (a i) v e) ∧ ∀ i ∈ s, CharacterFamilyCondition e c fun ω => ActsAsFieldMapsNearOne (ω.comp l) (Y i) (⋃ k, R i k) (r i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨e₀, v + 1, v.lt_succ_self, b₀, nofun⟩
    | insert i s _ ih =>
      obtain ⟨e, c, lt, b, m⟩ := ih
      obtain ⟨t, ht⟩ := hv i e c (b i) lt
      obtain ⟨c', o, le⟩ := (ht.and (eventually_ge_atTop c)).exists
      exact ⟨_, c', lt.trans_le le, fun j => bl_add_pow_mul_of_lt t lt (b j), (Finset.forall_mem_insert _ _ _).2 ⟨by simpa using o 0, fun j w => ms_add_pow_mul_of_le le (m j w)⟩⟩
  have := Fintype.ofFinite I
  obtain ⟨e, c, -, -, m⟩ := st Finset.univ
  obtain ⟨𝓖, z, q⟩ := id.2 p h e c
  refine ⟨𝓖, z, eventually_all.2 fun i => (q _ (m i (Finset.mem_univ i))).mono fun ω k f w => ?_⟩
  obtain ⟨S, hS⟩ := k f w
  obtain ⟨C, mc⟩ := (fd i).1
  refine (hS.and ((X.π.continuous.tendsto' 1 1 (map_one X.π)).eventually ((exists_isLiftFixingParameter ι (k1_tr (fd i)) mc.1.2.2.2.1).1 S))).mono fun x ⟨s, γ, t, y⟩ => ?_
  exact (s γ y t.2).imp fun _ o => o.1
end ProPGrothendieck.MotivicMarkedExtensions.G
