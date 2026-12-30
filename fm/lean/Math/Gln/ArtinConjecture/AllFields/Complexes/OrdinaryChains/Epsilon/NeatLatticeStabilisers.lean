import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.AdelicLattices
noncomputable section
open scoped Classical Pointwise
open Matrix NumberField
namespace ArtinAllFields.Cx.EpsilonCharacter
open Ch Lc
variable {p N : ℕ} {K : Type} [Field K] [NumberField K] (X : Side p K) {U : Subgroup (GA K N)}

theorem one_add_pow {A : Type} [CommRing A] (odd : Odd p) (t : A) (c k : ℕ) :
    ∃ b : A, (1 + p * t) ^ (c * p ^ k) = 1 + p ^ k * (c + p * b) * (p * t) := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, one_mul]
    induction c with
    | zero => exact ⟨0, by simp⟩
    | succ c ih => obtain ⟨b, e⟩ := ih; exact ⟨b + (c + p * b) * t, by rw [pow_succ, e]; push_cast; ring⟩
  | succ k ih =>
    obtain ⟨b, e⟩ := ih
    obtain ⟨d, h⟩ := odd_sq_dvd_geom_sum₂_sub (1 : A) (p ^ k * (c + p * b) * t) odd
    simp only [one_pow, mul_one, sub_eq_iff_eq_add] at h
    rw [pow_succ, ← mul_assoc, pow_mul, e, mul_left_comm, ← add_eq_of_eq_sub (geom_sum_mul _ p), h]
    exact ⟨b + d * (c + p * b), by ring⟩

theorem mem_stab_coset {a : GA K N} {γ : GeneralLinearOver K N} : γ ∈ stab X.latAct [a • (U : Set (GA K N))] ↔ a⁻¹ * X.emb γ * a ∈ U := by
  rw [mul_assoc, ← leftCoset_eq_iff, eq_comm, mul_smul]
  simp [stab, mem_fixingSubgroup_iff, Side.latAct]

theorem nat_mem {q : ℕ} {a : GA K N} (h : a ∈ cong q K N) : X.nat a ∈ cong q K N := mix_mem_cong X.P (contra_mem_cong h) h

theorem comap_cong_one : (cong 1 K N).comap X.emb = (GeneralLinearGroup.map (algebraMap (𝓞 K) K)).range := by
  refine le_antisymm (fun γ h => ?_) ?_
  · have h : rat γ ∈ cong 1 K N := X.nat_nat (rat γ) ▸ nat_mem X h
    have key (γ : GeneralLinearOver K N) (h : rat γ ∈ cong 1 K N) : ∃ a, (algebraMap (𝓞 K) K).mapMatrix a = γ.val := by
      choose a e using fun i j => ArtinSoluble.Z.K.Ad.of_alg_mem (x := γ.val i j) (entry_mem_integers_of_mem_cong h i j)
      exact ⟨of a, Matrix.ext e⟩
    obtain ⟨a, ha⟩ := key γ h
    obtain ⟨b, hb⟩ := key γ⁻¹ (by simpa using h)
    have inj : Function.Injective ((algebraMap (𝓞 K) K).mapMatrix (m := Fin N)) := Matrix.map_injective RingOfIntegers.coe_injective
    exact ⟨⟨a, b, inj (by rw [map_mul, map_one, ha, hb, γ.mul_inv]), inj (by rw [map_mul, map_one, ha, hb, γ.inv_mul])⟩, Units.ext ha⟩
  · rintro _ ⟨a, rfl⟩
    exact nat_mem X (mem_cong_one.2 ⟨fun i j => ArtinSoluble.Z.K.Ad.alg_mem (a.val i j), fun i j => ArtinSoluble.Z.K.Ad.alg_mem (a⁻¹.val i j)⟩)

theorem relIndex_ne {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U V : Subgroup G} (o : IsOpen (U : Set G))
    (c : IsCompact (V : Set G)) : U.relIndex V ≠ 0 :=
  have : CompactSpace V := isCompact_iff_compactSpace.1 c
  have := (U.subgroupOf V).quotient_finite_of_isOpen (o.preimage continuous_subtype_val)
  Subgroup.index_ne_zero_of_finite

variable [hp : Fact p.Prime]

theorem fixed_of_pow {O F : Type} [CommRing O] [IsLocalRing O] [Field F] [CharZero F] (odd : p ≠ 2) (m : ¬ IsUnit (p : O))
    (f : Matrix (Fin N) (Fin N) O →+* Matrix (Fin N) (Fin N) F) (t : Matrix (Fin N) (Fin N) O) {n : ℕ} (n0 : n ≠ 0) {x : Fin N → F}
    (h : f (1 + p * t) ^ n *ᵥ x = x) : f (1 + p * t) *ᵥ x = x := by
  obtain ⟨k, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.out.ne_one
  obtain ⟨b, e⟩ := one_add_pow (hp.out.odd_of_ne_two odd) (.X : Polynomial ℤ) c k
  replace e := congrArg (Polynomial.aeval t) e
  simp only [map_add, map_mul, map_pow, map_one, map_natCast, Polynomial.aeval_X] at e
  generalize Polynomial.aeval t b = b at e
  have : CharP (IsLocalRing.ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((IsLocalRing.residue_eq_zero_iff (p : O)).2 m)
  have un {F : Type} [Field F] {c : ℕ} (h : (c : F) ≠ 0) : IsUnit (c : Matrix (Fin N) (Fin N) F) := by
    simpa only [map_natCast] using h.isUnit.map (algebraMap F (Matrix (Fin N) (Fin N) F))
  have u : IsUnit (c + p * b) := by
    rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (IsLocalRing.residue O), RingHom.map_det, ← isUnit_iff_isUnit_det, map_add, map_mul, map_natCast,
      map_natCast, ← map_natCast (algebraMap (IsLocalRing.ResidueField O) _) p, CharP.cast_eq_zero _ p, map_zero, zero_mul, add_zero]
    exact un (mt (CharP.cast_eq_zero_iff _ p c).1 hc)
  rw [← map_pow, mul_comm _ c, e, map_add, map_one, add_mulVec, one_mulVec, add_eq_left, map_mul, ← mulVec_mulVec, map_mul, map_pow, map_natCast] at h
  rw [map_add, map_one, add_mulVec, one_mulVec, add_eq_left]
  exact mulVec_injective_of_isUnit (((un (NeZero.ne (p : F))).pow k).mul (u.map f)) (h.trans (mulVec_zero _).symm)

variable (ne : (wild p K).Nonempty)
include ne

theorem mulVec_eq_self_of_pow_mulVec_eq_self (odd : p ≠ 2) {γ : GeneralLinearOver K N} {a : GA K N} (m : a⁻¹ * rat γ * a ∈ cong p K N) {n : ℕ} (n0 : n ≠ 0) {x : Fin N → K}
    (h : (γ ^ n).val *ᵥ x = x) : γ.val *ᵥ x = x := by
  obtain ⟨v, hv⟩ := ne
  let ι := algebraMap K (v.adicCompletion K)
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap ι.injective
  have key (g : Matrix (Fin N) (Fin N) K) : ι.mapMatrix g *ᵥ (ι ∘ x) = ι ∘ x ↔ g *ᵥ x = x := by
    simp only [funext_iff, RingHom.mapMatrix_apply, ← RingHom.map_mulVec, Function.comp_apply, ι.injective.eq_iff]
  obtain ⟨t, ht⟩ : ∃ t : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers K),
      (v.adicCompletionIntegers K).subtype.mapMatrix (1 + (p : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers K)) * t) =
        (evG v (a⁻¹ * rat γ * a)).val := by
    generalize a⁻¹ * rat γ * a = u at m
    choose t ht e using fun i j => exists_eq_mul.2 ((mem_cong.1 m).2 i j)
    have : u.val - 1 = p • of t := Matrix.ext fun i j => (e i j).trans (nsmul_eq_mul _ _).symm
    refine ⟨of fun i j => ⟨ev v (t i j), ht i j v⟩, ?_⟩
    rw [val_evalGL, ← RingHom.mapMatrix_apply, eq_add_of_sub_eq' this, nsmul_eq_mul]
    simp only [map_add, map_one, map_mul, map_natCast]; rfl
  obtain ⟨f, e⟩ : ∃ f : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers K) →+* Matrix (Fin N) (Fin N) (v.adicCompletion K),
      f (1 + p * t) = ι.mapMatrix γ.val := by
    refine ⟨(MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (evG v a))).comp (v.adicCompletionIntegers K).subtype.mapMatrix, ?_⟩
    rw [RingHom.comp_apply, ht]
    exact congrArg Units.val (show evG v a * evG v (a⁻¹ * rat γ * a) * (evG v a)⁻¹ = evG v (rat γ) by simp only [map_mul, map_inv]; group)
  rw [← key, ← e]
  refine fixed_of_pow odd (fun u => (mem_wild.1 hv).ne ?_) f t n0 (by rwa [e, ← map_pow, key])
  rw [← ArtinSoluble.Z.K.Ad.v_alg, map_natCast]
  exact (Valuation.valuationSubring.integers Valued.v).one_of_isUnit u

theorem coset_good (o : IsOpen (U : Set (GA K N))) (le : U ≤ cong p K N) (a : GA K N) : a • (U : Set (GA K N)) ∈ X.good := by
  refine ⟨?_, fun γ h n x => mulVec_eq_self_of_pow_mulVec_eq_self ne X.odd (a := X.nat a) ?_ n.succ_ne_zero⟩
  · rw [← comap_cong_one X, show stab X.latAct [a • (U : Set (GA K N))] = (U.comap (MulAut.conj a⁻¹).toMonoidHom).comap X.emb from
      Subgroup.ext fun γ => mem_stab_coset X]
    let e := (Homeomorph.mulLeft a⁻¹).trans (.mulRight a)
    exact ⟨⟨Subgroup.relIndex_comap_ne_zero _ (relIndex_ne (o.preimage e.continuous) isCompact_cong)⟩, ⟨Subgroup.relIndex_comap_ne_zero _
      (relIndex_ne isOpen_cong (e.isCompact_preimage.2 (isCompact_cong.of_isClosed_subset (U.isClosed_of_isOpen o) le)))⟩⟩
  · simpa [Side.emb, X.nat_nat] using nat_mem_cong X (le ((mem_stab_coset X).1 h))

theorem finite_classes (o : IsOpen (U : Set (GA K N))) : ∃ T : Finset (GA K N), ∀ a, ∃ γ, ∃ u ∈ U, X.emb γ * a * u ∈ T := by
  let V := U.comap X.nat ⊓ cong p K N
  have o : IsOpen (V : Set (GA K N)) := (o.preimage (continuous_nat X)).inter isOpen_cong
  let _ : MulAction (GeneralLinearOver K N) (GA K N ⧸ V) := .compHom _ rat
  obtain ⟨D⟩ := ArtinSoluble.L.Op.FiniteDomination.adelic (U := V) (isCompact_cong.of_isClosed_subset (V.isClosed_of_isOpen o) fun _ => And.right) o (fun _ _ => rfl)
    fun γ b m f => by
      obtain ⟨n, n0, e⟩ := f.exists_pow_eq_one
      exact Units.ext (ext_iff_mulVec.2 fun x => by simpa using mulVec_eq_self_of_pow_mulVec_eq_self ne X.odd (x := x) m.2 n0.ne' (by simp [e]))
  refine ⟨D.fin.toFinset.image fun t => X.nat t.2.out, fun a => ?_⟩
  obtain ⟨⟨γ, h⟩, -⟩ := (Finsupp.mem_supported ℤ _).1 (D.mem (X.nat a) []) (show [] ∈ _ by simp [D.nil, ArtinSoluble.L.Op.FiniteDomination.dl])
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul V (rat γ * X.nat a)
  exact ⟨γ, X.nat u, u.2.1, Finset.mem_image.2 ⟨_, D.fin.mem_toFinset.2 h, (congrArg X.nat e).trans (by simp [Side.emb, X.nat_nat])⟩⟩

end ArtinAllFields.Cx.EpsilonCharacter
