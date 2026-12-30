import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CountingPlaces.LocalField
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CountingPlaces.TorsionFree
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PlacesAboveP.DoubleCosets
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MixedPlaces.FlippedDatum
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.RealSubfield
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicLocalResidues
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount.Count
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def placeUnder₉ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (g : 𝔾 p) : AdelicSymplecticBasics.Pl k := X.PlacesAboveP₂.DoubleCosetPlaces.pl C.B.toZ k (toAbsoluteGalois p g)

theorem j_eq (g : 𝔾 p) (x : Qb) : C.B.j (toAbsoluteGalois p g x) = C.B.toZ.emb (toAbsoluteGalois p g) x :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).injective ((C.B.coe_j _).trans (C.B.toZ.coe_emb _ _).symm)

theorem mem_place_iff_norm_lt_one {g : 𝔾 p} {x : 𝓞 k} : x ∈ (placeUnder₉ C k g).asIdeal ↔ ‖C.B.j (toAbsoluteGalois p g ((x : k) : Qb))‖ < 1 := by
  rw [j_eq]
  exact C.B.toZ.ind_inducedPlace (toAbsoluteGalois p g) _

theorem isPlaceOf_iff_eq_place {g : 𝔾 p} {v : AdelicSymplecticBasics.Pl k} : IsPlaceInducedBy C k g v ↔ v = placeUnder₉ C k g := by
  refine ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext (SetLike.ext fun x => (h x).trans mem_place_iff_norm_lt_one.symm), ?_⟩
  rintro rfl x
  exact mem_place_iff_norm_lt_one

theorem prime_mem_place_asIdeal (g : 𝔾 p) : ((p : ℕ) : 𝓞 k) ∈ (placeUnder₉ C k g).asIdeal := by
  rw [mem_place_iff_norm_lt_one]
  rw [show ((((p : ℕ) : 𝓞 k) : k) : Qb) = ((p : ℕ) : Qb) from (congrArg Subtype.val (map_natCast (algebraMap (𝓞 k) k) p)).trans (map_natCast k.val p),
    map_natCast, map_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem exists_eq_place_of_prime_mem {v : AdelicSymplecticBasics.Pl k} (h : ((p : ℕ) : 𝓞 k) ∈ v.asIdeal) : ∃ g, v = placeUnder₉ C k g := by
  obtain ⟨w, rfl⟩ := ArtinSoluble.C.Zeta.place_surjective_of_field k v
  have hc : w.char = p := QPlace.char_eq_of_mem (Fact.out : p.Prime) (by simpa [ArtinSoluble.C.Zeta.pl] using h)
  obtain ⟨x, rfl⟩ := C.B.toZ.exists_inducedPlace hc
  obtain ⟨g, rfl⟩ := toAbsGaloisRat_surjective (p := p) x
  exact ⟨g, rfl⟩

theorem toAbsoluteGalois_decomposition (g : 𝔾 p) (s : PadicAbsoluteGaloisGroup₂ p) : toAbsoluteGalois p (C.B.dec g s) = C.B.toZ.loc (toAbsoluteGalois p g) s := by
  have h0 : toAbsoluteGalois p (C.B.dec₀ s) = C.B.toZ.loc 1 s := by
    obtain ⟨t, e, ht⟩ := C.B.dec₀_spec s
    rw [e, toAbsGaloisRat_ofAbsGaloisRat]
    refine AlgEquiv.ext fun x => C.B.j.injective ?_
    have := C.B.toZ.emb_loc 1 s x
    rw [show (1 : GQ) = toAbsoluteGalois p 1 from (map_one _).symm, ← j_eq, ← j_eq, map_one] at this
    exact (ht x).trans this.symm
  rw [C.B.dec_apply, map_mul, map_mul, map_inv, h0, mul_assoc, inv_mul_eq_iff_eq_mul]
  exact (X.PlacesAboveP₂.DoubleCosetPlaces.mul_loc (B := C.B.toZ) (x := toAbsoluteGalois p g) s).symm

theorem mem_ofField {h : 𝔾 p} : h ∈ LimitField.ofField p k ↔ toAbsoluteGalois p h ∈ k.fixingSubgroup := Iff.rfl

theorem same (hk : IsGround C k) {g g' : 𝔾 p} (e : placeUnder₉ C k g = placeUnder₉ C k g') :
    (g ∈ C.B.LimitFieldOfE ↔ g' ∈ C.B.LimitFieldOfE) ∧ C.sgn g = C.sgn g' := by
  obtain ⟨s, h, hh, eq⟩ := X.PlacesAboveP₂.DoubleCosetPlaces.place_eq_iff_doubleCoset.1 e
  have h0 : toAbsoluteGalois p (C.B.dec 1 s) = C.B.toZ.loc 1 s := by rw [toAbsoluteGalois_decomposition, map_one]
  set h' := (C.B.dec 1 s * g')⁻¹ * g with hdef
  have m : h' ∈ LimitField.ofField p k := by
    rw [mem_ofField, hdef, map_mul, map_inv, map_mul, h0, eq]
    simpa [mul_assoc] using hh
  have eg : g = C.B.dec 1 s * g' * h' := by rw [hdef]; group
  obtain ⟨m1, -, m3⟩ := hk.le h' m
  constructor
  · rw [eg]
    exact (C.B.LimitFieldOfE.toSubgroup.mul_mem_cancel_right m1).trans (C.B.LimitFieldOfE.toSubgroup.mul_mem_cancel_left C.B.auxElement_mem_limitFieldOfE)
  · rw [eg, map_mul, map_mul, C.sgn_dec, m3, one_mul, mul_one]

theorem conjugate_place_eq_place_conj_mul (g : 𝔾 p) : UnitaryLift.cP (placeUnder₉ C k g) = placeUnder₉ C k (complexConjugation p * g) := by
  refine IsDedekindDomain.HeightOneSpectrum.ext (SetLike.ext fun x => ?_)
  show IsCMField.ringOfIntegersComplexConj k x ∈ (placeUnder₉ C k g).asIdeal ↔ _
  rw [mem_place_iff_norm_lt_one, mem_place_iff_norm_lt_one, j_eq, j_eq]
  refine iff_of_eq (congrArg (fun y : PadicAlgCl p => ‖y‖ < 1) ?_)
  have hc : toAbsoluteGalois p (complexConjugation p) = Qb.conj := toAbsGaloisRat_ofAbsGaloisRat Qb.conj
  rw [map_mul, hc]
  refine UniformSpace.Completion.coe_injective _ ?_
  rw [C.B.toZ.coe_emb, C.B.toZ.coe_emb]
  exact congrArg C.B.toZ.ι ((IsCMField.complexEmbedding_complexConj k (ArtinSoluble.C.Zeta.emb k (toAbsoluteGalois p g)) (x : k)).trans
    (RingHom.congr_fun (ArtinSoluble.C.Zeta.Flip.MixedPlaces.conj_emb (k := k) (g := toAbsoluteGalois p g)) (x : k)))

theorem sgn_conj (hk : IsGround C k) (g : 𝔾 p) : C.sgn (complexConjugation p * g) = C.sgn g := by rw [map_mul, hk.real, one_mul]

theorem complexConjugation_mul_mem_EL_iff (g : 𝔾 p) : complexConjugation p * g ∈ C.B.LimitFieldOfE ↔ g ∉ C.B.LimitFieldOfE := by
  have : C.B.LimitFieldOfE.toSubgroup.Normal := Subgroup.normal_of_index_eq_two C.B.index_EL_eq_two
  exact this.mem_comm_iff.trans (ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent.mul_complexConjugation_mem_iff_notMem C)

theorem root_mem (hk : IsGround C k) : C.B.root ∈ k := by
  refine (InfiniteGalois.fixedField_fixingSubgroup k).le fun h => ?_
  have := (hk.le (ofAbsGaloisRat p h.1) (by rw [mem_ofField, toAbsGaloisRat_ofAbsGaloisRat]; exact h.2)).2.1
  rw [C.B.mem_E₀, toAbsGaloisRat_ofAbsGaloisRat] at this
  exact this

structure CompletionAtGaloisElement (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (g : 𝔾 p) where
  K : PField p
  fd : FiniteDimensional ℚ_[p] K
  E : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g) ≃+* K
  eq : ∀ a : k, (E (algebraMap k _ a) : PadicAlgCl p) = C.B.toZ.emb (toAbsoluteGalois p g) a
  le : ∀ a b, ‖(E a : PadicAlgCl p)‖ ≤ ‖(E b : PadicAlgCl p)‖ ↔ ‖a‖ ≤ ‖b‖
  fix : ∀ (a : K) (s : PadicAbsoluteGaloisGroup₂ p), Fix C.B s → s a = a
  mem : ∀ a : PadicAlgCl p, (∀ s, Fix C.B s → s a = a) → a ∈ K

theorem nonempty_completionAtGaloisElement (hk : IsGround C k) (g : 𝔾 p) : Nonempty (CompletionAtGaloisElement C k g) := by
  let K := C.B.fld (LimitField.ofField p k) g
  have fixK (s : PadicAbsoluteGaloisGroup₂ p) : s ∈ K.fixingSubgroup ↔ Fix C.B s := by
    rw [C.B.fixingSubgroup_fld]
    exact (hk.loc g s).trans (and_congr_right fun _ => dvd_iff)
  have fd : FiniteDimensional ℚ_[p] K := inferInstance
  obtain ⟨E, hE⟩ := X.PlacesAboveP₂.DoubleCosetPlaces.exists_completionIso (B := C.B.toZ) (K := k) (x := toAbsoluteGalois p g) (𝒦 := K) fun s => by
    rw [C.B.fixingSubgroup_fld]
    show C.B.dec g s ∈ LimitField.ofField p k ↔ _
    rw [mem_ofField, toAbsoluteGalois_decomposition]
  let E' : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g) ≃+* K := E
  have le1 : ∀ a : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g), ‖(E' a : PadicAlgCl p)‖ ≤ 1 ↔ ‖a‖ ≤ 1 := hE.le
  refine ⟨⟨K, fd, E', hE.eq, fun a b => ?_, fun a s hs => (((fixK s).2 hs) : s ∈ K.fixingSubgroup) a, fun a ha =>
    (InfiniteGalois.fixedField_fixingSubgroup K).le fun s => ha s.1 ((fixK s.1).1 s.2)⟩⟩
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, ZeroMemClass.coe_zero, norm_zero, norm_zero, norm_le_zero_iff, norm_le_zero_iff, ZeroMemClass.coe_eq_zero, map_eq_zero_iff E' E'.injective]
  have hb' : 0 < ‖(E' b : PadicAlgCl p)‖ := norm_pos_iff.2 (fun h => hb (E'.injective ((Subtype.ext h : E' b = 0).trans (map_zero E').symm)))
  have := le1 (a / b)
  rw [show (E' (a / b) : PadicAlgCl p) = (E' a : PadicAlgCl p) / E' b from (congrArg Subtype.val (map_div₀ E' a b)).trans rfl, norm_div, norm_div,
    div_le_one hb', div_le_one (norm_pos_iff.2 hb)] at this
  exact this

namespace CompletionAtGaloisElement
theorem E_nat {g : 𝔾 p} (Q : CompletionAtGaloisElement C k g) (n : ℕ) : (Q.E (n : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g)) : PadicAlgCl p) = n :=
  (congrArg Subtype.val (map_natCast Q.E n)).trans (map_natCast Q.K.val n)
variable {g : 𝔾 p} (Q : CompletionAtGaloisElement C k g)
include Q

theorem lt (a b : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g)) : ‖(Q.E a : PadicAlgCl p)‖ < ‖(Q.E b : PadicAlgCl p)‖ ↔ ‖a‖ < ‖b‖ := by
  rw [← not_le, ← not_le, Q.le]

theorem p_ne : ((p : ℕ) : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g)) ≠ 0 := fun h => by
  have := congrArg (fun x => (Q.E x : PadicAlgCl p)) h
  simp [(Fact.out : p.Prime).ne_zero] at this

theorem p_lt : ‖((p : ℕ) : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g))‖ < 1 := by
  rw [← norm_one (α := AdelicSymplecticBasics.Fv k (placeUnder₉ C k g)), ← Q.lt]
  rw [Q.E_nat, map_one, OneMemClass.coe_one, norm_one]
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem val {y : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g)} (h : ‖y‖ < 1) : ‖y‖ ^ (p - 1) ≤ ‖((p : ℕ) : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g))‖ := by
  rw [← norm_pow, ← Q.le]
  have y1 : ‖(Q.E y : PadicAlgCl p)‖ < 1 := by
    have := (Q.lt y 1).2 (by rwa [norm_one])
    simpa using this
  have := value C.B y1 (Q.fix _)
  rw [Q.E_nat, map_pow, SubmonoidClass.coe_pow, norm_pow]
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact this

theorem exists_zeta : ∃ ζ : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g), IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  have m : ζ ∈ Q.K := Q.mem ζ fun s hs => zeta_fix C.B hζ.pow_eq_one hs
  have h : IsPrimitiveRoot (⟨ζ, m⟩ : Q.K) p := IsPrimitiveRoot.of_map_of_injective (f := Q.K.val) hζ Subtype.val_injective
  exact ⟨_, h.map_of_injective Q.E.symm.injective⟩

end CompletionAtGaloisElement

theorem card_residueField_eq_prime_sq (hk : IsGround C k) (g : 𝔾 p) {F : Type} [Field F] [Fintype F] [CharP F p] (f : 𝓞 k →+* F)
    (hf : Function.Surjective f) (ker : ∀ x, f x = 0 ↔ x ∈ (placeUnder₉ C k g).asIdeal) : Fintype.card F = p ^ 2 := by
  obtain ⟨Q⟩ := nonempty_completionAtGaloisElement hk g
  have fixe (x : k) (s : PadicAbsoluteGaloisGroup₂ p) (hs : Fix C.B s) : s (C.B.j (toAbsoluteGalois p g x)) = C.B.j (toAbsoluteGalois p g x) := by
    rw [j_eq, ← Q.eq]; exact Q.fix _ s hs
  have root (z : F) : z ^ p ^ 2 = z := by
    obtain ⟨x, rfl⟩ := hf z
    rw [← sub_eq_zero, ← map_pow, ← map_sub, ker, mem_place_iff_norm_lt_one]
    have y1 : ‖C.B.j (toAbsoluteGalois p g ((x : k) : Qb))‖ ≤ 1 := by
      have i : IsIntegral ℤ (C.B.j (toAbsoluteGalois p g ((x : k) : Qb))) :=
        ((x.isIntegral_coe.map (k.val : k →ₐ[ℚ] Qb)).map (toAbsoluteGalois p g).toAlgHom).map C.B.j.toIntAlgHom
      exact Valuation.Integers.mem_of_integral (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))) (i.tower_top)
    simpa using residue C.B y1 (fixe _)
  obtain ⟨m, -, hcard⟩ := FiniteField.card F p
  obtain ⟨n, hn, hcard⟩ : ∃ n : ℕ, 0 < n ∧ Fintype.card F = p ^ n := ⟨m, m.pos, hcard⟩
  have le : p ^ n ≤ p ^ 2 := by
    rw [← hcard]
    let P : Polynomial F := Polynomial.X ^ p ^ 2 - Polynomial.X
    have two : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt
    have deg : P.natDegree = p ^ 2 := FiniteField.X_pow_card_sub_X_natDegree_eq F two
    rw [← deg]
    exact Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ) fun z _ => by
      rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero F two)]; simp [root z]
  have n2 : n ≤ 2 := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 le
  have n1 : n ≠ 1 := fun h => by
    rw [h, pow_one] at hcard
    let e : ZMod p ≃+* F := RingEquiv.ofBijective (ZMod.castHom dvd_rfl F)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨(ZMod.castHom dvd_rfl F).injective, by rw [ZMod.card, hcard]⟩)
    let r : 𝓞 k := ⟨⟨C.B.root, root_mem hk⟩, by
      refine (isIntegral_algHom_iff (k.val.restrictScalars ℤ) Subtype.val_injective).1 ?_
      refine IsIntegral.of_pow two_pos ?_
      show IsIntegral ℤ (C.B.root ^ 2)
      rw [C.B.root_sq]
      exact (isIntegral_algebraMap (A := Qb) (x := (C.B.d₀ : ℤ))).neg⟩
    have r2 : r ^ 2 = -(C.B.d₀ : 𝓞 k) := by
      apply RingOfIntegers.ext
      apply Subtype.ext
      show C.B.root ^ 2 = ((-((C.B.d₀ : ℕ) : 𝓞 k) : 𝓞 k) : k).1
      rw [C.B.root_sq]
      simp
    exact C.B.inert ⟨e.symm (f r), e.injective (by simp [← sq, ← map_pow f, r2])⟩
  obtain rfl : n = 2 := by omega
  exact hcard

theorem residueCard_place_eq_prime_sq (hk : IsGround C k) (g : 𝔾 p) : (SymplecticTransfer.qv (placeUnder₉ C k g) : ℝ) = (p : ℝ) ^ 2 := by
  let F := 𝓞 k ⧸ (placeUnder₉ C k g).asIdeal
  let : Field F := Ideal.Quotient.field (placeUnder₉ C k g).asIdeal
  have : Finite F := Ideal.finiteQuotientOfFreeOfNeBot _ (placeUnder₉ C k g).ne_bot
  let := Fintype.ofFinite F
  have z : ((p : ℕ) : F) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (placeUnder₉ C k g).asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (prime_mem_place_asIdeal g)
  have : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 z
  have h := card_residueField_eq_prime_sq hk g (Ideal.Quotient.mk (placeUnder₉ C k g).asIdeal) Ideal.Quotient.mk_surjective fun x => Ideal.Quotient.eq_zero_iff_mem
  rw [show SymplecticTransfer.qv (placeUnder₉ C k g) = Fintype.card F by
    unfold SymplecticTransfer.qv
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card], h]
  push_cast
  rfl

end ArtinAllFieldsProofs.CyclotomicLocalResidues
