import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.Statements
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L
open scoped Pointwise

theorem FrobMatchP_esymm_map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (s : Multiset R) (k : ℕ) :
    f (s.esymm k) = (s.map f).esymm k := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro t _
  simp [map_multiset_prod]

theorem FrobMatchP_esymm_mul {T : Type} [CommRing T] (s : Multiset T) (c : T) (k : ℕ) :
    (s.map fun a => a * c).esymm k = c ^ k * s.esymm k := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro t ht
  have hk : Multiset.card t = k := (Multiset.mem_powersetCard.mp ht).2
  simp only [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, hk]
  ring

theorem frobenius_normalization_pow_cancel (q : ℕ) (hq : q ≠ 0) (n k : ℕ) (hk : k ≤ n) :
    (q : ℂ) ^ k.choose 2 * ((q : ℂ) ^ (((k * (n - k) : ℕ) : ℂ) / 2) * ((q : ℂ) ^ (-(((n : ℂ) - 1) / 2))) ^ k) = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [← Complex.cpow_natCast (q : ℂ) (k.choose 2), ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hq0,
    ← Complex.cpow_add _ _ hq0]
  have : ((k.choose 2 : ℕ) : ℂ) + ((((k * (n - k) : ℕ) : ℂ) / 2) + (k : ℂ) * (-(((n : ℂ) - 1) / 2))) = 0 := by
    rw [Nat.cast_choose_two, Nat.cast_mul, Nat.cast_sub hk]
    ring
  rw [this, Complex.cpow_zero]

theorem FrobMatchP_coeff {F : Type} [Field F] [IsAlgClosed F] (ι : F ≃+* ℂ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (q : ℕ) (hq : q ≠ 0) (k : ℕ) :
    ι (M.charpolyRev.coeff k) = (-1 : ℂ) ^ k * (q : ℂ) ^ k.choose 2 *
      ((q : ℂ) ^ (((k * (n - k) : ℕ) : ℂ) / 2) *
        (Multiset.map (fun a => a * (q : ℂ) ^ (-(((n : ℂ) - 1) / 2))) (Multiset.map ι M.charpoly.roots)).esymm k) := by
  have hdeg : M.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon : M.charpoly.Monic := Matrix.charpoly_monic M
  have hcard : Multiset.card M.charpoly.roots = n := by
    exact (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits M.charpoly)).trans hdeg
  have hmap : (Multiset.map ι M.charpoly.roots).esymm k = ι (M.charpoly.roots.esymm k) :=
    (FrobMatchP_esymm_map ι.toRingHom _ k).symm
  rw [FrobMatchP_esymm_mul, hmap]
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, hdeg]
  by_cases hk : k ≤ n
  · rw [Polynomial.revAt_le hk, Polynomial.coeff_eq_esymm_roots_of_card (by rw [hcard, hdeg]) (by rw [hdeg]; omega),
      hmon.leadingCoeff, hdeg, Nat.sub_sub_self hk]
    simp only [one_mul, map_mul, map_pow, map_neg, map_one]
    have h := frobenius_normalization_pow_cancel q hq n k hk
    calc (-1 : ℂ) ^ k * ι (M.charpoly.roots.esymm k)
        = (-1 : ℂ) ^ k * ι (M.charpoly.roots.esymm k) *
          ((q : ℂ) ^ k.choose 2 * ((q : ℂ) ^ (((k * (n - k) : ℕ) : ℂ) / 2) * ((q : ℂ) ^ (-(((n : ℂ) - 1) / 2))) ^ k)) := by
            rw [h, mul_one]
      _ = _ := by ring
  · replace hk : n < k := by omega
    have hz : M.charpoly.roots.esymm k = 0 := by
      unfold Multiset.esymm
      rw [Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact hk)]
      simp
    rw [Polynomial.revAt_eq_self_of_lt hk,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hk), hz]
    simp

theorem FrobMatchP_fix (E : IntermediateField ℚ Qb) (γ : GQ) (hγ : γ ∈ E.fixingSubgroup)
    (x : NumberField.RingOfIntegers E) :
    γ • (algebraMap (NumberField.RingOfIntegers E) AlgebraicIntegers₃ x) = algebraMap (NumberField.RingOfIntegers E) AlgebraicIntegers₃ x := by
  apply NumberField.RingOfIntegers.ext
  show γ (((algebraMap (NumberField.RingOfIntegers E) AlgebraicIntegers₃ x : AlgebraicIntegers₃) : Qb)) = ((algebraMap (NumberField.RingOfIntegers E) AlgebraicIntegers₃ x : AlgebraicIntegers₃) : Qb)
  have h1 : ((algebraMap (NumberField.RingOfIntegers E) AlgebraicIntegers₃ x : AlgebraicIntegers₃) : Qb) = ((x : E) : Qb) := rfl
  rw [h1]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hγ _ (x : E).2

theorem FrobMatchP_trans (E : IntermediateField ℚ Qb) [NumberField E] (P Q : Ideal AlgebraicIntegers₃) [P.IsMaximal] [Q.IsMaximal]
    (h : Ideal.under (NumberField.RingOfIntegers E) P = Ideal.under (NumberField.RingOfIntegers E) Q) :
    ∃ γ ∈ E.fixingSubgroup, ∀ z : AlgebraicIntegers₃, z ∈ P ↔ γ • z ∈ Q := by
  classical
  letI : TopologicalSpace AlgebraicIntegers₃ := ⊥
  haveI : DiscreteTopology AlgebraicIntegers₃ := ⟨rfl⟩
  haveI : CompactSpace E.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed E).isCompact
  haveI : SMulCommClass E.fixingSubgroup (NumberField.RingOfIntegers E) AlgebraicIntegers₃ := ⟨fun g a b => by
    rw [Algebra.smul_def, Algebra.smul_def, Subgroup.smul_def, Subgroup.smul_def, smul_mul', FrobMatchP_fix E _ g.2]⟩
  haveI : ContinuousSMul E.fixingSubgroup AlgebraicIntegers₃ := by
    refine ⟨continuous_prod_of_discrete_right.mpr fun b => ?_⟩
    rw [continuous_discrete_rng]
    intro c
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    have hint : IsIntegral ℚ (b : Qb) := Algebra.IsIntegral.isIntegral _
    haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : Qb)}) := IntermediateField.adjoin.finiteDimensional hint
    let U : Subgroup E.fixingSubgroup := ((IntermediateField.adjoin ℚ {(b : Qb)}).fixingSubgroup).comap E.fixingSubgroup.subtype
    have hUo : IsOpen (U : Set E.fixingSubgroup) :=
      (IntermediateField.fixingSubgroup_isOpen _).preimage continuous_subtype_val
    have hU : ∀ u ∈ U, u • b = b := by
      intro u hu
      apply NumberField.RingOfIntegers.ext
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hu _ (IntermediateField.mem_adjoin_simple_self ℚ _)
    refine ⟨(g * ·) '' U, ?_, ?_, ⟨1, U.one_mem, mul_one g⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
      rw [mul_smul, hU u hu, hg]
    · exact isOpenMap_mul_left g _ hUo
  haveI : Algebra.IsInvariant (NumberField.RingOfIntegers E) AlgebraicIntegers₃ E.fixingSubgroup := ⟨fun b hb => by
    have hmem : (b : Qb) ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
      intro g hg
      exact congrArg (fun z : AlgebraicIntegers₃ => (z : Qb)) (hb ⟨g, hg⟩)
    refine ⟨⟨⟨b, hmem⟩, ?_⟩, ?_⟩
    · exact (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap E Qb).injective).mp b.2
    · apply NumberField.RingOfIntegers.ext
      rfl⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := E.fixingSubgroup) P Q h
  refine ⟨g, g.2, fun z => ?_⟩
  rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  show z ∈ P ↔ g⁻¹ • (g • z) ∈ P
  rw [inv_smul_smul]

theorem FrobMatchP_isFrob {p : ℕ} [Fact p.Prime] (E : IntermediateField ℚ Qb) [NumberField E] (P : QPlace) (τ : GQ)
    (hτ : FrobeniusInertiaGalois₂.IsFrob E P.ideal τ) :
    Place.IsFrob (LimitField.ofField p E : Subgroup (𝔾 p)) (Place.ofQ p P) (ofAbsGaloisRat p τ⁻¹) := by
  classical
  have hPm := P.isMaximal
  obtain ⟨φQ, hφQ⟩ := QPlace.exists_isFrob P
  have hφ₀ : (Place.ofQ p P).IsFrobQ (ofAbsGaloisRat p φQ) :=
    Place.isFrobQ_ofSeq (p := p) (v := fun _ => P) (s := fun _ => φQ) (fun _ => hφQ)
  set ℓ := P.char with hℓ
  set w := Ideal.under (NumberField.RingOfIntegers E) P.ideal with hw
  set q := Nat.card (NumberField.RingOfIntegers E ⧸ w) with hq
  have hφpow : ∀ (n : ℕ) (z : AlgebraicIntegers₃),
      Ideal.Quotient.mk P.ideal ((φQ ^ n)⁻¹ • z) = Ideal.Quotient.mk P.ideal z ^ ℓ ^ n := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ', mul_inv_rev, mul_smul, ih, Ideal.Quotient.eq.mpr (hφQ z), map_pow, ← pow_mul, ← pow_succ']
  have hτq : ∀ z : AlgebraicIntegers₃, Ideal.Quotient.mk P.ideal (τ • z) = Ideal.Quotient.mk P.ideal z ^ q := by
    intro z
    rw [Ideal.Quotient.eq.mpr (hτ.2 z), map_pow]
  have hin : ∀ n : ℕ, ℓ ^ n = q → (ofAbsGaloisRat p φQ ^ n)⁻¹ * ofAbsGaloisRat p τ⁻¹ ∈ (Place.ofQ p P).I := by
    intro n hn
    rw [← map_pow, ← map_inv, ← map_mul, Place.ofAbsGaloisRat_mem_I_ofQ]
    intro z
    show ((φQ ^ n)⁻¹ * τ⁻¹) • z - z ∈ P.ideal
    rw [← Ideal.Quotient.eq, mul_smul, hφpow, hn]
    conv_rhs => rw [← smul_inv_smul τ z]
    rw [hτq]
  have hwne : w ≠ ⊥ := (Sh.FieldType₂.under E P).ne_bot
  have hq0 : q ≠ 0 := by
    have := (Ideal.absNorm_eq_zero_iff (I := w)).not.mpr hwne
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at this
  haveI : Finite (NumberField.RingOfIntegers E ⧸ w) := Nat.finite_of_card_ne_zero hq0
  haveI : Fintype (NumberField.RingOfIntegers E ⧸ w) := Fintype.ofFinite _
  haveI hwp : w.IsPrime := (Sh.FieldType₂.under E P).isPrime
  haveI hwmax : w.IsMaximal := Ideal.IsPrime.isMaximal hwp hwne
  letI : Field (NumberField.RingOfIntegers E ⧸ w) := Ideal.Quotient.field w
  have hj := Ideal.quotientMap_injective (I := P.ideal) (f := algebraMap (NumberField.RingOfIntegers E) AlgebraicIntegers₃)
  set j := Ideal.quotientMap P.ideal (algebraMap (NumberField.RingOfIntegers E) AlgebraicIntegers₃) (le_refl w) with hjdef
  haveI : CharP (AlgebraicIntegers₃ ⧸ P.ideal) ℓ := ringChar.charP _
  haveI : CharP (NumberField.RingOfIntegers E ⧸ w) ℓ := (RingHom.charP_iff j hj ℓ).mpr inferInstance
  obtain ⟨a, hℓp, hcard⟩ := FiniteField.card (NumberField.RingOfIntegers E ⧸ w) ℓ
  have hqa : ℓ ^ (a : ℕ) = q := by rw [hq, Nat.card_eq_fintype_card, hcard]
  set f := Place.resDeg (LimitField.ofField p E : Subgroup (𝔾 p)) (Place.ofQ p P) with hf
  have hdvd := Place.Aux.resDeg_dvd_iff hφ₀ (LimitField.ofField p E)
  have hmemτ : ofAbsGaloisRat p τ⁻¹ ∈ (LimitField.ofField p E : Subgroup (𝔾 p)) := by
    show toAbsoluteGalois p (ofAbsGaloisRat p τ⁻¹) ∈ E.fixingSubgroup
    rw [toAbsGaloisRat_ofAbsGaloisRat]
    exact inv_mem hτ.1
  have hfa : f ∣ a := (hdvd a).mpr ⟨_, hmemτ, hin a hqa⟩
  have haf : (a : ℕ) ≤ f := by
    obtain ⟨y, hyK, hyI⟩ := (hdvd f).mp dvd_rfl
    have hφD : ofAbsGaloisRat p φQ ∈ (Place.ofQ p P).D := Place.ofAbsGaloisRat_mem_D_ofQ.mpr hφQ.mem_D
    have hyD : y ∈ (Place.ofQ p P).D := by
      have := (Place.ofQ p P).D.mul_mem ((Place.ofQ p P).D.pow_mem hφD f) (Place.I_le_D _ hyI)
      simpa using this
    have hy' := Place.ofAbsGaloisRat_toGQ_of_mem_decomposition hyD
    have hyE : toAbsoluteGalois p y ∈ E.fixingSubgroup := hyK
    rw [← hy', ← map_pow, ← map_inv, ← map_mul, Place.ofAbsGaloisRat_mem_I_ofQ] at hyI
    have hroot : ∀ u : NumberField.RingOfIntegers E ⧸ w, u ^ ℓ ^ f = u := by
      intro u
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
      apply hj
      rw [map_pow, Ideal.quotientMap_mk]
      have h1 : ((φQ ^ f)⁻¹ * toAbsoluteGalois p y) • (algebraMap (NumberField.RingOfIntegers E) AlgebraicIntegers₃ x) -
          algebraMap (NumberField.RingOfIntegers E) AlgebraicIntegers₃ x ∈ P.ideal := hyI _
      rw [mul_smul, FrobMatchP_fix E _ hyE x] at h1
      have h2 := Ideal.Quotient.eq.mpr h1
      rw [hφpow] at h2
      exact h2
    have hℓ1 : 1 < ℓ := hℓp.one_lt
    have hf0 : f ≠ 0 := (Place.resDeg_pos _ _).ne'
    have hle := Polynomial.card_le_degree_of_subset_roots
      (p := (Polynomial.X ^ ℓ ^ f - Polynomial.X : Polynomial (NumberField.RingOfIntegers E ⧸ w)))
      (Z := Finset.univ) (by
        intro u _
        rw [Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ hf0 hℓ1)]
        simp [hroot u])
    rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hf0 hℓ1, Finset.card_univ, hcard] at hle
    exact (Nat.pow_le_pow_iff_right hℓ1).mp hle
  have hfeq : f = a := le_antisymm (Nat.le_of_dvd a.pos hfa) haf
  refine ⟨hmemτ, ofAbsGaloisRat p φQ, hφ₀, ?_⟩
  rw [← hf, hfeq]
  exact hin a hqa

theorem FrobMatchP_charpoly {p : ℕ} [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev)
    (x : D.K.G → ArtinAllFields.Gal.Mat (2 * D.b) (PadicAlgCl p)) (r : DworkFamily.St.Rep p (2 * D.b + 1))
    (hx : IsLiftQ x) (hin : ∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1)
    (hr : DworkFamily.St.IsRep 𝔫.fld r) (hxr : ∀ g : D.K.G, x g = r (toAbsoluteGalois p g)) (i : FixedTameHeckeIndex S) :
    (x (ArtinAllFields.Gal.frob (D.K.prime (Place.ofQ p i.1.1)))).charpoly =
      ((r (chosenArithmeticFrobenius 𝔫.fld (Sh.FieldType₂.under 𝔫.fld i.1.1))⁻¹ : GL (Fin (2 * D.b + 1)) (PadicAlgCl p)) :
        Matrix (Fin (2 * D.b + 1)) (Fin (2 * D.b + 1)) (PadicAlgCl p)).charpoly := by

  classical
  set P := i.1.1 with hP
  have := P.isMaximal
  obtain ⟨τ', hτ'⟩ := FrobeniusInertiaGalois₂.exists_frob 𝔫.fld P.ideal
  have hspec := Classical.epsilon_spec (⟨τ', P.ideal, P.isMaximal, rfl, hτ'⟩ : ∃ g, ∃ P'' : Ideal DworkFamily.St.Zb,
    P''.IsMaximal ∧ (Sh.FieldType₂.under 𝔫.fld P).asIdeal = Ideal.under (NumberField.RingOfIntegers 𝔫.fld) P'' ∧
      DworkFamily.St.IsFrob 𝔫.fld P'' g)
  set τ₀ := chosenArithmeticFrobenius 𝔫.fld (Sh.FieldType₂.under 𝔫.fld P) with hτ₀
  obtain ⟨Q, hQm, hQw, hQF⟩ : ∃ P'' : Ideal DworkFamily.St.Zb,
    P''.IsMaximal ∧ (Sh.FieldType₂.under 𝔫.fld P).asIdeal = Ideal.under (NumberField.RingOfIntegers 𝔫.fld) P'' ∧
      DworkFamily.St.IsFrob 𝔫.fld P'' τ₀ := hspec
  obtain ⟨γ, hγE, hγ⟩ := FrobMatchP_trans 𝔫.fld P.ideal Q (by rw [← hQw]; rfl)
  set τ₁ : GQ := γ⁻¹ * τ₀ * γ with hτ₁def
  have hτ₁ : FrobeniusInertiaGalois₂.IsFrob 𝔫.fld P.ideal τ₁ := by
    refine ⟨?_, ?_⟩
    · exact mul_mem (mul_mem (inv_mem hγE) hQF.1) hγE
    · intro z
      rw [hγ]
      have hq : Nat.card (NumberField.RingOfIntegers 𝔫.fld ⧸
          Ideal.under (NumberField.RingOfIntegers 𝔫.fld) P.ideal) = DworkFamily.St.qN 𝔫.fld Q := by
        unfold DworkFamily.St.qN; rw [← hQw]; rfl
      rw [hq]
      have := hQF.2 (γ • z)
      convert this using 1
      rw [smul_sub, smul_pow', hτ₁def, mul_smul, mul_smul, smul_inv_smul]
  have hφ := FrobMatchP_isFrob (p := p) 𝔫.fld P τ₁ hτ₁
  have hφK : Place.IsFrob D.K.G (Place.ofQ p P) (ofAbsGaloisRat p τ₁⁻¹) := by
    show Place.IsFrob (D.K.K : Subgroup (𝔾 p)) _ _
    rw [𝔫.eq]; exact hφ
  set v := D.K.prime (Place.ofQ p P) with hv
  have hg : Place.IsFrob D.K.G v.place (ArtinAllFields.Gal.frob v : 𝔾 p) := by
    obtain ⟨φ, hφ'⟩ := Place.exists_isFrob D.K.K v.place
    exact Classical.epsilon_spec (p := fun g : D.K.G => Place.IsFrob D.K.G v.place (g : 𝔾 p)) ⟨⟨φ, hφ'.mem⟩, hφ'⟩
  obtain ⟨h, hh⟩ : ∃ h : D.K.G, (h : 𝔾 p) • Place.ofQ p P = v.place := by
    have h1 : (MulAction.orbitRel D.K.G (Place p)) v.place (Place.ofQ p P) := Quotient.exact (Quotient.out_eq v)
    rw [MulAction.orbitRel_apply] at h1
    obtain ⟨h, hh⟩ := h1
    exact ⟨h, hh⟩
  have hconj := hφK.conj (g := (h : 𝔾 p)) (L := D.K.G) (fun y => by
    have hh' := h.2
    constructor
    · intro hy
      have := D.K.G.mul_mem (D.K.G.mul_mem (D.K.G.inv_mem hh') hy) hh'
      simpa [mul_assoc] using this
    · intro hy
      exact D.K.G.mul_mem (D.K.G.mul_mem hh' hy) (D.K.G.inv_mem hh'))
  rw [hh] at hconj
  have hI := hg.isFrob_iff.mp hconj
  have hnp : v.place ∉ pPlaces p := by
    intro hmem
    apply i.1.2
    rw [ArtinAllFields.Fld.Lev.mem_primes]
    exact S.isLevel.pPlaces_subset hmem
  set φK : D.K.G := ⟨ofAbsGaloisRat p τ₁⁻¹, hφK.mem⟩ with hφKdef
  set g := ArtinAllFields.Gal.frob v with hgdef
  have hx1 : x 1 = 1 := hin 1 ⟨v.place, hnp, by simpa using v.place.I.one_mem⟩
  have hu : x (g⁻¹ * (h * φK * h⁻¹)) = 1 := hin _ ⟨v.place, hnp, by simpa [φK] using hI.1⟩
  have hxg : x g = x (h * φK * h⁻¹) := by
    have := hx.mul g (g⁻¹ * (h * φK * h⁻¹))
    rw [hu, mul_one, ← mul_assoc, mul_inv_cancel, one_mul] at this
    exact this.symm
  have hinv : x h⁻¹ * x h = 1 := by rw [← hx.mul, inv_mul_cancel, hx1]
  have hcp : (x g).charpoly = (x φK).charpoly := by
    rw [hxg, hx.mul, hx.mul, Matrix.charpoly_mul_comm, ← mul_assoc, hinv, one_mul]
  rw [hcp, hxr φK]
  have hφc : ((φK : D.K.G) : 𝔾 p) = ofAbsGaloisRat p τ₁⁻¹ := rfl
  rw [hφc, toAbsGaloisRat_ofAbsGaloisRat]
  have hmul := hr.1
  have hr1 : r 1 = 1 := by
    have := hmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact mul_eq_left.mp this.symm
  have e1 : τ₁⁻¹ = γ⁻¹ * τ₀⁻¹ * γ := by simp [hτ₁def, mul_assoc]
  rw [e1, hmul _ (mul_mem (inv_mem hγE) (inv_mem hQF.1)) _ hγE, hmul _ (inv_mem hγE) _ (inv_mem hQF.1),
    Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← mul_assoc, ← Units.val_mul,
    ← hmul _ hγE _ (inv_mem hγE), mul_inv_cancel, hr1, Units.val_one, one_mul]

theorem frobMatch_holds : CohomologyComparison.FrobMatch := by
  intro p _ D 𝔫 S x ι r hx hin hB hr hxr i
  have hq : Ideal.absNorm (Sh.FieldType₂.under 𝔫.fld i.1.1).asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact (Sh.FieldType₂.under 𝔫.fld i.1.1).ne_bot
  have hA := FrobMatchP_charpoly D 𝔫 S x r hx hin hr hxr i
  unfold θx cGal UnitaryTraceFormula.ev SymplecticTransfer.qv
  rw [← Matrix.reverse_charpoly, hA, Matrix.reverse_charpoly, FrobMatchP_coeff ι _ _ hq]
  simp only [Complex.ofReal_natCast]
  congr 4

end ArtinAllFieldsProofs.EfAuto
