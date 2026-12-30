import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.CharacteristicPolynomials
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.WeightZero
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.PowerSums
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PadicComplexNumbers.Isomorphism
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Euler
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ClassicalPointWeights.FrobeniusValueWeight
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal IsLocalRing Filter Topology Polynomial
open ArtinAllFieldsProofs.ClassicalPointWeights.Zero ArtinAllFieldsProofs.ClassicalPointWeights.CharpolyValuesRoots

theorem exists_alg_extend {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] (k : Type) [Field k]
    [Algebra k K] [Algebra k L] (hk : Cardinal.mk k ≤ Cardinal.aleph0) (hK : Cardinal.aleph0 < Cardinal.mk K)
    (hKL : Cardinal.mk K = Cardinal.mk L) : Nonempty (K →ₐ[k] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k L
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ hs hk hK
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ ht hk (hKL ▸ hK)
  simp only [Cardinal.lift_id] at h1 h2
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hKL.trans h2))
  have hw : AlgebraicIndependent k fun i : s => ((e i : t) : L) := ht.1.comp _ e.injective
  let g : Algebra.adjoin k (Set.range ((↑) : s → K)) →ₐ[k] L :=
    (MvPolynomial.aeval fun i : s => ((e i : t) : L)).comp hs.1.aevalEquiv.symm.toAlgHom
  have gi : Function.Injective g := by
    unfold AlgebraicIndependent at hw
    rw [AlgHom.coe_comp]
    exact Function.Injective.comp hw hs.1.aevalEquiv.symm.injective
  letI : Algebra (Algebra.adjoin k (Set.range ((↑) : s → K))) L := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (Algebra.adjoin k (Set.range ((↑) : s → K))) L :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  haveI : Module.IsTorsionFree (Algebra.adjoin k (Set.range ((↑) : s → K))) L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 gi
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ((↑) : s → K))) K := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := Algebra.adjoin k (Set.range ((↑) : s → K))) (S := K) (M := L)).restrictScalars k⟩

theorem exists_ext_countable {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ) {C : Set (PadicAlgCl p)} (hC : C.Countable) :
    ∃ ιC : ℂ_[p] →+* ℂ, ∀ x ∈ C, ιC (x : ℂ_[p]) = ι x := by
  let k := Subfield.closure C
  letI : Algebra k ℂ_[p] := ((algebraMap (PadicAlgCl p) ℂ_[p]).comp k.subtype).toAlgebra
  letI : Algebra k ℂ := (ι.toRingHom.comp k.subtype).toAlgebra
  obtain ⟨e0⟩ := ArtinAllFieldsProofs.PadicComplexIsomorphism.exists_iota (p := p)
  have hc : Cardinal.mk ℂ_[p] = Cardinal.mk ℂ := Cardinal.mk_congr e0.toEquiv
  have hk : Cardinal.mk k ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max C).trans (max_le (Cardinal.le_aleph0_iff_set_countable.2 hC) le_rfl)
  obtain ⟨f⟩ := exists_alg_extend (K := ℂ_[p]) (L := ℂ) k hk
    (by rw [hc, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) hc
  exact ⟨f.toRingHom, fun x hx => f.commutes ⟨x, Subfield.subset_closure hx⟩⟩

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ}
  {A Λ O : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] {φ : A →+* Λ} {𝔷 : Ideal A}
  {P : GPt F n Λ} {e : Eig (n + 1) S Λ}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem isFrob_ofAbsGaloisRat (D : Num F) {Q : ArtinSoluble.QPlace} {f : ArtinSoluble.GQ} (hf : CharactersWithLocalConditions.IsFrob D.fld Q.ideal f) :
    ArtinSoluble.Place.IsFrob F.G (ArtinSoluble.Place.ofQ p Q) (ArtinSoluble.ofAbsGaloisRat p f⁻¹) := by
  have hG : F.G.comap (ArtinSoluble.ofAbsGaloisRat p) = ArtinSoluble.C.Zeta.grp D.fld := Subgroup.ext fun g => ofAbsGaloisRat_mem_iff D g
  have h := (ArtinSoluble.Z.PadicHeckeCharacter.isFrob_iff (K := D.fld) (v := Q) (φ := f⁻¹)).2 (by rw [inv_inv]; exact hf)
  rw [← hG] at h
  exact ArtinAllFields.EF.MC.DeterminantLimit.EulerFactorLimit.isFrob_ofQ (fixed D) h

theorem inv_mem_G (D : Num F) {Q : ArtinSoluble.QPlace} {f : ArtinSoluble.GQ} (hf : CharactersWithLocalConditions.IsFrob D.fld Q.ideal f) :
    ArtinSoluble.ofAbsGaloisRat p f⁻¹ ∈ F.G :=
  (isFrob_ofAbsGaloisRat D hf).1

variable (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (j : O →+* PadicAlgCl p) (e₂ : Eig (n + 1) S O)
  (hX₂ : ∀ v, v ∉ S.primes → ∀ i h, X ⟨(e.hecke v).coeff i, h⟩ = (e₂.hecke v).coeff i)

include hX₂

theorem r_frob (D : Num F) {Q : ArtinSoluble.QPlace} {f : ArtinSoluble.GQ} (hf : CharactersWithLocalConditions.IsFrob D.fld Q.ideal f)
    (off : F.prime (ArtinSoluble.Place.ofQ p Q) ∉ S.primes) (i : ℕ) :
    r rep of X j f⁻¹ i = j ((e₂.hecke (F.prime (ArtinSoluble.Place.ofQ p Q))).coeff i) := by
  have hF := isFrob_ofAbsGaloisRat D hf
  obtain ⟨ψ, hψ, hc⟩ :=
    ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.frob_at (rho rep) (u := F.prime (ArtinSoluble.Place.ofQ p Q)) (w := ArtinSoluble.Place.ofQ p Q) rfl
  have hS : ArtinSoluble.Place.ofQ p Q ∉ S.set := by
    intro hw
    obtain ⟨a, ha, e'⟩ := (F.prime_eq_iff).1 (F.prime_place (F.prime (ArtinSoluble.Place.ofQ p Q)))
    exact off (S.mem_primes.2 (e' ▸ S.isLevel.toIsPrimeSet.stable a ha _ hw))
  have hi := (hψ.isFrob_iff).1 hF
  have h1 : P.mat (ψ⁻¹ * ⟨ArtinSoluble.ofAbsGaloisRat p f⁻¹, hF.1⟩) = 1 := mat_inertia rep ⟨_, hS, by simpa using hi.1⟩
  have h2 : P.mat (⟨ArtinSoluble.ofAbsGaloisRat p f⁻¹, hF.1⟩ : F.G) = P.mat ψ := by
    rw [← mul_one (P.mat ψ), ← h1, ← mat_mul' rep, mul_inv_cancel_left]
  obtain ⟨hm, h⟩ := R_hecke rep of X off (g := ⟨ArtinSoluble.ofAbsGaloisRat p f⁻¹, hF.1⟩) ((congrArg Matrix.charpolyRev h2).trans hc) i
  rw [r, dif_pos hF.1, h, hX₂ _ off i hm]

theorem hecke_eq_prod (D : Num F) {Q : ArtinSoluble.QPlace} {f : ArtinSoluble.GQ} (hf : CharactersWithLocalConditions.IsFrob D.fld Q.ideal f)
    (off : F.prime (ArtinSoluble.Place.ofQ p Q) ∉ S.primes) :
    (e₂.hecke (F.prime (ArtinSoluble.Place.ofQ p Q))).map j = ((charpolyRootsAt rep of X j f⁻¹).map fun a => 1 - C a * Polynomial.X).prod :=
  Polynomial.ext fun i => by
    rw [Polynomial.coeff_map, coeff_prod_charpolyRootsAt rep of X j (inv_mem_G D hf), r_frob rep of X j e₂ hX₂ D hf off]

omit hX₂

theorem roots_frobenius_inv_eq_of_same_place (D : Num F) (hX₂ : ∀ v, v ∉ S.primes → ∀ i h, X ⟨(e.hecke v).coeff i, h⟩ = (e₂.hecke v).coeff i)
    {Q Q' : ArtinSoluble.QPlace} {f f' : ArtinSoluble.GQ} (hf : CharactersWithLocalConditions.IsFrob D.fld Q.ideal f) (hf' : CharactersWithLocalConditions.IsFrob D.fld Q'.ideal f')
    (hv : FieldType₂.under D.fld Q = FieldType₂.under D.fld Q') (off : F.prime (ArtinSoluble.Place.ofQ p Q') ∉ S.primes) :
    charpolyRootsAt rep of X j f⁻¹ = charpolyRootsAt rep of X j f'⁻¹ := by
  haveI := Q.isMaximal
  haveI := Q'.isMaximal
  obtain ⟨g, hg, e'⟩ := CharactersWithLocalConditions.trans_primes D.fld Q.ideal Q'.ideal (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hv)
  have hc : CharactersWithLocalConditions.IsFrob D.fld Q'.ideal (g * f * g⁻¹) := e' ▸ WeilDeligneTheory.IsFrob.conj hf hg
  have h1 : charpolyRootsAt rep of X j (g * f * g⁻¹)⁻¹ = charpolyRootsAt rep of X j f⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact charpolyRootsAt_conj rep of X j ((ofAbsGaloisRat_mem_iff D g).2 hg) (inv_mem_G D hf)
  rw [← h1]
  refine charpolyRootsAt_eq_of_coeff_prod rep of X j (inv_mem_G D hc) (card_charpolyRootsAt rep of X j _) fun i => ?_
  rw [coeff_prod_charpolyRootsAt rep of X j (inv_mem_G D hf'), r_frob rep of X j e₂ hX₂ D hf' off, r_frob rep of X j e₂ hX₂ D hc off]

def M (g : ArtinSoluble.GQ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p) := Pow.comp (n + 1) (pol rep of X j g)

theorem M_roots (g : ArtinSoluble.GQ) : (M rep of X j g).charpoly.roots = charpolyRootsAt rep of X j g := by
  rw [M, Pow.comp_charpoly _ (pol_monic rep of X j g) (pol_natDegree rep of X j g)]
  rfl

theorem M_conj (D : Num F) {a g : ArtinSoluble.GQ} (ha : a ∈ D.fld.fixingSubgroup) (hg : g ∈ D.fld.fixingSubgroup) :
    (M rep of X j (a * g * a⁻¹)).charpoly = (M rep of X j g).charpoly := by
  rw [M, M, pol_conj rep of X j ((ofAbsGaloisRat_mem_iff D a).2 ha) ((ofAbsGaloisRat_mem_iff D g).2 hg)]

theorem M_cont [CharZero O] (D : Num F) (dp : S.IsDeep) (η : ∀ v i, e.η v i ∈ φ '' (𝔷 : Set A))
    (hX : ∀ m, ∃ k, ∀ a : Rb φ 𝔷 e, (a : Λ) ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) k → X a ∈ maximalIdeal O ^ m)
    (hj : ∀ ε > 0, ∃ m : ℕ, ∀ x ∈ maximalIdeal O ^ m, ‖j x‖ < ε) :
    ContinuousOn (M rep of X j) (D.fld.fixingSubgroup : Set ArtinSoluble.GQ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Pow.comp_continuous (fun x : (D.fld.fixingSubgroup : Set ArtinSoluble.GQ) => pol rep of X j x.1) fun i _ => ?_
  have h := continuousOn_iff_continuous_domRestrict.1 (cont_r rep of X j D dp η hX hj (Polynomial.revAt (n + 1) i))
  refine h.congr fun x => ?_
  show r rep of X j x.1 (Polynomial.revAt (n + 1) i) = _
  rw [← pol_coeff rep of X j ((ofAbsGaloisRat_mem_iff D x.1).2 x.2), Polynomial.revAt_invol]

theorem countable_places_intermediateField (K : IntermediateField ℚ ArtinSoluble.Qb) [NumberField K] : Countable (ArtinSoluble.C.Zeta.Pl K) := by
  haveI : Countable (NumberField.RingOfIntegers K) :=
    Countable.of_equiv _ (Module.Free.chooseBasis ℤ (NumberField.RingOfIntegers K)).equivFun.toEquiv.symm
  haveI : Countable (Ideal (NumberField.RingOfIntegers K)) :=
    (show Function.Surjective fun s : Finset (NumberField.RingOfIntegers K) => Ideal.span (s : Set _) from
      fun I => Submodule.fg_def.1 (IsNoetherian.noetherian I) |> fun ⟨t, ht, h⟩ => ⟨ht.toFinset, by simpa using h⟩).countable
  exact Function.Injective.countable (f := IsDedekindDomain.HeightOneSpectrum.asIdeal) fun a b h =>
    IsDedekindDomain.HeightOneSpectrum.ext h

theorem finite_over_p (D : Num F) :
    Set.Finite {v : ArtinSoluble.Z.K.Pl D.K | ((p : NumberField.RingOfIntegers D.fld)) ∈ v.asIdeal} := by
  refine (Ideal.finite_factors (I := Ideal.span {(p : NumberField.RingOfIntegers D.fld)}) ?_).subset fun v hv => ?_
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact (Fact.out : p.Prime).ne_zero
  · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)

theorem sqrt_pow_eq {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : ((√q : ℝ) : ℂ) ^ n = (q : ℂ) ^ ((n : ℂ) / 2) := by
  rw [← Complex.ofReal_pow, show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hq]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq]
  congr 1
  ring

theorem balanced_weight_zero_of_character_weights [CharZero O] (D : Num F) (B : ArtinSoluble.Z.Base p) (dp : S.IsDeep)
    (η : ∀ v i, e.η v i ∈ φ '' (𝔷 : Set A))
    (hX : ∀ m, ∃ k, ∀ a : Rb φ 𝔷 e, (a : Λ) ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) k → X a ∈ maximalIdeal O ^ m)
    (hX₂ : ∀ v, v ∉ S.primes → ∀ i h, X ⟨(e.hecke v).coeff i, h⟩ = (e₂.hecke v).coeff i)
    (hj : ∀ ε > 0, ∃ m : ℕ, ∀ x ∈ maximalIdeal O ^ m, ‖j x‖ < ε)
    (hwt : ∀ (a : ℕ) (ν : ArtinSoluble.GQ → PadicAlgCl p) (k : ArtinSoluble.GQ → ℤ), 0 < a → a ≤ n + 1 →
      ArtinSoluble.Z.IsChar (ArtinSoluble.C.Zeta.grp D.fld) Set.univ ν →
      (∀ g ∈ D.fld.fixingSubgroup, ∃ T ≤ charpolyRootsAt rep of X j g, Multiset.card T = a ∧ T.prod = ν g) →
      ArtinSoluble.Z.PadicHeckeCharacter.HasSenWeights B ν k → ∀ (w : ℤ), (∀ g : ArtinSoluble.GQ, k g + k (ArtinSoluble.Qb.conj * g) = w) → w = 0) :
    ∃ ιC : ℂ_[p] →+* ℂ, ArtinAllFieldsProofs.EigensystemMatching.IsBalancedEigensystemOfWeight D ιC ((algebraMap (PadicAlgCl p) ℂ_[p]).comp j) 0 e₂ := by
  obtain ⟨ι, hι⟩ := ArtinSoluble.Z.PadicHeckeCharacter.exists_compatible_embedding B.ι
  choose Q hQ using fun v => ArtinSoluble.C.Zeta.place_surjective_of_field D.fld v
  have hfr : ∀ v, ∃ f, CharactersWithLocalConditions.IsFrob D.fld (Q v).ideal f := fun v => by
    haveI := (Q v).isMaximal
    exact CharactersWithLocalConditions.exists_frob D.fld (Q v).ideal
  choose fr hfr using hfr
  haveI : Countable (ArtinSoluble.C.Zeta.Pl D.fld) := countable_places_intermediateField _
  obtain ⟨ιC, hιC⟩ := exists_ext_countable ι
    (C := Set.range fun x : ArtinSoluble.C.Zeta.Pl D.fld × ℕ => j ((e₂.hecke (F.prime (ArtinSoluble.Place.ofQ p (Q x.1)))).coeff x.2))
    (Set.countable_range _)
  let As : ArtinSoluble.C.Zeta.Pl D.fld → Multiset ℂ := fun v =>
    (charpolyRootsAt rep of X j (fr v)⁻¹).map fun a => ι a / ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ n
  have hq : ∀ v : ArtinSoluble.C.Zeta.Pl D.fld, 0 < RamanujanSelberg.q v := fun v =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hs : ∀ v : ArtinSoluble.C.Zeta.Pl D.fld, ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ n ≠ 0 := fun v =>
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (hq v)))
  have hAs : ∀ v, Multiset.card (As v) = n + 1 := fun v => by rw [Multiset.card_map, card_charpolyRootsAt]
  have hbad : ∀ᶠ v : ArtinSoluble.C.Zeta.Pl D.fld in cofinite,
      F.prime (ArtinSoluble.Place.ofQ p (Q v)) ∉ S.primes ∧ (p : ArtinSoluble.AlgebraicIntegers₃) ∉ (Q v).ideal := by
    refine eventually_and.2 ⟨?_, ?_⟩
    · refine (((S.primes : Set F.Prime).toFinite).image fun u => (D.gen u 0).w).eventually_cofinite_notMem.mono fun v hv h => hv ?_
      exact ⟨_, h, (D.gen_const (Q v) 0).trans (hQ v)⟩
    · refine (finite_over_p D).eventually_cofinite_notMem.mono fun v hv h => hv ?_
      show (p : NumberField.RingOfIntegers D.fld) ∈ v.asIdeal
      rw [← congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (hQ v)]
      show (p : NumberField.RingOfIntegers D.fld) ∈ Ideal.under _ (Q v).ideal
      rw [Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
  refine ⟨ιC, fun v i => UnitaryTraceFormula.ev v (n + 1) i (As v), ?_, ?_⟩
  · refine balanced_weight_zero_of_wts B ι hι _ (M rep of X j) (M_cont rep of X j D dp η hX hj)
      (fun a ha g hg => M_conj rep of X j D ha hg) ?_ fun a ν k ha ha' hν hE => hwt a ν k ha ha' hν fun g hg => ?_
    · filter_upwards [hbad] with v hv
      refine ⟨(Q v).ideal, As v, (Q v).isMaximal, hv.2, ?_, hAs v, fun _ _ => rfl, fun f hf => ?_⟩
      · rw [← congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (hQ v)]
        rfl
      · have hex : ((((n + 1 : ℕ) : ℤ)) - 1 - 0) = (n : ℤ) := by push_cast; ring
        rw [M_roots, roots_frobenius_inv_eq_of_same_place rep of X j e₂ D hX₂ hf (hfr v) rfl hv.1, hex, Multiset.map_map]
        refine (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun a _ => ?_)
        show a = ι.symm (((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (n : ℤ) * (ι a / ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ n))
        rw [zpow_natCast, mul_div_cancel₀ _ (hs v), RingEquiv.symm_apply_apply]
    · obtain ⟨T, hT, h1, h2⟩ := hE g hg
      exact ⟨T, by rwa [M_roots] at hT, h1, h2⟩
  · filter_upwards [hbad] with v hv u hu off huv
    refine ⟨As v, hAs v, fun _ _ => rfl, ?_⟩
    obtain ⟨P', rfl⟩ := hu
    haveI := P'.isMaximal
    obtain ⟨f', hf'⟩ := CharactersWithLocalConditions.exists_frob D.fld P'.ideal
    have hu' : FieldType₂.under D.fld P' = FieldType₂.under D.fld (Q v) :=
      ((D.gen_const P' 0).symm.trans huv).trans (hQ v).symm
    have he : (e₂.hecke (F.prime (ArtinSoluble.Place.ofQ p P'))).map j
        = (e₂.hecke (F.prime (ArtinSoluble.Place.ofQ p (Q v)))).map j := by
      rw [hecke_eq_prod rep of X j e₂ hX₂ D hf' off, hecke_eq_prod rep of X j e₂ hX₂ D (hfr v) hv.1,
        roots_frobenius_inv_eq_of_same_place rep of X j e₂ D hX₂ hf' (hfr v) hu' hv.1]
    have h1 : ((e₂.hecke (F.prime (ArtinSoluble.Place.ofQ p P'))).map j).map (ιC.comp (algebraMap (PadicAlgCl p) ℂ_[p]))
        = ((e₂.hecke (F.prime (ArtinSoluble.Place.ofQ p (Q v)))).map j).map ι.toRingHom := by
      rw [he]
      refine Polynomial.ext fun i => ?_
      simp only [Polynomial.coeff_map]
      exact hιC _ ⟨(v, i), rfl⟩
    rw [Polynomial.map_map, RingHom.comp_assoc] at h1
    rw [h1, hecke_eq_prod rep of X j e₂ hX₂ D (hfr v) hv.1, Polynomial.map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X]
    congr 3
    show ι a = _
    refine Eq.trans ?_ (congrArg (· * (ι a / ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ n)) (sqrt_pow_eq (hq v).le n))
    exact (mul_div_cancel₀ _ (hs v)).symm

end ArtinAllFieldsProofs.ClassicalPointWeights.FrobeniusValueWeight
