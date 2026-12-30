import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.EigenformStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.GaloisCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
section
open scoped NumberField Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.E
variable {k : Fld} [NumberField k] [IsCMField k]

lemma ex_prime (v : Pl k) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := by
  obtain ⟨P, hP, e⟩ := CharactersWithLocalConditions.exists_over v
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  refine ⟨p, hp, ?_⟩
  rw [← e]
  exact (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP

lemma far_of {S : Finset (Pl k)} {s : Pl k} (hs : s ∈ S) {p₀ : ℕ} (hp₀ : p₀.Prime) (hps : (p₀ : 𝓞 k) ∈ s.asIdeal)
    {w : Pl k} (hw : (p₀ : 𝓞 k) ∉ w.asIdeal) : Far S w := by
  refine ⟨s, hs, fun p hp hpw hpS => ?_⟩
  have hne : p ≠ p₀ := fun e => hw (e ▸ hpw)
  have hco : IsCoprime ((p : ℤ) : 𝓞 k) ((p₀ : ℤ) : 𝓞 k) :=
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hp₀).2 hne)).map (Int.castRingHom (𝓞 k))
  obtain ⟨a, b, hab⟩ := hco
  have h1 : (1 : 𝓞 k) ∈ s.asIdeal := by
    rw [← hab]
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hpS) (Ideal.mul_mem_left _ _ hps)
  exact s.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

lemma finite_over (p₀ : ℕ) (hp₀ : p₀.Prime) : {w : Pl k | (p₀ : 𝓞 k) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(p₀ : 𝓞 k)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp₀.ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw

lemma mem_cPl (w : Pl k) (x : 𝓞 k) :
    x ∈ (conjPlace k w).asIdeal ↔ IsCMField.ringOfIntegersComplexConj k x ∈ w.asIdeal := Iff.rfl

lemma nat_mem_cPl (w : Pl k) (p : ℕ) : (p : 𝓞 k) ∈ (conjPlace k w).asIdeal ↔ (p : 𝓞 k) ∈ w.asIdeal := by
  rw [mem_cPl, map_natCast]

lemma far_c {S : Finset (Pl k)} {s : Pl k} (hs : s ∈ S) {p₀ : ℕ} (hp₀ : p₀.Prime) (hps : (p₀ : 𝓞 k) ∈ s.asIdeal)
    {w : Pl k} (hw : (p₀ : 𝓞 k) ∉ w.asIdeal) : Far S (conjPlace k w) :=
  far_of hs hp₀ hps (by rwa [nat_mem_cPl])

lemma splitE_c {E₀ : Fld} (hq : ImaginaryQuadratic E₀) {w : Pl k} (h : SplitE E₀ w) : SplitE E₀ (conjPlace k w) := by
  obtain ⟨x, hxw, hxE, hxc⟩ := h
  obtain ⟨c, -, hck⟩ := AutomorphicTensorProduct.exists_cc k
  obtain ⟨d, δ, -, hδ, rfl⟩ := hq
  have hc2 : (c δ) ^ 2 = δ ^ 2 := by rw [← map_pow, hδ]; simp
  have hcd : ∀ g ∈ Gal (IntermediateField.adjoin ℚ {δ}), g (c δ) = c δ := fun g hg => by
    have hgδ : g δ = δ := CharactersWithLocalConditions.mem_Gal_adjoin.1 hg
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc2 with e | e <;> rw [e] <;> simp [hgδ]
  have key : ∀ e ∈ IntermediateField.adjoin ℚ {δ}, c e ∈ IntermediateField.adjoin ℚ {δ} := fun e he =>
    CharactersWithLocalConditions.mem_of_fixed fun g hg => by
      have h1 : c⁻¹ * g * c ∈ Gal (IntermediateField.adjoin ℚ {δ}) := CharactersWithLocalConditions.mem_Gal_adjoin.2 (by
        simp only [AlgEquiv.mul_apply]
        rw [hcd g hg]; exact c.symm_apply_apply δ)
      have h2 := CharactersWithLocalConditions.mem_Gal.1 h1 e he
      simp only [AlgEquiv.mul_apply] at h2
      have h3 : g (c e) = c (c⁻¹ (g (c e))) := (c.apply_symm_apply _).symm
      rw [h3, h2]
  have cc : ∀ y : 𝓞 k, IsCMField.ringOfIntegersComplexConj k (IsCMField.ringOfIntegersComplexConj k y) = y :=
    fun y => RingOfIntegers.ext (by simp)
  refine ⟨IsCMField.ringOfIntegersComplexConj k x, ?_, ?_, ?_⟩
  · rw [mem_cPl, cc]; exact hxw
  · rw [IsCMField.coe_ringOfIntegersComplexConj, ← hck]
    exact key _ hxE
  · rw [AutomorphyLiftingStatement.cPl_cPl]; exact hxc
end UnitarySimilitudeShimura.E
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
open E

lemma fixedVectors_anti {Γ : Type} [Group Γ] {R V : Type} [Field R] [AddCommGroup V] [Module R V] {K K' : Subgroup Γ}
    (h : K ≤ K') (ρ : Γ →* Module.End R V) : subgroupFixedVectors K' ρ ≤ subgroupFixedVectors K ρ := fun x hx => by
  rw [subgroupFixedVectors, Representation.mem_invariants] at hx ⊢
  intro g; exact hx ⟨g, h g.2⟩

theorem ga1 (hSoft : StSoft) (hCr : CrystallineSemisimplificationTwist) (hA : StA) (hD : StD) (hCoh : HasCoh) (hSh : ShVar)
    (hExt : ExtensionToSimilitudeGroup) (hHk : EHk) (hEig : SphericalEigenvectorExists) (hSph : SphericalAlmostAllSplitPlaces) (hDual : ConjugatePlaceContragredient) (hGal : GaloisCharacterOfHeckeCharacter) (hSpl : ESplit)
    (hIso : IsoOfChebotarevBrauerNesbitt) (hCsd : ConjSelfDualOfFrobeniusPoly) : GaloisRepWeightZeroUnitary := by
  intro k E₀ _ _ B _ _ _ _ _ N C S π l _ ι hb hu hodd h1 hd hc hmo hgen
  have : NeZero N := ⟨by omega⟩
  have hy : Hyp k E₀ B N C S := ⟨hb, hodd, h1, hd, hu⟩
  obtain ⟨I, T, hS1, hfull⟩ := hSh k E₀ B N C S hb hu hodd h1 hd
  have hfull' : T.Full E₀ := hfull
  obtain ⟨W, hW, hWc⟩ := hCoh l
  obtain ⟨Rs, hRs⟩ := hSph k E₀ B N C S π hy hc hmo hgen
  obtain ⟨s₀, hs₀⟩ := hd.ne
  obtain ⟨p₀, hp₀, hp₀s⟩ := ex_prime s₀
  set Rp := (finite_over (k := k) p₀ hp₀).toFinset
  have hRp : ∀ w, w ∉ Rp → (p₀ : 𝓞 k) ∉ w.asIdeal := fun w hw h => hw (by simpa [Rp] using h)
  have step : ∀ w (ψ : Spl B N w) H, SplitE E₀ w → Far S w → HasHeckePolynomialAt C (tr1 _) π ψ H →
      ∃ (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (r : Rep N (Ol l)), T.sm K ∧ GoodAt E₀ K ψ ∧
        Nonempty (Model T E₀ K ψ) ∧ ConstU P ∧ IsExt π P ∧ P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ ∧ TwistedRepLocalProperties T E₀ ι K P r := by
    intro w ψ H hs hf hH
    obtain ⟨P, ω, cu, ext, mu, gu, hk, hfin, ⟨K₁, o1, c1, g1, f1⟩, hω⟩ :=
      hExt k E₀ B N C S π hy hc hmo hgen w ψ H hs hf hH
    obtain ⟨χ, art, ⟨m, hm0, hm⟩, ⟨L, fdL, hL⟩, ram⟩ := hGal k ω hk hfin
    obtain ⟨K, hKle, sK, gK, hM⟩ := hS1 w ψ K₁ hs hf o1 c1 g1
    have hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ := fun e =>
      f1 (le_bot_iff.1 (e ▸ inf_le_inf_left _ (fixedVectors_anti hKle _)))
    have hpk : Nonempty (Pack T E₀ l) := hA k E₀ B N C I T l W hW hWc ⟨K, sK⟩
    obtain ⟨r, gr⟩ := good hSoft hCr hD T ι hy hfull' hpk P cu mu gu ω hω χ art m hm0 hm fdL hL ram K sK hK
    exact ⟨K, P, r, sK, gK, hM, cu, ext, hK, gr⟩
  obtain ⟨w₀, hw₀R, hw₀s, hw₀p⟩ := hSpl k E₀ hb Rs {p₀} (by simpa using hp₀)
  obtain ⟨ψ₀, H₀, hH₀⟩ := hRs w₀ hw₀R hw₀s
  obtain ⟨K₀, P₀, r, sK₀, -, -, cu₀, ext₀, hK₀, gr₀⟩ :=
    step w₀ ψ₀ H₀ hw₀s (far_of hs₀ hp₀ hp₀s (hw₀p p₀ (Finset.mem_singleton_self _))) hH₀
  have main : ∀ w (v : Over k w) (ψ : Spl B N w) H, SplitE E₀ w → Far S w → HasHeckePolynomialAt C (tr1 _) π ψ H →
      ((l : Zb) ∉ v.P → HasFrobeniusCharpoly ι k v.P r H) ∧ ((l : Zb) ∈ v.P → CrisBox (N - 1) k v.P r) := by
    intro w v ψ H hs hf hH
    obtain ⟨K, P, r', sK, gK, ⟨M⟩, cu, ext, hK, gr⟩ := step w ψ H hs hf hH
    have iso := cmp hSoft hEig hHk hIso T ι π hy hc hmo hgen hfull' sK sK₀ cu cu₀ ext ext₀ hK hK₀ gr gr₀
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · have hsoft := hSoft k E₀ B N C S hy
      obtain ⟨a, ha, -⟩ := hsoft.2.2.1 w ψ (hsoft.2.2.2.1 w 1 hs one_ne_zero).1
      have oc := T.small_isOpen_isCompact K sK
      obtain ⟨y, α, hy1, hy2, he⟩ := hEig k E₀ B N C S P hy cu w ψ a K hs ha oc.1 oc.2 gK hK
      have fr := (gr.2.2 w ψ M v hs gK).2 hl a y α ha hy1 hy2 he
      have hk := hHk k E₀ B N C S π hy hc hmo hgen
      rw [hk.1 w ψ _ _ hs (hk.2 P w ψ a y α cu ext hs ha hy1 hy2 he) hH] at fr
      exact frobeniusCharpoly_of_iso iso fr
    · exact (hCr l k v.P N (N - 1) r' r gr.1 gr₀.1 ((gr.2.2 w ψ M v hs gK).1 hl)).1 gr₀.2.1 (tr_iso iso)
  refine ⟨r, gr₀.1, gr₀.2.1, ?_, main⟩
  refine hCsd k E₀ N l ι r hb gr₀.1 gr₀.2.1 ⟨Rs ∪ Rp, fun w hw hs => ?_⟩
  simp only [Finset.mem_union, not_or] at hw
  obtain ⟨ψ, H, hH⟩ := hRs w hw.1 hs
  have hp := hRp w hw.2
  obtain ⟨ψ', hH'⟩ := hDual k E₀ B N C S π hy hc hmo hgen w ψ H hs hH
  exact ⟨H, fun v hl => (main w v ψ H hs (far_of hs₀ hp₀ hp₀s hp) hH).1 hl,
    fun v hl => (main _ v ψ' _ (splitE_c hb.iq hs) (far_c hs₀ hp₀ hp₀s hp) hH').1 hl⟩

end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Classical Pointwise
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.E

lemma frob_deg1 {k : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal] {φ : G}
    (h : IsFrob (⊥ : Fld) P φ) (hk : φ ∈ Gal k) : IsFrob k P φ := by
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  suffices e : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) by
    exact ⟨hk, fun x => by rw [e]; exact h.2 x⟩
  have hq₀ : 1 < Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) := WeilDeligneTheory.one_lt_residueCard₁₃ ⊥ P
  haveI fin : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  haveI : (P.under (𝓞 k)).IsMaximal := Ideal.IsMaximal.under (𝓞 k) P
  letI : Field (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.Quotient.field _
  letI := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  apply le_antisymm
  · have hroot : ∀ a : 𝓞 k ⧸ P.under (𝓞 k), a ^ Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) = a := by
      intro a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_pow, Ideal.Quotient.eq]
      show algebraMap (𝓞 k) Zb (_ - x) ∈ P
      have h2 := h.2 (algebraMap (𝓞 k) Zb x)
      rw [smul_alg hk] at h2
      have h3 := P.neg_mem h2
      simpa [map_sub, map_pow] using h3
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card (𝓞 k ⧸ P.under (𝓞 k)) = (Finset.univ : Finset (𝓞 k ⧸ P.under (𝓞 k))).card := rfl
      _ ≤ (X ^ Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) - X : (𝓞 k ⧸ P.under (𝓞 k))[X]).natDegree :=
          Polynomial.card_le_degree_of_subset_roots (fun a _ => by
            rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hq₀)]; simp [hroot])
      _ = _ := FiniteField.X_pow_card_sub_X_natDegree_eq _ hq₀
  · let f₀ := Ideal.quotientMap P (algebraMap (𝓞 (⊥ : Fld)) Zb) le_rfl
    let f := Ideal.quotientMap P (algebraMap (𝓞 k) Zb) le_rfl
    have i₀ : Function.Injective f₀ := Ideal.quotientMap_injective
    have i : Function.Injective f := Ideal.quotientMap_injective
    have sub : Set.range f₀ ⊆ Set.range f := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, hy⟩ := CharactersWithLocalConditions.exists_alg (k := k) (algebraMap (𝓞 (⊥ : Fld)) Zb x)
        (by rw [coe_alg]; exact (bot_le : (⊥ : Fld) ≤ k) (x : (⊥ : Fld)).2)
      exact ⟨Ideal.Quotient.mk _ y, by simp [f, f₀, Ideal.quotientMap_mk, hy]⟩
    calc Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) = Nat.card (Set.range f₀) :=
          (Nat.card_range_of_injective i₀).symm
      _ ≤ Nat.card (Set.range f) := Nat.card_mono (Set.finite_range f) sub
      _ = _ := Nat.card_range_of_injective i

lemma cc_eq' {k : Fld} [NumberField k] [IsCMField k] {c : G} {φ : Qb →+* ℂ}
    (h : ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)) (a : k) : (IsCMField.complexConj k a : Qb) = c a :=
  φ.injective (by rw [h]; exact IsCMField.complexEmbedding_complexConj _ (φ.comp (algebraMap _ Qb)) a)

lemma chebotarev_degreeOne_split {k E₀ : Fld} [NumberField k] [IsCMField k] (hb : Base k E₀) {g : G} (hg : g ∈ Gal k) (M : Fld)
    [FiniteDimensional ℚ M] (hkM : k ≤ M) (hM : ∀ x : G, ∀ h ∈ Gal M, x * h * x⁻¹ ∈ Gal M) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) : ∃ (P : Ideal Zb) (_ : P.IsMaximal), (∀ p ∈ B, (p : Zb) ∉ P) ∧
      SplitE E₀ (placeUnderMaximalIdeal₃ k P) ∧ ∃ φ, IsFrob k P φ ∧ φ⁻¹ * g ∈ Gal M := by
  obtain ⟨d, δ, hd7, hδE, hδ2⟩ := hb.two
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ)
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcδ : c δ ≠ δ := fun e => by
    have h1 := hc δ
    rw [e] at h1
    have h2 : (φ δ) ^ 2 = -(d : ℂ) := by rw [← map_pow, hδ2]; simp
    have hr := Complex.conj_eq_iff_re.1 h1.symm
    rw [← hr] at h2
    have h3 := congrArg Complex.re h2
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h3
    have : (7 : ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
    nlinarith [sq_nonneg (φ δ).re]
  have hcE : c ∉ Gal E₀ := fun m => hcδ (CharactersWithLocalConditions.mem_Gal.1 m δ hδE)
  have hC : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨P, hP, hB', hI, φ₀, hF, hg'⟩ := hC ⊥ M inferInstance ⟨bot_le, fun x _ h hh => hM x h hh⟩ g
    (AutomorphicTensorProduct.mem_Gal_bot g) B hB
  have hφk : φ₀ ∈ Gal k := by
    have h1 : φ₀⁻¹ * g ∈ Gal k := Gal_anti hkM hg'
    have h2 := mul_mem hg (inv_mem h1)
    simpa [mul_inv_rev] using h2
  refine ⟨P, hP, hB', ?_, φ₀, frob_deg1 hF hφk, hg'⟩
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have hkE : Gal k ≤ Gal E₀ := Gal_anti hb.le
  have hDec : Dec P ≤ Gal E₀ := fun x hx => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc M bot_le hF (AutomorphicTensorProduct.mem_Gal_bot x) hx
    exact hkE (mul_mem (mul_mem (pow_mem hφk j) (Gal_anti hkM (hI hi))) (Gal_anti hkM hn))
  haveI : FiniteDimensional ℚ E₀ :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hb.le).toLinearMap
      (IntermediateField.inclusion hb.le).injective
  haveI : NumberField E₀ := CharactersWithLocalConditions.nf E₀
  have hne : ¬ (P.under (𝓞 E₀) ≤ (c⁻¹ • P).under (𝓞 E₀)) := by
    intro hle
    have heq := (Ideal.IsMaximal.under (𝓞 E₀) P).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
    obtain ⟨x, hx, e⟩ := CharactersWithLocalConditions.trans_primes E₀ P (c⁻¹ • P) heq
    have h1 : x⁻¹ * c⁻¹ ∈ Dec P := by rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e, inv_smul_smul]
    have h2 := mul_mem hx (hDec h1)
    rw [mul_inv_cancel_left] at h2
    exact hcE (by simpa using inv_mem h2)
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 hne
  obtain ⟨y, hy⟩ := CharactersWithLocalConditions.exists_alg (k := k) (algebraMap (𝓞 E₀) Zb x)
    (by rw [coe_alg]; exact hb.le (x : E₀).2)
  refine ⟨y, ?_, ?_, fun hmem => hx' ?_⟩
  · show algebraMap (𝓞 k) Zb y ∈ P
    rw [hy]; exact hx
  · rw [← coe_alg k y, hy, coe_alg]; exact (x : E₀).2
  · rw [mem_cPl] at hmem
    change algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k y) ∈ P at hmem
    have e1 : algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k y) = c • algebraMap (𝓞 k) Zb y := by
      apply RingOfIntegers.ext
      rw [CharactersWithLocalConditions.coe_smul, coe_alg, coe_alg, IsCMField.coe_ringOfIntegersComplexConj, cc_eq' hc]
    rw [e1, hy] at hmem
    show algebraMap (𝓞 E₀) Zb x ∈ c⁻¹ • P
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]; exact hmem

end UnitarySimilitudeShimura.E
end
end
section
open scoped NumberField Classical Pointwise
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.E

lemma primes_of {k : Fld} [NumberField k] [IsCMField k] (R : Finset (Pl k)) (Bp : Finset ℕ) :
    ∃ B : Finset ℕ, (∀ p ∈ B, p.Prime) ∧ (∀ p ∈ Bp, p.Prime → p ∈ B) ∧
      ∀ (P : Ideal Zb) [P.IsMaximal], (∀ p ∈ B, (p : Zb) ∉ P) → placeUnderMaximalIdeal₃ k P ∉ R := by
  classical
  choose f hf1 hf2 using fun v : Pl k => ex_prime v
  refine ⟨Bp.filter Nat.Prime ∪ R.image f, fun p hp => ?_, fun p hp hpp => ?_, fun P _ hB hR => ?_⟩
  · rcases Finset.mem_union.1 hp with h | h
    · exact (Finset.mem_filter.1 h).2
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h; exact hf1 v
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hpp⟩)
  · exact hB (f (placeUnderMaximalIdeal₃ k P)) (Finset.mem_union_right _ (Finset.mem_image_of_mem f hR))
      ((CharactersWithLocalConditions.nat_mem_under k P _).1 (hf2 (placeUnderMaximalIdeal₃ k P)))

theorem eSplit : ESplit := by
  intro k E₀ _ _ hb R Bp hBp
  obtain ⟨B, hB1, hB2, hB3⟩ := primes_of R Bp
  obtain ⟨M, fdM, hkM, hM⟩ := CharactersWithLocalConditions.exists_normal k
  obtain ⟨P, hP, hB, hs, -⟩ := chebotarev_degreeOne_split hb (one_mem _) M hkM hM B hB1
  exact ⟨placeUnderMaximalIdeal₃ k P, hB3 P hB, hs, fun p hp hpw => hB p (hB2 p hp (hBp p hp)) ((CharactersWithLocalConditions.nat_mem_under k P p).1 hpw)⟩

theorem eIso : IsoOfChebotarevBrauerNesbitt := by
  intro k E₀ _ _ N l _ ι r r' hb hr hr' s s' hR
  obtain ⟨R, hR⟩ := hR
  obtain ⟨B, hB1, hB2, hB3⟩ := primes_of R {l}
  have hlB : l ∈ B := hB2 l (Finset.mem_singleton_self _) Fact.out
  have tr : ∀ g ∈ Gal k, (gen r g).val.trace = (gen r' g).val.trace := by
    intro g hg
    by_contra ne
    have h1 : ContinuousOn (fun g => (gen r g).val.trace) (Gal k) :=
      continuous_id.matrix_trace.comp_continuousOn hr.2
    have h2 : ContinuousOn (fun g => (gen r' g).val.trace) (Gal k) :=
      continuous_id.matrix_trace.comp_continuousOn hr'.2
    have o := (isOpen_Gal k).mem_nhds hg
    have := ((h1 g hg).continuousAt o).ne_iff_eventually_ne ((h2 g hg).continuousAt o) |>.1 ne
    have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
    have := c.tendsto (by rwa [one_mul])
    obtain ⟨Nn, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
    haveI := hN
    obtain ⟨M, fdM, hkM, hM⟩ := CharactersWithLocalConditions.exists_normal (k ⊔ Nn)
    obtain ⟨P, hP, hB, hsp, φ, hφ, hφg⟩ := chebotarev_degreeOne_split hb (inv_mem hg) M (le_sup_left.trans hkM) hM B hB1
    have h3 := hs (Gal_anti (le_sup_right.trans hkM) hφg)
    simp only [Set.mem_preimage, inv_mul_cancel_right, Set.mem_ofPred_eq] at h3
    apply h3
    obtain ⟨H, f1, f2⟩ := hR (placeUnderMaximalIdeal₃ k P) (hB3 P hB) hsp ⟨P, hP, rfl⟩ (hB l hlB)
    have e := Polynomial.map_injective _ ι.toRingHom.injective ((f1.2 φ hφ).trans (f2.2 φ hφ).symm)
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, e]
  have hh : ∀ ρ : Rep N (Ol l), IsRep (Gal k) ρ → IsHom (Gal k) (gen ρ) := fun ρ h a ha b hb => by
    simp [gen, h.1 a ha b hb]
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (ρ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hh r hr)) (ρ' := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hh r' hr'))
    (fun U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun U hU => (s' U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (funext fun g => tr g g.2)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩

end UnitarySimilitudeShimura.E
end
end
section
namespace UnitarySimilitudeShimura

theorem galoisRepWeightZeroUnitary_of_conjSelfDual (hSoft : StSoft) (hCr : CrystallineSemisimplificationTwist) (hA : StA) (hD : StD) (hCoh : HasCoh) (hSh : ShVar)
    (hExt : ExtensionToSimilitudeGroup) (hHk : EHk) (hEig : SphericalEigenvectorExists) (hSph : SphericalAlmostAllSplitPlaces) (hDual : ConjugatePlaceContragredient) (hGal : GaloisCharacterOfHeckeCharacter) (hCsd : ConjSelfDualOfFrobeniusPoly) : GaloisRepWeightZeroUnitary :=
  ga1 hSoft hCr hA hD hCoh hSh hExt hHk hEig hSph hDual hGal E.eSplit E.eIso hCsd

end UnitarySimilitudeShimura
end
section
namespace UnitarySimilitudeShimura

theorem galoisRepWeightZeroUnitary_of_shimuraVariety (hSoft : StSoft) (hCr : CrystallineSemisimplificationTwist) (hA : StA) (hD : StD) (hCoh : HasCoh) (hSh : ShVar)
    (hExt : ExtensionToSimilitudeGroup) (hHk : EHk) (hEig : SphericalEigenvectorExists) (hSph : SphericalAlmostAllSplitPlaces) (hDual : ConjugatePlaceContragredient) : GaloisRepWeightZeroUnitary :=
  galoisRepWeightZeroUnitary_of_conjSelfDual hSoft hCr hA hD hCoh hSh hExt hHk hEig hSph hDual eGal (conjSelfDualOfFrobeniusPoly_of_EIso E.eIso)

end UnitarySimilitudeShimura
end
