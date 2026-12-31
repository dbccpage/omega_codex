import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.NonemptinessStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.GammaFactorOnLine
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Main
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.Main
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.Main
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.FunctionalEquation
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.Main
import Gln.Functoriality.SmallRank.PadicGroups.Exponents.Main
import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.Main
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.RankOne
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.Factorisation
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.GindikinKarpelevich
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms.A
open AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.LF
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}
open SymplecticTransfer.HeightsAndSections in
theorem exists_data_of_localPack {φ : Datum F S0 n b0} {pk : LocalPack ψ m σ0 ℒ φ M} {ξ} {fA fB : LocalSectionFamilies M} {T' : Finset (Pf F S0)}
    {A : Pf F S0 → ℝ} (h1 : pk.T ⊆ T') (h2 : ∀ v, 0 < A v)
    (h3 : ∀ v, HolSec (M v) (φ.P ψ v) b0 1 (fA v) ∧ HolSec (M v) (dualP (φ.P ψ v)) b0 (-1) (fB v))
    (h4 : ∀ v ∉ T', A v = 1 ∧ OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 1 (fA v) ∧ SphSec (M v) b0 (-1) (fB v))
    (h5 : ∀ v (s : ℂ), b0 + 1 < s.re → fA v s 1 = (pk.p v s * (A v : ℂ) ^ s) • ξ v)
    (h6 : ∀ (s : ℂ) x, b0 + 1 < -s.re → fB pk.v2 s x ≠ 0 →
      ∃ a b β, (M pk.v2).pr x = mS a * nS b * wSp n _ * nS β)
    (h7 : ∀ v, ZId (𝔣 := φ.fam v) b0 m σ0 ℒ pk.c (φ.z v) (pk.ℓA v) (pk.ℓB v) (fA v) (fB v) (v ∉ T')) :
    ∃ d : SD pk ξ, d.fA = fA := by
  refine ⟨⟨fA, fB, T', A, h2, ⟨fun v => ⟨(h3 v).1, fun W hW => Fam.isWhittakerFunctionGL_of_mem_WM hW⟩,
    (ev_off T').mono fun v h => ⟨(h4 v h).2.1, (h4 v h).2.2.1⟩⟩, ⟨fun v => ⟨(h3 v).2, fun W hW => ?_⟩,
    (ev_off T').mono fun v h => ⟨(h4 v h).2.1, (h4 v h).2.2.2⟩⟩, fun v h => (h4 v h).1,
    (ev_off T').mono fun v h => ?_, h5, h6, fun σ 𝒲 a b v => h7 v σ 𝒲 a b⟩, rfl⟩
  · obtain ⟨W', hW', rfl⟩ := mem_dualWhittakerSpace.1 hW
    exact (Fam.isWhittakerFunctionGL_of_mem_WM hW').isWhittakerFunctionGL_dualWhittaker
  · obtain ⟨hA, -, ⟨W, hW, -, e⟩, -⟩ := h4 v h
    have hs : b0 + 1 < ((b0 + 2 : ℝ) : ℂ).re := by simp
    have hs' : b0 + 1 < (1 : ℤ) * ((b0 + 2 : ℝ) : ℂ).re := by simp
    have e1 := h5 v _ hs
    rw [(pk.hp v).2.2 fun h' => h (h1 h'), hA] at e1
    simp only [Pi.one_apply, Complex.ofReal_one, Complex.one_cpow, mul_one, one_smul] at e1
    have e2 := e _ hs' 1
    rw [map_one, e1] at e2
    exact ⟨e1 ▸ ((h3 v).1.1 _ hs').1 1, e2 ▸ hW⟩
theorem exists_v2 (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) {φ : Datum F S0 n b0} (hD : IsTemperedDatum φ) {s0 : ℝ}
    (h0 : 0 ≤ s0) (hI : s0 = 0 → InfGood ψ φ) (S : Finset (Pf F S0)) :
    ∃ v ∉ S, (φ.fam v).Good (ψ.loc v) ∧ ∃ χ, (φ.fam v).IsSat χ ∧
      iSym (fun i => ((φ.fam v).y χ (fun i => φ.z v i + s0) i)⁻¹) 1 ≠ 0 := by
  have key : ∀ y : Fin n → ℂ, (∀ i j, i ≤ j → y i * y j ≠ 1) → iSym (fun i => (y i)⁻¹) 1 ≠ 0 :=
    fun y h => Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj e => by
      rw [mul_one, ← mul_inv, sub_eq_zero, eq_comm, inv_eq_one] at e
      exact h i j (Finset.mem_Ici.1 hj) e
  rcases h0.eq_or_lt with rfl | h0
  · obtain ⟨v, ⟨hg, χ, hχ, h⟩, hv⟩ := (hI rfl).exists_notMem_finset S
    exact ⟨v, hv, hg, χ, hχ, key _ (by simpa using h)⟩
  · obtain ⟨v, -, ⟨hv, hg, hu⟩, -⟩ := exists_two_places_distinct_residue_char (S.eventually_cofinite_notMem.and ((ae_odd ψ).and φ.unr))
    obtain ⟨χ, hχ, h1⟩ := (((L v).1.2.1 hg).2 _ hu ((I.2.2.2.2.2 v).2 _).2.1).1
    refine ⟨v, hv, ⟨hg, hu⟩, χ, hχ, key _ fun i j _ e => ?_⟩
    have := congrArg norm e
    rw [norm_mul, norm_y h1, norm_y h1, ← Real.rpow_add (residueCard_pos₃ _), norm_one] at this
    refine (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard₇ v.1) ?_).ne this
    simp [hD v]; linarith
end TemperedForms.A
namespace TemperedForms
open SymplecticTransfer SymplecticTransfer.LF AdelicSymplecticBasics TemperedForms.A
theorem stA : StA := by
  classical
  intro F _ _ _ S0 n b0 κ ψ m σ0 ℒ M φ s0 hn I hb he hTG hD h0 h1 hI
  have L : LocAll ψ M := fun v => by
    have iw := (I.2.2.2.2.2 v).1
    have a := tSec F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw
    have b := tMat F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw a
    have c := localZetaObligation_holds F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw a b
    exact ⟨a, b, c, t24 F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw a c⟩
  have ha := SphericalLaurentFactors.unramifiedSectionNormalisation_of_local I hb L
  obtain ⟨c, S, hc, H⟩ := SphericalLaurentFactors.symmetricSquareGammaIdentity_holds I hb L he
  have gd : ∀ᶠ v in cofinite, (φ.fam v).Good (ψ.loc v) := (ae_odd ψ).and φ.unr
  obtain ⟨v2, v2S, v2g, χ2, hχ2, v2n⟩ := exists_v2 I L hD h0 hI S
  let T : Finset (Pf F S0) := insert v2 (S ∪ (eventually_cofinite.1 gd).toFinset)
  have hT : ∀ v ∉ T, v ≠ v2 ∧ v ∉ S ∧ (φ.fam v).Good (ψ.loc v) := fun v hv => by simpa [T] using hv
  have loc : ∀ v, ∃ (p ℓA ℓB : ℂ → ℂ) (W0 : GL (Fin n) (Fv F v.1) → ℂ) (χ : (φ.fam v).Z),
      (LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) p ∧ p ≠ 0 ∧ (v ∉ T → p = 1)) ∧
      (v ∈ T → ℓA = 1 ∧ ℓB = 1 ∧ ∀ ξ ∈ φ.P ψ v, ∃ fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ,
        IsLocalSectionData b0 m σ0 ℒ c (φ.z v) ℓA ℓB p ξ fA fB 1 False ∧ LDiv b0 m σ0 ℒ (φ.z v) p fA s0 ∧
        (v = v2 → ∀ s x, fB s x ≠ 0 → ∃ a b β, (M v).pr x = mS a * nS b * wSp n _ * nS β)) ∧
      (v ∉ T → (IsNormalizedSphericalGL W0 ∧ W0 ∈ φ.P ψ v ∧ φ.P ψ v ≤ Submodule.span ℂ (Set.range fun a => rt a W0) ∧
        ∀ W ∈ φ.P ψ v, IsNormalizedSphericalGL W → W = W0) ∧ (IsNormalisingFactor (qv v.1) b0 n 1 ℓA ∧ IsNormalisingFactor (qv v.1) b0 n (-1) ℓB ∧
        ∀ a, ∃ fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ,
          IsLocalSectionData b0 m σ0 ℒ c (φ.z v) ℓA ℓB p (rt a W0) fA fB ‖a.val.det‖ (a = 1) ∧
          (a = 1 → SphSec (M v) b0 1 fA ∧ SphSec (M v) b0 (-1) fB)) ∧
        (φ.fam v).IsSat χ ∧ (∀ i, ‖χ i‖ = 1) ∧
        ℓA = fun s => (iSym ((φ.fam v).y χ fun i => φ.z v i + s) (qv v.1 : ℂ)⁻¹)⁻¹) := fun v => by
    obtain ⟨Λ, hΛ⟩ := ((I.2.2.2.2.2 v).2 (φ.fam v)).1
    obtain ⟨cn, cd, g1, g2⟩ := H v _ Λ hΛ
    by_cases hv : v ∈ T
    · by_cases e : v = v2
      · subst e
        obtain ⟨p, p1, p2, p3⟩ := v2_pack I hb L hTG hΛ g1 (φ.bd v) (hD v) h1 v2g hχ2 (g2 v2S v2g χ2 hχ2) v2n
        refine ⟨p, 1, 1, 0, 0, ⟨p1, p2, fun h => (h hv).elim⟩, fun _ => ⟨rfl, rfl, fun ξ hξ => ?_⟩,
          fun h => (h hv).elim⟩
        obtain ⟨fA, fB, a, b, d⟩ := p3 ξ hξ
        exact ⟨fA, fB, a, b, fun _ => d⟩
      · obtain ⟨p, p1, p2, p3⟩ := flat_pack I hb L hTG hΛ g1 (φ.bd v) (hD v) h0
        refine ⟨p, 1, 1, 0, 0, ⟨p1, p2, fun h => (h hv).elim⟩, fun _ => ⟨rfl, rfl, fun ξ hξ => ?_⟩,
          fun h => (h hv).elim⟩
        obtain ⟨fA, fB, a, b⟩ := p3 ξ hξ
        exact ⟨fA, fB, a, b, fun h => (e h).elim⟩
    · obtain ⟨W0, ℓA, ℓB, ⟨χ, a0⟩, a1, a2, a3, a4, a5⟩ := good_pack' I L ha hΛ (hT v hv).2.2 g1
        (g2 (hT v hv).2.1 (hT v hv).2.2) (φ.bd v) (φ.lang v)
      exact ⟨1, ℓA, ℓB, W0, χ, ⟨⟨1, 0, by simp⟩, one_ne_zero, fun _ => rfl⟩, fun h => (hv h).elim,
        fun _ => ⟨⟨a1, a2, a3, a4⟩, a5, a0⟩⟩
  choose p ℓA ℓB W0 χ hp hb hg using loc
  have sec : ∀ ξ ∈ XX φ ψ T W0, ∃ (fA fB : LocalSectionFamilies M) (T' : Finset (Pf F S0)) (A : Pf F S0 → ℝ),
      T ⊆ T' ∧ (∀ v, 0 < A v) ∧
      (∀ v, HolSec (M v) (φ.P ψ v) b0 1 (fA v) ∧ HolSec (M v) (dualP (φ.P ψ v)) b0 (-1) (fB v)) ∧
      (∀ v ∉ T', A v = 1 ∧ OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 1 (fA v) ∧ SphSec (M v) b0 (-1) (fB v)) ∧
      (∀ v (s : ℂ), b0 + 1 < s.re → fA v s 1 = (p v s * (A v : ℂ) ^ s) • ξ v) ∧
      (∀ (s : ℂ) x, b0 + 1 < -s.re → fB v2 s x ≠ 0 →
        ∃ a b β, (M v2).pr x = mS a * nS b * wSp n _ * nS β) ∧
      (∀ v, ZId (𝔣 := φ.fam v) b0 m σ0 ℒ c (φ.z v) (ℓA v) (ℓB v) (fA v) (fB v) (v ∉ T')) ∧
      ∀ v ∈ T, LDiv (𝔣 := φ.fam v) b0 m σ0 ℒ (φ.z v) (p v) (fA v) s0 := by
    rintro ξ ⟨h1, a, h2, h3⟩
    let T' := T ∪ (eventually_cofinite.1 h3).toFinset
    have hT' : ∀ v ∉ T', v ∉ T ∧ a v = 1 := fun v hv => by simpa [T'] using hv
    have loc : ∀ v, ∃ (fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ) (A : ℝ) (g : Prop),
        IsLocalSectionData b0 m σ0 ℒ c (φ.z v) (ℓA v) (ℓB v) (p v) (ξ v) fA fB A g ∧
        (v ∉ T' → g ∧ A = 1 ∧ SphSec (M v) b0 1 fA ∧ SphSec (M v) b0 (-1) fB) ∧
        (v ∈ T → LDiv b0 m σ0 ℒ (φ.z v) (p v) fA s0 ∧
          (v = v2 → ∀ s x, fB s x ≠ 0 → ∃ a b β, (M v).pr x = mS a * nS b * wSp n _ * nS β)) := fun v => by
      by_cases hv : v ∈ T
      · obtain ⟨fA, fB, e1, e2⟩ := (hb v hv).2.2 _ (h1 v hv)
        exact ⟨fA, fB, 1, False, e1, fun h => ((hT' v h).1 hv).elim, fun _ => e2⟩
      · obtain ⟨fA, fB, e1, e2⟩ := (hg v hv).2.1.2.2 (a v)
        exact ⟨fA, fB, _, _, h2 v hv ▸ e1, fun h => ⟨(hT' v h).2, by simp [(hT' v h).2], e2 (hT' v h).2⟩,
          fun h => (hv h).elim⟩
    choose fA fB A g e1 e2 e3 using loc
    refine ⟨fA, fB, T', A, Finset.subset_union_left, fun v => (e1 v).1, fun v => ⟨(e1 v).2.1, (e1 v).2.2.1⟩,
      fun v h => ⟨(e2 v h).2.1, (hT v (hT' v h).1).2.2.1, (e2 v h).2.2⟩, fun v => (e1 v).2.2.2.1,
      fun s x _ => (e3 v2 (Finset.mem_insert_self _ _)).2 rfl s x, fun v σ 𝒲 t1 t2 W hW Φ => ?_,
      fun v hv => (e3 v hv).1⟩
    obtain ⟨R, r1, r2, r3⟩ := (e1 v).2.2.2.2 σ 𝒲 t1 t2 W hW Φ
    exact ⟨R, r1, fun h => r2 (e2 v h).1, r3⟩
  let pk : LocalPack ψ m σ0 ℒ φ M := ⟨T, v2, ℓA, ℓB,
    symFac (n := n) (fun v h => (hb v h).1) fun v h => (hg v h).2.1.1,
    symFac (n := n) (fun v h => (hb v h).2.1) fun v h => (hg v h).2.1.2.1, p, hp, c, hc, XX φ ψ T W0,
    span_pureTensors_eq_finitePart φ T W0 fun v h => (hg v h).1, fun ξ hξ => by
      obtain ⟨fA, fB, T', A, a1, a2, a3, a4, a5, a6, a7, -⟩ := sec ξ hξ
      exact ⟨fA, fB, T', A, a1, a2, a3, a4, a5, a6, fun σ 𝒲 a b v => a7 v σ 𝒲 a b⟩⟩
  refine ⟨pk, ⟨χ, fun v hv => ⟨(hT v hv).2.2, (hg v hv).2.2⟩⟩, fun ξ hξ => ?_⟩
  obtain ⟨fA, fB, T', A, a1, a2, a3, a4, a5, a6, a7, a8⟩ := sec ξ hξ
  obtain ⟨d, hd⟩ := exists_data_of_localPack (pk := pk) a1 a2 a3 a4 a5 a6 a7
  refine ⟨d, fun σ 𝒲 t1 t2 v hv W hW Φ R hR e => a8 v hv σ 𝒲 t1 t2 W hW Φ R hR fun s hs => ?_⟩
  rw [← e s hs, hd, show pk.ℓA v = 1 from (hb v hv).1, Pi.one_apply, one_mul]
end TemperedForms
end
end
section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
theorem lemma58 : TemperedFamilyLargeKappa := lemma58_of stA
theorem lemma57 : TwistFamilyNonempty := lemma57_of lemma58
theorem lemma57_4 : TwistFamilyNonemptyNoEisenstein := fun n d n0 hn => by
  obtain ⟨κ1, h⟩ := lemma57 n d n0 hn
  exact ⟨κ1, fun κ hκ F _ _ _ S0 hd h0 ψ m σ0 ℒ M a e i b g => h κ hκ F S0 hd h0 ψ m σ0 ℒ M
    ⟨a, e, inputsLoc_of tSec tMat t5Base t5ExpGL t5ExpG generic_irreducibility_induced t5Rank1 t5Fact whittakerOfRankOneFactorization_holds t5Inv gindikinKarpelevich_of_rankOne
      ψ m σ0 ℒ M hn a.heis i, b⟩ g⟩
theorem lemma58_4 : TemperedFamilyLargeKappaIsobaric := fun n d n0 hn => by
  obtain ⟨κ1, h⟩ := lemma58 n d n0 hn
  refine ⟨κ1, fun κ hκ F _ _ _ S0 hd h0 ψ m σ0 ℒ M φ C l ε β ρ z s0 a e i b I hS g hT hz hc hD hN s1 s2
    s3 => ?_⟩
  have P : TransferHypotheses₂ ψ m σ0 ℒ M := ⟨a, e, inputsLoc_of tSec tMat t5Base t5ExpGL t5ExpG generic_irreducibility_induced t5Rank1
    t5Fact whittakerOfRankOneFactorization_holds t5Inv gindikinKarpelevich_of_rankOne ψ m σ0 ℒ M hn a.heis i, b⟩
  have L := i.2.2.2.2.2
  exact h κ hκ F S0 hd h0 ψ m σ0 ℒ M φ s0 P
    (gammaProportionalityTier_of tSec tMat localZetaObligation_holds t24 tCount tDense whittakerBounded_holds localL1Norm_holds tLine parameterDensityObligation_holds tCov globalSectionObligation_holds tConvR tNonvan unfoldingObligation_holds tII
      t32 tEq F S0 n κ ψ m σ0 ℒ M C l ε hn P I) g
    (fun σ 𝒲 h1 h2 v => t5ExpG F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) (L v).1 (L v).2.1
      (t5Base F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) (L v).1 (a.heis M v)).2.2.1 _ 0 (hT σ 𝒲 h1 h2 v))
    hD hN s1 s2 fun h => ⟨s3 h, hS β ρ z hz hc⟩
end TemperedForms
end
