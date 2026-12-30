import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.NewtonIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.FrobeniusDensity
section
open scoped NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cg
open UnitarySimilitudeShimura.FromSplitPrimes
variable {k : Fld} [NumberField k]

lemma splitE_ne [IsCMField k] {E₀ : Fld} {w : Pl k} (h : SplitE E₀ w) : conjPlace k w ≠ w := by
  obtain ⟨x, hx, -, hx'⟩ := h
  intro e; rw [e] at hx'; exact hx' hx

lemma nat_over {w : Pl k} (v : Over k w) (p : ℕ) : (p : 𝓞 k) ∈ w.asIdeal ↔ (p : Zb) ∈ v.P := by
  rw [v.ov]; exact CharactersWithLocalConditions.nat_mem_under k v.P p

lemma good_of [IsCMField k] {E₀ : Fld} (hB : Base k E₀) (S : Finset (Pl k)) (hS : S.Nonempty)
    (R₀ : Finset (Pl k)) (l : ℕ) [Fact l.Prime] :
    ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (hP : P.IsMaximal), Off B P → Dec P ≤ Gal k →
      (pk k P hP).v ∉ R₀ ∧ SplitE E₀ (k := k) (pk k P hP).v ∧ Far (E := k) S (pk k P hP).v ∧ (l : Zb) ∉ P := by
  obtain ⟨B1, h1⟩ := off_of_finite (k := k) (S := (R₀ : Set (Pl k))) R₀.finite_toSet
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨p₀, hp₀, hps₀⟩ := exists_prime_mem_asIdeal s₀
  refine ⟨B1 ∪ {l, p₀}, fun P hP o dec => ⟨h1 P hP (off_mono Finset.subset_union_left o),
    split_of_dec hB.iq hB.le hP (dec.trans (Gal_anti hB.le)), ⟨s₀, hs₀, fun p hp hpw hps => ?_⟩,
    o l (by simp) (Fact.out)⟩⟩
  have e := prime_uniq hp hp₀ hps hps₀
  subst e
  exact o p (by simp) hp ((natCast_mem_placeBelow_iff hP).1 hpw)

variable [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {S : Finset (Pl k)} {A : UnitaryTraceComparison.Arch N (E := k) B}
  {a : UnitaryBaseChange.HighestWeightDatum A} {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → a.κ → ℂ)} {l : ℕ} [Fact l.Prime]

theorem run (g1 : GaloisRepWeightZeroUnitary) (ub : UnitaryBaseChangeInputs) (uq : HeckePolynomialUniqueness) (cl : CgL) {E₀ : Fld} (ι : Ql l ≃+* ℂ) {M : Subfield ℂ}
    (hB : Base k E₀) (hU : Unr k) (hO : Odd N) (h1 : 1 < N) (hD : DefiniteUnitaryGroup.Datum B N C S) (hπ : UnitaryBaseChange.ConstA a π)
    (hloc : ∀ w ∈ S, ∃ σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ)
    (hin : ∀ w, conjPlace k w = w → ∀ H, DefiniteUnitaryGroup.Hyp B N C w H → DefiniteUnitaryGroup.HasNonzeroFixedVector (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π H)
    (hl : ∀ w : Pl k, (l : 𝓞 k) ∈ w.asIdeal → conjPlace k w ≠ w ∧ w ∉ S) (hM : FiniteDimensional ℚ M)
    (hco : ∀ (w : Pl k) (ψ : DefiniteUnitaryGroup.Spl B N w) H, conjPlace k w ≠ w →
      HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ H → ∀ j, H.coeff j ∈ M)
    (W₀ : Finset (Pl k)) (hW : W₀.card ≤ 1)
    (hW' : ∀ w ∈ W₀, ∃ (ψ : DefiniteUnitaryGroup.Spl B N w) (H : ℂ[X]), HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ H) :
    ∃ (R₀ : Finset (Pl k)) (R : Rep N (Ol l)), Disjoint R₀ W₀ ∧ IsRep (Gal k) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen R) ∧
      IsConjugateSelfDual k R ∧
      (∀ w ∉ R₀, conjPlace k w ≠ w → (l : 𝓞 k) ∉ w.asIdeal →
        ∃ (ψ : DefiniteUnitaryGroup.Spl B N w) (H : ℂ[X]), HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ H) ∧
      ∀ (w : Pl k) (v : Over k w) (ψ : DefiniteUnitaryGroup.Spl B N w) (H : ℂ[X]), w ∉ R₀ → SplitE E₀ w → Far S w →
        HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ H → (l : Zb) ∉ v.P → HasFrobeniusCharpoly ι k v.P R H := by
  obtain ⟨R₀, α, J, _, b, ρ, hdis, hc, hπH, hρ⟩ := cl k B N C S A a π l ι hU hO h1 hD hπ hloc hin hl W₀ hW hW'
  have hN : 0 < N := by omega
  have hr : ∀ m j, ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ IsConjugateSelfDual k r ∧
      ∀ (w : Pl k) (v : Over k w) (ψ : DefiniteUnitaryGroup.Spl B N w) (H : ℂ[X]), SplitE E₀ w → Far S w →
        HasHeckePolynomialAt C (tr1 _) (ρ m j) ψ H →
        ((l : Zb) ∉ v.P → HasFrobeniusCharpoly ι k v.P r H) ∧ ((l : Zb) ∈ v.P → CrisBox (N - 1) k v.P r) := fun m j => by
    obtain ⟨c1, c2, c3, -⟩ := hρ m j
    obtain ⟨mo, ge⟩ := ub.mult k B N C S A hU hO h1 hD (ρ m j) c1 c2 c3
    exact g1 k E₀ B N C S (ρ m j) l ι hB hU hO h1 hD c1 mo ge
  choose r hr using hr
  let Good : Pl k → Ideal Zb → Prop := fun w P => w ∉ R₀ ∧ SplitE E₀ w ∧ Far S w ∧ (l : Zb) ∉ P
  have hlw : ∀ (w : Pl k) (v : Over k w), (l : Zb) ∉ v.P → (l : 𝓞 k) ∉ w.asIdeal :=
    fun w v h h' => h ((nat_over v l).1 h')
  have hf : ∀ m j (w : Pl k) (v : Over k w), Good w v.P →
      HasFrobeniusCharpoly ι k v.P (r m j) (hpoly N (qw w) fun i => ι (b m j (w, i))) := by
    rintro m j w v ⟨x1, x2, x3, x4⟩
    obtain ⟨ψ, hψ⟩ := (hρ m j).2.2.2 w x1 (splitE_ne x2) (hlw w v x4)
    exact ((hr m j).2.2.2 w v ψ _ x2 x3 hψ).1 x4
  have hd : (Gal k : Set G) ⊆ closure {g | ∃ (w : Pl k) (v : Over k w) (φ : G), Good w v.P ∧
      IsFrob k v.P φ ∧ g = φ⁻¹} := by
    obtain ⟨B', hB'⟩ := good_of hB S hD.ne R₀ l
    refine (dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) B').trans (closure_mono ?_)
    rintro g ⟨P, hP, o, dec, φ, hφ, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, φ, hB' P hP o dec, hφ, rfl⟩
  obtain ⟨E', fE, hE'⟩ := fin_E ι M hM
  have hE : ∀ (w : Pl k) (v : Over k w), Good w v.P → ((α (w, 1) : Ol l) : Ql l) ∈ E' := by
    rintro w v ⟨x1, x2, -, x4⟩
    obtain ⟨ψ, hψ⟩ := hπH w x1 (splitE_ne x2) (hlw w v x4)
    have := hco w ψ _ (splitE_ne x2) hψ (N - 1)
    rw [hpoly_coeff N _ _ (n := 1) (by omega)] at this
    refine hE' _ ?_
    simpa using neg_mem this
  obtain ⟨R, hR, hss, pq, hFR⟩ := lim_app ι hN Good α J b r hd (fun m j => (hr m j).1) hf hc E' fE hE
  refine ⟨R₀, R, hdis, hR, hss,
    isConjugateSelfDual_of_trace hR hss (trace_conjugateSelfDual_of_limit α b r R (fun m j => ⟨(hr m j).1, (hr m j).2.2.1⟩) pq),
    fun w hw hcw hl' => (hπH w hw hcw hl').imp fun ψ h => ⟨_, h⟩, fun w v ψ H hw hs hfa hH hlv => ?_⟩
  obtain ⟨ψ', hψ'⟩ := hπH w hw (splitE_ne hs) (hlw w v hlv)
  rw [uq k B N C S A a π hU hO h1 hD hπ w ψ ψ' H _ (splitE_ne hs) hH hψ']
  exact hFR w v ⟨hw, hs, hfa, hlv⟩
end UnitarySimilitudeShimura.Cg
end
end
section
open scoped NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
open UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg

theorem stCong' (g1 : GaloisRepWeightZeroUnitary) (ub : UnitaryBaseChangeInputs) (uq : HeckePolynomialUniqueness) (cl : CgL) : StCong := by
  intro k E₀ _ _ B _ _ _ _ _ N C S A a π l _ ι M hB hU hO h1 hD hπ hloc hin hl hM hco
  obtain ⟨R₀, R, -, hR, hss, hcsd, hsph, hFR⟩ :=
    run g1 ub uq cl ι hB hU hO h1 hD hπ hloc hin hl hM hco ∅ (by simp) (by simp)
  refine ⟨R, hR, hss, hcsd, fun w v ψ H hs hfa hH hlv => ?_⟩
  by_cases hw : w ∈ R₀
  swap
  · exact hFR w v ψ H hw hs hfa hH hlv
  obtain ⟨R₁, R', hdis, hR', hss', -, -, hFR'⟩ :=
    run g1 ub uq cl ι hB hU hO h1 hD hπ hloc hin hl hM hco {w} (by simp)
      (by simpa using ⟨ψ, H, hH⟩)
  have hw1 : w ∉ R₁ := Finset.disjoint_singleton_right.1 hdis
  have F' := hFR' w v ψ H hw1 hs hfa hH hlv
  obtain ⟨B', hB'⟩ := good_of hB S hD.ne (R₀ ∪ R₁) l
  have tr : ∀ g ∈ Gal k, (gen R g).val.trace = (gen R' g).val.trace := fun g hg =>
    tr_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) hR hR' B' (fun P hP o dec φ hφ => by
      obtain ⟨x1, x2, x3, x4⟩ := hB' P hP o dec
      have n0 : (pk k P hP).v ∉ R₀ := fun h => x1 (Finset.mem_union_left _ h)
      have n1 : (pk k P hP).v ∉ R₁ := fun h => x1 (Finset.mem_union_right _ h)
      obtain ⟨ψ'', H'', hH''⟩ := hsph _ n0 (splitE_ne x2) fun h => x4 ((natCast_mem_placeBelow_iff hP).1 h)
      let v'' : Over k (pk k P hP).v := ⟨P, hP, rfl⟩
      have a1 := (hFR _ v'' ψ'' H'' n0 x2 x3 hH'' x4).2 φ hφ
      have a2 := (hFR' _ v'' ψ'' H'' n1 x2 x3 hH'' x4).2 φ hφ
      exact Polynomial.map_injective _ ι.toRingHom.injective (a1.trans a2.symm)) hg
  obtain ⟨X, hX⟩ := iso_tr hR.1 hR'.1 hss hss' tr
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have e := hX g hg.2
    have h1' : gen R' g = 1 := by rw [gen, F'.1 g hg, map_one]
    rw [h1'] at e
    have e2 : gen R g = 1 := by
      calc gen R g = X⁻¹ * (X * gen R g * X⁻¹) * X := by group
        _ = 1 := by rw [← e]; group
    exact UnitarySimilitudeShimura.FromSplitPrimes.gen_inj (by rw [← gen, e2, map_one])
  · rw [← F'.2 φ hφ, hX φ⁻¹ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj]
end UnitarySimilitudeShimura
end
end
