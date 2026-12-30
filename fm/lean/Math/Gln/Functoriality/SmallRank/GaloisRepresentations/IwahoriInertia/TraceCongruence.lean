import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.CongruenceLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.DegreeOnePlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField Filter Topology
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.LocalGlobalInterpolation
variable {l : ℕ} [Fact l.Prime]

theorem dvd_of_norm {z : Ql l} (h : ‖z‖ ≤ ‖(l : Ql l)‖) : ∃ x : Ol l, z = (l : Ql l) * x := by
  have hl : (l : Ql l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine ⟨⟨z / l, mem_padicClosureIntegers_iff_norm_le_one₂.2 ?_⟩, ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  · show z = (l : Ql l) * (z / l)
    field_simp

theorem dens {F : Fld} [NumberField F] [IsCMField F] (S : Finset (Pl F)) :
    (Gal F : Set G) ⊆ closure {g | ∃ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w) (φ : G), (w ∉ S ∧ cP (E := F) w ≠ w) ∧
      IsFrob F v.P φ ∧ g = φ⁻¹} := by
  obtain ⟨B', hB'⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := F) S.finite_toSet
  refine (UnitarySimilitudeShimura.Cg.dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) B').trans (closure_mono ?_)
  rintro g ⟨P, hP, o, dec, φ, hφ, rfl⟩
  exact ⟨_, ⟨P, hP, rfl⟩, φ, ⟨fun h => hB' P hP o (Finset.mem_coe.2 h), UnitaryTraceFormula.GaloisLimitDegreeOne.not_inert hP dec _ rfl⟩, hφ, rfl⟩

theorem lim {F : Fld} [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) {Pi : Cusp F (Fin 4)} {r : Rep 4 (Ol l)}
    (hA : IsAttachedGaloisRep ι Pi r) {S : Finset (Pl F)} (hS1 : UnitaryTraceFormula.ovP F l ⊆ S) (hS2 : ∀ v ∉ S, (Pi.loc v).Sph)
    {J : Type} [Fintype J] {Pi' : J → Cusp F (Fin 4)} {r' : J → Rep 4 (Ol l)} (hA' : ∀ j, IsAttachedGaloisRep ι (Pi' j) (r' j))
    (hS2' : ∀ j, ∀ v ∉ S, ((Pi' j).loc v).Sph) (ζ : J → Ol l) (b : J → UnitaryTraceFormula.Ix 4 S → Ol l) (b₀ : UnitaryTraceFormula.Ix 4 S → Ol l)
    (hb₀ : UnitaryTraceFormula.IsEv ι (fun v => AutomorphicTensorProduct.sat (Pi.loc v)) b₀) (hb : ∀ j, UnitaryTraceFormula.IsEv ι (fun v => AutomorphicTensorProduct.sat ((Pi' j).loc v)) (b j))
    (hQ : ∀ Q : MvPolynomial (Option (UnitaryTraceFormula.Ix 4 S)) (Ol l),
      (∀ j, MvPolynomial.eval (fun o => o.elim (ζ j) (b j)) Q = 0) → (l : Ol l) ∣ MvPolynomial.eval (fun o => o.elim 1 b₀) Q)
    {h : G} (hh : h ∈ Gal F) (c : Fin 4 → Ol l) (e : Fin 4 → ℕ)
    (htr : ∀ j, (r' j h).val.trace = ∑ i, c i * ζ j ^ e i) :
    ‖(((r h).val.trace - ∑ i, c i : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ := by
  set D : Set G := {g | ∃ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w) (φ : G), (w ∉ S ∧ cP (E := F) w ≠ w) ∧
      IsFrob F v.P φ ∧ g = φ⁻¹} with hD
  have hd := dens (F := F) S
  have sub : D ⊆ Gal F := by
    rintro g ⟨w, v, φ, -, hφ, rfl⟩; exact inv_mem hφ.1
  let idx : D → UnitaryTraceFormula.Ix 4 S := fun d =>
    (⟨d.2.choose, d.2.choose_spec.choose_spec.choose_spec.1.1, d.2.choose_spec.choose_spec.choose_spec.1.2⟩, 1)
  have trD : ∀ (R : Rep 4 (Ol l)) (Q : Cusp F (Fin 4)) (β : UnitaryTraceFormula.Ix 4 S → Ol l), IsAttachedGaloisRep ι Q R →
      (∀ v ∉ S, (Q.loc v).Sph) → UnitaryTraceFormula.IsEv ι (fun v => AutomorphicTensorProduct.sat (Q.loc v)) β → ∀ d : D, (R d).val.trace = β (idx d) := by
    intro R Q β hR hsph hβ d
    obtain ⟨v, φ, ⟨hwS, hs⟩, hφ, e⟩ := d.2.choose_spec
    have hF := hR.2.2 _ v (fun h => hwS (hS1 h)) (hsph _ hwS)
    rw [UnitaryTraceFormula.HeckePolynomialLimits.heckePolynomial_eq_extendHeckeSystemByZero ι hβ hwS hs] at hF
    have := UnitarySimilitudeShimura.Cg.frob_tr (by norm_num) hF hφ
    rw [e, this]
    simp only [UnitaryTraceFormula.HeckePolynomialLimits.extendHeckeSystemByZero, dif_pos (show _ ∧ _ ∧ 1 < 4 + 1 from ⟨hwS, hs, by norm_num⟩)]
    rfl
  have tr0 := trD r Pi b₀ hA hS2 hb₀
  have trj := fun j => trD (r' j) (Pi' j) (b j) (hA' j) (hS2' j) (hb j)
  let A : Option D → Ol l := fun o => o.elim 1 fun d => (r d).val.trace
  let B : J → Option D → Ol l := fun j o => o.elim (ζ j) fun d => (r' j d).val.trace
  have hQ' : ∀ Q : MvPolynomial (Option D) (Ol l), (∀ j, MvPolynomial.eval (B j) Q = 0) →
      (l : Ol l) ^ 1 ∣ MvPolynomial.eval A Q := by
    intro Q hz
    have eA : A = (fun o => o.elim 1 b₀) ∘ Option.map idx := funext fun o => by cases o <;> simp [A, tr0]
    have eB : ∀ j, B j = (fun o => o.elim (ζ j) (b j)) ∘ Option.map idx := fun j =>
      funext fun o => by cases o <;> simp [B, trj]
    rw [pow_one, eA, ← MvPolynomial.eval_rename]
    exact hQ _ fun j => by rw [MvPolynomial.eval_rename, ← eB]; exact hz j
  obtain ⟨ε, ε0, hε⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.bound A B 1 hQ'
  have cont : ∀ R : Rep 4 (Ol l), IsRep (Gal F) R →
      ContinuousOn (fun g => (((R g).val.trace : Ol l) : Ql l)) (Gal F) := fun R hR => by
    simp only [← TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr]; exact (continuous_id.matrix_trace).comp_continuousOn hR.2
  have nb : (𝓝[D] h).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd hh)
  have tend : ∀ R : Rep 4 (Ol l), IsRep (Gal F) R → ∀ δ > 0, ∀ᶠ x in 𝓝[D] h,
      ‖(((R x).val.trace : Ol l) : Ql l) - (((R h).val.trace : Ol l) : Ql l)‖ < δ := by
    intro R hR δ hδ
    have t : Tendsto (fun g => (((R g).val.trace : Ol l) : Ql l)) (𝓝[D] h) (𝓝 (((R h).val.trace : Ol l) : Ql l)) :=
      ((cont R hR) h hh).mono sub
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 t δ hδ
  have hl0 : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  obtain ⟨d, ⟨hdD, hd1⟩, hd2⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_all.2 fun j => tend (r' j) (hA' j).1 ε ε0)).and (tend r hA.1 _ hl0)).exists
  let Q : MvPolynomial (Option D) (Ol l) :=
    MvPolynomial.X (some ⟨d, hdD⟩) - ∑ i, MvPolynomial.C (c i) * MvPolynomial.X none ^ e i
  have hB : ∀ j, ‖((MvPolynomial.eval (B j) Q : Ol l) : Ql l)‖ < ε := fun j => by
    have : MvPolynomial.eval (B j) Q = (r' j d).val.trace - (r' j h).val.trace := by
      simp only [Q, B, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Option.elim_some, Option.elim_none, htr j]
    rw [this]; push_cast; exact hd1 j
  have hAQ := hε Q hB
  have eQ : MvPolynomial.eval A Q = (r d).val.trace - ∑ i, c i := by
    simp only [Q, A, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Option.elim_some, Option.elim_none, one_pow, mul_one]
  rw [eQ, pow_one] at hAQ
  have e2 : (((r h).val.trace - ∑ i, c i : Ol l) : Ql l) = ((((r d).val.trace - ∑ i, c i : Ol l) : Ql l)) -
      ((((r d).val.trace : Ol l) : Ql l) - (((r h).val.trace : Ol l) : Ql l)) := by push_cast; ring
  rw [e2]
  exact (norm_sub_le_max_padic₂ _ _).trans (max_le hAQ hd2.le)

end LocalGlobalTorsion.T.LocalGlobalInterpolation
