import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologyOccurrence.TorsionFreeLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologyOccurrence.AlgebraicRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.GlobalToLocal
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter ArtinSoluble ArtinSoluble.Z Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FormCohomologyOccurrence
open ArtinGalois.ZCoh ArtinGalois.GLnCohomologyOccurrence

theorem roots_inj {a b : Multiset ℂ} (h : ofRoots a = ofRoots b) (n : a.card = b.card) : a = b := by
  have key : ∀ (a : Multiset ℂ) (t : ℂ), t ≠ 0 →
      (a.map fun x => Polynomial.X - Polynomial.C x).prod.eval t = t ^ a.card * (ofRoots a).eval t⁻¹ := fun a t ht => by
    induction a using Multiset.induction with
    | empty => simp [ofRoots]
    | cons x a ih =>
      simp only [ofRoots, Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul] at ih ⊢
      simp [ih]; field_simp; ring
  rw [← Polynomial.roots_multiset_prod_X_sub_C a, ← Polynomial.roots_multiset_prod_X_sub_C b]
  exact congrArg _ (Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
    fun t ht => (key a t ht).trans (by rw [key b t ht, h, n])))

theorem level_ex (L : NumberFieldOddRank) (f : RamanujanSelberg.Form L.K) (hn : f.n = L.N) (S : Set (RamanujanSelberg.Pl L.K)) (w₀ : RamanujanSelberg.Pl L.K) (hS : S.Finite)
    (hw₀ : w₀ ∈ S) (hsat : ∀ w ∉ S, ∃ a, RamanujanSelberg.Sat w f.φ a)
    (hJ : ∀ w : RamanujanSelberg.Pl L.K, ∃ J : Subgroup (GL (Fin f.n) (w.adicCompletion L.K)),
      IsOpen (J : Set (GL (Fin f.n) (w.adicCompletion L.K))) ∧ J ≤ RamanujanSelberg.KO w f.n ∧
      ∀ k ∈ J, ∀ h, f.φ (h * RamanujanSelberg.finitePlaceEmbedding w k) = f.φ h)
    (hs : ArtinGalois.Aut.Sph f.φ) (hloc : ∀ w, ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n, ArtinGalois.Aut.Loc w f.φ σ) :
    ∃ (U : Subgroup (FiniteAdelicGL₁₂ L)) (Uw : ∀ w, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))), Lev L U Uw S ∧
      (∀ w, Uw w ≤ RamanujanSelberg.KO w L.N) ∧ (∀ k ∈ Uw w₀, IsOfFinOrder k → k = 1) ∧
      (∀ h g : RamanujanSelberg.G L.K L.N, fin L.K L.N h ∈ U →
        GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing L.K) (FiniteAdeleRing (𝓞 L.K) L.K)) h = 1 →
        (hn ▸ f.φ) (g * h) = (hn ▸ f.φ) g) ∧
      ∃ d, d ≠ 0 ∧ DimFix L Uw (hn ▸ f.φ) d := by
  obtain ⟨n, pos, φ, cusp⟩ := f
  dsimp only at hn hsat hJ hs hloc
  subst hn
  choose J hJo hJle hJf using hJ
  choose σ hσ using hloc
  obtain ⟨P, hPo, hP⟩ := exists_open_torsionFree_subgroup w₀ L.N
  let Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K)) :=
    Function.update (fun w => if w ∈ S then J w else RamanujanSelberg.KO w L.N) w₀ (J w₀ ⊓ P)
  have h0 : Uw w₀ = J w₀ ⊓ P := Function.update_self ..
  have hoff : ∀ w ∉ S, Uw w = RamanujanSelberg.KO w L.N := fun w hw =>
    (Function.update_of_ne (fun e : w = w₀ => hw (e ▸ hw₀)) _ _).trans (if_neg hw)
  have hall : ∀ w, IsOpen (Uw w : Set (GL (Fin L.N) (w.adicCompletion L.K))) ∧ Uw w ≤ RamanujanSelberg.KO w L.N ∧
      ∀ k ∈ Uw w, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding w k) = φ g := fun w => by
    by_cases hw : w ∈ S
    · by_cases e : w = w₀
      · subst e
        rw [h0]
        exact ⟨(hJo w).inter hPo, inf_le_left.trans (hJle w), fun k hk => hJf w k hk.1⟩
      · have : Uw w = J w := (Function.update_of_ne e _ _).trans (if_pos hw)
        rw [this]
        exact ⟨hJo w, hJle w, hJf w⟩
    · rw [hoff w hw]
      refine ⟨?_, le_rfl, ?_⟩
      · rw [(RamanujanSelberg.hkL L.K L.N w).1]
        simpa only [SymplecticTransfer.principalCongruenceSubgroupGL_zero] using SymplecticTransfer.principalCongruenceSubgroupGL_open (v := w) (ι := Fin L.N) 0
      · obtain ⟨a, ha⟩ := hsat w hw
        exact ha.2.1
  have hev : ∀ᶠ w in cofinite, Uw w = RamanujanSelberg.KO w L.N :=
    Filter.eventually_cofinite.2 (hS.subset fun w hw => by
      by_contra c
      exact hw (hoff w c))
  refine ⟨localSubgroupProduct Uw, Uw, ⟨⟨fun g => mem_localSubgroupProduct, hev⟩, hS, hoff, fun w => isOpen_isCompact_of_le_maximalCompact w _ (hall w).1 (hall w).2.1, w₀, ?_⟩,
    fun w => (hall w).2.1, ?_, ?_, ?_⟩
  · intro k hk m hm hkm
    rw [h0] at hk
    exact hP k hk.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hkm⟩)
  · intro k hk
    rw [h0] at hk
    exact hP k hk.2
  · intro h g hu h1
    refine adelicGL_right_invariant_of_locally_invariant φ cusp.cont Uw hev (fun w => (hall w).2.2) _ (mem_localSubgroupProduct.1 hu) h g fun a b => ⟨?_, rfl⟩
    exact (congrArg (fun x : GL (Fin L.N) (InfiniteAdeleRing L.K) => x.val a b) h1).trans (Matrix.one_apply)
  · have hψ : φ ∈ ArtinGalois.Aut.SatakeSpan φ := Submodule.subset_span ⟨hs, cusp, Filter.Eventually.of_forall fun u a h => h⟩
    have hne : ∀ w, Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (σ w) (Uw w)) ≠ 0 := fun w => by
      have := ArtinGaloisProofs.FlathLocalFixedLines.fd_fix (σ w) (Uw w) (hall w).1
      rw [Ne, Submodule.finrank_eq_zero]
      exact ArtinGaloisProofs.NonzeroLocalFixedVectors.main pos φ cusp hs w (σ w) (hσ w) (Uw w) (hall w).1 hψ cusp.ne (hall w).2.2
    exact ⟨_, finprod_induction (fun x : ℕ => x ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) hne, σ, hσ, rfl⟩

theorem inf_cast {K : Type} [Field K] [NumberField K] (f : RamanujanSelberg.Form K) {N : ℕ} (hn : f.n = N) (s : K →+* ℂ)
    {l l' : Multiset ℂ} (h : RamanujanSelberg.HasInfinitesimalCharacter s f.φ l') (e : l = l') : RamanujanSelberg.HasInfinitesimalCharacter s f.φ l := e ▸ h

theorem sat_card {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {w : RamanujanSelberg.Pl K} {a : Multiset ℂ}
    (h : RamanujanSelberg.Sat w φ a) : a.card = n := h.1

end ArtinGaloisProofs.FormCohomologyOccurrence

open ArtinGalois.ZCoh ArtinGalois.GLnCohomologyOccurrence ArtinGaloisProofs.FormCohomologyOccurrence in
theorem ArtinGalois.GLnCohomologyOccurrence.occurrenceIntegralLevelOfSomeDegree_holds : ArtinGalois.GLnCohomologyOccurrence.OccurrenceIntegralLevelOfSomeDegree := by
  unfold ArtinGalois.GLnCohomologyOccurrence.OccurrenceIntegralLevelOfSomeDegree
  intro hO hP hF hU hT
  unfold ArtinGalois.GLnCohomologyOccurrence.OccurrenceIntegralLevel
  intro π hπ S w₀ A hS hw₀ hA
  unfold ArtinGalois.GLnCohomologyOccurrence.TotallyComplexOfForm at hT
  unfold ArtinGalois.GLnCohomologyOccurrence.FormVecS at hF
  unfold ArtinGalois.GLnCohomologyOccurrence.UnrSat at hU
  obtain ⟨g, hn, hsame, hsph, hRA, hInf, hSat, hJ, hloc⟩ := hF π hπ
  have : IsTotallyComplex π.K := hT π hπ
  have : IsTotallyComplex (kn π).K := hT π hπ
  have hsat : ∀ w ∉ S, ∃ a, RamanujanSelberg.Sat w g.φ a ∧ A w = shift (kn π) w π.x a := fun w hw => by
    obtain ⟨hc, he, v, rfl, hv⟩ := hA w hw
    obtain ⟨a, ha⟩ := hSat v hv
    refine ⟨a, ha, roots_inj (he.symm.trans (hU π g v a hπ hn hsame ha).2) ?_⟩
    rw [hc]
    simp [shift, sat_card ha, hn]
  obtain ⟨U, Uw, hL, hle, htf, hfix, d, hd, hD⟩ :=
    level_ex (kn π) g hn S w₀ hS hw₀ (fun w hw => (hsat w hw).imp fun a h => h.1) hJ hsph hloc
  obtain ⟨V, _, _, σ, hσ⟩ := rep_ex π
  refine ⟨U, Uw, hL, hle, htf, V, _, _, σ, hσ, ?_⟩
  have hwt : WtIs (kn π) g π.x (wtOf π) := fun s => inf_cast g hn s (hInf s) (wt_is π s)
  obtain ⟨i, hi⟩ := hO (kn π) (wtOf π) σ hσ U Uw S g π.x A hn hL hsph hwt hsat hfix
  have h := (hP (kn π) (wtOf π) σ hσ U Uw S g π.x A hn hL hsph hRA hsat ⟨i, hi⟩).2.1 d hD
  intro hb
  rw [hb, finrank_bot] at h
  exact hd h.symm
