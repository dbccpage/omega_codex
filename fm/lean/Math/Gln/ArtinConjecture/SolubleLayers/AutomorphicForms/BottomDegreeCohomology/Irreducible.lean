import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.BottomDegreeCohomology.LocalLine
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.BottomDegreeCohomology.Kunneth
import Gln.ArtinConjecture.GaloisFields.RealGroups.LocalParameters.ArchimedeanPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.CochainParameters
open scoped NumberField Matrix Topology Classical Kronecker InnerProductSpace Matrix.Norms.Operator
open ContinuousLinearMap (adjoint)
open NumberField LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.FlathDecompositionLemmas ArtinGalois.ArchimedeanStandardDatum
namespace ArtinSoluble.X.F3
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : UnitaryBaseChange.Sym G A ι κ} {w : S.CoefficientSystem δ} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)}

theorem irreducible_range_of_equivariant {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ Gf V} (h : SymplecticTransfer.Irred τ) (f : V →ₗ[ℂ] M.Y) (ne : f ≠ 0)
    (e : ∀ x v, f (τ x v) = M.π x (f v)) : IsIrreducibleSubrepresentation M f.range := by
  refine ⟨mt LinearMap.range_eq_bot.1 ne, by rintro x _ ⟨v, rfl⟩; exact ⟨_, e x v⟩, fun N le st => ?_⟩
  refine (h.2 (N.comap f) fun x v hv => by rw [Submodule.mem_comap, e]; exact st x _ hv).imp ?_ ?_ <;>
    (intro e; rw [← Submodule.map_comap_eq_self le, e]; simp)

theorem irr_of_line (h : AutomorphicCohomology.Harm w g M i) (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) {X} (o : IsArchComponent g X Z)
    (hy : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) {b : ℕ}
    (l : ∃ x₀ : Finset ι × δ → X.E, x₀ ≠ 0 ∧ ∀ x, (x ∈ w.RelativeLieCochains (ur X) ∧ ∀ p, p.1.card ≠ b → x p = 0) ↔ ∃ t : ℂ, x = t • x₀) :
    ∃ N, IsIrreducibleSubrepresentation M N ∧ ∀ y, y ∈ N ↔ (∀ p, i y p ∈ Z) ∧ ∀ p, p.1.card ≠ b → i y p = 0 := by
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  obtain ⟨x, x0, l⟩ := l
  obtain ⟨hc, hd⟩ := (l x).2 ⟨1, (one_smul _ _).symm⟩
  obtain ⟨f, hf⟩ : ∃ f : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2 →ₗ[ℂ] M.Y, ∀ T p, i (f T) p = lf hZ T (x p) := by
    choose f hf using fun T => (h.closed Z hZ hy _ (lf_comp_mem_chevalleyEilenbergAlgebra hZ T hc) fun p => ⟨lift_apply_mem hZ T _, (lift_eventually_fixed hZ T).mono fun _ e => e _⟩).1
    exact ⟨⟨⟨f, fun a b => h.inj (by rw [map_add, hf, hf, hf]; rfl)⟩, fun c a => h.inj (by simp only [map_smul, hf]; rfl)⟩, fun T => congrFun (hf T)⟩
  refine ⟨_, irreducible_range_of_equivariant P.irr f ?_ fun a T => h.inj (funext fun p => by rw [h.eqv, hf, hf]; rfl), fun y => ⟨?_, fun ⟨a, d⟩ => ?_⟩⟩
  · rintro rfl
    have := P.irr.1
    obtain ⟨T, T0⟩ := exists_ne (0 : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2)
    exact x0 (funext fun p => eq_zero_of_lf_eq_zero hZ P T0 (by rw [← hf]; simp))
  · rintro ⟨T, rfl⟩
    exact ⟨fun p => hf T p ▸ lift_apply_mem hZ T _, fun p hp => (hf T p).trans ((congrArg _ (hd p hp)).trans (map_zero _))⟩
  obtain ⟨m, e, he⟩ := expand hZ P lg (i y) a (AutomorphicCohomology.HarmonicModuleWeights.mem_smooth_of_harmonic h y)
  choose t ht using fun k => (l _).1 ⟨adj_co hZ (e k) (AutomorphicCohomology.HarmonicModuleWeights.co_of h y), fun p hp => (congrArg _ (d p hp)).trans (map_zero _)⟩
  refine ⟨∑ k, t k • e k, h.inj (funext fun p => ?_)⟩
  rw [← he p, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, hf, ← map_smul]
  exact congrArg _ (congrFun (ht k) p).symm
end

attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (AutomorphicCohomology.GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

set_option maxHeartbeats 800000 in
theorem bot_irr (u : GeneralLinearDatum₂ l) {Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))} (hw : Pi.Wt l.a) {Zs} (cor : u.d.cor Zs (Pi.twAbs ((l.ex : ℂ) / 2))) :
    ∃ N, IsIrreducibleSubrepresentation u.M N ∧ ∀ y, y ∈ N ↔ (∀ p, u.i y p ∈ Zs) ∧ ∀ p, p.1.card ≠ AutomorphicCohomology.cohomologyBottomDegree E (n + 1) → u.i y p = 0 := by
  have hZ := (u.spectralCorrespondence₂.irr _ _ cor).1
  obtain ⟨X, o⟩ := FlathDecompositionLemmas.exX u.d.g u.groupStructure₃ hZ
  obtain ⟨Z, y, c, y0, hy⟩ := ArtinGaloisProofs.ArchimedeanPlaceParameters.arch AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds u hw
  obtain rfl := c.2.trans cor.2.symm
  rw [show AutomorphicCohomology.cohomologyBottomDegree E (n + 1) = Fintype.card (A0 E n).I * ((n + 1) * (n + 1 - 1) / 2) from congrArg (· * _) (Fintype.card_congr (Equiv.refl _))]
  refine irr_of_line u.harm u.groupStructure₃ hZ o ⟨y, y0, hy⟩ (bot_prod u.c X _ fun i => ?_)
  obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := u.spectralCorrespondence₂.occ _ _ cor X o i
  obtain ⟨-, -, bd⟩ := u.spectralCorrespondence₂.inf _ _ cor X o i Y oY u₀ u0 φ hφ
  obtain ⟨v1, v2⟩ := ArtinGaloisProofs.HarmonicModuleWeight.vals u cor y0 hy o i oY u0 hφ
  obtain ⟨-, h2⟩ := AutomorphicCohomology.purN_proof (n + 1) Y u₀ φ _ _ (l.ex / 2) u0 (l.anti _) (l.anti _) hφ bd v1 v2 n.succ_pos
  exact ⟨Y, oY, fun z hz p hp => ((ArtinGaloisProofs.HarmonicModuleWeight.place AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds u i u0 hφ bd v1 v2).2.2 z hz p hp).1,
    bot_loc (d := dN l i) (d' := dN' l i) (c := u.c i) (s := l.ex) (l.hw i) (l.hw' i) (u.cW i) u0 (h2 ▸ hφ)⟩

end ArtinSoluble.X.F3
