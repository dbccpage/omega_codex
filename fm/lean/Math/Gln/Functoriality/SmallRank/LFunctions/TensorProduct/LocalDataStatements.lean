import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.EulerProduct
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.LocalGammaFactor
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.LocalAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ConverseTheoremConclusion
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]
def gammaProductOverPairs (X A : Isob k) (v : Pl k) (s : ℂ) : ℂ :=
  (X.map fun π => (A.map fun ρ => gam (localComponentClass π.f v) (localComponentClass ρ.f v) (ψv v) s).prod).prod
theorem loc_lp (I : In) (hC : IrreducibleProductProperties) {X Z A : Isob k} {τ : CF k} {μ : Hecke k} {v : Pl k} (hX : Unit X)
    (hsX : SphI X v) (hE : Exact1 A Z τ v) :
    ((TwistedTensorDatum X Z μ v).map fun a => InverseLocalLPolynomial (ψv v) (localComponentClass τ.f v) a).prod =
      ((twI μ X).map fun π => (A.map fun ρ => InverseLocalLPolynomial (ψv v) (localComponentClass π.f v) (localComponentClass ρ.f v)).prod).prod := loc_lp' I hC hX hsX hE
theorem loc_gam [Fact CharCusp] (I : In) {X Z A : Isob k} {τ : CF k} {μ : Hecke k} {v : Pl k} (hsX : SphI X v)
    {c : ℂ} (hG : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) v χ) fun s => c * isobaricTwistedLocalGamma Z {τ} v χ s) :
    MeromorphicEq (gammaProductOverPairs (twI μ X) A v) fun s => c ^ rank X * ((TwistedTensorDatum X Z μ v).map fun a => gam (localComponentClass τ.f v) a (ψv v) s).prod := loc_gam' I hsX hG
theorem dual_polynomial_prod_eq_of_gamma_eq {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {ι κ : Type*} (s₁ : Multiset ι) (s₂ : Multiset κ)
    (a₁ b₁ : ι → Cl x) (a₂ b₂ : κ → Cl x) (P₁ Pd₁ : ι → ℂ[X]) (e₁ : ι → ℂ → ℂ) (P₂ Pd₂ : κ → ℂ[X]) (e₂ : κ → ℂ → ℂ)
    (h₁ : ∀ i ∈ s₁, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ (a₁ i) (b₁ i) (P₁ i) (Pd₁ i) (e₁ i))
    (h₂ : ∀ j ∈ s₂, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ (a₂ j) (b₂ j) (P₂ j) (Pd₂ j) (e₂ j)) (hP : (s₁.map P₁).prod = (s₂.map P₂).prod)
    {c : ℂ} (hc : c ≠ 0) (hg : MeromorphicEq (fun s => (s₁.map fun i => gam (a₁ i) (b₁ i) ψ s).prod)
      fun s => c * (s₂.map fun j => gam (a₂ j) (b₂ j) ψ s).prod) :
    (s₁.map Pd₁).prod = (s₂.map Pd₂).prod ∧
      ∀ s, (s₁.map fun i => e₁ i s).prod = c * (s₂.map fun j => e₂ j s).prod :=
  dual_polynomial_epsilon_prod_eq G s₁ s₂ a₁ b₁ a₂ b₂ P₁ Pd₁ e₁ P₂ Pd₂ e₂ h₁ h₂ hP hc hg
theorem lPolynomial_and_dual_eq_one {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {a b : Cl x} {P Pd : ℂ[X]} {ε : ℂ → ℂ}
    (h : BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε) (hF : ∀ s, FF (supp a) (supp b) s = 0) : P = 1 ∧ Pd = 1 := lPolynomial_eq_one_of_no_pole G h hF
theorem not_dual_of_no_local_pole (I : In) {π ρ : CF k} {w : Pl k} (hF : ∀ s, FF (supp (localComponentClass π.f w)) (supp (localComponentClass ρ.f w)) s = 0) (t : ℝ) :
    ¬ RankinSelbergTheory.Du π.f ρ.f t ∧ ¬ RankinSelbergTheory.Du π.f.dual ρ.f.dual t := no_du' I hF t
theorem s_mono [Fact CharCusp] (I : In) {X Z : Isob k} (hX0 : X ≠ 0) {N : ℕ} (hr : rank Z < N) {w : Pl k}
    {μ : Chr (ptV k w)} (kμ : Continuous μ) {b : Cl (ptV k w)} (hb : Cu b) (hdb : dm b = N) :
    ∃ (C : ℂ) (F : ℤ), C ≠ 0 ∧ ∀ (A : Isob k) (τ : CF k) (zz c : ℂ), localComponentClass τ.f w = tw (nu _ zz) b →
      (∀ χ : Chr (ptV k w), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) w χ) fun s => c * isobaricTwistedLocalGamma Z {τ} w χ s) →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw μ)) (isobaricSupport A w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw μ)) (isobaricSupport A w) (ψv w)) →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw μ)) (isobaricSupport A w) (ψv w))
        fun s => c ^ rank X * (C * (SymplecticTransfer.qv w : ℂ) ^ (-(F * (s + zz)))) := s_mono' I hX0 hr kμ hb hdb
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem eps_ae (I : In) (π : Cusp k (Fin n)) (ρ : Cusp k (Fin m)) (hn : 0 < n) (hm : 0 < m)
    {P Pd : Pl k → ℂ[X]} {ε : Pl k → ℂ → ℂ} (J : RankinSelbergTheory.AreFiniteLocalFactors π ρ P Pd ε) : ∀ᶠ v in cofinite, ε v = 1 := by
  filter_upwards [BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ, RankinSelbergTheory.psi_unr k] with v h1 h2 h3
  obtain ⟨g, gn, G, -, -, -, -, -, -, sph, -⟩ := I.glob k n π v hn
  obtain ⟨g', gn', -, -, -, -, -, -, -, sph', -⟩ := I.glob k m ρ v hm
  obtain ⟨⟨α, hα, -⟩, -⟩ := sph h1
  obtain ⟨⟨β, hβ, -⟩, -⟩ := sph' h2
  exact (RankinSelbergTheory.le_unr hn hm g g' hα hβ G.1 G.2 gn gn' (J v)).2.2 h3
theorem ev_refl {p : ℂ → Prop} (h : ∀ᶠ u in codiscrete ℂ, p u) : ∀ᶠ s in codiscrete ℂ, p (1 - s) := by
  rw [ev_cod] at h ⊢
  intro z
  have ht : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] z) (𝓝[≠] (1 - z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.sub continuous_id).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_right_inj]
      exact hs
  exact ht.eventually (h (1 - z))
theorem eqM_one_sub {f g : ℂ → ℂ} (h : MeromorphicEq f g) : MeromorphicEq (fun s => f (1 - s)) fun s => g (1 - s) := ev_refl h
theorem finprod_mprod {ι α : Type*} (ps : Multiset ι) (f : ι → α → ℂ) (hf : ∀ p ∈ ps, (Function.mulSupport (f p)).Finite) :
    (ps.map fun p => ∏ᶠ v, f p v).prod = ∏ᶠ v, (ps.map fun p => f p v).prod ∧
      (Function.mulSupport fun v => (ps.map fun p => f p v).prod).Finite := by
  induction ps using Multiset.induction_on with
  | empty => simp
  | cons p ps ih =>
    obtain ⟨e, hs⟩ := ih fun q m => hf q (Multiset.mem_cons_of_mem m)
    have h0 := hf p (Multiset.mem_cons_self p ps)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨by rw [e, finprod_mul_distrib h0 hs], ?_⟩
    exact (h0.union hs).subset (Function.mulSupport_mul _ _)
theorem finprod_split {α : Type*} (S : Finset α) {f : α → ℂ} (hf : (Function.mulSupport f).Finite) :
    ∏ᶠ v, f v = (∏ v ∈ S, f v) * ∏ᶠ v : {v // v ∉ S}, f v := by
  rw [finprod_subtype_eq_finprod_cond, ← finprod_mem_univ, ← Set.union_compl_self (S : Set α),
    finprod_mem_union' disjoint_compl_right ((S.finite_toSet).inter_of_left _) (hf.inter_of_right _),
    finprod_mem_coe_finset]
  rfl
theorem gammaData_of_datum {S : Finset (Pl k)} {N : ℕ} (I : In) (φ : CD S N) (τ : Cusp k (Fin n)) (hn : 0 < n)
    {P Pd : ∀ v, Cl (ptV k v) → ℂ[X]} {ε : ∀ v, Cl (ptV k v) → ℂ → ℂ} (h : φ.LE τ P Pd ε) :
    ∀ v ∉ S, ∀ a ∈ φ.D v, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass τ v) a (P v a) (Pd v a) (ε v a) := by
  intro v hv a ha
  obtain ⟨d1, g1⟩ := (φ.gen v hv).1 a ha
  obtain ⟨-, -, -, d, g, -⟩ := I.glob k n τ v hn
  have e := LocalHarmonicAnalysis.LinkedSegments.cl_out a
  refine ⟨n, a.out.1, τ.loc v, a.out.2, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (by rw [d]; exact hn) g, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (by rw [e]; exact d1)
    (by rw [e]; exact g1), rfl, e, h v hv a ha⟩
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem prod_product {α β M : Type*} [CommMonoid M] (s : Multiset α) (t : Multiset β) (f : α × β → M) :
    ((s ×ˢ t).map f).prod = (s.map fun a => (t.map fun b => f (a, b)).prod).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_product, ih, Multiset.map_map, Function.comp_def]
theorem mem_product' {α β : Type*} {s : Multiset α} {t : Multiset β} {p : α × β} :
    p ∈ s ×ˢ t ↔ p.1 ∈ s ∧ p.2 ∈ t := Multiset.mem_product
variable {k : Fld} [NumberField k]
theorem loc_pack [Fact CharCusp] (I : In) (hC : IrreducibleProductProperties) {X Z A : Isob k} {τ : CF k} {μ : Hecke k} {v : Pl k}
    (hX : Unit X) (hsX : SphI X v) (hE : Exact1 A Z τ v) {c : ℂ} (hc : c ≠ 0)
    (hG : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) v χ) fun s => c * isobaricTwistedLocalGamma Z {τ} v χ s)
    (JP JPd : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → ℂ[X]) (Jε : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → ℂ → ℂ)
    (hJ : ∀ p ∈ twI μ X ×ˢ A, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass p.1.f v) (localComponentClass p.2.f v) (JP p) (JPd p) (Jε p))
    (P Pd : Cl (ptV k v) → ℂ[X]) (ε : Cl (ptV k v) → ℂ → ℂ)
    (hD : ∀ a ∈ TwistedTensorDatum X Z μ v, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass τ.f v) a (P a) (Pd a) (ε a)) :
    ((TwistedTensorDatum X Z μ v).map P).prod = ((twI μ X ×ˢ A).map JP).prod ∧
      ((TwistedTensorDatum X Z μ v).map Pd).prod = ((twI μ X ×ˢ A).map JPd).prod ∧
      ∀ u, ((twI μ X ×ˢ A).map fun p => Jε p u).prod = c ^ rank X * ((TwistedTensorDatum X Z μ v).map fun a => ε a u).prod := by
  have G := standardAddChar_good v
  have e1 : ((TwistedTensorDatum X Z μ v).map P).prod = ((twI μ X ×ˢ A).map JP).prod := by
    rw [Multiset.map_congr rfl fun a m => (AutomorphicTensorProduct.lp_eq G (hD a m)).symm, loc_lp I hC hX hsX hE, prod_product]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun π hπ => congrArg Multiset.prod
      (Multiset.map_congr rfl fun ρ hρ => AutomorphicTensorProduct.lp_eq G (hJ (π, ρ) (Multiset.mem_product.2 ⟨hπ, hρ⟩))))
  have hg : MeromorphicEq (fun s => ((twI μ X ×ˢ A).map fun p => gam (localComponentClass p.1.f v) (localComponentClass p.2.f v) (ψv v) s).prod)
      fun s => c ^ rank X * ((TwistedTensorDatum X Z μ v).map fun a => gam (localComponentClass τ.f v) a (ψv v) s).prod := by
    refine (MeromorphicEq.of_eq fun s => ?_).trans (loc_gam I hsX hG)
    rw [prod_product]; rfl
  have key : ((twI μ X ×ˢ A).map JPd).prod = ((TwistedTensorDatum X Z μ v).map Pd).prod ∧
      ∀ u, ((twI μ X ×ˢ A).map fun p => Jε p u).prod = c ^ rank X * ((TwistedTensorDatum X Z μ v).map fun a => ε a u).prod := by
    refine dual_polynomial_prod_eq_of_gamma_eq (x := ptV k v) (ψ := ψv v) G (twI μ X ×ˢ A) (TwistedTensorDatum X Z μ v) (fun p => localComponentClass p.1.f v)
      (fun p => localComponentClass p.2.f v) (fun _ => localComponentClass τ.f v) (fun a => a) JP JPd Jε P Pd ε ?_ ?_ ?_ ?_ ?_
    · exact hJ
    · exact hD
    · exact e1.symm
    · exact pow_ne_zero _ hc
    · exact hg
  exact ⟨e1, key.1.symm, key.2⟩
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem evq_multiset_prod (v : Pl k) {ι : Type*} (s : Multiset ι) (R : ι → ℂ[X]) (t : ℂ) :
    evq v (s.map R).prod t = (s.map fun i => evq v (R i) t).prod := by
  simp only [evq, eval_multiset_prod, Multiset.map_map, Function.comp_def]
theorem poleCount_eq_zero_of_le {x : Pt} {S S' T T' : Multiset (Cl x)} (h : S ≤ S') (h' : T ≤ T') {s : ℂ} (e : FF S' T' s = 0) :
    FF S T s = 0 := by
  rw [twistDualCount_eq_zero_iff] at e ⊢
  exact fun a ha b hb => e a (Multiset.mem_of_le h ha) b (Multiset.mem_of_le h' hb)
theorem support_le_isobaric_support {A : Isob k} {π : CF k} (h : π ∈ A) (v : Pl k) : supp (localComponentClass π.f v) ≤ isobaricSupport A v := by
  rw [isobaricSupport]; exact Multiset.le_bind _ h
theorem fin_ne_one {α : Type*} {f : α → ℂ → ℂ} (h : ∀ᶠ v in cofinite, f v = 1) : {v | f v ≠ 1}.Finite :=
  Filter.eventually_cofinite.1 h
variable [IsCMField k] {n : ℕ}
theorem twisted_functional_equation_of_datum [Fact CharCusp] (I : In) (hC : IrreducibleProductProperties) {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hX : Unit X) (hsX : ∀ v ∉ T.S, SphI X v) (hF : IsExactTensorFamily T l Z A)
    {μ : Hecke k} (hμ : Fin0 μ) (hst : IsStableForAllTwists T l X A μ) (φ : CD T.S (rank X * rank Z)) (hφ : φ.D = TwistedTensorDatum X Z μ)
    {τ : Cusp k (Fin (2 * n + 1))} (hτ : Tw T l τ) (c : Pl k → ℂ) (S'' : Finset (Pl k)) (hc0 : ∀ v, c v ≠ 0)
    (hc1 : ∀ v ∉ S'', c v = 1)
    (hcg : ∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma (A τ) (oneI k) v χ) fun s => c v * isobaricTwistedLocalGamma Z {cfT τ} v χ s)
    (Q : ℂ → ℂ) (hS : MeromorphicEq (fun u => ∏ w ∈ T.S, multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport (A τ) w) (ψv w) u)
      fun u => (∏ w ∈ T.S, c w) ^ rank X * Q u)
    (aa bb : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → ℂ → ℂ) (hab : ∀ p ∈ twI μ X ×ˢ A τ, RankinSelbergTheory.Gam p.1.f p.2.f (aa p) (bb p)) :
    ∃ E, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ ∀ P Pd ε, φ.LE τ P Pd ε → ∃ D Ep : ℂ → ℂ,
      ContinuousOn D {s | 2 ≤ s.re} ∧ ContinuousOn Ep {s | 2 ≤ s.re} ∧
      (∀ s : ℂ, 2 ≤ s.re → D s ≠ 0 ∧ Ep s ≠ 0 ∧ Ep s = Ai.PartialEpsilonFactor φ ε (1 - s) ∧ HasProd (Ai.TwistedLocalLFactor φ P s) (E s) ∧
        HasProd (Ai.TwistedLocalLFactor φ Pd s) (D s)) ∧
      ∀ᶠ s in codiscrete ℂ, 2 ≤ s.re → E (1 - s) * ((twI μ X ×ˢ A τ).map fun p => bb p (1 - s)).prod =
        ((twI μ X ×ˢ A τ).map fun p => aa p (1 - s)).prod * ((∏ v ∈ S'', c v) ^ rank X * Q (1 - s)) * Ep s * D s := by
  set ps := twI μ X ×ˢ A τ with hps
  obtain ⟨uA, -, -, hEx⟩ := hF τ hτ
  have uX := unit_tw I hμ hX
  have hu : ∀ p ∈ ps, p.1.f.Unitary ∧ p.2.f.Unitary := fun p m =>
    ⟨uX _ (Multiset.mem_product.1 m).1, uA _ (Multiset.mem_product.1 m).2⟩
  have hFF : ∀ w ∈ T.S, ∀ p ∈ ps, ∀ s, FF (supp (localComponentClass p.1.f w)) (supp (localComponentClass p.2.f w)) s = 0 := by
    intro w hw p m s
    have e := (hst w hw τ hτ).2 s
    rw [← isobaricSupport_twist I] at e
    exact poleCount_eq_zero_of_le (support_le_isobaric_support (Multiset.mem_product.1 m).1 w) (support_le_isobaric_support (Multiset.mem_product.1 m).2 w) e
  obtain ⟨w1, hw1⟩ := T.ne
  have hw : w1 ∈ T.S := Finset.mem_union_left _ hw1
  have nd : ∀ p ∈ ps, ∀ t, ¬ RankinSelbergTheory.Du p.1.f p.2.f t ∧ ¬ RankinSelbergTheory.Du p.1.f.dual p.2.f.dual t := fun p m t =>
    not_dual_of_no_local_pole I (hFF w1 hw p m) t
  choose JP JPd Jε hJ using fun p : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k => Ar.exists_jpss_factors I p.1.f p.2.f p.1.2 p.2.2
  obtain ⟨E, Dd, dE, pE, dD, hs, fe⟩ := family_functional_equation I ps hu nd JP JPd Jε (fun p _ => hJ p) aa bb hab
  refine ⟨E, dE, pE, fun P Pd ε hLE => ?_⟩
  have hgd := gammaData_of_datum I φ τ (by omega) hLE
  have hgp : ∀ v, ∀ p ∈ ps, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass p.1.f v) (localComponentClass p.2.f v) (JP p v) (JPd p v) (Jε p v) :=
    fun v p _ => gammaData_of_local_lEpsilon I p.1.f p.2.f p.1.2 p.2.2 v (hJ p v)
  have hloc : ∀ v ∉ T.S, ((φ.D v).map (P v)).prod = (ps.map fun p => JP p v).prod ∧
      ((φ.D v).map (Pd v)).prod = (ps.map fun p => JPd p v).prod ∧
      ∀ u, (ps.map fun p => Jε p v u).prod = c v ^ rank X * ((φ.D v).map fun a => ε v a u).prod := by
    intro v hv
    have h := hgd v hv
    rw [hφ] at h ⊢
    exact loc_pack I hC hX (hsX v hv) (hEx v hv) (hc0 v) (hcg v) (fun p => JP p v) (fun p => JPd p v)
      (fun p => Jε p v) (hgp v) (P v) (Pd v) (ε v) h
  have hone : ∀ w ∈ T.S, ∀ p ∈ ps, JP p w = 1 ∧ JPd p w = 1 := fun w hw p m =>
    lPolynomial_and_dual_eq_one (standardAddChar_good w) (hgp w p m) (hFF w hw p m)
  have hprod : ∀ (R : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → Pl k → ℂ[X]) (R' : ∀ v, Cl (ptV k v) → ℂ[X]) (F : ℂ → ℂ) (s : ℂ),
      (∀ w ∈ T.S, ∀ p ∈ ps, R p w = 1) → (∀ v ∉ T.S, ((φ.D v).map (R' v)).prod = (ps.map fun p => R p v).prod) →
      HasProd (fun v => ((ps.map fun p => evq v (R p v) s).prod)⁻¹) (F s) → HasProd (Ai.TwistedLocalLFactor φ R' s) (F s) := by
    intro R R' F s h1 h2 h3
    have sub : Function.mulSupport (fun v => ((ps.map fun p => evq v (R p v) s).prod)⁻¹) ⊆ {v | v ∉ T.S} := by
      intro v hv
      by_contra h
      simp only [Set.mem_ofPred_eq, not_not] at h
      apply hv
      show ((ps.map fun p => evq v (R p v) s).prod)⁻¹ = 1
      rw [Multiset.map_congr rfl fun p m => by rw [h1 v h p m]]
      simp [evq]
    refine ((hasProd_subtype_iff_of_mulSupport_subset sub).2 h3).congr_fun fun v => ?_
    simp only [Ai.TwistedLocalLFactor, Function.comp_apply]
    rw [← evq_multiset_prod, h2 v.1 v.2, evq_multiset_prod]
  have hfin : ∀ p ∈ ps, {v | Jε p v ≠ 1}.Finite := fun p _ => fin_ne_one (eps_ae I p.1.f p.2.f p.1.2 p.2.2 (hJ p))
  have hFe : {v | ∃ p ∈ ps, Jε p v ≠ 1}.Finite := by
    refine (ps.toFinset.finite_toSet.biUnion fun p hp => hfin p (Multiset.mem_toFinset.1 hp)).subset ?_
    rintro v ⟨p, m, h⟩; exact Set.mem_biUnion (Multiset.mem_toFinset.2 m) h
  set G0 : Finset (Pl k) := S'' ∪ hFe.toFinset with hG0
  have hout : ∀ v ∉ G0, c v = 1 ∧ ∀ p ∈ ps, Jε p v = 1 := fun v hv =>
    ⟨hc1 v fun h => hv (Finset.mem_union_left _ h), fun p m => by
      by_contra h; exact hv (Finset.mem_union_right _ (hFe.mem_toFinset.2 ⟨p, m, h⟩))⟩
  have he1 : ∀ v ∉ G0, ∀ u, (ps.map fun p => Jε p v u).prod = 1 := fun v hv u =>
    Multiset.prod_eq_one fun x hx => by
      obtain ⟨p, m, rfl⟩ := Multiset.mem_map.1 hx; rw [(hout v hv).2 p m]; rfl
  have hd1 : ∀ v : {v // v ∉ T.S}, v.1 ∉ G0 → ∀ u, ((φ.D v).map fun a => ε v a u).prod = 1 := by
    intro v hv u
    have := (hloc v.1 v.2).2.2 u
    rw [he1 v.1 hv u, (hout v.1 hv).1, one_pow, one_mul] at this
    exact this.symm
  have hsub : ∀ {g : {v // v ∉ T.S} → ℂ}, (∀ v : {v // v ∉ T.S}, v.1 ∉ G0 → g v = 1) →
      Function.mulSupport g ⊆ ↑(G0.subtype fun v => v ∉ T.S) := fun {g} h v hv => by
    rw [Finset.mem_coe, Finset.mem_subtype]; by_contra h'; exact hv (h v h')
  have hEf : ∀ u, Ai.PartialEpsilonFactor φ ε u = ∏ v ∈ G0.subtype (fun v => v ∉ T.S), ((φ.D v).map fun a => ε v a u).prod :=
    fun u => finprod_eq_prod_of_mulSupport_subset _ (hsub fun v hv => hd1 v hv u)
  have hcd : ∀ v : {v // v ∉ T.S}, Continuous (fun u => ((φ.D v).map fun a => ε v a u).prod) ∧
      ∀ u, ((φ.D v).map fun a => ε v a u).prod ≠ 0 := fun v =>
    ⟨continuous_multiset_prod _ fun a m => (BaseChangeAndInduction.G.mono_diff ((hgd v.1 v.2 a m).mono (standardAddChar_good v.1))).continuous,
      fun u => Multiset.prod_ne_zero fun h => by
        obtain ⟨a, m, e⟩ := Multiset.mem_map.1 h
        exact ((hgd v.1 v.2 a m).mono (standardAddChar_good v.1)).ne u e⟩
  have hE' : MeromorphicEq (fun u => ∏ w ∈ T.S, (ps.map fun p => Jε p w u).prod)
      fun u => (∏ w ∈ T.S, c w) ^ rank X * Q u := by
    refine MeromorphicEq.trans ?_ hS
    have h : ∀ w ∈ T.S.val, MeromorphicEq (fun u => (ps.map fun p => Jε p w u).prod)
        (multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport (A τ) w) (ψv w)) := by
      intro w hw
      have e1 : (fun u => (ps.map fun p => Jε p w u).prod) = isobaricPairGammaFactor (twI μ X) (A τ) w := by
        funext u
        rw [isobaricPairGammaFactor]
        refine Eq.trans ?_ (prod_product (twI μ X) (A τ) fun p => gam (localComponentClass p.1.f w) (localComponentClass p.2.f w) (ψv w) u)
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun p m => ?_)
        rw [(hgp w p m).gam (standardAddChar_good w), (hone w hw p m).1, (hone w hw p m).2]
        simp [evq]
      rw [e1, ← isobaricSupport_twist I]; exact isobaricPairGammaFactor_eq_gamma_support I _ _ w
    exact MeromorphicEq.mprod T.S.val h
  have hsc : (Function.mulSupport fun v => c v ^ rank X).Finite :=
    S''.finite_toSet.subset fun v hv => by by_contra h; exact hv (by simp [hc1 v h])
  have hc2 : (∏ w ∈ T.S, c w) ^ rank X * ∏ᶠ v : {v // v ∉ T.S}, c v ^ rank X = (∏ v ∈ S'', c v) ^ rank X := by
    rw [← Finset.prod_pow, ← finprod_split T.S hsc,
      finprod_eq_prod_of_mulSupport_subset _ (s := S'') fun v hv => by by_contra h; exact hv (by simp [hc1 v h]),
      Finset.prod_pow]
  refine ⟨Dd, fun s => Ai.PartialEpsilonFactor φ ε (1 - s), dD.continuous.continuousOn, ?_, fun s hs2 => ?_, ?_⟩
  · refine Continuous.continuousOn ?_
    simp only [hEf]
    exact continuous_finsetProd _ fun v _ => (hcd v).1.comp (continuous_const.sub continuous_id)
  · obtain ⟨a1, a2, a3⟩ := hs s (by linarith)
    refine ⟨a1, ?_, rfl, hprod JP P E s (fun w hw p m => (hone w hw p m).1) (fun v hv => (hloc v hv).1) a2,
      hprod JPd Pd Dd s (fun w hw p m => (hone w hw p m).2) (fun v hv => (hloc v hv).2.1) a3⟩
    show Ai.PartialEpsilonFactor φ ε (1 - s) ≠ 0
    rw [hEf]; exact Finset.prod_ne_zero_iff.2 fun v _ => (hcd v).2 _
  · filter_upwards [fe, ev_refl hE'] with s h1 h2 _
    rw [h1]
    have hsupE : (Function.mulSupport fun v => (ps.map fun p => Jε p v (1 - s)).prod).Finite :=
      G0.finite_toSet.subset fun v hv => by by_contra h; exact hv (he1 v h _)
    have A1 := (finprod_mprod ps (fun p v => Jε p v (1 - s)) fun p m =>
      (hfin p m).subset fun v hv => by intro h; apply hv; simp only [h, Pi.one_apply]).1
    have A2 := finprod_split T.S hsupE
    have hs1 : (Function.mulSupport fun v : {v // v ∉ T.S} => c v ^ rank X).Finite :=
      (Finset.finite_toSet (S''.subtype fun v => v ∉ T.S)).subset fun v hv => by
        rw [Finset.mem_coe, Finset.mem_subtype]; by_contra h; exact hv (by simp [hc1 v h])
    have hs2' : (Function.mulSupport fun v : {v // v ∉ T.S} => ((φ.D v).map fun a => ε v a (1 - s)).prod).Finite :=
      (Finset.finite_toSet _).subset (hsub fun v hv => hd1 v hv _)
    have A3 : ∏ᶠ v : {v // v ∉ T.S}, (ps.map fun p => Jε p v (1 - s)).prod =
        (∏ᶠ v : {v // v ∉ T.S}, c v ^ rank X) * Ai.PartialEpsilonFactor φ ε (1 - s) := by
      rw [Ai.PartialEpsilonFactor, ← finprod_mul_distrib hs1 hs2']
      exact finprod_congr fun v => (hloc v.1 v.2).2.2 (1 - s)
    rw [A1, A2, A3, h2, ← hc2]
    ring
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}
def pre (T : Types k N) (w : Pl k) : Pl k := if h : ∃ w₁ ∈ T.S1, cv w₁ = w then h.choose else w
theorem pre_spec (T : Types k N) {w : Pl k} (hw : w ∈ T.S) (h : w ∉ T.S1) : pre T w ∈ T.S1 ∧ cv (pre T w) = w := by
  have e : ∃ w₁ ∈ T.S1, cv w₁ = w := by
    rcases Finset.mem_union.1 hw with h' | h'
    · exact absurd h' h
    · obtain ⟨w₁, m, e⟩ := Finset.mem_image.1 h'; exact ⟨w₁, m, e⟩
  rw [pre, dif_pos e]; exact e.choose_spec
def twistUnramifiedExponent (T : Types k N) (z₀ z : Pl k → ℂ) (w : Pl k) : ℂ := if w ∈ T.S1 then z w else z₀ (pre T w) - z (pre T w)
def kap (T : Types k N) (F : Pl k → ℤ) (w : Pl k) : ℤ := F w - ∑ w' ∈ (T.S \ T.S1).filter (fun w' => pre T w' = w), F w'
def TypeReferenceConstant (T : Types k N) (F : Pl k → ℤ) (z₀ : Pl k → ℂ) : ℂ :=
  ∏ w ∈ T.S \ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * z₀ (pre T w)))
omit [IsCMField k] in
theorem residue_card_cast_ne_zero (w : Pl k) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
theorem prod_cpow {ι : Type*} (s : Finset ι) (q : ℂ) (hq : q ≠ 0) (f : ι → ℂ) :
    ∏ i ∈ s, q ^ f i = q ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Complex.cpow_add _ _ hq]
theorem prod_residueCard_cpow_eq_typeReferenceConstant_mul (T : Types k N) (F : Pl k → ℤ) (z₀ z : Pl k → ℂ)
    (hq : ∀ w ∈ T.S, w ∉ T.S1 → SymplecticTransfer.qv w = SymplecticTransfer.qv (pre T w)) :
    ∏ w ∈ T.S, (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * twistUnramifiedExponent T z₀ z w)) =
      TypeReferenceConstant T F z₀ * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kap T F w : ℂ) * z w)) := by
  have hsub : T.S1 ⊆ T.S := Finset.subset_union_left
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ w ∈ T.S \ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * twistUnramifiedExponent T z₀ z w)) =
      TypeReferenceConstant T F z₀ * ∏ w ∈ T.S \ T.S1, (SymplecticTransfer.qv (pre T w) : ℂ) ^ ((F w : ℂ) * z (pre T w)) := by
    rw [TypeReferenceConstant, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
    rw [twistUnramifiedExponent, if_neg hw2, ← hq w hw1 hw2, ← Complex.cpow_add _ _ (residue_card_cast_ne_zero w)]
    congr 1; ring
  have h2 : ∏ w ∈ T.S \ T.S1, (SymplecticTransfer.qv (pre T w) : ℂ) ^ ((F w : ℂ) * z (pre T w)) =
      ∏ w₁ ∈ T.S1, (SymplecticTransfer.qv w₁ : ℂ) ^ ((∑ w' ∈ (T.S \ T.S1).filter (fun w' => pre T w' = w₁), F w' : ℤ) * z w₁) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := pre T) fun w hw =>
      (pre_spec T (Finset.mem_sdiff.1 hw).1 (Finset.mem_sdiff.1 hw).2).1]
    refine Finset.prod_congr rfl fun w₁ _ => ?_
    rw [Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], prod_cpow _ _ (residue_card_cast_ne_zero w₁)]
    push_cast; rw [Finset.sum_mul]
  have h3 : ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * twistUnramifiedExponent T z₀ z w)) =
      ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * z w)) :=
    Finset.prod_congr rfl fun w hw => by rw [twistUnramifiedExponent, if_pos hw]
  rw [h1, h2, h3, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Complex.cpow_add _ _ (residue_card_cast_ne_zero w), kap]
  congr 1; push_cast; ring
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem isobaric_twist_trivial (A : Isob k) : twI (Hecke.one k) A = A := by
  conv_rhs => rw [← Multiset.map_id A]
  refine Multiset.map_congr rfl fun π _ => ?_
  obtain ⟨⟨m, f⟩, h⟩ := π
  show (⟨⟨m, f.tw (Hecke.one k)⟩, h⟩ : AutomorphicTensorProduct.CF k) = ⟨⟨m, f⟩, h⟩
  rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one f (a := Hecke.one k) fun x => rfl]
theorem diff_mprod {ι : Type*} (s : Multiset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ fun u => (s.map fun i => f i u).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using differentiable_const (1 : ℂ)
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul (ih fun i m => h i (Multiset.mem_cons_of_mem m))
theorem ne_mprod {ι : Type*} (s : Multiset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ s, Differentiable ℂ (f i))
    (h0 : ∀ i ∈ s, f i ≠ 0) : (fun u => (s.map fun i => f i u).prod) ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => intro e; simpa using congrFun e 0
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact RankinSelbergTheory.C4.mul_ne (h a (Multiset.mem_cons_self a s)) (diff_mprod s f fun i m => h i (Multiset.mem_cons_of_mem m))
      (h0 a (Multiset.mem_cons_self a s)) (ih (fun i m => h i (Multiset.mem_cons_of_mem m))
        fun i m => h0 i (Multiset.mem_cons_of_mem m))
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
def PP (X : Isob k) (μ : Hecke k) (B : Isob k) (f : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → ℂ → ℂ) (s : ℂ) : ℂ :=
  ((twI μ X ×ˢ B).map fun p => f p s).prod
theorem dat_nice [Fact CharCusp] (I : In) (hC : IrreducibleProductProperties) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hX : Unit X) (hZ : Unit Z) (hX0 : X ≠ 0) (hr : rank X * rank Z ≤ n)
    (hsX : ∀ v ∉ T.S, SphI X v) (hF : IsExactTensorFamily T l Z A) (hAr : ArchimedeanGammaIndependent T l X Z A) {μ : Hecke k} (hμ : Fin0 μ)
    (hst : IsStableForAllTwists T l X A μ) (φ : CD T.S (rank X * rank Z)) (hφ : φ.D = TwistedTensorDatum X Z μ) : IsNiceConverseDatum T l φ 2 := by
  by_cases hne : ∃ τ₀ z₀, TwZ T l τ₀ z₀
  swap
  · exact ⟨fun _ => 0, 0, fun τ z h => absurd ⟨τ, z, h⟩ hne⟩
  obtain ⟨τ₀, z₀, h₀⟩ := hne
  have hrZ : rank Z < 2 * n + 1 := by
    have := Nat.mul_le_mul_right (rank Z) (rank_ge_one hX0); rw [one_mul] at this; omega
  let b : ∀ w : Pl k, Cl (ptV k w) := fun w => if w ∈ T.S1 then T.τ0 w else localComponentClass τ₀ w
  have hb : ∀ w ∈ T.S, Cu (b w) ∧ dm (b w) = 2 * n + 1 ∧
      ∀ τ z, TwZ T l τ z → localComponentClass τ w = tw (nu _ (twistUnramifiedExponent T z₀ z w)) (b w) := by
    intro w hw
    by_cases h1 : w ∈ T.S1
    · simp only [b, if_pos h1, twistUnramifiedExponent]
      exact ⟨(T.cu w h1).1, (T.cu w h1).2, fun τ z hz => hz.2.2.2 w h1⟩
    · simp only [b, if_neg h1, twistUnramifiedExponent]
      obtain ⟨hp, hcv⟩ := pre_spec T hw h1
      obtain ⟨-, -, -, d, -⟩ := I.glob k _ τ₀ w (Nat.succ_pos _)
      refine ⟨?_, d, fun τ z hz => ?_⟩
      · have := ((I.twC k n T l τ₀ z₀ τ₀ z₀ h₀ h₀).2 _ hp).2.1; rwa [hcv] at this
      · have := ((I.twC k n T l τ₀ z₀ τ z h₀ hz).2 _ hp).2.2; rwa [hcv] at this
  have hq : ∀ w ∈ T.S, w ∉ T.S1 → SymplecticTransfer.qv w = SymplecticTransfer.qv (pre T w) := fun w hw h1 => by
    obtain ⟨hp, hcv⟩ := pre_spec T hw h1
    have := ((I.twC k n T l τ₀ z₀ τ₀ z₀ h₀ h₀).2 _ hp).1; rwa [hcv] at this
  have hmono : ∀ w, ∃ (C : ℂ) (F : ℤ), w ∈ T.S → C ≠ 0 ∧ ∀ (A' : Isob k) (τ : AutomorphicTensorProduct.CF k) (y c : ℂ),
      localComponentClass τ.f w = tw (nu _ y) (b w) →
      (∀ χ : Chr (ptV k w), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A' (oneI k) w χ) fun s => c * isobaricTwistedLocalGamma Z {τ} w χ s) →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport A' w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw (lch μ w))) (isobaricSupport A' w) (ψv w)) →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport A' w) (ψv w))
        fun s => c ^ rank X * (C * (SymplecticTransfer.qv w : ℂ) ^ (-(F * (s + y)))) := fun w => by
    by_cases hw : w ∈ T.S
    · obtain ⟨C, F, h1, h2⟩ := s_mono I hX0 hrZ (continuous_localHeckeChar μ w) (hb w hw).1 (hb w hw).2.1
      exact ⟨C, F, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, 0, fun h => absurd h hw⟩
  choose C F hCF using hmono
  have hGam : ∀ p : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k, ∃ a b : ℂ → ℂ, p.1.f.Unitary → p.2.f.Unitary → RankinSelbergTheory.Gam p.1.f p.2.f a b := by
    intro p
    by_cases h : p.1.f.Unitary ∧ p.2.f.Unitary
    · obtain ⟨a, b, hab⟩ := I.fe k _ _ p.1.f p.2.f p.1.2 p.2.2 h.1 h.2
      exact ⟨a, b, fun u u' => hab _ _ u u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun u u' => absurd ⟨u, u'⟩ h⟩
  choose aa bb hab using hGam
  have uX := unit_tw I hμ hX
  have habm : ∀ τ, Tw T l τ → ∀ p ∈ twI μ X ×ˢ A τ, RankinSelbergTheory.Gam p.1.f p.2.f (aa p) (bb p) := fun τ hτ p m =>
    hab p (uX _ (Multiset.mem_product.1 m).1) ((hF τ hτ).1 _ (Multiset.mem_product.1 m).2)
  obtain ⟨g, hg⟩ := hAr μ hμ
  have hL : ∀ τ, Tw T l τ → ∃ (c : Pl k → ℂ) (S'' : Finset (Pl k)), (∀ v, c v ≠ 0) ∧ (∀ v ∉ S'', c v = 1) ∧
      (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma (A τ) (oneI k) v χ) fun s => c v * isobaricTwistedLocalGamma Z {cfT τ} v χ s) ∧
      MeromorphicEq (fun s => PP X μ (A τ) aa s / PP X μ (A τ) bb s) fun s => ((∏ v ∈ S'', c v)⁻¹) ^ rank X * g s := by
    intro τ hτ
    obtain ⟨uA, -, hW, -⟩ := hF τ hτ
    have uτ : Unit {cfT τ} := Ar.unit_one' hτ.choose_spec.1
    obtain ⟨c, S'', hc0, hc1, hcg, harch⟩ := I.lemG k (A τ) (oneI k) Z {cfT τ} uA Ar.unit_one hZ uτ (by
      filter_upwards [hW] with v hv
      rw [Ar.isobaricSatake_one I, Ar.tens_one, hv])
    refine ⟨c, S'', hc0, hc1, hcg, ?_⟩
    obtain ⟨gA, hgA⟩ := Ar.exists_isobaricGammaFactor I (A τ) (oneI k) uA Ar.unit_one
    obtain ⟨gZ, hgZ⟩ := Ar.exists_isobaricGammaFactor I Z {cfT τ} hZ uτ
    have h1 := harch (Hecke.one k) gA gZ (fun x => by simp [Hecke.one]) (by rwa [isobaric_twist_trivial]) (by rwa [isobaric_twist_trivial])
    have hP : (∏ v ∈ S'', c v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hc0 v
    have h2 : MeromorphicEq gA fun s => (∏ v ∈ S'', c v)⁻¹ * gZ s := by
      filter_upwards [h1] with s hs
      rw [← hs]; field_simp
    have hgX : IsIsobaricArchimedeanGamma (twI μ X) (A τ) fun s => PP X μ (A τ) aa s / PP X μ (A τ) bb s := by
      refine ⟨fun π ρ => aa (π, ρ), fun π ρ => bb (π, ρ), fun π hπ ρ hρ =>
        habm τ hτ (π, ρ) (Multiset.mem_product.2 ⟨hπ, hρ⟩), ?_⟩
      funext s
      rw [PP, PP, ← Multiset.prod_map_div, prod_product]
    exact hg τ hτ gA gZ _ _ hgA hgZ hgX h2
  have dB : ∀ τ, Tw T l τ → Differentiable ℂ (PP X μ (A τ) bb) := fun τ hτ =>
    diff_mprod _ _ fun p m => (habm τ hτ p m).2.1
  have nB : ∀ τ, Tw T l τ → PP X μ (A τ) bb ≠ 0 := fun τ hτ =>
    ne_mprod _ _ (fun p m => (habm τ hτ p m).2.1) fun p m => (habm τ hτ p m).2.2.2.1
  have evB : ∀ τ, Tw T l τ → ∀ᶠ s in codiscrete ℂ, PP X μ (A τ) bb (1 - s) ≠ 0 := fun τ hτ => by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 (nB τ hτ)
    exact ev_refl (BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire (dB τ hτ) hz).ne
  obtain ⟨c₀, S₀', hc₀, -, -, harch₀⟩ := hL τ₀ ⟨z₀, h₀⟩
  set K₀ : ℂ := ((∏ v ∈ S₀', c₀ v)⁻¹) ^ rank X with hK₀
  have hK0 : K₀ ≠ 0 := pow_ne_zero _ (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => hc₀ v))
  refine Ai.isNiceConverseDatum_of_functionalEquationOffDiscrete T l φ 2 (PP X μ (A τ₀) aa) (PP X μ (A τ₀) bb)
    (fun s => K₀⁻¹ * (∏ w ∈ T.S, (C w * (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * (1 - s))))) * TypeReferenceConstant T F z₀) (kap T F)
    (dB τ₀ ⟨z₀, h₀⟩) (nB τ₀ ⟨z₀, h₀⟩) fun τ z hz => ?_
  have hτ : Tw T l τ := ⟨z, hz⟩
  obtain ⟨c, S'', hc0, hc1, hcg, harch⟩ := hL τ hτ
  set Q : ℂ → ℂ := fun u => ∏ w ∈ T.S, (C w * (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * (u + twistUnramifiedExponent T z₀ z w)))) with hQdef
  have hS : MeromorphicEq (fun u => ∏ w ∈ T.S, multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport (A τ) w) (ψv w) u)
      fun u => (∏ w ∈ T.S, c w) ^ rank X * Q u := by
    refine (MeromorphicEq.mprod T.S.val fun w hw => (hCF w hw).2 (A τ) (cfT τ) (twistUnramifiedExponent T z₀ z w) (c w)
      ((hb w hw).2.2 τ z hz) (hcg w) (hst w hw τ hτ).1).trans (MeromorphicEq.of_eq fun u => ?_)
    show ∏ w ∈ T.S, (c w ^ rank X * (C w * (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * (u + twistUnramifiedExponent T z₀ z w))))) = _
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
  obtain ⟨E, dE, pE, hfe⟩ := twisted_functional_equation_of_datum I hC hX hsX hF hμ hst φ hφ hτ c S'' hc0 hc1 hcg Q hS aa bb (habm τ hτ)
  refine ⟨E, dE, pE, fun P Pd ε hLE => ?_⟩
  obtain ⟨D, Ep, cD, cEp, hpt, hid⟩ := hfe P Pd ε hLE
  refine ⟨D, Ep, cD, cEp, hpt, ?_⟩
  filter_upwards [hid, ev_refl harch, ev_refl harch₀, evB τ hτ, evB τ₀ ⟨z₀, h₀⟩] with s h1 h2 h3 h4 h5 hs
  specialize h1 hs
  have h1' : E (1 - s) * PP X μ (A τ) bb (1 - s) =
      PP X μ (A τ) aa (1 - s) * ((∏ v ∈ S'', c v) ^ rank X * Q (1 - s)) * Ep s * D s := h1
  have hQ : Q (1 - s) = (∏ w ∈ T.S, (C w * (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * (1 - s))))) *
      (TypeReferenceConstant T F z₀ * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kap T F w : ℂ) * z w))) := by
    rw [← prod_residueCard_cpow_eq_typeReferenceConstant_mul T F z₀ z hq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [mul_assoc, ← Complex.cpow_add _ _ (residue_card_cast_ne_zero w)]; congr 2; ring
  have hPc : (∏ v ∈ S'', c v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hc0 v
  have ea : PP X μ (A τ) aa (1 - s) = ((∏ v ∈ S'', c v)⁻¹) ^ rank X * g (1 - s) * PP X μ (A τ) bb (1 - s) := by
    rw [← h2]; field_simp
  have ea0 : PP X μ (A τ₀) aa (1 - s) = K₀ * g (1 - s) * PP X μ (A τ₀) bb (1 - s) := by
    rw [← h3]; field_simp
  have hKc : ((∏ v ∈ S'', c v)⁻¹) ^ rank X * (∏ v ∈ S'', c v) ^ rank X = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hPc)]
  have eE : E (1 - s) = g (1 - s) * Q (1 - s) * Ep s * D s := by
    apply mul_right_cancel₀ h4
    rw [h1', ea]
    calc ((∏ v ∈ S'', c v)⁻¹) ^ rank X * g (1 - s) * PP X μ (A τ) bb (1 - s) * ((∏ v ∈ S'', c v) ^ rank X * Q (1 - s)) *
          Ep s * D s = (((∏ v ∈ S'', c v)⁻¹) ^ rank X * (∏ v ∈ S'', c v) ^ rank X) *
          (g (1 - s) * Q (1 - s) * Ep s * D s) * PP X μ (A τ) bb (1 - s) := by ring
      _ = _ := by rw [hKc, one_mul]
  rw [eE, ea0, hQ]
  field_simp
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
theorem mu_ex [Fact CharCusp] (I : In) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {X Z : Isob k} {A : Cusp k (Fin (2 * n + 1)) → Isob k}
    (hX : Unit X) (hZ : Unit Z) (hX0 : X ≠ 0) (hr : rank X * rank Z ≤ n) (hF : IsExactTensorFamily T l Z A) :
    ∃ μ, Fin0 μ ∧ IsStableForAllTwists T l X A μ := mu_ex' I T l hX hZ hX0 hr hF
theorem dat_concl (I : In) (hA : GenericClassSegments) (hB : SegmentPairLFactors) (hC : IrreducibleProductProperties) (hG : UnitaryCuspSmallCentres) {S : Finset (Pl k)} {X Z : Isob k}
    {μ : Hecke k} (hμ : Fin0 μ) (hX : Unit X) (hZ : Unit Z) (hsX : ∀ v ∉ S, SphI X v) (φ : CD S (rank X * rank Z))
    (hφ : φ.D = TwistedTensorDatum X Z μ) {B' : Isob k} (hc : φ.Concl B') (hr : rank B' = rank X * rank Z) :
    IsConverseTensorProduct S X Z (twI (μ.pow (-1)) B') := dat_concl' I hA hB hC hG hμ hX hZ hsX φ hφ hc hr
theorem rank_ge_one' {X : Isob k} (h : X ≠ 0) : 1 ≤ rank X := by
  obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero h
  have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk hπ)
  exact le_trans π.2 this
theorem tens (I : In) (hA : GenericClassSegments) (hB : SegmentPairLFactors) (hC : IrreducibleProductProperties) (hG : UnitaryCuspSmallCentres) : Tens := by
  intro _ k _ _ n T hk hp
  have hκ : ∀ N' : ℕ, ∃ κ : ℕ, 1 ≤ N' → N' ≤ n → ∀ l : ArithProgressionWeights k, (∀ f, κ ≤ l.st f) → ∀ φ : CD T.S N',
      φ.Bd (n + 1) → IsNiceConverseDatum T l φ 2 → ∃ A, rank A = N' ∧ φ.Concl A := fun N' => by
    by_cases h : 1 ≤ N' ∧ N' ≤ n
    · obtain ⟨κ, hκ⟩ := I.convC k n N' T (n + 1) 2 hk h.1 h.2 hp; exact ⟨κ, fun _ _ => hκ⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose κ hκ using hκ
  refine ⟨(Finset.range (n + 1)).sup κ, fun l hl X Z A hX hZ hX0 hZ0 hr hsX hFam hArch => ?_⟩
  have h1 : 1 ≤ rank X * rank Z := Nat.mul_le_mul (rank_ge_one' hX0) (rank_ge_one' hZ0)
  obtain ⟨μ, hμ, hst⟩ := mu_ex I T l hX hZ hX0 hr hFam
  obtain ⟨φ, hφ⟩ := dat_ex I hμ hX hZ hsX
  obtain ⟨B', hr', hc'⟩ := hκ _ h1 hr l
    (fun f => (Finset.le_sup (f := κ) (Finset.mem_range.2 (by omega))).trans (hl f)) φ
    (dat_bd I hA hG hμ hX hZ hX0 hsX hr φ hφ) (dat_nice I hC T l hX hZ hX0 hr hsX hFam hArch hμ hst φ hφ)
  exact ⟨_, dat_concl I hA hB hC hG hμ hX hZ hsX φ hφ hc' hr'⟩
end AutomorphicTensorProduct.TensorLocalData
end
end
section
namespace AutomorphicTensorProduct
theorem tens_ (I : In) (hA : GenericClassSegments) (hB : SegmentPairLFactors) (hC : IrreducibleProductProperties) (hG : UnitaryCuspSmallCentres) : Tens := TensorLocalData.tens I hA hB hC hG
theorem exactOf (I : In) (hC : IrreducibleProductProperties) (hG : UnitaryCuspSmallCentres) : ExactOf := TensorLocalData.exactOf I hC hG
theorem sphOf (I : In) (hA : GenericClassSegments) (hB : SegmentPairLFactors) (hC : IrreducibleProductProperties) (hG : UnitaryCuspSmallCentres) : SphOf := TensorLocalData.sphOf I hA hB hC hG
end AutomorphicTensorProduct
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.T1
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem sph_tw (I : In) {A : Isob k} {η : Hecke k} {v : Pl k} (e : lch η v = 1) (s : SphI A v) : SphI (twI η A) v := by
  intro π m
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨g, -, -, -, -, -, -, ht, -⟩ := I.glob k ρ.rk ρ.f v ρ.2
  have ρ' : 0 < ρ.rk := ρ.2
  obtain ⟨g', -⟩ := I.glob k ρ.rk (ρ.f.tw η) v ρ.2
  have h : localComponentClass (ρ.f.tw η) v = localComponentClass ρ.f v := by rw [(ht η).1, e, tw_one]
  exact Red.sph_iso (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (x := ptV k v) g g' h.symm) (s ρ hρ)
set_option linter.unusedSectionVars false
variable [IsCMField k] {n : ℕ}
theorem exists_stable_twist_trivial_at [Fact CharCusp] (I : In) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hZ : Unit Z) (hX0 : X ≠ 0) (hF : IsExactTensorFamily T l Z A) (G : Finset (Pl k)) :
    ∃ μ, Fin0 μ ∧ IsStableForAllTwists T l X A μ ∧ ∀ v ∈ G, v ∉ T.S → lch μ v = 1 := by
  have hN : ∀ w : Pl k, ∃ N, w ∈ T.S → ∀ ξ : Chr (ptV k w), Continuous ξ → Even (WeilDeligneTheory.cond (ptV k w) ξ) → N ≤ WeilDeligneTheory.cond (ptV k w) ξ →
      ∀ τ, Tw T l τ →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) ∧
        ∀ s, FF ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) s = 0 := fun w => by
    by_cases hw : w ∈ T.S
    · obtain ⟨N, h⟩ := loc_N I T l hZ hX0 hF hw
      exact ⟨N, fun _ => h⟩
    · exact ⟨0, fun a => absurd a hw⟩
  choose N hN using hN
  choose ξ c f e g using fun w : Pl k => ex_even (ptV k w) (N w)
  obtain ⟨μ, hμ, h⟩ := glob_S (T.S ∪ G) (fun w => if w ∈ T.S then ξ w else 1)
    (fun w => by
      by_cases hw : w ∈ T.S
      · simpa only [if_pos hw] using c w
      · simp only [if_neg hw]; exact continuous_const)
    (fun w => by
      by_cases hw : w ∈ T.S
      · simpa only [if_pos hw] using f w
      · simp only [if_neg hw]; exact ⟨1, one_pos, fun a => by simp⟩)
  refine ⟨μ, hμ, fun w hw τ hτ => ?_, fun v hv hs => ?_⟩
  · rw [h w (Finset.mem_union_left _ hw), if_pos hw]
    exact hN w hw (ξ w) (c w) (e w) (g w) τ hτ
  · rw [h v (Finset.mem_union_right _ hv), if_neg hs]
theorem unramified_datum_of_spherical (I : In) {X Z : Isob k} {μ : Hecke k} {v : Pl k} (hX : SphI (twI μ X) v) (hZ : SphI Z v) : UnrS (TwistedTensorDatum X Z μ v) := by
  have hU : UnrS (isobaricSupport (twI μ X) v) := fun a m => exists_eq_ch_nu_of_mem_supI I hX a m
  simp only [TwistedTensorDatum, if_pos (And.intro hZ hU)]
  intro a ha
  obtain ⟨d, hd, ha⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, hc, ζ, hζ, rfl⟩ := exists_eq_tw_of_mem_tenL hd
  obtain ⟨x, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hX c hc
  rw [supp_tw (cc_cont (by rw [dim_charClass (nu_cont x)]; exact one_pos)) (dim_localComponentClass_pos I ζ v)] at ha
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨z, rfl⟩ := (sph_data I ζ v (hZ ζ hζ)).1 e he
  exact ⟨x + z, tw_cc_ch_nu_eq_ch_nu_add x z⟩
theorem tensorSphericalAtFinset_holds (I : In) : TensorSphericalAtFinset := by
  intro k _ _ n T hk hp
  have hA := segment_first_statement_holds
  have hB := segment_pole_count_holds
  have hC := segment_irreducible_product_holds
  have hG := segment_global_statement_of_inputs I
  have hκ : ∀ N' : ℕ, ∃ κ : ℕ, 1 ≤ N' → N' ≤ n → ∀ l : ArithProgressionWeights k, (∀ f, κ ≤ l.st f) → ∀ φ : CD T.S N',
      φ.Bd (n + 1) → IsNiceConverseDatum T l φ 2 → ∃ A, rank A = N' ∧ φ.Concl A := fun N' => by
    by_cases h : 1 ≤ N' ∧ N' ≤ n
    · obtain ⟨κ, hκ⟩ := I.convC k n N' T (n + 1) 2 hk h.1 h.2 hp; exact ⟨κ, fun _ _ => hκ⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose κ hκ using hκ
  refine ⟨(Finset.range (n + 1)).sup κ, fun l hl X Z A G hX hZ hX0 hZ0 hr hsX hFam hArch => ?_⟩
  have h1 : 1 ≤ rank X * rank Z := Nat.mul_le_mul (rank_ge_one' hX0) (rank_ge_one' hZ0)
  obtain ⟨μ, hμ, hst, hG1⟩ := exists_stable_twist_trivial_at I T l hZ hX0 hFam G
  obtain ⟨φ, hφ⟩ := dat_ex I hμ hX hZ hsX
  obtain ⟨B', hr', hc'⟩ := hκ _ h1 hr l
    (fun f => (Finset.le_sup (f := κ) (Finset.mem_range.2 (by omega))).trans (hl f)) φ
    (dat_bd I hA hG hμ hX hZ hX0 hsX hr φ hφ) (dat_nice I hC T l hX hZ hX0 hr hsX hFam hArch hμ hst φ hφ)
  refine ⟨_, dat_concl I hA hB hC hG hμ hX hZ hsX φ hφ hc' hr', fun v hv hvS hZv => ?_⟩
  have e1 := hG1 v hv hvS
  have el : lch (μ.pow (-1)) v = 1 := by
    rw [(localCharacter_zpow μ (-1) v).trans (zpow_neg_one (lch μ v)), e1]; exact @_root_.inv_one (Chr (ptV k v)) _
  refine sph_tw I el ((hc' v hvS).2.1 ?_)
  rw [hφ]
  exact unramified_datum_of_spherical I (sph_tw I e1 (hsX v hvS)) hZv
end AutomorphicTensorProduct.T1
namespace AutomorphicTensorProduct
theorem tensor_product_spherical_at_finset (I : In) : TensorSphericalAtFinset := T1.tensorSphericalAtFinset_holds I
end AutomorphicTensorProduct
end
end
