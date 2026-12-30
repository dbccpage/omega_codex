import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.HeightProperties
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.UnimodularityFromLattice
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.QuadraticAdeleCocompact
open NumberField Matrix Set Topology IsDedekindDomain ArtinGalois.UGrp ArtinGalois.QuasiSplitUnitaryReduction

section quad
variable {R : Type} [CommRing R] [TopologicalSpace R] {a : R}

def hQ : Q R a ≃ₜ R × R where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

instance [T2Space R] : T2Space (Q R a) := (hQ (a := a)).symm.t2Space
instance [LocallyCompactSpace R] : LocallyCompactSpace (Q R a) := (hQ (a := a)).isClosedEmbedding.locallyCompactSpace
instance [SecondCountableTopology R] : SecondCountableTopology (Q R a) := (hQ (a := a)).secondCountableTopology

theorem cont_mk {X : Type} [TopologicalSpace X] {f : X → Q R a} (h1 : Continuous fun x => (f x).re)
    (h2 : Continuous fun x => (f x).im) : Continuous f := continuous_induced_rng.2 (h1.prodMk h2)

instance [IsTopologicalRing R] : ContinuousStar (Q R a) := ⟨cont_mk
  (by simp only [QuadraticAlgebra.re_star]; fun_prop) (by simp only [QuadraticAlgebra.im_star]; fun_prop)⟩
end quad

variable {Kp : Type} [Field Kp] [NumberField Kp]

instance countable_quadraticExtension (d : Kp) : Countable (Q Kp d) :=
  Function.Injective.countable (f := fun z : Q Kp d => (z.re, z.im)) fun x y h => QuadraticAlgebra.ext
    (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem φd_re (d : Kp) (q : Q Kp d) : (φd d q).re = algebraMap Kp (A Kp) q.re := rfl
theorem φd_im (d : Kp) (q : Q Kp d) : (φd d q).im = algebraMap Kp (A Kp) q.im := rfl

theorem φd_star (d : Kp) (q : Q Kp d) : φd d (star q) = star (φd d q) := quadraticRingMap_star _ _ q

theorem zero_of_small {c : Kp} (h2 : (algebraMap Kp (A Kp) c).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ Kp)
    (h1 : ∀ i, |(mixedEmbedding.latticeBasis Kp).repr (GT.San.Xi (algebraMap Kp (A Kp) c)).1 i| < 1) : c = 0 := by
  obtain ⟨o, ho⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of (q := c) fun v => by
    have := h2 v
    simpa [AutomorphicRepresentationsGL.ev_alg] using (show ‖AutomorphicRepresentationsGL.ev v (algebraMap Kp (AutomorphicRepresentationsGL.FiniteAdeles₄ Kp) c)‖ ≤ 1 from this)
  have hm : mixedEmbedding Kp c ∈ Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis Kp)) :=
    (mixedEmbedding.mem_span_latticeBasis Kp).2 ⟨o, by rw [← ho]; rfl⟩
  have hz : mixedEmbedding Kp c = 0 := by
    refine (mixedEmbedding.latticeBasis Kp).ext_elem fun i => ?_
    obtain ⟨n, hn⟩ := ((mixedEmbedding.latticeBasis Kp).mem_span_iff_repr_mem ℤ _).1 hm i
    have := h1 i
    rw [GT.San.Xi_alg, ← hn] at this
    have n0 : n = 0 := by
      have h' : |(n : ℝ)| < 1 := by simpa using this
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h')
    simp [← hn, n0]
  exact mixedEmbedding_injective Kp (hz.trans (map_zero _).symm)

theorem fin_princ {C : Set (A Kp)} (hC : IsCompact C) : {c : Kp | algebraMap Kp (A Kp) c ∈ C}.Finite := by
  let H := AdeleRing.principalSubgroup (𝓞 Kp) Kp
  let O : Set (A Kp) := {a | a.2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ Kp} ∩
    ⋂ i, {a | |(mixedEmbedding.latticeBasis Kp).repr (GT.San.Xi a).1 i| < 1}
  have hO : IsOpen O := (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_snd (X := InfiniteAdeleRing Kp) (Y := AutomorphicRepresentationsGL.FiniteAdeles₄ Kp))).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt ((((mixedEmbedding.latticeBasis Kp).coord i).continuous_of_finiteDimensional.comp
      (continuous_fst.comp GT.San.Xi.continuous)).abs) continuous_const)
  have : DiscreteTopology H := discreteTopology_of_isOpen_singleton_zero (isOpen_induced_iff.2 ⟨O, hO, by
    ext ⟨_, c, rfl⟩
    constructor
    · rintro ⟨h2, h1⟩
      have h1' := fun i => Set.mem_iInter.1 h1 i
      exact Subtype.ext (by rw [zero_of_small h2 h1']; exact map_zero _)
    · intro e
      have e' : algebraMap Kp (A Kp) c = 0 := congrArg Subtype.val e
      show algebraMap Kp (A Kp) c ∈ O
      rw [e', ← map_zero (algebraMap Kp (A Kp))]
      refine ⟨?_, Set.mem_iInter.2 fun i => ?_⟩
      · show (algebraMap Kp (AutomorphicRepresentationsGL.FiniteAdeles₄ Kp) 0) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ Kp
        rw [map_zero]; exact zero_mem _
      · show |_| < (1 : ℝ)
        rw [GT.San.Xi_alg]; simp⟩)
  have hc : IsClosed (H : Set (A Kp)) := AddSubgroup.isClosed_of_discrete
  have hd : DiscreteTopology ((H : Set (A Kp))) := this
  have := (hC.inter_right hc).finite (hd.of_subset Set.inter_subset_right |> fun h => isDiscrete_iff_discreteTopology.2 h)
  exact (this.preimage (AdeleRing.algebraMap_injective (𝓞 Kp) Kp).injOn).subset fun c hc => ⟨hc, c, rfl⟩

theorem fin_rat (d : Kp) {C : Set (AKd d)} (hC : IsCompact C) : {q : Q Kp d | φd d q ∈ C}.Finite := by
  have h := (fin_princ (hC.image continuous_re)).prod (fin_princ (hC.image continuous_im))
  refine Set.Finite.of_finite_image (f := fun z : Q Kp d => (z.re, z.im)) (h.subset ?_)
    fun x _ y _ e => QuadraticAlgebra.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨⟨_, hq, rfl⟩, ⟨_, hq, rfl⟩⟩

theorem cocpt (d : Kp) : ∃ C : Set (AKd d), IsCompact C ∧ ∀ x, ∃ q, x + φd d q ∈ C := by
  obtain ⟨C, c1, c2⟩ := GT.San.D0_compact (K := Kp)
  refine ⟨hQ ⁻¹' (C ×ˢ C), hQ.isCompact_preimage.2 (c1.prod c1), fun x => ?_⟩
  obtain ⟨a, ha⟩ := GT.San.exists_rep x.re
  obtain ⟨b, hb⟩ := GT.San.exists_rep x.im
  refine ⟨⟨a, b⟩, ?_, ?_⟩
  · show x.re + algebraMap Kp (A Kp) a ∈ C
    rw [add_comm]; exact c2 ha
  · show x.im + algebraMap Kp (A Kp) b ∈ C
    rw [add_comm]; exact c2 hb

end ArtinGaloisProofs.QuadraticAdeleCocompact
