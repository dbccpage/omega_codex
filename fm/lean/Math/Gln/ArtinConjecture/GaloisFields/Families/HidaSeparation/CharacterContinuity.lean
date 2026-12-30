import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.PolynomialStatements
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.LimitAndFiniteness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointSeparation
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointSeparation
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

lemma ker_open {G : Type} [CommGroup G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] (μ : G →* (Ql p)ˣ)
    (hc : Continuous fun x => (μ x : Ql p)) (hμ : IsOfFinOrder μ) : IsOpen (μ.ker : Set G) := by
  obtain ⟨N, hN, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  have hfin : {z : Ql p | z ^ N = 1 ∧ z ≠ 1}.Finite :=
    (Polynomial.nthRoots N (1 : Ql p)).toFinset.finite_toSet.subset fun z hz => by
      simp only [Multiset.mem_toFinset, Finset.mem_coe, Polynomial.mem_nthRoots hN]
      exact hz.1
  have : (μ.ker : Set G)ᶜ = (fun x => (μ x : Ql p)) ⁻¹' {z : Ql p | z ^ N = 1 ∧ z ≠ 1} := by
    ext g
    simp only [Set.mem_compl_iff, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨?_, fun h1 => h (Units.val_eq_one.1 h1)⟩
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, e]
      simp
    · intro h h1
      exact h.2 (by rw [h1]; simp)
  rw [← isClosed_compl_iff, this]
  exact hfin.isClosed.preimage hc

lemma cont_char {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime]
    [ArtinSoluble.IsFiniteZpModule p G] [ArtinSoluble.PComplete p O] (f : ArtinSoluble.Iwasawa O G →+* Ql p) (μ : G →* (Ql p)ˣ)
    (hc : Continuous fun x => (μ x : Ql p)) (hμ : IsOfFinOrder μ)
    (hO : ∀ o : O, ‖f (algebraMap O _ o)‖ ≤ 1) (hg : ∀ g, f (ArtinSoluble.Iwasawa.of O g) = μ g)
    (hp : ‖(p : Ql p)‖ < 1)
    {x : ℕ → ArtinSoluble.Iwasawa O G} {y : ArtinSoluble.Iwasawa O G} (hy : IsIwasawaUltralimit p x y) :
    Tendsto (fun n => f (x n)) NatHyperfilter₂ (𝓝 (f y)) := by
  let U : OpenSubgroup G := ⟨μ.ker, ker_open μ hc hμ⟩
  have hker : ∀ a, ArtinSoluble.Iwasawa.proj U a = 0 → f a = 0 := by
    intro a ha
    have h1 : a ∈ ArtinSoluble.Iwasawa.augIdeal O (U : Set G) := by
      rw [← ArtinSoluble.Iwasawa.ker_proj U]
      exact ha
    have h2 : ArtinSoluble.Iwasawa.augIdeal O (U : Set G) ≤ RingHom.ker f := by
      refine ArtinSoluble.Iwasawa.augIdeal_le.2 fun g hg' => ?_
      have : μ g = 1 := hg'
      rw [RingHom.mem_ker, map_sub, hg, this, map_one]
      simp
    exact h2 h1
  have hb : ∀ a, ‖f a‖ ≤ 1 := by
    intro a
    obtain ⟨b, hb, hn⟩ : ∃ b : ArtinSoluble.Iwasawa O G, ArtinSoluble.Iwasawa.proj U b = ArtinSoluble.Iwasawa.proj U a ∧ ‖f b‖ ≤ 1 := by
      induction ArtinSoluble.Iwasawa.proj U a using ArtinSoluble.Iwasawa.Level.induction with
      | single g o =>
        refine ⟨algebraMap O _ o * ArtinSoluble.Iwasawa.of O g, ?_, ?_⟩
        · rw [map_mul, AlgHom.commutes, ArtinSoluble.Iwasawa.proj_of]; simp
        · rw [map_mul, norm_mul, hg, ArtinGaloisProofs.F8E_7a.fin_ord_norm (x := ((μ g : (Ql p)ˣ) : Ql p)) ?_, mul_one]
          · exact hO o
          · obtain ⟨N, hN, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
            refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, ?_⟩
            rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, e]; simp
      | add a b ha hb =>
        obtain ⟨y, hy, hn⟩ := ha
        obtain ⟨z, hz, hm⟩ := hb
        exact ⟨y + z, by rw [map_add, hy, hz], by
          rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn hm)⟩
    have h := hker (a - b) (by rw [map_sub, hb, sub_self])
    have e : f a = f (a - b) + f b := by rw [← map_add, sub_add_cancel]
    rw [e, h, zero_add]
    exact hn
  exact ArtinGaloisProofs.EisensteinLimitFiniteness.tendsto_of_isIwasawaUltralimit₂ p f hb hp (fun k => ⟨U, fun a ha => by rw [hker a ha, norm_zero]; positivity⟩) hy

theorem character_continuity_holds : QCont := by
  unfold QCont
  intro _ hH B D c 𝔊 φ0 𝓕 b Z hZ χ y Fs hA a a0 ha
  obtain ⟨-, hO, hS, -⟩ := hH
  obtain ⟨⟨m, ⟨e⟩⟩, -, -, -, -, hTo, -⟩ := hS B D c
  have := ArtinGaloisProofs.EisensteinLimitFiniteness.isFiniteZpModule_Wg e
  obtain ⟨f, hf⟩ := (hTo b).exists
  obtain ⟨⟨hdom, hdvr, hcomp, -, hunit, -⟩, -⟩ := hO B b.c'
  have hpm : (B.p : b.c'.O) ∈ IsLocalRing.maximalIdeal b.c'.O := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have h1 := (hunit _).1 hu
    have h2 : ((B.p : b.c'.O) : Ql B.p) = (B.p : Ql B.p) := by push_cast; rfl
    rw [h2, ArtinGaloisProofs.EisensteinLimitFiniteness.norm_p] at h1
    have h3 : (1 : ℝ) < B.p := by exact_mod_cast (Fact.out : B.p.Prime).one_lt
    have h4 : (B.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h3
    linarith
  have : ArtinSoluble.PComplete B.p b.c'.O := ArtinSoluble.PComplete.of_mem _ hpm
  have hbB : ∀ s, Z.bB (f s) = Z.bT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s) := by
    intro s
    simp only [Over.bB, Over.bT, RingHom.comp_apply, hZ.1 f hf s]
  have hg : ∀ g : WeightGroup D, (y.comp Z.bB) (ArtinSoluble.Iwasawa.of b.c'.O g) = χ.μ g := by
    intro g
    have e1 : (ArtinSoluble.Iwasawa.of b.c'.O g : WeightIwasawaAlgebra D b.c') = f (inW D c (ArtinSoluble.Iwasawa.of c.O g)) := by
      rw [← RingHom.comp_apply f, hf.1, ArtinSoluble.Iwasawa.mapCoeff_of]
    have e2 : inW D c (ArtinSoluble.Iwasawa.of c.O g) = gl ((g, 1) : WeightGroup D × Dg D) := by
      simp [inW, iwasawaAlgebraMap, ArtinSoluble.Iwasawa.push_of, ArtinSoluble.Iwasawa.mapCoeff_of, gl]
      rfl
    rw [RingHom.comp_apply, e1, e2, hbB]
    have := hA.2.2.2.1.2.1 (g, 1)
    simp only [RingHom.comp_apply] at this
    rw [this, map_one, Units.val_one, mul_one]
  exact cont_char (y.comp Z.bB) χ.μ χ.cμ hA.2.2.1
    (fun o => by rw [RingHom.comp_apply, hA.1 o]; exact ArtinGaloisProofs.F8E_7a.O_le o) hg ArtinGaloisProofs.EisensteinLimitFiniteness.norm_p_lt ha

end ArtinGaloisProofs.PointSeparation
