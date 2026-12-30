import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.HeckeCoefficientBaseChange
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.r15_1a

theorem baseChange_heckeCombination {p : ℕ} [Fact p.Prime] {D D' : Setting p} {k : PadicCoefficientRing₂ p} {m m' : ℕ} {X' : Fam D' k m'} {B : Fam D k m}
    {s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m} (β : HeckeBaseChangeHom₃ X' B s) {L : Type} [Field L] [IsAlgClosed L] (ι : B.T →+* L)
    (hι : Function.Injective ι) (t : Place p × ℕ →₀ ℤ)
    (ht : ∀ v ∈ t.support, Tame v.1 ∧ v.1 ∉ B.lev ∧ v.1 ∉ X'.lev ∧ v.1.resDeg D'.K = 1 * v.1.resDeg D.K) :
    β.b (X'.op t) = B.op t := by
  unfold Fam.op
  rw [map_finsuppSum]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2, h3, h4⟩ := ht v hv
  have := eq_of_powRoots_one ι hι (β.pow v.1 h1 h2 h3 1 h4)
  simp only
  rw [map_zsmul, this, Polynomial.coeff_map]


section
variable {p : ℕ} [Fact p.Prime] {𝓦 : FamilySystem p} (𝔰 : CyclicExtensionSetting 𝓦)

theorem sigma0 : (𝔰.Φ.e.comp 𝔰.Φ.σ).comp (toHat _) = 𝔰.Φ.eT.comp (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) _) :=
  RingHom.ext fun s => congrArg 𝔰.Φ.e (𝔰.Φ.hσ.2 s)

theorem sheet_root (hAlg : Alg) (hL : 𝓦.Laws) (hDown : 𝔰.Down) (hy0 : 𝔰.Sheet 𝔰.y₀)
    {P : (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i))[X]} {t : Place p × ℕ →₀ ℤ}
    (ht : ∀ v ∈ t.support, Tame v.1 ∧ 𝔰.C.Split v.1)
    (hF : ∀ j (ι : (𝓦.X 𝔰.i 𝔰.k j).T →+* 𝔰.Φ.𝕂), (𝓦.X 𝔰.i 𝔰.k j).ram = ∅ →
      (∀ v ∈ t.support, v.1 ∉ (𝓦.X 𝔰.i 𝔰.k j).lev) → Function.Injective ι →
      ι.comp (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) _) = 𝔰.Φ.eT.comp (algebraMap _ _) →
      P.eval₂ (𝔰.Φ.eT.comp (algebraMap _ _)) (ι ((𝓦.X 𝔰.i 𝔰.k j).op t)) = 0 ∧
      (ι ((𝓦.X 𝔰.i 𝔰.k j).op t) = 𝔰.Φ.eT ((𝓦.Y 𝔰.i 𝔰.k).op t) → ∀ β', 𝓦.isBC 𝔰.h 𝔰.k j β' →
        ι.comp β'.b = 𝔰.Φ.eT.comp (𝓦.bc 𝔰.h 𝔰.k).b))
    (y : Hat 𝔰.a'.P →+* 𝔰.Φ.𝕂) (hy : 𝔰.Sheet y) (hu : 𝔰.Unram y) :
    P.eval₂ (𝔰.Φ.eT.comp (algebraMap _ _)) (y (toHat _ ((𝓦.Y 𝔰.i' 𝔰.k).op t))) = 0 ∧
      (y (toHat _ ((𝓦.Y 𝔰.i' 𝔰.k).op t)) = 𝔰.Φ.eT ((𝓦.Y 𝔰.i 𝔰.k).op t) → y = 𝔰.y₀) := by
  have hE := hL.ext 𝔰.h
  obtain ⟨-, -, -, huA', -⟩ := hatFacts hAlg (𝓦.Y 𝔰.i' 𝔰.k) 𝔰.a'.P (prime_mem_axisPrime _)
  have hs0 := sigma0 𝔰

  set σ0 := (𝔰.Φ.e.comp 𝔰.Φ.σ).comp (toHat _) with hσ0
  have hinj0 : Function.Injective σ0 := by
    rw [hs0]; exact (eT_inj 𝔰 hAlg).comp (𝓦.Y 𝔰.i 𝔰.k).cover.2.2.2.2
  have hc1 : ∀ s, (y.comp (toHat _)) (algebraMap _ _ s) = σ0 (𝓦.sm 𝔰.h 𝔰.k s) := by
    intro s
    have h1 := congrArg (fun f => f (toHat _ s)) hy.1
    simp only [RingHom.comp_apply] at h1
    rw [𝔰.hσ'.2, 𝔰.hsh.2] at h1
    exact h1
  have hc2 : ∀ a, (y.comp (toHat _)) (𝔰.γ a) = (y.comp (toHat _)) a := by
    intro a
    have h1 := congrArg (fun f => f (toHat _ a)) hy.2
    simp only [RingHom.comp_apply] at h1
    rw [𝔰.hγ.2] at h1
    exact h1
  have hc3 : RingHom.ker (y.comp (toHat _)) ≤ 𝔰.a'.P := by
    intro a ha
    by_contra hn
    have := ((huA' a).2 hn).map y
    have h0 : y (toHat _ a) = 0 := RingHom.mem_ker.1 ha
    rw [h0] at this
    exact not_isUnit_zero this
  obtain ⟨j, β, ι, hbc, hιi, hια, hιb, hlev, htw⟩ := 𝔰.desc 𝔰.Φ.𝕂 σ0 (y.comp (toHat _)) hinj0 hc1 hc2 hc3
  have hram := hDown y hy hu σ0 j β ι ⟨hbc, hιi, hια, hιb, hlev, htw⟩ rfl
  have hlv : ∀ v ∈ t.support, v.1 ∉ (𝓦.X 𝔰.i 𝔰.k j).lev :=
    fun v hv h => hlev _ h (fun g hg => (ht v hv).2 g (Place.I_le_D _ hg))
  obtain ⟨h1, h2⟩ := hF j ι hram hlv hιi (hια.trans hs0)
  have hop : β.b ((𝓦.Y 𝔰.i' 𝔰.k).op t) = (𝓦.X 𝔰.i 𝔰.k j).op t :=
    baseChange_heckeCombination β ι hιi t fun v hv => ⟨(ht v hv).1, hlv v hv, by rw [hL.lev]; exact fun h => h,
      resDeg_split hE 𝔰.cuts (ht v hv).2⟩
  have hyt : y (toHat _ ((𝓦.Y 𝔰.i' 𝔰.k).op t)) = ι ((𝓦.X 𝔰.i 𝔰.k j).op t) := by
    rw [← hop]; exact (RingHom.congr_fun hιb _).symm
  refine ⟨hyt ▸ h1, fun he => ?_⟩
  have h3 := h2 (hyt ▸ he) β hbc
  have hT : y.comp (toHat _) = 𝔰.y₀.comp (toHat _) := by
    rw [← hιb, h3]
    exact RingHom.ext fun a => congrArg 𝔰.Φ.e (𝔰.hbh.2 a).symm
  have hS : y.comp 𝔰.σ' = 𝔰.y₀.comp 𝔰.σ' := hy.1.trans hy0.1.symm
  obtain ⟨-, -, hHF, -⟩ := hAlg.2
  have := (𝓦.Y 𝔰.i' 𝔰.k).cover.2.2.2.1
  have hcl := ((hHF (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) (𝓦.Y 𝔰.i' 𝔰.k).T (und 𝔰.a'.P _ _)).1 𝔰.a'.P 𝔰.σ' 𝔰.hσ').2.1
  have hle : Subring.closure (Set.range 𝔰.σ' ∪ Set.range (toHat 𝔰.a'.P)) ≤ RingHom.eqLocus y 𝔰.y₀ := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact RingHom.congr_fun hS a
    · exact RingHom.congr_fun hT a
  rw [hcl] at hle
  exact RingHom.ext fun z => hle (Subring.mem_top z)
end
end ArtinGaloisProofs.r15_1a
