import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.BidualityOnOpens
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace QuotientModification
open IntegralElementClosure SchematicImageIsoOver

theorem aff_of_charts {r q M : ℕ} {W W₀ : SmallScheme₂} (C : Ch W r q M) (C₀ : Ch W₀ r 0 0) (tW : W ⟶ W₀)
    (hA : ∀ i, IsAffine (C.A i)) (hA₀ : ∀ i, IsAffine (C₀.A i))
    (hTr : ∀ i, ∃ ai : C.A i ⟶ C₀.A i, IsPullback ai (C.j i) (C₀.j i) tW) : IsAffineHom tW := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨i, y, hy⟩ := C₀.cov x
  obtain ⟨ai, sq⟩ := hTr i
  refine ⟨(C₀.j i).opensRange, ⟨y, hy⟩, isAffineOpen_opensRange _, ?_⟩
  have : tW ⁻¹ᵁ (C₀.j i).opensRange = (C.j i).opensRange := by
    ext w
    constructor
    · rintro ⟨y', hy'⟩
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y' w hy'
      refine ⟨sq.isoPullback.inv z, ?_⟩
      rw [← hz, ← Scheme.Hom.comp_apply, sq.isoPullback_inv_snd]
    · rintro ⟨u, rfl⟩
      refine ⟨ai u, ?_⟩
      rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
  rw [this]
  exact isAffineOpen_opensRange _

variable (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1]

theorem main (hW : BlowupTowerProperties) (hWp : StWp) (hI : StInt) : StMod Λ l := by
  intro R _ hl r q M f h W π C hC T₀ _ p hLoc
  let h₀ : Fin 0 → Γ(Sp R, ⊤) := Fin.elim0
  obtain ⟨W₀, π₀, C₀, hC₀⟩ := hW.ex 0 f h₀
  obtain ⟨hprj, hprop⟩ := hWp.proj C₀ hC₀
  have hpb : UniversalPushforwardBaseChange Λ π₀ := properBaseChange_of_isProj (n := l ^ 1) (by simpa using hl) hprj
  let C' : Ch W r 0 M :=
    { A := C.A, j := C.j, op := C.op, cov := C.cov, c := C.c, v := fun _ => Fin.elim0, one := C.one,
      ov := C.ov, rel := fun i k B a b hab => ⟨(C.rel i k B a b hab).1, fun m => m.elim0⟩ }
  have hSol : C'.Sol π f h₀ := fun i => ⟨(hC.1 i).1, (hC.1 i).2.1, fun a => a.elim0⟩
  obtain ⟨tW, htW, hTr⟩ := hW.map C₀ C' (Nat.zero_le M) hC₀ hSol
  have hTr' : ∀ i, ∃ ai : C.A i ⟶ C₀.A i, IsPullback ai (C.j i) (C₀.j i) tW ∧
      ∀ k, fn ai (C₀.c i k) = C.c i k := fun i =>
    let ⟨a, h1, h2, _⟩ := hTr i; ⟨a, h1, h2⟩
  obtain ⟨hAff, -, -, -, hIso⟩ := hW.chart C hC
  obtain ⟨hAff₀, -⟩ := hW.chart C₀ hC₀
  have hA : ∀ i, IsAffine (C.A i) := fun i =>
    have := hAff i; isAffine_of_isAffineHom (C.j i ≫ π)
  have hA₀ : ∀ i, IsAffine (C₀.A i) := fun i =>
    have := hAff₀ i; isAffine_of_isAffineHom (C₀.j i ≫ π₀)
  have : IsAffineHom tW := aff_of_charts C C₀ tW hA hA₀ fun i =>
    let ⟨a, h1, _⟩ := hTr' i; ⟨a, h1⟩
  let fst₂ := pullback.fst p π₀
  let snd₂ := pullback.snd p π₀
  have hp₂ : IsPullback snd₂ fst₂ π₀ p := (IsPullback.of_hasPullback p π₀).flip
  have hfst : UniversalPushforwardBaseChange Λ fst₂ := hpb.bc hp₂
  let g₁ := pullback.fst snd₂ tW
  let sn₁ := pullback.snd snd₂ tW
  have hP : IsPullback sn₁ g₁ tW snd₂ := (IsPullback.of_hasPullback snd₂ tW).flip
  let fs := g₁ ≫ fst₂
  have hw : sn₁ ≫ π = fs ≫ p := by
    rw [← htW, reassoc_of% hP.w, hp₂.w]; simp only [fs, Category.assoc]
  have hext : ∀ (Z : SmallScheme₂) (a b : Z ⟶ pullback snd₂ tW), a ≫ fs = b ≫ fs → a ≫ sn₁ = b ≫ sn₁ →
      a = b := by
    intro Z a b h1 h2
    refine hP.hom_ext h2 (hp₂.hom_ext ?_ (by simpa only [fs, Category.assoc] using h1))
    simp only [Category.assoc, ← hP.w, reassoc_of% h2]
  let O : T₀.Opens := ⨆ k, T₀.basicOpen (fn p (f k))
  let Vc : (Sp R).Opens := ⨆ k, (Sp R).basicOpen (f k)
  have hgen : ∀ {Y : SmallScheme₂} (t : Fin r → Γ(Y, ⊤)),
      ((⨆ k, Y.basicOpen (t k) : Y.Opens) : Set Y) = (Zer t)ᶜ := by
    intro Y t
    ext x
    rw [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup]
    simp [Zer]
  have hOs : (O : Set T₀) = (Zer (pullbackSectionTuple p f))ᶜ := hgen _
  have hVs : (Vc : Set (Sp R)) = (Zer f)ᶜ := hgen _
  have hiso := hIso Vc hVs
  have hO : ∀ x ∈ O, p x ∈ Vc := by
    intro x hx
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨k, ?_⟩
    rw [fn, ← Scheme.preimage_basicOpen_top] at hk
    exact hk
  obtain ⟨aW, haW⟩ := exists_lift hiso (O.ι ≫ p) fun z => hO _ z.2
  let σ₂ : O.toScheme ⟶ pullback p π₀ := pullback.lift O.ι (aW ≫ tW) (by
    rw [Category.assoc, htW, haW])
  have hσ₂f : σ₂ ≫ fst₂ = O.ι := pullback.lift_fst _ _ _
  have hσ₂s : σ₂ ≫ snd₂ = aW ≫ tW := pullback.lift_snd _ _ _
  let σ₁ : O.toScheme ⟶ pullback snd₂ tW := pullback.lift σ₂ aW hσ₂s
  have hσ₁g : σ₁ ≫ g₁ = σ₂ := pullback.lift_fst _ _ _
  have hσ₁s : σ₁ ≫ sn₁ = aW := pullback.lift_snd _ _ _
  have hσ₁ : σ₁ ≫ fs = O.ι := by simp only [fs]; rw [reassoc_of% hσ₁g, hσ₂f]
  have hcp : IsCompact (O : Set T₀) := by
    simp only [O, TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun k => isCompact_basicOpen T₀ isCompact_univ _
  have : CompactSpace O.toScheme := isCompact_iff_compactSpace.mp hcp
  have : IsSeparated π₀ := inferInstance
  have : QuasiCompact π₀ := inferInstance
  have : QuasiCompact (σ₁ ≫ fs) := by rw [hσ₁]; infer_instance
  have : QuasiCompact σ₁ := .of_comp σ₁ fs
  let ι := σ₁.imageι
  let σT := σ₁.toImage
  have hσT : σT ≫ ι = σ₁ := σ₁.toImage_imageι
  have : IsAffineHom g₁ := isAffineHom_isStableUnderBaseChange.of_isPullback hP ‹IsAffineHom tW›
  have hint : IsIntegralHom (ι ≫ g₁) := by
    refine GlobalIntegrality.int_glob hI C C₀ hC hC₀ tW htW hTr' p fst₂ snd₂ hp₂.w sn₁ g₁ hP ι hLoc
      (Set.range σT) ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 z.2
      refine ⟨k, ?_⟩
      rw [fn, ← Scheme.preimage_basicOpen_top] at hk
      have h1 : σT ≫ ι ≫ g₁ ≫ fst₂ ≫ p = O.ι ≫ p := by
        rw [reassoc_of% hσT, reassoc_of% hσ₁g, reassoc_of% hσ₂f]
      rw [← Scheme.Hom.comp_apply, h1]
      exact hk
    · intro V s d hs h0
      exact reg_of_dense σT (toImage_inj σ₁) V s d hs h0
  have hPBC : UniversalPushforwardBaseChange Λ ((ι ≫ g₁) ≫ fst₂) := (universalPushforwardBaseChange_integral (ι ≫ g₁)).comp hfst
  refine ⟨σ₁.image, ι ≫ fs, ι ≫ sn₁, ?_, ?_, ?_⟩
  · simpa only [fs, Category.assoc] using hPBC
  · intro W' hW'
    obtain rfl : W' = O := TopologicalSpace.Opens.ext (hW'.trans hOs.symm)
    exact isoOver p fs sn₁ hw hext ι O hiso hO σT (by rw [reassoc_of% hσT, hσ₁])
  · rw [Category.assoc, hw]; simp only [fs, Category.assoc]
end QuotientModification
theorem stMod (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] (hW : BlowupTowerProperties) (hWp : StWp) (hI : StInt) :
    StMod Λ l := QuotientModification.main Λ l hW hWp hI
end EtaleDuality
