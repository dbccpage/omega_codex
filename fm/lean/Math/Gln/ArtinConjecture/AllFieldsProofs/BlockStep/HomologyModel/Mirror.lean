import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.MirrorMatrices
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsInLimit
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.TwistRings
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsTransfer
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.DiscLetters
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.SimpleZeroStability
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.Measures
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.UniversalComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

theorem mem_bot_smul_top {A Mo : Type} [CommRing A] [AddCommGroup Mo] [Module A Mo] (x : Mo) :
    x ∈ (⊥ : Ideal A) • (⊤ : Submodule A Mo) ↔ x = 0 := by
  rw [Submodule.bot_smul, Submodule.mem_bot]

theorem not_isUnit_of_sub_one {R Q : Type} [CommRing R] [Nontrivial R] [Monoid Q] (q : Q) :
    ¬ IsUnit (MonoidAlgebra.of R Q q - 1) := by
  intro hu
  have := hu.map (MonoidAlgebra.lift R R Q 1)
  simp at this

theorem isLocalHom_algebraMap_grp {R Q : Type} [CommRing R] [Monoid Q] :
    IsLocalHom (algebraMap R (MonoidAlgebra R Q)) :=
  ⟨fun a ha => by simpa using ha.map (MonoidAlgebra.lift R R Q 1)⟩

open ArtinSoluble.Iwasawa ArtinAllFields.EF.BlockStep₂.Dv in
theorem mirror (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y.Ok) (nb : y.Numbered) (disc : f' (𝔯'.x y.disc) ≠ 0) {h : ℕ} {Z : ZetaOperators h F 𝔯'.Λ} {c : 𝔯'.Λ} (hc : f' c ≠ 0) (rep : IsRep C f' 𝔫 y Z c) :
    ∀ T, IsDeepModulus C.S T → ∀ (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) (A : Type) [CommRing A] (j : k →+* A) (g : Iwasawa 𝔯'.Λ (ClassGroupModTorsion T) →+* A),
      (∀ c, g (algebraMap 𝔯'.Λ _ c) = j (f' c)) → ∃ a b : List (LocallyConstant (ClassGroupModTorsion T) ℤ) → Matrix (Fin h) (Fin h) A, ∀ x y, p - 1 ∣ x.length →
        ((Z T).map (fun μ => g (CyclicPatchedModules.integ (mapCoeff _ (algebraMap 𝔯'.Λ _) μ) fun c => (η c).toAdd.val • of 𝔯'.Λ c)) * (x.map (Z.at_ (j ∘ f'))).prod + (Z T).map g * a x) *
          (y.map (Z.at_ (j ∘ f'))).prod * (Z T).map g = (Z T).map g * (x.map (Z.at_ (j ∘ f'))).prod * b y := by
  intro T hT η A _ j g hg
  classical
  obtain ⟨w⟩ := Rings.nonempty_iwasawaLimitData 𝔯' (ClassGroupModTorsion T)
  have hφf : ∀ a, w.hom.f a = algebraMap 𝔯'.Λ (Iwasawa 𝔯'.Λ (ClassGroupModTorsion T)) a := fun a => rfl
  have hk : ∀ a, f' a = 0 → g (w.hom.f a) ∈ (⊥ : Ideal A) := fun a ha => by
    rw [hφf, hg, ha, map_zero]; exact Submodule.zero_mem _
  obtain ⟨deg, -, H⟩ := rep
  obtain ⟨s, t, hs, ht, hsd, hdt, hst, hts, hZ⟩ := H w.rings w.hom A g ⊥ hk
  simp only [mem_bot_smul_top] at hsd hdt hst hts hZ
  have hunit : ∀ e, f' e ≠ 0 → IsUnit (g (w.hom.f e)) := fun e he => by
    rw [hφf, hg]; exact (Ne.isUnit he).map j
  let ψ : ClassGroupModTorsion T →* StageRingProduct w.rings.R := (𝔯'.of (ClassGroupModTorsion T)).comp invMonoidHom
  let χ : F.G →* (Iwasawa 𝔯'.Λ (ClassGroupModTorsion T))ˣ := (Iwasawa.of 𝔯'.Λ (G := ClassGroupModTorsion T)).toHomUnits.comp (invMonoidHom.comp (toG T).toMonoidHom)
  have hχ : ∀ a, (χ a : w.rings.Λ) = w.rings.x (ψ (toG T a)) := fun a => (w.of _).symm
  have small : ∀ a i, ¬ IsUnit (ψ a i - 1) := fun a i => by
    have := (inferInstance : IsSt p (𝔯'.R i.1)).isLocal
    exact not_isUnit_of_sub_one _
  have ok₁ : (y.map w.hom.sq).Ok := ⟨ok.deep, w.st, fun i => by
    have : IsLocalHom (w.hom.φ i).toRingHom := isLocalHom_algebraMap_grp
    exact HomotopyMultiplicities.small_map (ok.small i) (w.hom.φ i).toRingHom⟩
  have hV : C.IsBasic 𝔫 (V₀ C w.rings 𝔫) := fun i => ⟨Unit, ⟨Iso.refl _⟩⟩
  have ch₁ : (p : A) = 0 := by rw [← map_natCast j, ch, map_zero]
  obtain ⟨r, B', W', X', i₁, π₁, Φ, dZ, op, core, hop, hdZ⟩ :=
    C.exists_core (𝔯 := w.rings) g 𝔫 pos ch₁ ok₁ hT ψ small hχ hV
  obtain ⟨cc, hcc⟩ := hdZ η
  obtain ⟨a, b, Hab⟩ := core_matrices core (Fact.out : p.Prime).one_lt deg s t hs ht hsd hdt (hunit c hc) (fun i => sub_eq_zero.mp (hst i))
    (fun i => by obtain ⟨e, a, b, he, hab⟩ := hts i; exact ⟨_, a, b, hunit e he, hab⟩) cc
  have χsmall : (∀ a, ¬ IsUnit ((χ a : w.rings.Λ) - 1)) ∧ ∀ a, toG T a = 1 → χ a = 1 := by
    refine ⟨fun a hu => ?_, fun a ha => ?_⟩
    · have hχa : ((χ a : Iwasawa 𝔯'.Λ (ClassGroupModTorsion T))) = of 𝔯'.Λ ((toG T a)⁻¹) := rfl
      rw [hχa] at hu
      simpa using hu.map (aug 𝔯'.Λ (ClassGroupModTorsion T))
    · simp [χ, ha]
  have hint : ∀ μ : Iwasawa 𝔯'.Λ (ClassGroupModTorsion T), CyclicPatchedModules.integ (mapCoeff _ (algebraMap 𝔯'.Λ (Iwasawa 𝔯'.Λ (ClassGroupModTorsion T))) μ) (fun c => of 𝔯'.Λ c) = μ := by
    intro μ
    have e : wt (fun _ : ClassGroupModTorsion T => (1 : 𝔯'.Λ)) μ = μ :=
      ext_integ fun l' hl' => by
        rw [integ_wt μ (ArtinAllFields.CyclicPatchedModules.isLetter_const 1) hl']
        congr 1; funext x; simp
    calc _ = wt (fun _ : ClassGroupModTorsion T => (1 : 𝔯'.Λ)) μ := by simp [wt]
      _ = μ := e
  have hlet : ∀ l : LocallyConstant (ClassGroupModTorsion T) ℤ, Z.at_ (j ∘ f') l = ms deg s t (op l).E := by
    intro l
    obtain ⟨hl, hil⟩ := letter_int (O := Iwasawa 𝔯'.Λ (ClassGroupModTorsion T)) l
    have key : (Z T).map (fun μ => g (CyclicPatchedModules.integ (mapCoeff _ w.hom.f μ) fun c => ((l c : ℤ) : Iwasawa 𝔯'.Λ (ClassGroupModTorsion T)))) = Z.at_ (j ∘ f') l := by
      ext u v
      simp only [Matrix.map_apply, ZetaOperators.at_, Function.comp_apply]
      rw [hil, integral_coeff]
      exact hg _
    rw [hop l, ← key]
    simp only [ms]
    refine (homologyMatrix_eq_of_degreewise deg s t _ _ fun i => ?_).symm
    rw [ArtinAllFields.CyclicPatchedModules.mat_same]; exact sub_eq_zero.mp (hZ T hT _ hl i)
  have hZg : (Z T).map g = ms deg s t (C.katzLetterEndomorphism (𝔯 := w.rings) g B (y.map w.hom.sq).δ (V₀ C w.rings 𝔫) (derivativeLetter T χ 1)) := by
    have hl : CyclicPatchedModules.IsLetter (derivativeLetter T χ 1) := letter_derivativeLetter χsmall lc_one
    simp only [ms]
    rw [homologyMatrix_eq_of_degreewise deg s t _ _ fun i => by rw [ArtinAllFields.CyclicPatchedModules.mat_same]; exact sub_eq_zero.mp (hZ T hT _ hl i)]
    have hd : derivativeLetter T χ 1 = fun c => of 𝔯'.Λ c := funext fun c => by
      simp only [derivativeLetter, Pi.one_apply, ZMod.val_one, Nat.cast_one, one_mul]; simp [χ, toG_out]
    ext u v
    simp only [Matrix.map_apply]
    rw [hd]
    exact congrArg g (hint _).symm
  have hZη : (Z T).map (fun μ => g (CyclicPatchedModules.integ (mapCoeff _ (algebraMap 𝔯'.Λ _) μ) fun c => (η c).toAdd.val • of 𝔯'.Λ c)) =
      ms deg s t (∑ k, cc k • dZ k) := by
    have hl : CyclicPatchedModules.IsLetter (derivativeLetter T χ fun a => (η (toG T a)).toAdd) :=
      letter_derivativeLetter χsmall (Cls.lc ⟨fun a b => by simp, fun a ha => by simp [ha]⟩)
    simp only [ms]
    rw [hcc, homologyMatrix_eq_of_degreewise deg s t _ _ fun i => by rw [ArtinAllFields.CyclicPatchedModules.mat_same]; exact sub_eq_zero.mp (hZ T hT _ hl i)]
    have hd : (derivativeLetter T χ fun a => (η (toG T a)).toAdd) = fun c => (η c).toAdd.val • of 𝔯'.Λ c :=
      funext fun c => by simp [derivativeLetter, χ, toG_out, nsmul_eq_mul]
    ext u v
    simp only [Matrix.map_apply]
    rw [hd]
    rfl
  have hmap : ∀ L : List (LocallyConstant (ClassGroupModTorsion T) ℤ), L.map (Z.at_ (j ∘ f') (T := T)) = L.map fun ν => ms deg s t (op ν).E :=
    fun L => List.map_congr_left fun l _ => hlet l
  refine ⟨a, b, fun x y' hx => ?_⟩
  rw [hmap x, hmap y', hZg, hZη]
  exact Hab x y' hx

end ArtinAllFieldsProofs.StageRingChange
