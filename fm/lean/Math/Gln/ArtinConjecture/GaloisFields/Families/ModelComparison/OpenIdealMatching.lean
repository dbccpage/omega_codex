import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.UniformLevel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.fmc0
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem desc {P : ℕ → Prop} {c1 : ℕ} (h : ∀ cc, c1 ≤ cc → P (cc + 1) → P cc) (K : ℕ)
    (hK : ∀ cc, K ≤ cc → P cc) : ∀ cc, c1 ≤ cc → P cc := by
  suffices H : ∀ d cc, c1 ≤ cc → K ≤ cc + d → P cc by
    intro cc hcc; exact H K cc hcc (by omega)
  intro d
  induction d with
  | zero => intro cc _ hK'; exact hK cc (by omega)
  | succ d ih => intro cc hcc hK'; exact h cc hcc (ih (cc + 1) (by omega) (by omega))

variable {B : Base} {D : Datum B} {c : Coef B}

set_option maxHeartbeats 800000 in
theorem top (hops : OpsIn2) (hG : GalStabIn) (hOF : OpenFin) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
    (hSp : C.Spec2 W0) :
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∃ K : ℕ, ∀ cc, K ≤ cc → MatchT W0 C πU n 𝔞 cc := by
  obtain ⟨πU, hπ, hs⟩ := hSp
  refine ⟨πU, hπ, fun n 𝔞 ha => ?_⟩
  obtain ⟨hid, -⟩ := hOF B D c n 𝔞 ha
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, -⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  obtain ⟨c0, hc0⟩ := hs n 𝔞 ha
  refine ⟨1 + c8 + c7 + c0, fun cc hK => ?_⟩
  have k1 : 1 ≤ cc := by omega
  have k8 : c8 ≤ cc := by omega
  have k7 : c7 ≤ cc := by omega
  have k0 : c0 ≤ cc := by omega
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, k1, hc7 cc k7⟩
  let U := LevelSubgroup D n cc
  let ρ := coefficientModuleRep D c W0 n 𝔞 cc
  choose ψT hψT using fun (w : PlaceOutsideLevel D n) (i : Fin D.N) =>
    (h8T B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  choose ψI hψI using fun w : PlaceOutsideLevel D n => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψH hψH using h8H B D c W0 n 𝔞 cc hop
  choose ψU hψU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => h8U B D c W0 n 𝔞 cc hop w.1 w.2 _ (hπ w)
  have eP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b + 1 →
      IsPositiveDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b + 1 then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψP hψP using eP
  have eM : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b →
      IsShiftedNegativeDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).2.1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψM hψM using eM
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ ψ, ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' ψ := fun γ hγ' =>
    if h : GalK D γ then (hc8 cc k8 hop γ h hγ' (hG B D n cc γ h k1)).imp fun ψ hψ _ => hψ
    else ⟨0, fun h' => absurd h' h⟩
  choose ψG hψG using eG
  obtain ⟨f, hf, hfω⟩ := hc0 cc k0 ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM fun γ hγ hγ' => hψG γ hγ' hγ
  refine ⟨ψT, ψU, ψP, ψM, ⟨hψT, hψU, hψP, hψM⟩, f, hf, ?_⟩
  rintro ⟨w, i⟩
  exact hfω (Sum.inl (w, i))

end ArtinGaloisProofs.fmc0
