import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.LevelPoints
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SliceLevelPointIndex

theorem notMem_ev {S : Set QPlace} (h : (QPlace.char '' S).Finite) : ∀ᶠ v in almostAll, v ∉ S := by
  obtain ⟨N, hN⟩ := h.bddAbove
  unfold almostAll
  rw [Filter.eventually_comap]
  filter_upwards [eventually_gt_atTop N] with n hn v hv hvS
  exact absurd (hN ⟨v, hvS, hv⟩) (not_le.mpr hn)

theorem same_of_coeff {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (π1 π2 : Form) (S : Set QPlace)
    (hS : (QPlace.char '' S).Finite) (hK : π1.K = π2.K)
    (h : ∀ v ∉ S, ∀ i, (π1.H ι v).coeff i = (π2.H ι v).coeff i) : ArtinGalois.ZZ.Same π1 π2 := by
  unfold ArtinGalois.ZZ.Same
  refine ⟨fun g => ?_, ?_⟩
  · simp only [one_mul, inv_one, mul_one, Form.G, hK]
  · filter_upwards [notMem_ev hS] with v hv
    rw [one_smul]
    have e : π1.H ι v = π2.H ι v := Polynomial.ext (h v hv)
    unfold Form.H at e
    exact (Polynomial.map_injective ι ι.injective e).symm

theorem same_trans {a b c : Form} (h1 : ArtinGalois.ZZ.Same a b) (h2 : ArtinGalois.ZZ.Same b c) : ArtinGalois.ZZ.Same a c := by
  unfold ArtinGalois.ZZ.Same at *
  refine ⟨fun g => ?_, ?_⟩
  · have f1 := h1.field g
    have f2 := h2.field g
    simp only [one_mul, inv_one, mul_one] at f1 f2 ⊢
    exact f2.trans f1
  · filter_upwards [h1.frob, h2.frob] with v e1 e2
    simp only [one_smul] at e1 e2 ⊢
    rw [e2, e1]

theorem K_of_isOf {π : Form} {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : IsOf π φ) :
    π.K = K := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  rfl

section pts
variable [CanP] {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D} {𝔊 : ArtinGalois.Fam.Loci D c}
  {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c} {R : Reached D A} {Z : ArtinGalois.Fam.Over b 𝓕.A}
  {m : ℕ} {Zm : ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m)}

theorem isFiniteOrderLevelPoint_of_baseChange {Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]} {π' : Form}
    (h : ArtinGalois.LevelBaseChangePoints.IsPtBC 𝓕 R Z m Zm Yn π') : ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R m Zm Yn π' := by
  obtain ⟨χ, y, Fs, yn, hA, hF, hOn, hL, hR, hbc⟩ := h
  exact ⟨χ, Fs m, yn, hA.2.2.1, hF, hOn.2, hL, hR, hbc⟩

theorem field_eq_of_isFiniteOrderLevelPoint {Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]} {π' : Form}
    (h : ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R m Zm Yn π') : π'.K = R.F R.m m := by
  obtain ⟨_, _, _, _, _, _, _, _, φ', _, hof⟩ := h
  let _ := R.inst m
  exact K_of_isOf hof

theorem same_of_isFiniteOrderLevelPoint (ι : ℂ →+* ℂ_[J.p]) (S : Set QPlace) (hS : (QPlace.char '' S).Finite)
    (hhk : ∀ v ∉ S, ∀ i, ∃ h : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ∀ Yn π', ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R m Zm Yn π' →
      Yn h = (π'.H ι v).coeff i)
    {Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]} {π1 π2 : Form}
    (h1 : ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R m Zm Yn π1) (h2 : ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R m Zm Yn π2) : ArtinGalois.ZZ.Same π1 π2 := by
  refine same_of_coeff ι π1 π2 S hS ((field_eq_of_isFiniteOrderLevelPoint h1).trans (field_eq_of_isFiniteOrderLevelPoint h2).symm) fun v hv i => ?_
  obtain ⟨h, hh⟩ := hhk v hv i
  exact (hh Yn π1 h1).symm.trans (hh Yn π2 h2)

theorem exists_isFiniteOrderLevelPoint_and_same (ι : ℂ →+* ℂ_[J.p]) (S : Set QPlace) (hS : (QPlace.char '' S).Finite)
    (hhk : ∀ v ∉ S, ∀ i, ∃ h : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ∀ Yn π', ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R m Zm Yn π' →
      Yn h = (π'.H ι v).coeff i)
    {Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]} {π : Form}
    (hex : ∃ π', ArtinGalois.LevelBaseChangePoints.IsPtBC 𝓕 R Z m Zm Yn π') (hu : ∀ π', ArtinGalois.LevelBaseChangePoints.IsPtBC 𝓕 R Z m Zm Yn π' → ArtinGalois.ZZ.Same π' π) :
    (∃ π', ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R m Zm Yn π') ∧ ∀ π', ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R m Zm Yn π' → ArtinGalois.ZZ.Same π' π := by
  obtain ⟨π0, h0⟩ := hex
  exact ⟨⟨π0, isFiniteOrderLevelPoint_of_baseChange h0⟩, fun π' h' => same_trans (same_of_isFiniteOrderLevelPoint ι S hS hhk h' (isFiniteOrderLevelPoint_of_baseChange h0)) (hu π0 h0)⟩

theorem pt_idx {Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)} (ι : ℂ →+* ℂ_[J.p]) (Sx : ℕ → Set QPlace)
    (hS : ∀ n, (QPlace.char '' Sx n).Finite) (k n : ℕ) (hkn : k = n)
    (hhk : ∀ v ∉ Sx k, ∀ i, ∃ h : (Zn k).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ∀ Yn π', ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R k (Zn k) Yn π' →
      Yn h = (π'.H ι v).coeff i)
    (Yn : ∀ n, (Zn n).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]) (π : ℕ → Form)
    (hex : ∃ π', ArtinGalois.LevelBaseChangePoints.IsPtBC 𝓕 R Z n (Zn n) (Yn n) π')
    (hu : ∀ π', ArtinGalois.LevelBaseChangePoints.IsPtBC 𝓕 R Z n (Zn n) (Yn n) π' → ArtinGalois.ZZ.Same π' (π n)) :
    (∃ π', ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R k (Zn k) (Yn k) π') ∧ ∀ π', ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R k (Zn k) (Yn k) π' → ArtinGalois.ZZ.Same π' (π n) := by
  subst hkn
  exact exists_isFiniteOrderLevelPoint_and_same ι (Sx k) (hS k) hhk hex hu

end pts
end ArtinGaloisProofs.SliceLevelPointIndex
