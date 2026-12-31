import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.LevelPoints
import Gln.ArtinConjecture.GaloisFields.Families.Slices.FieldSequences
import Gln.ArtinConjecture.GaloisFields.Families.Slices.BaseFieldAssembly
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf IsBase)
open ArtinGalois.LevelBaseChangePoints (IsPtBC)
open ArtinGalois.FiniteOrderLevelPoints (IsFiniteOrderLevelPoint)
open scoped TensorProduct
noncomputable section

namespace ArtinGaloisProofs.SliceLevelPointBaseChange

theorem lv [CanP] {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D}
    {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}
    {R : Reached D A} {Z : ArtinGalois.Fam.Over b 𝓕.A} {m : ℕ} {Zm : ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m)}
    {Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]} {π' : Form}
    (h : IsPtBC 𝓕 R Z m Zm Yn π') : IsFiniteOrderLevelPoint R m Zm Yn π' := by
  obtain ⟨χ, y, Fs, yn, hA, hF, hO, hL, hR, hB⟩ := h
  exact ⟨χ, Fs m, yn, hA.2.2.1, hF, hO.2, hL, hR, hB⟩

def SlicePoint [CanP] {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D}
    {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}
    (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A) (m : ℕ) (Zm : ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m))
    (Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]) (π' : Form) : Prop :=
  IsFiniteOrderLevelPoint R m Zm Yn π' ∧ ((∃ π'', IsPtBC 𝓕 R Z m Zm Yn π'') → IsPtBC 𝓕 R Z m Zm Yn π')

section
variable [CanP] {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D}
    {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}
    {R : Reached D A} {Z : ArtinGalois.Fam.Over b 𝓕.A} {m : ℕ} {Zm : ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m)}
    {Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]}

theorem SlicePoint.lv {π' : Form} (h : SlicePoint 𝓕 R Z m Zm Yn π') : IsFiniteOrderLevelPoint R m Zm Yn π' := h.1

theorem point_of_baseChangePoint {π' : Form} (h : IsPtBC 𝓕 R Z m Zm Yn π') : SlicePoint 𝓕 R Z m Zm Yn π' :=
  ⟨lv h, fun _ => h⟩

theorem exists_point_of_isFiniteOrderLevelPoint {π' : Form} (h : IsFiniteOrderLevelPoint R m Zm Yn π') : ∃ π'', SlicePoint 𝓕 R Z m Zm Yn π'' := by
  classical
  by_cases hc : ∃ π'', IsPtBC 𝓕 R Z m Zm Yn π''
  · obtain ⟨π'', h''⟩ := hc
    exact ⟨π'', point_of_baseChangePoint h''⟩
  · exact ⟨π', h, fun h' => absurd h' hc⟩

theorem SlicePoint.bc {π' π0 : Form} (h : SlicePoint 𝓕 R Z m Zm Yn π') (h0 : IsPtBC 𝓕 R Z m Zm Yn π0) :
    IsPtBC 𝓕 R Z m Zm Yn π' := h.2 ⟨π0, h0⟩

end

end ArtinGaloisProofs.SliceLevelPointBaseChange

theorem ArtinGalois.FiniteOrderLevelPoints.slicedBaseFieldOfInputs_holds : ArtinGalois.FiniteOrderLevelPoints.SlicedBaseFieldOfInputs := by
  unfold ArtinGalois.FiniteOrderLevelPoints.SlicedBaseFieldOfInputs
  intro _ h111 hsl _ _ hReach hTow hHE hPt
  unfold ArtinGalois.SlicedFamiliesZeta.SlicedOverBaseField ArtinGalois.ZV.AllSl
  intro J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hOm hN hFits X hX
  unfold ArtinGalois.ZZ.Sliced
  intro star S G S' T' hLev hS0 hFS hSS hMod
  obtain ⟨R, hR0, hRL⟩ := hReach J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hN hFits
  have hSR : ArtinGalois.Fam.FamilyThroughAnchor.SR D ⊆ S := hX.level ▸ hS0
  have hLev' : IsLevel R.L S := by rw [hRL]; exact hLev
  have hseq : IsFieldSeq (LimitField.ofField J.p D.K).toSubgroup (fun n => Gal (R.F R.m n)) := by
    rw [← hRL]; exact R.seq
  have hGeq := ArtinGaloisProofs.SlicePointFormSelection.fs_eq hFS hseq
  have hMod' : ∀ᶠ m in (NatHyperfilter : Filter ℕ), Bz.IsModulus star (Gal (R.F R.m m)) (S' m) (T' m) :=
    (hMod.and hGeq).mono fun m h => h.2 ▸ h.1
  obtain ⟨G', tow, hmod, hT⟩ :=
    hTow J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hOm hN hFits R star S S' T' hLev' hSR hSS hMod'
  obtain ⟨-, ⟨Z, z, hZ, hzL, hzR⟩, -⟩ := hsl J D c A 𝔊 φ0 𝓕 a hSeed b Sl
  obtain ⟨Zn, ⟨d, hHida⟩, h2, -, hb⟩ := h111 J D c 𝔊 φ0 𝓕 b Z hZ
  have hH : ∀ᶠ n in (NatHyperfilter : Filter ℕ), ArtinGalois.Fam.IsHida 𝔊 n (Zn n) := hHida.mono fun n h => h.1
  have hT' := hT Z Zn hZ hH
  have hE := hHE J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hOm hN hFits R Z Zn hZ ⟨z, hzL, hzR⟩ hH h2
  obtain ⟨κ, hκ, hκm⟩ := ArtinGaloisProofs.SlicePointFormSelection.reindex (hT'.and hE)
  choose ιf hιf using fun m => (hκ m).1
  choose HF hHF using fun m => (hκ m).2
  have hOnZ : ∀ x ∈ X.pts, ArtinGalois.LevelBaseChangePoints.LiesOverApproximantForm 𝓕 Sl R Z z x (X.π x) := fun x hx =>
    hPt J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hOm hN hFits X hX Z z hZ hzL hzR R hR0 x hx
  unfold ArtinGalois.LevelBaseChangePoints.LiesOverApproximantForm at hOnZ
  choose χX yX FsX hZAX hxLX hxRX hZnX using hOnZ
  choose ynX YnX hYnX using fun x (hx : x ∈ X.pts) => hZnX x hx Zn hH h2
  have hF5 : ∀ f : ∀ n, (Zn n).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ∃ w : Sl.Λ, ∀ x (hx : x ∈ X.pts),
      HasLim (fun n => YnX x hx n (f n)) (x w) := fun f => by
    obtain ⟨g, hg⟩ := (hb f).exists
    exact ⟨z g, fun x hx => hg (χX x hx) (yX x hx) (FsX x hx) (ynX x hx) (x.comp z) (YnX x hx) (hZAX x hx)
      (hxLX x hx) (hxRX x hx) ((hYnX x hx).mono fun m h => ⟨h.1, h.2.1, h.2.2.1⟩)⟩
  have hPP : ∀ m Yn π', ArtinGaloisProofs.SliceLevelPointBaseChange.SlicePoint 𝓕 R Z (κ m) (Zn (κ m)) Yn π' → ∃ j, ∃ y' : ((tow (κ m)).D j).R →+* ℂ_[J.p],
      ∃ ev : ArtinGalois.Z.WittExtendedSubring (G' (κ m)).O ⊗[(G' (κ m)).O] ((tow (κ m)).D j).R →+* ℂ_[J.p],
        ((tow (κ m)).D j).OccursInComplex (RingHom.id _) y' π' ∧ (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧
        ∀ a : (tow (κ m)).Lim, Yn (ιf m a) = ev (a.1 j) := fun m Yn π' hp => (hιf m).2.1 Yn π' hp.lv
  have hHH : ∀ m, ∀ v ∉ (G' (κ m)).S, ∀ k, ∃ h : (Zn (κ m)).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'),
      ∀ Yn π', ArtinGaloisProofs.SliceLevelPointBaseChange.SlicePoint 𝓕 R Z (κ m) (Zn (κ m)) Yn π' → Yn h = (π'.H Bz.ι v).coeff k := fun m v hv k => by
    obtain ⟨h, hh⟩ := (hιf m).2.2 v hv k
    exact ⟨h, fun Yn π' hp => hh Yn π' hp.lv⟩
  have hDD : ∀ m i (a : (HF m).Λ i), (∀ Y : (HF m).Λ i →+* ℂ_[J.p],
      (∃ π', ArtinGaloisProofs.SliceLevelPointBaseChange.SlicePoint 𝓕 R Z (κ m) (Zn (κ m)) (ArtinGaloisProofs.SlicePointFormSelection.toE (HF m).q i Y) π') → Y a = 0) → a = 0 := by
    intro m i a ha
    refine hHF m i a fun Y hY => ha Y ?_
    obtain ⟨π', hπ⟩ := hY
    exact ArtinGaloisProofs.SliceLevelPointBaseChange.exists_point_of_isFiniteOrderLevelPoint hπ
  have hYY : ∀ x (hx : x ∈ X.pts), ∀ᶠ m in (NatHyperfilter : Filter ℕ),
      (∃ π', ArtinGaloisProofs.SliceLevelPointBaseChange.SlicePoint 𝓕 R Z m (Zn m) (YnX x hx m) π') ∧
      ∀ π', ArtinGaloisProofs.SliceLevelPointBaseChange.SlicePoint 𝓕 R Z m (Zn m) (YnX x hx m) π' → ArtinGalois.ZZ.Same π' (X.π x m) := fun x hx =>
    (hYnX x hx).mono fun m h => by
      obtain ⟨π0, hπ0⟩ := h.2.2.2.1
      exact ⟨⟨π0, ArtinGaloisProofs.SliceLevelPointBaseChange.point_of_baseChangePoint hπ0⟩, fun π' hp => h.2.2.2.2 π' (hp.bc hπ0)⟩
  exact ArtinGaloisProofs.SlicePointFormSelection.assemble X star S' T' tow (hmod.mono fun m h => h.2)
    (E := fun m => (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'))
    (fun m Yn π' => ArtinGaloisProofs.SliceLevelPointBaseChange.SlicePoint 𝓕 R Z m (Zn m) Yn π') κ hκm ιf
    (fun m => (hιf m).1) hPP hHH (fun m => (HF m).n) (fun m => (HF m).Λ)
    (fun m => (HF m).q) hDD YnX hYY hF5
