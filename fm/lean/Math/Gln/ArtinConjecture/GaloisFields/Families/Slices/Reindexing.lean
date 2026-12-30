import Gln.ArtinConjecture.GaloisFields.Families.Slices.SlicesFromFactors
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.Slices
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SliceFieldSequenceReindex

theorem reidx (Q : ℕ → Prop) (hQ : ∀ᶠ m in (NatHyperfilter : Filter ℕ), Q m) :
    ∃ σ : ℕ → ℕ, (∀ m, Q (σ m)) ∧ ∀ᶠ m in (NatHyperfilter : Filter ℕ), σ m = m := by
  obtain ⟨m0, hm0⟩ := hQ.exists
  refine ⟨fun m => if Q m then m else m0, fun m => ?_, hQ.mono fun m hm => if_pos hm⟩
  by_cases h : Q m
  · simp only [if_pos h]; exact h
  · simp only [if_neg h]; exact hm0

theorem main : ArtinGalois.HidaFamilySlices.SlicedExtensionOfInputs := by
  unfold ArtinGalois.HidaFamilySlices.SlicedExtensionOfInputs
  intro _ h11 hsl _ _ _ _ _ hTow hHE hPt
  unfold ArtinGalois.SlicedFamiliesZeta.SlicedOverExtension ArtinGalois.ZV.AllSl
  intro J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hΩ hN hFits X hX R Y hY
  unfold ArtinGalois.ZZ.Sliced
  intro star S G S' T' hLev hS0 hFS hSS hMod
  have hGal : ∀ᶠ m in (NatHyperfilter : Filter ℕ), G m = DworkFamily.St.Gal (R.F R.m m) := fieldSeq_ev hFS R.seq
  have hMod' : ∀ᶠ m in (NatHyperfilter : Filter ℕ), Bz.IsModulus star (DworkFamily.St.Gal (R.F R.m m)) (S' m) (T' m) := by
    filter_upwards [hMod, hGal] with m h1 h2
    rw [← h2]; exact h1
  have hS0' : ArtinGalois.Fam.FamilyThroughAnchor.SR D ⊆ S := hY.level ▸ hS0
  obtain ⟨G', tow, hG', hTH⟩ := hTow J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hΩ hN hFits R star S S' T' hLev hS0' hSS hMod'
  obtain ⟨-, ⟨Z, z, hZ, hzL, hzR⟩, -⟩ := hsl J D c A 𝔊 φ0 𝓕 a hSeed b Sl
  obtain ⟨Zn, ⟨d, hHida⟩, hUn, -, hb⟩ := h11 J D c 𝔊 φ0 𝓕 b Z hZ
  have hIsH : ∀ᶠ n in (NatHyperfilter : Filter ℕ), ArtinGalois.Fam.IsHida 𝔊 n (Zn n) := hHida.mono fun _ h => h.1
  have hT := hTH Z Zn hZ hIsH
  have hE := hHE J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hΩ hN hFits R Z Zn hZ hIsH hUn
  obtain ⟨σ, hσ, hσev⟩ := reidx _ (hT.and hE)
  choose ι hιfin hιocc hιhk using fun m => (hσ m).1
  choose H hHden using fun m => (hσ m).2
  have hOn := fun x (hx : x ∈ Y.pts) =>
    hPt J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hΩ hN hFits X hX Z z hZ hzL hzR R Y hY x hx
  choose χ_ y_ Fs_ hZA hL hR hrest using hOn
  choose yn Yn hYnev using fun x (hx : x ∈ Y.pts) => hrest x hx Zn hIsH hUn
  have hcast : ∀ x (hx : x ∈ Y.pts) (n k : ℕ) (h : k = n) (e : (Zn k).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c')),
      Yn x hx k e = Yn x hx n (cast (congrArg (fun k => (Zn k).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c')) h) e) := by
    intro x hx n k h e; subst h; rfl
  refine ArtinGaloisProofs.SliceFieldSequenceReindex.slices_of Y star S' T' (fun m => G' (σ m)) (fun m => tow (σ m)) ?_
    (fun m => (Zn (σ m)).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c')) ι hιfin (fun m => ArtinGalois.HidaLevelTowers.IsPtBC 𝓕 R Z (σ m) (Zn (σ m)))
    hιocc hιhk H hHden (fun x hx m => Yn x hx (σ m)) ?_ ?_
  · filter_upwards [hG', hσev] with m h1 h2
    rw [h2]; exact ⟨h1.2.1, h1.2.2⟩
  · intro x hx
    filter_upwards [hYnev x hx, hσev] with m h1 h2
    rw [h2]; exact ⟨h1.2.2.2.1, h1.2.2.2.2⟩
  · intro f
    let f' : ∀ n, (Zn n).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') := fun n =>
      if h : σ n = n then cast (congrArg (fun k => (Zn k).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c')) h) (f n) else 0
    obtain ⟨g, hg, -⟩ := hb f'
    refine ⟨z g, fun x hx => ?_⟩
    have hl := hg (χ_ x hx) (y_ x hx) (Fs_ x hx) (yn x hx) (x.comp z) (Yn x hx) (hZA x hx) (hL x hx) (hR x hx)
      ((hYnev x hx).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    refine hl.congr ?_
    filter_upwards [hσev] with n hn
    show Yn x hx n (f' n) = Yn x hx (σ n) (f n)
    simp only [f', dif_pos hn]
    exact (hcast x hx n (σ n) hn (f n)).symm

end ArtinGaloisProofs.SliceFieldSequenceReindex
