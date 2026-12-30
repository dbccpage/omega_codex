import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.LocalCharacters
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.WeilNormUnderExtension
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.resChar
open Topology

theorem imOne {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) : e.Im 1 1 := fun _ => rfl

theorem imMul {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {a b : y.W} {u v : x.W} (hu : e.Im a u) (hv : e.Im b v) :
    e.Im (a * b) (u * v) := by
  intro z
  show e.b (u.1.1 (v.1.1 z)) = a.1.1 (b.1.1 (e.b z))
  rw [hu, hv]

def img {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (w' : y.W) : x.W :=
  Classical.choose (LocalCorrespondence.exIm LocalCorrespondence.exAll' x y e w').exists

theorem img_spec {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (w' : y.W) : e.Im w' (img e w') :=
  Classical.choose_spec (LocalCorrespondence.exIm LocalCorrespondence.exAll' x y e w').exists

def rW {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) : y.W →* x.W where
  toFun := img e
  map_one' := (LocalCorrespondence.exIm LocalCorrespondence.exAll' x y e 1).unique (img_spec e 1) (imOne e)
  map_mul' a b := (LocalCorrespondence.exIm LocalCorrespondence.exAll' x y e (a * b)).unique (img_spec e (a * b))
    (imMul e (img_spec e a) (img_spec e b))

theorem deg0 {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {w' : y.W} {w : x.W} (h : e.Im w' w)
    (hw' : LocalCorrespondence.LF.deg w' = 0) : LocalCorrespondence.LF.deg w = 0 := by
  have hn := ArtinGaloisProofs.InducedConductorBound.nrm_im e h 1
  simp only [LocalCorrespondence.LF.nrm, hw', Int.cast_zero, Complex.cpow_zero, mul_one] at hn
  rw [Complex.cpow_intCast] at hn
  have hq : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  have h1 : (1 : ℝ) < x.q := by exact_mod_cast hq
  have h3 : (((x.q : ℝ) ^ (LocalCorrespondence.LF.deg w) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast; exact hn
  have h2 : ((x.q : ℝ) ^ (LocalCorrespondence.LF.deg w)) = (x.q : ℝ) ^ (0 : ℤ) := by
    rw [zpow_zero]; exact Complex.ofReal_injective h3
  exact (zpow_right_strictMono₀ h1).injective h2

theorem fix_of {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {w' : y.W} {w : x.W} (h : e.Im w' w) {s : x.Kb}
    (hs : (w' : Gal(y.Kb/y.K) × Multiplicative ℤ).1 (e.b s) = e.b s) :
    (w : Gal(x.Kb/x.K) × Multiplicative ℤ).1 s = s := by
  apply e.b.injective
  rw [h s, hs]

theorem ker_nhds {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (μ : x.W →* ℂˣ) (hμ : IsOpen {g | μ g = 1}) :
    ((μ.comp (rW e)).ker : Set y.W) ∈ 𝓝 (1 : y.W) := by
  have h1 : {g : x.W | μ g = 1} ∈ 𝓝 (1 : x.W) := hμ.mem_nhds (by simp)
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype _ _ _).1 h1
  obtain ⟨A, hA, V, hV, hAV⟩ :=
    mem_nhds_prod_iff.1 (show u ∈ 𝓝 ((1 : Gal(x.Kb/x.K)), (1 : Multiplicative ℤ)) from hu)
  obtain ⟨E, hE, hEA⟩ := (krullTopology_mem_nhds_one_iff _ _ A).1 hA
  obtain ⟨t, ht⟩ : E.FG := IntermediateField.fg_of_fg_toSubalgebra _
    (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 hE))
  let B : Set Gal(y.Kb/y.K) := ⋂ s ∈ t, (MulAction.stabilizer Gal(y.Kb/y.K) (e.b s) : Set _)
  have hB : B ∈ 𝓝 1 :=
    (Filter.biInter_finset_mem t).2 fun s _ =>
      (stabilizer_isOpen_of_isIntegral (e.b s)).mem_nhds (by simp)
  have hU : Subtype.val ⁻¹' (B ×ˢ ({1} : Set (Multiplicative ℤ))) ∈ 𝓝 (1 : y.W) := by
    apply continuous_subtype_val.continuousAt.preimage_mem_nhds
    exact prod_mem_nhds hB (by simp [nhds_discrete])
  refine Filter.mem_of_superset hU ?_
  rintro g' ⟨hg1, hg2⟩
  have hI := img_spec e g'
  have hd : LocalCorrespondence.LF.deg g' = 0 := by
    show Multiplicative.toAdd (g' : Gal(y.Kb/y.K) × Multiplicative ℤ).2 = 0
    rw [Set.mem_singleton_iff.1 hg2]; rfl
  have hdw := deg0 e hI hd
  have hw2 : (rW e g' : Gal(x.Kb/x.K) × Multiplicative ℤ).2 = 1 := by
    change Multiplicative.toAdd _ = 0 at hdw
    exact hdw
  have hw1 : (rW e g' : Gal(x.Kb/x.K) × Multiplicative ℤ).1 ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff, ← ht]
    intro z hz
    refine (IntermediateField.forall_mem_adjoin_smul_eq_self_iff (F := x.K) (S := (t : Set x.Kb))
      (rW e g' : Gal(x.Kb/x.K) × Multiplicative ℤ).1).2 ?_ z hz
    intro s hs
    have hs' := Set.mem_iInter₂.1 hg1 s hs
    exact fix_of e hI (MulAction.mem_stabilizer_iff.1 hs')
  show μ (rW e g') = 1
  exact hsub (hAV ⟨hEA hw1, by rw [hw2]; exact mem_of_mem_nhds hV⟩)

end ArtinGaloisProofs.resChar
