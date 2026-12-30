import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.OnePlaceDecomposition
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.S3

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem finite_places_localComponent_notMem_integralGL (c : RamanujanSelberg.G k r) : {w : RamanujanSelberg.Pl k | cpt w c ∉ RamanujanSelberg.KO w r}.Finite := by
  have h0 : ∀ᶠ w : RamanujanSelberg.Pl k in Filter.cofinite, ∀ a b, (c.val a b).2 w ∈ w.adicCompletionIntegers k ∧
      ((c⁻¹).val a b).2 w ∈ w.adicCompletionIntegers k :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => (c.val a b).2.2.and ((c⁻¹).val a b).2.2
  have h1 : ∀ᶠ w : RamanujanSelberg.Pl k in Filter.cofinite, cpt w c ∈ RamanujanSelberg.KO w r := by
    filter_upwards [h0] with w hw
    exact (RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff w).2 fun a b => ⟨(hw a b).1, by rw [← map_inv]; exact (hw a b).2⟩
  exact Filter.eventually_cofinite.1 h1

theorem bad_fin {C : Set (RamanujanSelberg.G k r)} (hC : IsCompact C) :
    ∃ T : Finset (RamanujanSelberg.Pl k), ∀ w ∉ T, ∀ g ∈ C, cpt w g ∈ RamanujanSelberg.KO w r := by
  let Oi : Set (RamanujanSelberg.Ad k) := Prod.snd ⁻¹' {f | ∀ w : RamanujanSelberg.Pl k, f w ∈ w.adicCompletionIntegers k}
  have hOi : IsOpen Oi :=
    (RestrictedProduct.isOpen_forall_mem fun w : RamanujanSelberg.Pl k => Valued.isOpen_valuationSubring _).preimage continuous_snd
  let V : Set (RamanujanSelberg.G k r) :=
    ⋂ i, ⋂ j, ((fun g : RamanujanSelberg.G k r => g.val i j) ⁻¹' Oi ∩ (fun g : RamanujanSelberg.G k r => (g⁻¹).val i j) ⁻¹' Oi)
  have hV : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (hOi.preimage (Units.continuous_val.matrix_elem i j)).inter
      (hOi.preimage ((Units.continuous_val.comp continuous_inv).matrix_elem i j))
  have h1e : ∀ (i j : Fin r) (w : RamanujanSelberg.Pl k),
      ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 w ∈ w.adicCompletionIntegers k := by
    intro i j w
    rw [Matrix.one_apply]
    split_ifs
    · exact (w.adicCompletionIntegers k).one_mem
    · exact (w.adicCompletionIntegers k).zero_mem
  have hV1 : (1 : RamanujanSelberg.G k r) ∈ V := by
    refine Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun j => ⟨fun w => h1e i j w, fun w => ?_⟩
    show (((1 : RamanujanSelberg.G k r)⁻¹).val i j).2 w ∈ w.adicCompletionIntegers k
    rw [inv_one]; exact h1e i j w
  have hVK : ∀ g ∈ V, ∀ w, cpt w g ∈ RamanujanSelberg.KO w r := fun g hg w =>
    (RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff w).2 fun a b =>
      ⟨(Set.mem_iInter.1 (Set.mem_iInter.1 hg a) b).1 w,
        by rw [← map_inv]; exact (Set.mem_iInter.1 (Set.mem_iInter.1 hg a) b).2 w⟩
  obtain ⟨b, hbC, hbf, hcov⟩ := hC.elim_finite_subcover_image (b := C)
    (c := fun c => (fun t => c⁻¹ * t) ⁻¹' V) (fun c _ => hV.preimage (continuous_const_mul _))
    (fun g hg => Set.mem_biUnion hg (show g⁻¹ * g ∈ V by rw [inv_mul_cancel]; exact hV1))
  refine ⟨(hbf.biUnion fun c _ => finite_places_localComponent_notMem_integralGL c).toFinset, fun w hw g hg => ?_⟩
  obtain ⟨c, hc, hgc⟩ := Set.mem_iUnion₂.1 (hcov hg)
  have hcw : cpt w c ∈ RamanujanSelberg.KO w r := by
    by_contra hne
    exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hc hne))
  have e : cpt w g = cpt w c * cpt w (c⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
  rw [e]
  exact (RamanujanSelberg.KO w r).mul_mem hcw (hVK _ hgc w)

def GoodT (Sg T : Finset (RamanujanSelberg.Pl k)) (h : RamanujanSelberg.G k r → ℂ) : Prop :=
  Continuous h ∧ HasCompactSupport h ∧
    (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) ∧
    ∀ v ∉ Sg, v ∉ T → ∀ g, h g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r

theorem good_phi {Sg T : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.Pl k} (hvS : v ∉ Sg) {h : RamanujanSelberg.G k r → ℂ}
    (hh : GoodT Sg (insert v T) h) (y : GL (Fin r) (v.adicCompletion k)) : GoodT Sg T (phi v h y) := by
  refine ⟨phi_cont hh.1 v y, phi_supp hh.2.1 v y, fun w hw x hx g => ?_, fun w hw hwT g hg => ?_⟩
  · by_cases hwv : w = v
    · subst hwv; exact ⟨phi_mul_finiteEmbedding w y x hx g, phi_finiteEmbedding_mul w y x hx g⟩
    · exact ⟨phi_rw hwv y x (fun g => (hh.2.2.1 w hw x hx g).1) g, phi_finiteEmbedding_mul_of_ne hwv y x (fun g => (hh.2.2.1 w hw x hx g).2) g⟩
  · by_cases hwv : w = v
    · subst hwv; exact localComponent_mem_integralGL_of_phi_ne_zero w y g hg
    · exact localComponent_mem_integralGL_of_ne_of_phi_ne_zero hwv y (hh.2.2.2 w hw (by rw [Finset.mem_insert]; rintro (e | e); exacts [hwv e, hwT e])) g hg

theorem dens_ind (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (T : Finset (RamanujanSelberg.Pl k)) :
    ∀ h : RamanujanSelberg.G k r → ℂ, GoodT Sg T h → ∃ (ι : Type) (_ : Fintype ι) (φ : ι → RamanujanSelberg.G k r → ℂ) (l : ι → LocalElementWord k r),
      (∀ i, GoodT Sg ∅ (φ i)) ∧ (∀ i, ∀ p ∈ l i, p.1 ∉ Sg) ∧ Z.P h = ∑ i, hkW (l i) (Z.P (φ i)) := by
  induction T using Finset.induction_on with
  | empty =>
    intro h hh
    exact ⟨Unit, inferInstance, fun _ => h, fun _ => [], fun _ => hh, fun _ p hp => by simp at hp, by simp [hkW]⟩
  | insert v T hv IH =>
    intro h hh
    by_cases hvS : v ∈ Sg
    · refine IH h ⟨hh.1, hh.2.1, hh.2.2.1, fun w hw hwT g hg => hh.2.2.2 w hw ?_ g hg⟩
      rw [Finset.mem_insert]; rintro (e | e)
      · exact hw (e ▸ hvS)
      · exact hwT e
    · obtain ⟨Q, hQ⟩ := decomp hh.2.1 v (fun x hx g => (hh.2.2.1 v hvS x hx g).1) (fun x hx g => (hh.2.2.1 v hvS x hx g).2)
      have hex := fun y : GL (Fin r) (v.adicCompletion k) => IH (phi v h y) (good_phi hvS hh y)
      choose ι hι φ l hφ hl hP using hex
      letI : ∀ y, Fintype (ι y) := hι
      refine ⟨Σ y : Q, ι y, inferInstance, fun p => φ p.1 p.2, fun p => ⟨v, (p.1 : GL (Fin r) (v.adicCompletion k))⁻¹⟩ :: l p.1 p.2,
        fun p => hφ _ _, ?_, ?_⟩
      · rintro ⟨y, i⟩ p hp
        rw [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hvS
        · exact hl _ _ p hp
      · have key : ∀ y, Z.P (RamanujanSelberg.hecke v y⁻¹ (phi v h y)) =
            fun g => ∑ i, RamanujanSelberg.hecke v y⁻¹ (hkW (l y i) (Z.P (φ y i))) g := fun y => by
          rw [P_hecke Z (phi_cont hh.1 v y) (phi_supp hh.2.1 v y), hP y]
          have e : (∑ i, hkW (l y i) (Z.P (φ y i))) = fun g => ∑ i, hkW (l y i) (Z.P (φ y i)) g := by
            funext g; exact Finset.sum_apply g _ _
          rw [e, hecke_add]
        conv_lhs => rw [hQ]
        rw [P_sum Z Q _ (fun y => (hecke_cc (phi_cont hh.1 v y) (phi_supp hh.2.1 v y) v y⁻¹).1)
          (fun y => (hecke_cc (phi_cont hh.1 v y) (phi_supp hh.2.1 v y) v y⁻¹).2)]
        funext g
        simp_rw [key]
        rw [Finset.sum_apply, Fintype.sum_sigma]
        exact (Finset.sum_coe_sort Q (fun y => ∑ i : ι y, RamanujanSelberg.hecke v y⁻¹ (hkW (l y i) (Z.P (φ y i))) g)).symm

theorem dens_holds : St3Dens := by
  intro k _ _ _ r Z hr Sg h hc hs hbi
  obtain ⟨T, hT⟩ := bad_fin (r := r) hs
  obtain ⟨ι, hι, φ, l, hφ, hl, hP⟩ := dens_ind Z Sg T h ⟨hc, hs, hbi, fun v hv hvT g hg => hT v hvT g (subset_tsupport _ hg)⟩
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => φ (e.symm i), fun i => l (e.symm i),
    fun i => ⟨(hφ _).1, (hφ _).2.1, fun v hv => ⟨(hφ _).2.2.1 v hv, (hφ _).2.2.2 v hv (Finset.notMem_empty v)⟩⟩,
    fun i => hl _, ?_⟩
  rw [hP]
  exact (Equiv.sum_comp e.symm (fun j => hkW (l j) (Z.P (φ j)))).symm

end ArtinGaloisProofs.SpectralSesquilinearForm
