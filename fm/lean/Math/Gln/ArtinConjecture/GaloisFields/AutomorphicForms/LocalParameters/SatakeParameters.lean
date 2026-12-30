import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IsobaricSumParameterData
open ArtinGalois.Pair ArtinGalois.Aut

section loc
variable {x : LocalCorrespondence.LF}

theorem comp_tr {n a b : ℕ} (h : a = b) (W : LocalCorrespondence.WD x a) (W' : LocalCorrespondence.WD x b) (hW : HEq W W')
    (M : Matrix (Fin n) (Fin a) ℂ) (V : LocalCorrespondence.WD x n) (c : ℂ) (h1 : V.N * M = M * W.N)
    (h2 : ∀ w, V.ρ w * M = LocalCorrespondence.LF.nrm c w • (M * W.ρ w)) :
    ∃ M' : Matrix (Fin n) (Fin b) ℂ, LinearMap.range M'.mulVecLin = LinearMap.range M.mulVecLin ∧
      V.N * M' = M' * W'.N ∧ ∀ w, V.ρ w * M' = LocalCorrespondence.LF.nrm c w • (M' * W'.ρ w) := by
  subst h
  cases hW
  exact ⟨M, rfl, h1, h2⟩

theorem isSum_reindex {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {d : ι → ℕ} {d' : κ → ℕ}
    (U : ∀ i, LocalCorrespondence.WD x (d i)) (U' : ∀ j, LocalCorrespondence.WD x (d' j)) (s : ι → ℂ) (s' : κ → ℂ)
    (h : ∀ j, s' j = s (e.symm j) ∧ d' j = d (e.symm j) ∧ HEq (U' j) (U (e.symm j))) {V : LocalCorrespondence.WD x n}
    (hV : LocalCorrespondence.WD.IsSum U s V) : LocalCorrespondence.WD.IsSum U' s' V := by
  obtain ⟨hn, J, hJ, hJ2⟩ := hV
  have c := fun j => comp_tr (h j).2.1.symm (U (e.symm j)) (U' j) (h j).2.2.symm (J (e.symm j)) V
    (s (e.symm j)) (hJ2 _).1 (hJ2 _).2
  choose M hM using c
  refine ⟨?_, M, ?_, fun j => ⟨(hM j).2.1, fun w => by rw [(h j).1]; exact (hM j).2.2 w⟩⟩
  · rw [hn, ← Equiv.sum_comp e.symm d]
    exact Finset.sum_congr rfl fun j _ => ((h j).2.1).symm
  · have hf : (fun j => LinearMap.range (M j).mulVecLin) = fun j => LinearMap.range (J (e.symm j)).mulVecLin :=
      funext fun j => (hM j).1
    rw [show (⨆ j, LinearMap.range (M j).mulVecLin) = ⨆ j, LinearMap.range (J (e.symm j)).mulVecLin from
      congrArg iSup hf, e.symm.iSup_comp (g := fun i => LinearMap.range (J i).mulVecLin)]
    exact hJ

theorem heq_tr {a b : ℕ} (h : a = b) (W : LocalCorrespondence.WD x a) : HEq (h ▸ W : LocalCorrespondence.WD x b) W := by
  subst h; rfl
end loc

section glob
variable {F : Type} [Field F] [NumberField F]

theorem eventually_satake_rep_eq (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∀ᶠ v in cofinite,
    RankinSelbergTheory.GammaVerticalStrips.sm (⟨f.n, ArtinGaloisProofs.RealExponentMultiplicityOne.rep f⟩ : RankinSelbergTheory.GammaVerticalStrips.CuspAnyRank F) v = sat f.φ v := by
  filter_upwards [hf] with v ⟨a, ha⟩
  obtain ⟨α, hα, he⟩ := (ArtinGaloisProofs.RealExponentMultiplicityOne.rep_ex f).choose_spec.2 v a ha
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ← he]
  exact RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (Classical.epsilon_spec ⟨_, hα⟩) hα

theorem class_eq_of_satake_eq (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ)
    (H : ∀ᶠ v in cofinite, sat f.φ v = sat g.φ v) :
    (⟨f.n, ArtinGaloisProofs.RealExponentMultiplicityOne.rep f⟩ : RankinSelbergTheory.GammaVerticalStrips.CuspAnyRank F) = ⟨g.n, ArtinGaloisProofs.RealExponentMultiplicityOne.rep g⟩ := by
  have E := RankinSelbergTheory.GammaVerticalStrips.multiset_eq_of_eventually_sum_sm_eq RankinSelbergTheory.Main.part 1 {⟨f.n, ArtinGaloisProofs.RealExponentMultiplicityOne.rep f⟩} {⟨g.n, ArtinGaloisProofs.RealExponentMultiplicityOne.rep g⟩} rfl
    (fun y hy => ?_) ?_
  · exact Multiset.singleton_inj.1 E
  · rcases Multiset.mem_add.1 hy with hy | hy <;> rw [Multiset.mem_singleton.1 hy]
    · exact f.pos
    · exact g.pos
  · filter_upwards [eventually_satake_rep_eq f hf, eventually_satake_rep_eq g hg, H] with v h1 h2 h3
    simp [h1, h2, h3]

theorem sat_of_near (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ) (hN : Near f g) :
    ∀ᶠ v in cofinite, sat f.φ v = sat g.φ v := by
  have hN' : ∀ᶠ v in cofinite, ∀ m, 0 < m → cuspFormDatum f v m = cuspFormDatum g v m := hN
  filter_upwards [hf, hg, hN'] with v ⟨a, ha⟩ ⟨b, hb⟩ h
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g hb]
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne ha) (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne hb) fun m hm => ?_
  have := h m hm
  simp only [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g hb] at this
  exact this

theorem n_eq_of_near (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ) (hN : Near f g) : f.n = g.n :=
  congrArg Sigma.fst (class_eq_of_satake_eq f g hf hg (sat_of_near f g hf hg hN))

theorem sat_span (f : RamanujanSelberg.Form F) (hf : Sph f.φ) {v : RamanujanSelberg.Pl F} {a b : Multiset ℂ} (ha : RamanujanSelberg.Sat v f.φ a)
    {ψ : RamanujanSelberg.G F f.n → ℂ} (hψ : ψ ∈ SatakeSpan f.φ) (h0 : ψ ≠ 0) (hb : RamanujanSelberg.Sat v ψ b) : b = a := by
  obtain ⟨⟨hc, hs⟩, he⟩ := ArtinGaloisProofs.F8B_cen.cen_main f.cusp hf hψ h0
  have h1 := ArtinGaloisProofs.FamilyInductionBase.eventually_satake_of_space_eq hc hs he
  have H : ∀ᶠ u in cofinite, sat f.φ u = sat (RamanujanSelberg.Form.mk f.n f.pos ψ hc).φ u := by
    filter_upwards [hf, h1] with u ⟨c, hc'⟩ h
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f hc', ArtinGaloisProofs.WeakTransferDataEquality.sat_eq (RamanujanSelberg.Form.mk f.n f.pos ψ hc) (h c hc')]
  have E := class_eq_of_satake_eq f (RamanujanSelberg.Form.mk f.n f.pos ψ hc) hf hs H
  have E2 : ArtinGaloisProofs.RealExponentMultiplicityOne.rep f = ArtinGaloisProofs.RealExponentMultiplicityOne.rep (RamanujanSelberg.Form.mk f.n f.pos ψ hc) :=
    eq_of_heq (Sigma.mk.inj_iff.1 E).2
  obtain ⟨α, hα, e1⟩ := (ArtinGaloisProofs.RealExponentMultiplicityOne.rep_ex f).choose_spec.2 v a ha
  obtain ⟨β, hβ, e2⟩ := (ArtinGaloisProofs.RealExponentMultiplicityOne.rep_ex (RamanujanSelberg.Form.mk f.n f.pos ψ hc)).choose_spec.2 v b hb
  have hα' : AutomorphicRepresentationsGL.HeckeM ((ArtinGaloisProofs.RealExponentMultiplicityOne.rep (RamanujanSelberg.Form.mk f.n f.pos ψ hc)).loc v) α := by
    rw [← E2]; exact hα
  rw [← e1, ← e2]
  exact RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM hβ hα'
end glob

theorem eventually_isobaricData_eq {k : Type} [Field k] [NumberField k] {Sg : Finset (RamanujanSelberg.Pl k)} {r : ℕ} {S : RamanujanSelberg.RealIsobaricSum k}
    {x : Dat k} (hX : ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum Sg r S x) : ∀ᶠ v in cofinite, ∀ m, isobaricSumDatum S v m = x v m := by
  have hsph := hX.1.2
  filter_upwards [Sg.finite_toSet.compl_mem_cofinite, eventually_all.2 hsph] with v hv hs
  obtain ⟨a, ⟨b, hb, rfl⟩, hx⟩ := hX.2.2.2 v hv
  intro m
  rw [hx m, ← ArtinGaloisProofs.RealExponentMultiplicityOne.ps_tot]
  congr 1
  unfold ArtinGaloisProofs.RealExponentMultiplicityOne.tot
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨ψ, hψ, h0, hψv⟩ := hb i
  obtain ⟨c, hc⟩ := hs i
  rw [sat_span (S.f i) (hsph i) hc hψ h0 hψv, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ hc]

end ArtinGaloisProofs.IsobaricSumParameterData
