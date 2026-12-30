import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.DecompositionGroupInclusion
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Main02
set_option autoImplicit false
open scoped NumberField Classical
open NumberField DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.FormLocalProperties

theorem exists_map_weilGroup_local {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {P : Ideal Zb} (hP : P.IsMaximal)
    (hv : v.asIdeal = P.under (𝓞 F)) :
    ∃ i : Qb →+* (LocalCorrespondence.lf v).Kb, RegularReciprocity.St.Over v i ∧
      (∀ z : Zb, z ∈ P ↔ spectralNorm (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (i z) < 1) ∧ ∃ f : AbsGaloisRat → (LocalCorrespondence.lf v).W,
      (∀ g ∈ WeilDeligneTheory.WW F P, RegularReciprocity.St.IsWeilGroupImage i (f g) g ∧ LocalCorrespondence.LF.deg (f g) = WeilDeligneTheory.deg F P g) ∧
      (∀ g ∈ WeilDeligneTheory.WW F P, ∀ h ∈ WeilDeligneTheory.WW F P, f (g * h) = f g * f h) ∧
      (∀ w, ∃ g ∈ WeilDeligneTheory.WW F P, f g = w) ∧
      ∀ (n : ℕ) (ρ : (LocalCorrespondence.lf v).W →* LocalCorrespondence.Mat n), IsOpen {w | ρ w = 1} →
        ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup F P, g ∈ Gal N → ρ (f g) = 1 := by
  have hv' : (WeilDeligneTheory.ptP F inferInstance P hP).v = v := IsDedekindDomain.HeightOneSpectrum.ext hv.symm
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) (WeilDeligneTheory.ptP F inferInstance P hP) (RegularReciprocity.WeilDeligneComparison₂.adicCompletionEquivOfEq hv') (RegularReciprocity.WeilDeligneComparison₂.transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  let f : AbsGaloisRat → (LocalCorrespondence.lf v).W := fun g => if hg : g ∈ WeilDeligneTheory.WW F P then θ'.symm ⟨g, hg⟩ else 1
  have hf : ∀ g (hg : g ∈ WeilDeligneTheory.WW F P), f g = θ'.symm ⟨g, hg⟩ := fun g hg => dif_pos hg
  refine ⟨ι', fun a => (alg' a).trans (congrArg _ (RegularReciprocity.WeilDeligneComparison₂.cEq_alg hv' a)), ind', f, fun g hg => ⟨fun x => ?_, ?_⟩,
    fun g hg h hh => ?_, fun w => ⟨θ' w, (θ' w).2, ?_⟩, fun n ρ hρ => ?_⟩
  · have := eq' (θ'.symm ⟨g, hg⟩) x
    rw [MulEquiv.apply_symm_apply] at this
    rw [hf g hg]
    exact this
  · have := deg' (θ'.symm ⟨g, hg⟩)
    rw [MulEquiv.apply_symm_apply] at this
    rw [hf g hg]
    exact this.symm
  · rw [hf _ (mul_mem hg hh), hf g hg, hf h hh, ← map_mul]
    rfl
  · rw [hf _ (θ' w).2]
    exact θ'.symm_apply_apply w
  · obtain ⟨N, fN, hN⟩ := (sm' n ρ).1 hρ
    refine ⟨N, fN, fun g hg hgN => ?_⟩
    have hW : g ∈ WeilDeligneTheory.WW F P := WeilDeligneTheory.localInertiaGroup_le_weilGroup hg
    rw [hf g hW]
    exact hN ⟨g, hW⟩ hg hgN

variable {p n : ℕ} [Fact p.Prime]

theorem weilDeligne_rel_of_monodromy_zero {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {ρ : Rep p n} {v : RamanujanSelberg.Pl F} {i : Qb →+* (LocalCorrespondence.lf v).Kb}
    {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) (hN : V.N = 0) :
    ∃ (Φ : (LocalCorrespondence.lf v).W) (u X : GL (Fin n) ℂ), LocalCorrespondence.LF.deg Φ = -1 ∧ IsNilpotent (u.val - 1) ∧
      (∀ w, Commute u.val (V.ρ w)) ∧ ∀ (m : ℤ) (a : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg a = 0 →
        RegularReciprocity.St.IsWeilGroupImage i (Φ ^ m * a) g → (ρ g).val.map ι * X.val = X.val * (V.ρ (Φ ^ m * a) * (u ^ m).val) := by
  obtain ⟨Φ, t, u, X, hΦ, -, -, -, hu, hc, -, hm⟩ := h
  refine ⟨Φ, u, X, hΦ, hu, hc, fun m a g ha hg => ?_⟩
  rw [hm m a g ha hg, hN, smul_zero, IsNilpotent.exp_zero, mul_one]
  simp [LocalCorrespondence.LF.nrm]

theorem exists_intertwiner_on_inertia {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {ρ : Rep p n} {v : RamanujanSelberg.Pl F} {i : Qb →+* (LocalCorrespondence.lf v).Kb}
    {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) (hN : V.N = 0) :
    ∃ X : GL (Fin n) ℂ, ∀ (a : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg a = 0 → RegularReciprocity.St.IsWeilGroupImage i a g →
      (ρ g).val.map ι * X.val = X.val * V.ρ a := by
  obtain ⟨Φ, u, X, -, -, -, hm⟩ := weilDeligne_rel_of_monodromy_zero h hN
  refine ⟨X, fun a g ha hg => ?_⟩
  have := hm 0 a g ha (by simpa using hg)
  simpa using this

theorem map_inj_gl (ι : Ql p ≃+* ℂ) : Function.Injective fun A : GL (Fin n) (Ql p) => A.val.map ι := by
  intro A B h
  ext a b
  have := congrFun (congrFun h a) b
  exact ι.injective this

theorem finite_image_inertia {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {ρ : Rep p n} {v : RamanujanSelberg.Pl F}
    {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} (hWD : ∀ i, RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) (hN : V.N = 0)
    {P : Ideal Zb} (hP : P.IsMaximal) (hv : v.asIdeal = P.under (𝓞 F)) :
    (ρ '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite := by
  obtain ⟨i, hi, -, f, hf, hmul, -, hsm⟩ := exists_map_weilGroup_local hP hv
  obtain ⟨X, hX⟩ := exists_intertwiner_on_inertia (hWD i hi) hN
  obtain ⟨N, fN, hN'⟩ := hsm n V.ρ V.smooth
  haveI : (Gal N).FiniteIndex := by
    first | exact TB9.gal_fi fN | exact TC9.gal_fi fN | exact WeilDeligneTheory.gal_fi fN | exact CF.gal_fi fN
  let r : AbsGaloisRat → (LocalCorrespondence.Mat n)ˣ := fun g => V.ρ.toHomUnits (f g)
  have hr : (r '' (WeilDeligneTheory.LocalInertiaGroup F P : Set AbsGaloisRat)).Finite := by
    refine TotallyRealModularity.ConstantTraceCosets.fin_img (WeilDeligneTheory.LocalInertiaGroup F P) (Gal N) r (fun a ha b hb => ?_) (fun g hg hgN => ?_)
    · simp only [r]
      rw [hmul a (WeilDeligneTheory.localInertiaGroup_le_weilGroup ha) b (WeilDeligneTheory.localInertiaGroup_le_weilGroup hb), map_mul]
    · exact Units.ext (hN' g hg hgN)
  have hdeg : ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup F P, LocalCorrespondence.LF.deg (f g) = 0 := fun g hg => by
    rw [(hf g (WeilDeligneTheory.localInertiaGroup_le_weilGroup hg)).2]
    exact (WeilDeligneTheory.deg_eq_zero (WeilDeligneTheory.localInertiaGroup_le_weilGroup hg)).2 hg
  refine Set.Finite.of_finite_image (f := fun A : GL (Fin n) (Ql p) => A.val.map ι) ?_
    ((map_inj_gl (n := n) ι).injOn)
  refine (hr.image fun U : (LocalCorrespondence.Mat n)ˣ => X.val * U.val * (X⁻¹).val).subset ?_
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨r g, ⟨g, hg, rfl⟩, ?_⟩
  have := hX (f g) g (hdeg g hg) (hf g (WeilDeligneTheory.localInertiaGroup_le_weilGroup hg)).1
  show X.val * V.ρ (f g) * (X⁻¹).val = _
  rw [← this, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

end ArtinGaloisProofs.FormLocalProperties
