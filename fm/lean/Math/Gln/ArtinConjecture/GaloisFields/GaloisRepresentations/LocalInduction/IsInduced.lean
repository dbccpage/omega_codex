import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.RelativeDegree
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem over_uniq {L : Fld} [NumberField L] {w : RamanujanSelberg.Pl L} {x : LocalCorrespondence.LF} (b : x.Kb ≃+* (lf w).Kb) (i : Qb →+* x.Kb)
    {s1 s2 : AbsGaloisRat} (h1 : RegularReciprocity.St.Over w (b.toRingHom.comp (i.comp (s1 : Qb →+* Qb))))
    (h2 : RegularReciprocity.St.Over w (b.toRingHom.comp (i.comp (s2 : Qb →+* Qb)))) : s1⁻¹ * s2 ∈ Gal L := by
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have e1 := h1 ⟨z, hz⟩
  have e2 := h2 ⟨z, hz⟩
  rw [← e2] at e1
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at e1
  have e3 : s1 z = s2 z := i.injective (b.injective e1)
  show s1.symm (s2 z) = z
  rw [← e3]; exact s1.symm_apply_apply z

theorem img_ext {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (i : Qb →+* x.Kb) (s : AbsGaloisRat) {u : x.W} {u' : y.W} {g : AbsGaloisRat}
    (hg : ∀ z, i (g z) = u.1.1 (i z)) (hIm : e.Im u' u) :
    ∀ z, (e.b.toRingHom.comp (i.comp (s : Qb →+* Qb))) ((s⁻¹ * g * s) z) =
      u'.1.1 ((e.b.toRingHom.comp (i.comp (s : Qb →+* Qb))) z) := by
  intro z
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, show s (s⁻¹ (g (s z))) = g (s z) from s.apply_symm_apply _, hg]
  exact hIm _

theorem mul_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n) (a : Fin n) (b : Fin 1) :
    (M * Matrix.of (fun c (_ : Fin 1) => if c = y then (1 : ℂ) else 0)) a b = M a y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ y) h

variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

theorem mem_gal_kF_sup_of_mem_gal_sup {K L : Fld} (hk : D.kF ≤ K) (hL : L = K ⊔ A.M) {g : AbsGaloisRat} (hg : g ∈ Gal L) :
    g ∈ Gal (D.kF ⊔ A.M) := by
  subst hL
  rw [mem_gal_sup] at hg ⊢
  exact ⟨gal_anti hk hg.1, hg.2⟩

theorem isInd_main {K : Fld} [NumberField K] (hMid : A.Mid K) {L : Fld} [NumberField L] (h : K ≤ L) (hL : L = K ⊔ A.M)
    {v : RamanujanSelberg.Pl K} (i : Qb →+* (lf v).Kb) (hex : ∀ w : (lf v).W, ∃ g, RegularReciprocity.St.IsWeilGroupImage i w g) (hi : RegularReciprocity.St.Over v i)
    {P : Ideal Zb} (hP : ArtinGalois.Fam.Lies P v) (hv : (B.p : 𝓞 K) ∉ v.asIdeal)
    (hine : ∀ (w : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → RegularReciprocity.St.IsWeilGroupImage i w g → g ∈ Ine P)
    {ι : Type} [Fintype ι] (pl : ι → RamanujanSelberg.Pl L) (e : ∀ w : ι, LocalCorrespondence.Ext (lf v) (lf (pl w))) (Pw : ∀ w : ι, LocalCorrespondence.WD (lf (pl w)) 1)
    (s : ι → AbsGaloisRat) (hsK : ∀ w, s w ∈ Gal K)
    (hsO : ∀ w, RegularReciprocity.St.Over (pl w) ((e w).b.toRingHom.comp (i.comp (s w : Qb →+* Qb))))
    (hmatch : ∀ w (u' : (lf (pl w)).W) (g' : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage ((e w).b.toRingHom.comp (i.comp (s w : Qb →+* Qb))) u' g' →
      B.iC ((A.psiEta η g').val 0 0) = (Pw w).ρ u' 0 0)
    (hsum : ∑ w, (e w).deg = B.p)
    (hcover : ∀ s0 ∈ Gal K, ∃ (w : ι) (u : (lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i u g ∧
      RegularReciprocity.St.Over (pl w) ((e w).b.toRingHom.comp (i.comp ((g⁻¹ * s0 : AbsGaloisRat) : Qb →+* Qb)))) :
    LocalCorrespondence.WD.IsInd e Pw (InducedWeilDeligneRep A η i hex hi hMid.1.1 hP hv hine) := by
  have hk : D.kF ≤ K := hMid.1.1
  have hy : ∀ w, ∃ a, (A.t a)⁻¹ * s w ∈ Gal (D.kF ⊔ A.M) := fun w => (cosets_kF A).2.2 (s w) (gal_anti hk (hsK w))
  choose yI hyI using hy
  refine ⟨by simp [hsum], fun w => Matrix.of (fun c (_ : Fin 1) => if c = yI w then (1 : ℂ) else 0), ?_, fun w => ⟨?_, fun u' u hIm => ?_⟩⟩
  ·
    refine eq_top_iff.2 ?_
    rw [← (Pi.basisFun ℂ (Fin B.p)).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨s0, hs0K, hs0⟩ := exists_coset A hMid.1 x
    obtain ⟨w, u, g, hg, hO⟩ := hcover s0 hs0K
    have hgal : gal i hex u = g := img_uniq i (gal_spec i hex u) hg
    have hLm := over_uniq (e w).b i (hsO w) hO
    have h2 : (g⁻¹ * s0)⁻¹ * s w ∈ Gal (D.kF ⊔ A.M) := by
      have := mem_gal_kF_sup_of_mem_gal_sup A hk hL (inv_mem hLm); convert this using 1; group
    have hmem : (A.t x)⁻¹ * g * A.t (yI w) ∈ Gal (D.kF ⊔ A.M) := by
      have := mul_mem (mul_mem hs0 h2) (inv_mem (hyI w))
      convert this using 1; group
    refine Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem u ?_)
    refine ⟨fun _ => (B.iC (fE A η ((A.t x)⁻¹ * g * A.t (yI w))))⁻¹, ?_⟩
    funext a
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.basisFun_apply]
    rw [mul_col]
    show ((InducedCharacterMatrix A η (gal i hex u)).map B.iC) a (yI w) * _ = _
    rw [hgal, Matrix.map_apply]
    simp only [InducedCharacterMatrix]
    by_cases hax : a = x
    · subst hax
      rw [if_pos hmem, Pi.single_eq_same]
      exact mul_inv_cancel₀ (by simpa using fE_ne_zero A η _)
    · rw [if_neg (fun h' => hax (col_uniq A h' hmem)), Pi.single_eq_of_ne hax]
      simp
  ·
    show (0 : LocalCorrespondence.Mat B.p) * _ = _ * (Pw w).N
    rw [fin_one_eq_zero_of_isNilpotent_of_isReduced (Pw w).nil]
    ext a b; simp [Matrix.mul_apply]
  ·
    set g := gal i hex u
    have hg : RegularReciprocity.St.IsWeilGroupImage i u g := gal_spec i hex u
    have hg' := img_ext (e w) i (s w) hg hIm
    have hg'L : (s w)⁻¹ * g * s w ∈ Gal L := img_mem _ (hsO w) hg'
    have hH' := mem_gal_kF_sup_of_mem_gal_sup A hk hL hg'L
    have hm := hmatch w u' _ hg'
    ext a b
    rw [Subsingleton.elim b 0, mul_col, Matrix.mul_apply, Fin.sum_univ_one]
    show ((InducedCharacterMatrix A η g).map B.iC) a (yI w) = _
    rw [Matrix.map_apply]
    simp only [InducedCharacterMatrix]
    have hyy : (A.t (yI w))⁻¹ * g * A.t (yI w) ∈ Gal (D.kF ⊔ A.M) := by
      have := mul_mem (mul_mem (hyI w) hH') (inv_mem (hyI w))
      convert this using 1; group
    by_cases hay : a = yI w
    · subst hay
      rw [if_pos hyy, Matrix.of_apply, if_pos rfl, one_mul, ← hm]
      congr 1
      have e1 : (A.t (yI w))⁻¹ * g * A.t (yI w) =
          ((A.t (yI w))⁻¹ * s w) * (((s w)⁻¹ * g * s w) * ((A.t (yI w))⁻¹ * s w)⁻¹) := by group
      rw [e1, fE_mul_of_mem_gal A η (hyI w) (mul_mem hH' (inv_mem (hyI w))), fE_mul_of_mem_gal A η hH' (inv_mem (hyI w))]
      have e2 : fE A η ((A.t (yI w))⁻¹ * s w) * fE A η ((A.t (yI w))⁻¹ * s w)⁻¹ = 1 := by
        rw [← fE_mul_of_mem_gal A η (hyI w) (inv_mem (hyI w)), mul_inv_cancel, auxFamily_one]
      show _ = fE A η _
      linear_combination (fE A η ((s w)⁻¹ * g * s w)) * e2
    · rw [if_neg (fun h' => hay (col_uniq A h' hyy)), Matrix.of_apply, if_neg hay]
      simp

end ArtinGaloisProofs.LocalInductionOfCharacter
