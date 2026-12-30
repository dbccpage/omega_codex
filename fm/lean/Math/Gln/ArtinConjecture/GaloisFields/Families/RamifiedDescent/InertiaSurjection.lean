import Gln.ArtinConjecture.GaloisFields.Families.RamifiedDescent.InertialCharacters
import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.WeilGroupDegrees
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.LocalRestrictionInduction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.CommutativeImageCharacters
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.UnramifiedExtensions
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option linter.all false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalEulerProductInertia
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.F8T_tower
open ArtinGaloisProofs.TotallyRamifiedTowerDescent (img img_spec weilToGaloisHom over_conj img_conj comm_mem gal_iff)

section ram
variable {f : ℕ} {K K' : Fld} [NumberField K] [NumberField K']

theorem sur (hc : ArtinGalois.Data.CycExt f K K') {w' : RamanujanSelberg.Pl K'}
    (hin : ∀ P, Lies P (pu hc.1 w') → ∀ s ∈ Gal K, ∃ s' ∈ Ine P ⊓ Gal K, s'⁻¹ * s ∈ Gal K')
    {i : Qb →+* (lf (pu hc.1 w')).Kb} (hi : RegularReciprocity.St.Over (pu hc.1 w') i) (s : AbsGaloisRat) (hs : s ∈ Gal K) :
    ∃ u, deg u = 0 ∧ (img hi u).1⁻¹ * s ∈ Gal K' := by
  obtain ⟨P, hP⟩ := exists_lies (pu hc.1 w')
  obtain ⟨s', hs', hss⟩ := hin P hP s hs
  obtain ⟨i1, hi1, -, hlift⟩ := ArtinGaloisProofs.InertiaWeilLift.loc_lift P hP.1 (pu hc.1 w') hP.2.symm
  obtain ⟨u, hu, him⟩ := hlift s' hs'
  obtain ⟨τ, hτ, hτi⟩ := over_conj hi hi1
  refine ⟨u, hu, ?_⟩
  rw [ArtinGaloisProofs.e_loc3.img_uniq (img_spec hi u) (img_conj hτi him)]
  have := mul_mem (comm_mem hc hs'.2 (inv_mem hτ)) hss
  simpa [_root_.mul_inv_rev, mul_assoc] using this
end ram

theorem im_of_fix {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (w : x.W)
    (h : ∀ a : y.K, w.1.1 (e.b.symm (algebraMap y.K y.Kb a)) = e.b.symm (algebraMap y.K y.Kb a)) :
    ∃ g', e.Im g' w := by
  have hi : ∀ z, e.b ((ArtinGaloisProofs.LocalParameterResInd.chosenModel x).ι z) = (ArtinGaloisProofs.LocalParameterResInd.up e).ι z := fun z =>
    (ArtinGaloisProofs.LocalParameterResInd.up_over_chosenModel e).2.2 z
  have hW := ArtinGaloisProofs.InducedTraceFormula.W_of_fix e _ _ (ArtinGaloisProofs.LocalParameterResInd.up_le e) hi w fun a => by
    rw [h a, RingEquiv.apply_symm_apply]
  exact ⟨(ArtinGaloisProofs.LocalParameterResInd.up e).θ.symm ⟨_, hW⟩, (ArtinGaloisProofs.LocalParameterResInd.up_im e _ w).2 (by simp)⟩

theorem fix_top {A C : Fld} [NumberField A] [NumberField C] {v : RamanujanSelberg.Pl A} {u : RamanujanSelberg.Pl C}
    (e : LocalCorrespondence.Ext (lf v) (lf u)) {j : Qb →+* (lf u).Kb} (hj : RegularReciprocity.St.Over u j) {w : (lf v).W} {g : AbsGaloisRat}
    (hg : RegularReciprocity.St.IsWeilGroupImage (e.b.symm.toRingHom.comp j) w g) (hg2 : g ∈ Gal C) : ∃ w' : (lf u).W, e.Im w' w := by
  let τ : (lf u).Kb ≃+* (lf u).Kb := (e.b.symm.trans w.1.1.toRingEquiv).trans e.b
  have τ_apply : ∀ z, τ (e.b z) = e.b (w.1.1 z) := fun z => by
    show e.b (w.1.1 (e.b.symm (e.b z))) = _
    rw [e.b.symm_apply_apply]
  have hτK : ∀ z : C, τ (algebraMap _ _ (algebraMap C (lf u).K z)) = algebraMap _ _ (algebraMap C (lf u).K z) := fun z => by
    rw [← hj z]
    show e.b (w.1.1 (e.b.symm (j (z : Qb)))) = j (z : Qb)
    rw [show w.1.1 (e.b.symm (j (z : Qb))) = e.b.symm (j (g (z : Qb))) from (hg (z : Qb)).symm,
      gal_iff.1 hg2 _ z.2, e.b.apply_symm_apply]
  letI := e.f.toAlgebra
  haveI : ContinuousSMul (lf v).K (lf u).K := continuousSMul_of_algebraMap _ _ e.cont
  let b := Module.finBasis ℚ C
  let S : Submodule (lf v).K (lf u).K :=
    Submodule.span (lf v).K (Set.range fun n => algebraMap C (lf u).K (b n))
  have hS : ∀ z : C, algebraMap C (lf u).K z ∈ S := fun z => by
    rw [← b.sum_repr z, map_sum]
    refine sum_mem fun n _ => ?_
    rw [Algebra.smul_def, map_mul, show algebraMap C (lf u).K (algebraMap ℚ C (b.repr z n)) =
      algebraMap (lf v).K (lf u).K (algebraMap A (lf v).K (algebraMap ℚ A (b.repr z n))) by
        simp only [eq_ratCast, map_ratCast], ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  haveI : FiniteDimensional (lf v).K S := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hST : ∀ c, c ∈ S := fun c =>
    (Submodule.closed_of_finiteDimensional S).closure_subset_iff.2
      (Set.range_subset_iff.2 hS) (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 C) C u c)
  have hτ : ∀ c : (lf u).K, τ (algebraMap _ _ c) = algebraMap _ _ c := fun c => by
    induction hST c using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact hτK (b n)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, map_mul, hx]
      congr 1
      show τ (algebraMap _ _ (e.f a)) = algebraMap _ _ (e.f a)
      rw [← e.comm, τ_apply, w.1.1.commutes]
  refine im_of_fix e w ?_
  intro c
  have h1 := hτ c
  have h2 : τ (algebraMap (lf u).K (lf u).Kb c) = e.b (w.1.1 (e.b.symm (algebraMap (lf u).K (lf u).Kb c))) := rfl
  rw [h2, ← RingEquiv.eq_symm_apply] at h1
  exact h1

section eig
variable {ι : Type} {n : ℕ}

def E (A : ι → Matrix (Fin n) (Fin n) ℂ) (χ : ι → ℂ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ w, A w *ᵥ v = χ w • v}
  add_mem' {a c} ha hc w := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mulVec_add, ha w, hc w, smul_add]
  zero_mem' w := by simp
  smul_mem' a v hv w := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mulVec_smul, hv w, smul_comm]

theorem E_eq (A : ι → Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ι → ℂ) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (hb : ∀ k w, A w *ᵥ b k = c k w • b k) (χ : ι → ℂ) :
    E A χ = Submodule.span ℂ (Set.range (⇑b ∘ (Subtype.val : {k // c k = χ} → Fin n))) := by
  apply le_antisymm
  · intro v hv
    have hz : ∀ k, c k ≠ χ → b.repr v k = 0 := fun k hk => by
      obtain ⟨w, hw⟩ := Function.ne_iff.1 hk
      have h1 : A w *ᵥ v = ∑ k, (b.repr v k * c k w) • b k := by
        conv_lhs => rw [← b.sum_repr v]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mulVec_smul, hb, smul_smul]
      have h3 : b.repr (∑ k, (b.repr v k * c k w) • b k) k = b.repr v k * c k w := by
        rw [b.repr_sum_self]
      have h4 : b.repr (χ w • v) k = χ w * b.repr v k := by simp
      have hv' : χ w • v = ∑ k, (b.repr v k * c k w) • b k := (hv w).symm.trans h1
      rw [hv', h3] at h4
      have : b.repr v k * (c k w - χ w) = 0 := by rw [mul_sub, h4]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) hw
    rw [← b.sum_repr v]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : c k = χ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    · rw [hz k hk, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩ w
    show A w *ᵥ b k = χ w • b k
    rw [hb, hk]

theorem finrank_E (A : ι → Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ι → ℂ) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (hb : ∀ k w, A w *ᵥ b k = c k w • b k) (χ : ι → ℂ) :
    Module.finrank ℂ (E A χ) = Multiset.count χ (Finset.univ.val.map c) := by
  rw [E_eq A c b hb χ, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_subtype, Multiset.count_map]
  rw [Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun k _ => eq_comm

theorem chars_eq {x : LocalCorrespondence.LF} {U U' : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (h' : WD.IsSum U' 0 V) :
    (Finset.univ.val.map fun k (u : x.W) => (U k).ρ u 0 0) = Finset.univ.val.map fun k (u : x.W) => (U' k).ρ u 0 0 := by
  obtain ⟨-, b, hb⟩ := ArtinGaloisProofs.PrincipalSeriesFixedDimension.sum_eig h
  obtain ⟨-, b', hb'⟩ := ArtinGaloisProofs.PrincipalSeriesFixedDimension.sum_eig h'
  ext χ
  rw [← finrank_E (fun u => V.ρ u) _ b hb χ, ← finrank_E (fun u => V.ρ u) _ b' hb' χ]

theorem roots_sum {x : LocalCorrespondence.LF} {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (w : x.W) :
    (V.ρ w).charpoly.roots = Finset.univ.val.map fun k => (U k).ρ w 0 0 := by
  obtain ⟨J, hJ, h1, -⟩ := ArtinGaloisProofs.f42.sum_mat h
  obtain ⟨u, rfl⟩ := hJ
  have : V.ρ w = u.val * Matrix.diagonal (fun k => (U k).ρ w 0 0) * u⁻¹.val := by
    rw [← h1 w, mul_assoc, Units.mul_inv, mul_one]
  rw [this, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun k _ => Polynomial.X_sub_C_ne_zero _)]
  simp [Multiset.bind_singleton]

theorem charpoly_res {x y : LocalCorrespondence.LF} {e : LocalCorrespondence.Ext x y} {V : WD x n} {V2 : WD y n} (h : WD.IsRes e V V2) {w' : y.W}
    {w : x.W} (hi : e.Im w' w) : (V2.ρ w').charpoly = (V.ρ w).charpoly := by
  obtain ⟨X, -, hX⟩ := h
  have : V2.ρ w' = X.val * V.ρ w * X⁻¹.val := by
    rw [← hX w' w hi, mul_assoc, Units.mul_inv, mul_one]
  rw [this, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
end eig

theorem t3_of {n : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] (hs : StrongMultiplicityOneHypothesis) (hn : 0 < n) (h : K ≤ K')
    {φ : RamanujanSelberg.G K n → ℂ} {φ' : RamanujanSelberg.G K' n → ℂ} (hφ' : IsAlmostSphericalCuspForm φ')
    (h3 : ∀ (w' : RamanujanSelberg.Pl K') (w : RamanujanSelberg.Pl K), PlaceLiesAbove w' w → Toral w φ → Toral w' φ' ∧ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r →
      ∀ (e : LocalCorrespondence.Ext (lf w) (lf w')) V V', EOv h e → ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → LocalCorrespondence.WD.IsRes e V V' →
        ArtinGalois.Aut.HasFiniteLocalParameter r w' φ' V') : T3 h φ φ' := by
  intro v w hv hT
  subst hv
  obtain ⟨hT', h3'⟩ := h3 w _ (ov_pu_self h w) hT
  refine ⟨hT', fun ar ε r hL e he V V2 hV hV2 => ?_⟩
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.WeilGroupInducedCharacters.res_ex e V
  have hRP := h3' ar ε r hL e V R he hV hR
  obtain ⟨Y, hYN, hY⟩ := ((hs K' n φ' hn hφ').1 ar ε r hL w).2.1 R V2 hRP hV2
  obtain ⟨X, hXN, hX⟩ := hR
  refine ⟨Y * X, ?_, fun w1 w0 hi => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hYN, mul_assoc, hXN, ← mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, hY, mul_assoc, hX w1 w0 hi, ← mul_assoc]

end ArtinGaloisProofs.LocalEulerProductInertia
