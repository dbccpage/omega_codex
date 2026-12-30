import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.GeneralLinearStatements
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.CosetCount
import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.InertPlace
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split chosenPlaceAbove₂ uEig avE)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange.ContractingHeckeOperators
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryBaseChange.SphericalGeneralLinearTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} (hv : ¬ Split v)
theorem indexEquiv_swap_eq_rev (a : OddUnitaryIndex n) : ixE n (sw n a) = (ixE n a).rev := Fin.ext (by rw [indexEquiv_swap_val, Fin.val_rev]; omega)
theorem uEig_rev (z : Fin n → ℂˣ) (i) : uEig z i * uEig z i.rev = 1 := by
  obtain ⟨a, rfl⟩ := (ixE n).surjective i
  rw [← indexEquiv_swap_eq_rev]
  rcases a with (a | a) | a <;> simp [uEig, sw, UnitaryLift.symplecticEigenvalues]
include hv
theorem star_I {g : LocalInvolutionMatrixUnits n v} (h : toH (chosenPlaceAbove₂ v) g ∈ AutomorphicRepresentationsGL.Iw _ _) : toH (chosenPlaceAbove₂ v) (star g) ∈ AutomorphicRepresentationsGL.Iw _ _ := by
  obtain ⟨h1, h2⟩ := SimpleTraceFormula.Iw.mem_I.1 h
  obtain ⟨k1, k2⟩ := UnitaryLift.mem_KA'.1 ((mem_integral_iff_toGeneralLinear_mem hv g).2 h1)
  refine SimpleTraceFormula.Iw.mem_I.2 ⟨(mem_integral_iff_toGeneralLinear_mem hv _).1 (UnitaryLift.mem_KA'.2 ⟨fun a b => ?_, fun a b => ?_⟩), fun i j l => ?_⟩
  · exact ((congrArg norm (star_apply g a b)).trans (norm_star _)).trans_le (k1 _ _)
  · have := star_apply g⁻¹ a b
    rw [star_inv] at this
    exact ((congrArg norm this).trans (norm_star _)).trans_le (k2 _ _)
  · rw [toGeneralLinear_val_apply, ← UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv, ContractingHeckeOperators.star_apply, norm_star, UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv (chosenPlaceAbove₂ v)]
    have := h2 j.rev i.rev (Fin.rev_lt_rev.2 l)
    rw [toGeneralLinear_val_apply] at this
    rwa [show (ixE n).symm j.rev = sw n ((ixE n).symm j) by rw [Equiv.symm_apply_eq, indexEquiv_swap_eq_rev, Equiv.apply_symm_apply],
      show (ixE n).symm i.rev = sw n ((ixE n).symm i) by rw [Equiv.symm_apply_eq, indexEquiv_swap_eq_rev, Equiv.apply_symm_apply]] at this
theorem diag_I (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) (b : Fin (2 * n + 1) → ℤ) (h : ∀ a, ‖(τ a).val‖ = UnitaryLift.residueCardAbove v ^ (-b (ixE n a))) :
    ∃ i ∈ AutomorphicRepresentationsGL.Iw (chosenPlaceAbove₂ v).1 _, ∃ j ∈ AutomorphicRepresentationsGL.Iw (chosenPlaceAbove₂ v).1 _, toH (chosenPlaceAbove₂ v) (dH τ) = i * SymplecticTransfer.tμ _ (chosenPlaceAbove₂ v).1 b * j := by
  let δ : Fin (2 * n + 1) → (Fv E (chosenPlaceAbove₂ v).1)ˣ := fun i => Units.map (evO (chosenPlaceAbove₂ v)).toMonoidHom (τ ((ixE n).symm i))
  refine ⟨SymplecticTransfer.dg fun i => δ i * SymplecticTransfer.unif (chosenPlaceAbove₂ v).1 ^ (-b i), SimpleTraceFormula.Iw.mem_I.2 ⟨SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun i => ?_, fun i j l => ?_⟩,
    1, one_mem _, ?_⟩
  · have := h ((ixE n).symm i)
    rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv (chosenPlaceAbove₂ v), Equiv.apply_symm_apply] at this
    rw [Units.val_mul, norm_mul, SymplecticTransfer.norm_unif_zpow, show ‖(δ i).val‖ = _ from this, neg_neg]
    exact (zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ _) _ _).symm.trans (by simp)
  · show ‖diagonal _ i j‖ < 1
    rw [diagonal_apply_ne _ l.ne']; simp
  · rw [toGeneralLinear_diagonalUnit, mul_one]
    refine Units.ext ?_
    show diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Units.val_mul, mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one]
def τa (a : Fin (2 * n + 1) → ℤ) (p : OddUnitaryIndex n) : (SemilocalCompletion v)ˣ :=
  Units.map (avE hv (chosenPlaceAbove₂ v)).symm.toRingHom.toMonoidHom (SymplecticTransfer.unif (chosenPlaceAbove₂ v).1 ^ a (ixE n p))
theorem ev_τa (a : Fin (2 * n + 1) → ℤ) (p : OddUnitaryIndex n) : evO (chosenPlaceAbove₂ v) (τa hv a p).val = (SymplecticTransfer.unif (chosenPlaceAbove₂ v).1 ^ a (ixE n p)).val :=
  (avE hv (chosenPlaceAbove₂ v)).apply_symm_apply _
theorem norm_uniformizerTuple (a : Fin (2 * n + 1) → ℤ) (p : OddUnitaryIndex n) : ‖(τa hv a p).val‖ = UnitaryLift.residueCardAbove v ^ (-a (ixE n p)) := by
  rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv (chosenPlaceAbove₂ v), ev_τa, SymplecticTransfer.norm_unif_zpow]; rfl
theorem toGeneralLinear_uniformizerTuple (a : Fin (2 * n + 1) → ℤ) : toH (chosenPlaceAbove₂ v) (dH (τa hv a)) = SymplecticTransfer.tμ _ (chosenPlaceAbove₂ v).1 a := by
  rw [toGeneralLinear_diagonalUnit]
  refine Units.ext ?_
  show diagonal _ = diagonal _
  congr 1; funext i
  exact (ev_τa hv a _).trans (by rw [Equiv.apply_symm_apply])
theorem cov (hn : 1 ≤ n) (α) : Cov (chosenPlaceAbove₂ v).1 n (ΛI n v) (toH (chosenPlaceAbove₂ v)) (chT α) α := by
  have q1 : 1 < UnitaryLift.residueCardAbove v := UnitaryIwahoriSubgroup.q_gt
  refine ⟨fun x hx => ?_, fun a ha => ⟨dH (τa hv a), .inr ⟨τa hv a, rfl, .inl ⟨rfl, fun p r l => ?_⟩⟩,
    ⟨1, one_mem _, 1, one_mem _, by rw [toGeneralLinear_uniformizerTuple, one_mul, mul_one]⟩, ?_⟩⟩
  · obtain ⟨τ, h1, h2⟩ := UnitaryIwahoriSubgroup.exists_diagonal_norm_strictMono hv hn hx
    refine ⟨vl x, fun i j l => ?_, ?_, rfl⟩
    · have := h2 ((ixE n).symm i) ((ixE n).symm j) (by simpa using l)
      rw [UnitaryIwahoriSubgroup.norm_eq_zpow_diagonalValuation hv h1, UnitaryIwahoriSubgroup.norm_eq_zpow_diagonalValuation hv h1, zpow_lt_zpow_iff_right₀ q1] at this
      simpa using this
    · have := diag_I hv τ (vl x) (UnitaryIwahoriSubgroup.norm_eq_zpow_diagonalValuation hv h1)
      rwa [← eq_diagonalUnit_of_val h1] at this
  · rw [norm_uniformizerTuple, norm_uniformizerTuple, zpow_lt_zpow_iff_right₀ q1]; exact neg_lt_neg (ha l)
  · have : vl (dH (τa hv a)) = a := funext fun i => by
      obtain ⟨p, rfl⟩ := (ixE n).surjective i
      exact UnitaryIwahoriSubgroup.diagonalValuation_eq_of_norm hv (diagonalUnit_val₅ _) (norm_uniformizerTuple hv a p)
    rw [chT, this]; rfl
omit hv
theorem iwahoriSpherical_of_generalLinear (h1 : GenericAntitoneIsPrincipalSeries) (h2 : GL2) : KHs := by
  intro E _ _ n v hU hv hn ρ g z hz
  refine ⟨fun gn ne => h1 E _ n ρ _ _ _ _ g (cov hv hn _) gn hz ne, fun hH hU k η hk hη => ?_⟩
  let e := MulEquiv.ofBijective (toH (n := n) (chosenPlaceAbove₂ v)) (toGeneralLinear_bijective hv)
  have ee : ∀ x, e.symm (toH (chosenPlaceAbove₂ v) x) = x := e.symm_apply_apply
  have ee' : ∀ x, toH (chosenPlaceAbove₂ v) (e.symm x) = x := e.apply_symm_apply
  refine h2 E _ n ρ _ _ _ _ g (cov hv hn _) hH hU (uEig_rev z) (fun x => toH (chosenPlaceAbove₂ v) (star (e.symm x))⁻¹) k η
    (fun x hx => ?_) (fun x y => ?_) (fun x => ?_) (fun a ha => ?_) (fun x => ?_) hη
  · rw [map_inv]; exact inv_mem (star_I hv (by rwa [ee']))
  · rw [map_mul, star_mul, _root_.mul_inv_rev, map_mul]
  · simp only [ee]; rw [star_inv, star_star, inv_inv, ee']
  · rw [← toGeneralLinear_uniformizerTuple hv a, ee, star_diagonalUnit, diagonalUnit_inv₃]
    refine diag_I hv _ _ fun p => ?_
    rw [Pi.inv_apply, nu_inv hv, nu_star, norm_uniformizerTuple, indexEquiv_swap_eq_rev, ← _root_.zpow_neg]
  · have := hk (e.symm x); rwa [ee'] at this
end UnitaryBaseChange.SphericalGeneralLinearTransfer
end
end
section
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer AutomorphicRepresentationsGL SimpleTraceFormula SimpleTraceFormula.Iw
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryBaseChange.SphericalGeneralLinearTransfer
theorem exists_perm_of_multiset_eq₂ {N : ℕ} {α β : Fin N → ℂ} (h : ms β = ms α) : ∃ s : Equiv.Perm (Fin N), α ∘ s = β := by
  classical
  have : ∀ c, Fintype.card {i // β i = c} = Fintype.card {i // α i = c} := fun c => by
    have := congrArg (Multiset.count c) h
    simp only [ms, Multiset.count_map] at this
    simp only [Fintype.card_subtype, eq_comm (b := c)]
    exact this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (this c), funext fun i => Equiv.ofFiberEquiv_map _ i⟩
theorem gl1 (C : Core) : GenericAntitoneIsPrincipalSeries := by
  intro F _ v n ρ X Λ t χ α g hc gn an ne
  obtain ⟨z, rfl, em⟩ := exists_principalSeries_embedding_of_ne_bot g hc ne
  have hu := C F v _ ρ z (Nat.succ_pos _) g gn em an
  refine ⟨hu, fun β hβ => ?_⟩
  obtain ⟨s, rfl⟩ := exists_perm_of_multiset_eq₂ hβ
  let m : MeasurableSpace (GLv (Fin (2 * n + 1)) v) := borel _
  have : BorelSpace (GLv (Fin (2 * n + 1)) v) := ⟨rfl⟩
  have : LG (GLv (Fin (2 * n + 1)) v) := locallyCompactGroup_generalLinear
  obtain ⟨μ, uμ⟩ := exists_isTwoSidedHaarMeasure_generalLinear (v := v) (n := 2 * n + 1)
  obtain ⟨M, -, -, -, h4, h5⟩ := iwahoriDoubleCosetTrace_of_smoothOperatorCalculus operatorDatum F v _ μ (Nat.succ_pos _) ρ g
  have hm : HeckeM ρ (al v z) := by
    obtain ⟨e, he⟩ := Lc.RIso.symm (emb_iso' g (irr hu) em)
    obtain ⟨y, y0, hy⟩ := sph_RP (v := v) (z := z)
    exact ⟨⟨e y, e.map_ne_zero_iff.2 y0, fun k hk => by rw [← he, hy k hk]⟩, _, em.subquotient_of_embedding, fun _ => rfl⟩
  refine h5 _ ?_ fun i j => hu _ _
  rw [h4 _ hm hu]
  exact Multiset.mem_map.2 ⟨s, Finset.mem_univ_val _, rfl⟩
theorem iwahoriSpherical_of_core (C : Core) (h2 : GL2) : KHs := iwahoriSpherical_of_generalLinear (gl1 C) h2
end UnitaryBaseChange.SphericalGeneralLinearTransfer
end
end
