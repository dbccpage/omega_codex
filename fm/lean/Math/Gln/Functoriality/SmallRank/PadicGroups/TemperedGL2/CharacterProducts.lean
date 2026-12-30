import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
open NumberField Filter Matrix
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GT.TwoCharacterPrincipalSeries
open AutomorphicRepresentationsGL hiding WBC IsCusp
open WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm ClassSubquotientOfProduct Dat dm_class_eq_card)
open LocalCoefficients (chr)
section tr
variable {H Y : Type} [Group H] [AddCommGroup Y] [Module ℂ Y]
theorem subquotient_map (ℓ : Y ≃ₗ[ℂ] ℂ) {ρ : Rp H} {P : Submodule ℂ (H → Y)} {Q : Submodule ℂ (H → ℂ)}
    (h : ∀ f ∈ P, (fun g => ℓ (f g)) ∈ Q) (s : AutomorphicComparison.IsSubquotientRep P ρ) : AutomorphicComparison.IsSubquotientRep Q ρ := by
  obtain ⟨A, hA, hR, T, hT, hT2⟩ := s
  let L : (H → Y) ≃ₗ[ℂ] (H → ℂ) := LinearEquiv.piCongrRight fun _ => ℓ
  refine ⟨A.map L.toLinearMap, ?_, ?_, T ∘ₗ L.symm.toLinearMap, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact h f (hA hf)
  · rintro g _ ⟨f, hf, rfl⟩; exact ⟨SymplecticTransfer.rt g f, hR g f hf, rfl⟩
  · rw [← Submodule.map_comp, ← hT]; congr 1; ext f; simp
  · rintro g _ ⟨f, hf, rfl⟩
    have e : SymplecticTransfer.rt g (L f) = L (SymplecticTransfer.rt g f) := rfl
    simpa [e] using hT2 g f hf
end tr
variable {x : Pt}
abbrev bl : SymplecticTransfer.Blocks 2 := ⟨2, id, monotone_id, Function.surjective_id⟩
def eo (i : Fin 2) : bl.B i ≃ Fin 1 :=
  ⟨fun _ => 0, fun _ => ⟨i, rfl⟩, fun a => Subtype.ext a.2.symm, fun a => Subsingleton.elim _ _⟩
def pr (χ : Fin 2 → Chr x) (i : Fin 2) : Rp (GLv (bl.B i) x.v) := reidx (eo i) (chr x (χ i))
theorem card_block_eq_one (i : Fin 2) : Fintype.card (bl.B i) = 1 := by simp
theorem factorRep_scalar (χ : Fin 2 → Chr x) (i : Fin 2) (z : x.Kˣ) (y : ℂ) :
    (show ℂ from (pr χ i).π (GeneralLinearGroup.scalar (bl.B i) z) y) = χ i z * y := by
  have e : GeneralLinearGroup.det (Units.map (Matrix.reindexAlgEquiv x.K x.K (eo i)).toMulEquiv.toMonoidHom
      (GeneralLinearGroup.scalar (bl.B i) z)) = z := by
    refine Units.ext ?_
    have := congrArg Units.val (det_sc (x := x) (ι := bl.B i) z)
    rw [card_block_eq_one, pow_one] at this
    rw [← this]
    exact Matrix.det_reindexAlgEquiv x.K x.K (eo i) _
  show ((χ i (GeneralLinearGroup.det _) : ℂ) • (1 : Module.End ℂ ℂ)) y = _
  rw [e]; simp
theorem rho0 : bl.rho 0 = 1 / 2 := by
  have a : (Finset.univ.filter fun a : Fin 2 => (0 : Fin 2) < bl.blk a).card = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_two]; simp
  have b : (Finset.univ.filter fun a : Fin 2 => bl.blk a < (0 : Fin 2)).card = 0 := by
    rw [Finset.card_filter, Fin.sum_univ_two]; simp
  rw [SymplecticTransfer.Blocks.rho, a, b]; simp
theorem rho1 : bl.rho 1 = -1 / 2 := by
  have a : (Finset.univ.filter fun a : Fin 2 => (1 : Fin 2) < bl.blk a).card = 0 := by
    rw [Finset.card_filter, Fin.sum_univ_two]; simp
  have b : (Finset.univ.filter fun a : Fin 2 => bl.blk a < (1 : Fin 2)).card = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_two]; simp
  rw [SymplecticTransfer.Blocks.rho, a, b]; simp
theorem inQ (y : x.K) (a d : x.Kˣ) :
    bl.HasLeviComponent (fun i => GeneralLinearGroup.scalar (bl.B i) (![a, d] i)) (n y * diag a d) := by
  refine ⟨fun p q h => ?_, fun i p q => ?_⟩
  · have h' : q < p := h
    obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 0 := by omega
    simp [n, diag]
  · obtain ⟨p, hp⟩ := p
    obtain ⟨q, hq⟩ := q
    obtain rfl : p = i := hp
    obtain rfl : q = p := hq
    fin_cases q <;> simp [n, diag, GeneralLinearGroup.scalar]
def el (χ : Fin 2 → Chr x) : (⨂[ℂ] i : Fin bl.r, (pr χ i).Y) ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.constantBaseRingEquiv (Fin 2) ℂ).toLinearEquiv
theorem tensorFunctional_map_scalar (χ : Fin 2 → Chr x) (a d : x.Kˣ) (t : ⨂[ℂ] i : Fin bl.r, (pr χ i).Y) :
    el χ (PiTensorProduct.map (fun i => (pr χ i).π (GeneralLinearGroup.scalar (bl.B i) (![a, d] i))) t) =
      χ 0 a * χ 1 d * el χ t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    rw [map_smul, map_smul, map_smul, PiTensorProduct.map_tprod]
    have e : ∀ (y : ∀ i : Fin bl.r, (pr χ i).Y), el χ (PiTensorProduct.tprod ℂ y) = (show ℂ from y 0) * (show ℂ from y 1) := fun y =>
      (PiTensorProduct.constantBaseRingEquiv_tprod (ι := Fin 2) (R := ℂ) y).trans (Fin.prod_univ_two _)
    rw [e, e]
    change r • ((show ℂ from (pr χ 0).π (GeneralLinearGroup.scalar (bl.B 0) a) (y 0)) *
      (show ℂ from (pr χ 1).π (GeneralLinearGroup.scalar (bl.B 1) d) (y 1))) = _
    rw [factorRep_scalar, factorRep_scalar]
    simp only [smul_eq_mul]; ring
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
theorem sq_eq {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    (A : ℂ) ^ ((0 : ℂ) + 1 / 2) * (D : ℂ) ^ ((0 : ℂ) + -1 / 2) = (√(A / D) : ℝ) := by
  have a : (A : ℂ) ^ ((0 : ℂ) + 1 / 2) = ((A ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hA.le]; norm_num
  have d : (D : ℂ) ^ ((0 : ℂ) + -1 / 2) = ((D ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hD.le]; norm_num
  rw [a, d, ← Complex.ofReal_mul, Real.sqrt_eq_rpow, Real.div_rpow hA.le hD.le, Real.rpow_neg hD.le]
  exact congrArg _ (div_eq_mul_inv _ _).symm
theorem det_s (i : Fin 2) (z : x.Kˣ) : (GeneralLinearGroup.scalar (bl.B i) z).val.det = z := by
  have := congrArg Units.val (det_sc (x := x) (ι := bl.B i) z)
  rw [card_block_eq_one, pow_one] at this
  exact this
theorem ind_mem (χ : Fin 2 → Chr x) {f : GLv (Fin 2) x.v → ⨂[ℂ] i : Fin bl.r, (pr χ i).Y}
    (hf : f ∈ SymplecticTransfer.Ind bl (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (pr χ i).π (l i)) (0 : Fin bl.r → ℂ)) :
    SymplecticTransfer.FSmooth (fun g => el χ (f g)) ∧ ∀ (y : x.K) a d g, el χ (f (n y * diag a d * g)) =
      χ 0 a * χ 1 d * (√(‖(a : x.K)‖ / ‖(d : x.K)‖) : ℝ) * el χ (f g) := by
  refine ⟨?_, fun y a d g => ?_⟩
  · have e : {h | SymplecticTransfer.rt h (fun g => el χ (f g)) = fun g => el χ (f g)} = {h | SymplecticTransfer.rt h f = f} := by
      ext h
      exact ⟨fun k => funext fun g => (el χ).injective (congrFun k g), fun k => funext fun g => congrArg (el χ) (congrFun k g)⟩
    rw [SymplecticTransfer.FSmooth, e]; exact hf.1
  · rw [hf.2 _ _ g (inQ y a d), map_smul, tensorFunctional_map_scalar]
    have key : (∏ i : Fin bl.r, ((‖(GeneralLinearGroup.scalar (bl.B i) (![a, d] i)).val.det‖ : ℝ) : ℂ) ^
        ((0 : Fin bl.r → ℂ) i + bl.rho i)) = (√(‖(a : x.K)‖ / ‖(d : x.K)‖) : ℝ) := by
      refine (Fin.prod_univ_two _).trans ?_
      rw [det_s, det_s]
      show ((‖(a : x.K)‖ : ℝ) : ℂ) ^ ((0 : ℂ) + bl.rho 0) * ((‖(d : x.K)‖ : ℝ) : ℂ) ^ ((0 : ℂ) + bl.rho 1) = _
      rw [rho0, rho1]
      exact sq_eq (norm_pos_iff.2 a.ne_zero) (norm_pos_iff.2 d.ne_zero)
    refine (congrArg (· • _) key).trans ?_
    simp only [smul_eq_mul]; ring
theorem sq_ps {χ : Fin 2 → Chr x} (k : ∀ i, Continuous (χ i)) {ρ : Rp (GLv (Fin 2) x.v)} (g : ρ.Good)
    (h : ClassSubquotientOfProduct (cl ρ) [ch (χ 0), ch (χ 1)]) : AutomorphicComparison.IsSubquotientRep (PS (χ 0) (χ 1)) ρ := by
  have d : Dat bl (pr χ) [ch (χ 0), ch (χ 1)] := by
    have gd : ∀ i, (pr χ i).Good := fun i => Lc.good_reidx _ (good_chr (k i))
    refine ⟨gd, ?_⟩
    have e : ∀ i, cl (pr χ i) = ch (χ i) := fun i => LocalHarmonicAnalysis.LinkedSegments.class_reindex _ (good_chr (k i))
    simp [List.ofFn_succ, e]
  refine subquotient_map (el χ) (fun f hf => ?_) (LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.any g d h)
  let L : (GLv (Fin 2) x.v → ⨂[ℂ] i : Fin bl.r, (pr χ i).Y) →ₗ[ℂ] (GLv (Fin 2) x.v → ℂ) :=
    (LinearEquiv.piCongrRight fun _ => el χ).toLinearMap
  have s : (ParabolicInducedSpace bl (pr χ) 0).map L ≤ PS (χ 0) (χ 1) :=
    (Submodule.map_span_le L _ _).2 fun f hf => Submodule.subset_span (ind_mem χ hf)
  exact s ⟨f, hf, rfl⟩
end GT.TwoCharacterPrincipalSeries
