import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.TorusDegree
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

def precompAlgHom {X Y : Type} (g : Y → X) : (X → ℂ) →ₐ[ℂ] (Y → ℂ) where
  toFun f := f ∘ g
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem precompAlgHom_apply {X Y : Type} (g : Y → X) (f : X → ℂ) (y : Y) : precompAlgHom g f y = f (g y) := rfl

theorem l1_single {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (k : ℤ) : ∑ j, |(Pi.single a k : ι → ℤ) j| = |k| := by
  rw [Finset.sum_eq_single a (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]; simp

theorem monoSU_single {n : ℕ} (a : Fin (2 * n + 1)) (k : ℤ) (θ : Fin (2 * n) → ℝ) :
    monoSU (Pi.single a k) θ = ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a ^ k := by
  unfold monoSU
  rw [Finset.prod_eq_single a (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]; simp

theorem symplecticTorusMonomial_single {n : ℕ} (a : Fin n) (k : ℤ) (θ : Fin n → ℝ) : symplecticTorusMonomial (Pi.single a k) θ = ep θ a ^ k := by
  unfold symplecticTorusMonomial
  rw [Finset.prod_eq_single a (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]; simp

theorem compA_PLX_mem_SzSU {n : ℕ} {sp : Prop} (hsp : sp) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (s : PlaceSide sp) (k : ℕ+) :
    precompAlgHom (fun θ : Fin (2 * n) → ℝ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) (LocalSideVariable n sp ζ s k) ∈
      SpecialUnitaryTorusPolynomials n k := by
  have htr : ∀ θ : Fin (2 * n) → ℝ, ((ζ • (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))).val.val) ^ (k : ℕ)).trace =
      ζ ^ (k : ℕ) * ∑ a, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a ^ (k : ℕ) := by
    intro θ
    rw [val_mk_diagonal_snocInvProd hsp, smul_pow, trace_smul, diagonal_pow, trace_diagonal, smul_eq_mul]; rfl
  have hno : ¬ (¬sp ∧ Odd (k : ℕ)) := fun h => h.1 hsp
  by_cases hs : s.1 = true
  · have e : precompAlgHom (fun θ : Fin (2 * n) → ℝ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) (LocalSideVariable n sp ζ s k) =
        ∑ a, (conj ζ ^ (k : ℕ) / (Real.sqrt (k : ℕ) : ℂ)) • monoSU (Pi.single a (-(k : ℤ))) := by
      funext θ
      simp only [precompAlgHom_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monoSU_single]
      unfold LocalSideVariable
      rw [if_pos hsp, if_pos hs, if_neg hno, sub_zero, htr, map_mul, map_pow, map_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_pow, conj_one (norm_snocInvProd_torusExp θ a), _root_.zpow_neg, zpow_natCast, inv_pow]; ring
    rw [e]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    rw [l1_single]; simp
  · have e : precompAlgHom (fun θ : Fin (2 * n) → ℝ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) (LocalSideVariable n sp ζ s k) =
        ∑ a, (ζ ^ (k : ℕ) / (Real.sqrt (k : ℕ) : ℂ)) • monoSU (Pi.single a (k : ℤ)) := by
      funext θ
      simp only [precompAlgHom_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monoSU_single]
      unfold LocalSideVariable
      rw [if_pos hsp, if_neg hs, if_neg hno, sub_zero, htr, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [zpow_natCast]; ring
    rw [e]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    rw [l1_single]; simp

theorem compA_PLX_mem_SzC {n : ℕ} {sp : Prop} (hsp : ¬ sp) (ζ : ℂ) (s : PlaceSide sp) (k : ℕ+) :
    precompAlgHom (fun θ : Fin n → ℝ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))) (LocalSideVariable n sp ζ s k) ∈ SymplecticTorusPolynomials n k := by
  set o : ℂ := if ¬sp ∧ Odd (k : ℕ) then 1 else 0
  have e : precompAlgHom (fun θ : Fin n → ℝ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))) (LocalSideVariable n sp ζ s k) =
      ((1 - o) / (Real.sqrt (k : ℕ) : ℂ)) • (1 : (Fin n → ℝ) → ℂ) +
        (∑ i, (1 / (Real.sqrt (k : ℕ) : ℂ)) • symplecticTorusMonomial (Pi.single i (k : ℤ)) +
          ∑ i, (1 / (Real.sqrt (k : ℕ) : ℂ)) • symplecticTorusMonomial (Pi.single i (-(k : ℤ)))) := by
    funext θ
    simp only [precompAlgHom_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symplecticTorusMonomial_single, Pi.add_apply, Pi.one_apply]
    unfold LocalSideVariable
    rw [if_neg hsp, val_mk_diagonal_symplecticTorus hsp, diagonal_pow, trace_diagonal]
    simp only [Pi.pow_apply]
    rw [trace_tSp θ (k : ℕ), Fintype.sum_sum_type]
    simp only [symplecticEigenvalues_zU, Sum.elim_inl, Sum.elim_inr, _root_.zpow_neg, zpow_natCast, inv_pow]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [e]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (symplecticTorusPolynomials_mono (Nat.zero_le _) (one_mem_symplecticTorusPolynomials n)))
    (Submodule.add_mem _ ?_ ?_) <;>
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩) <;>
  rw [l1_single] <;> simp

theorem locPoly_restrict_mem_specialUnitaryTorusPolynomials {n : ℕ} {sp : Prop} (hsp : sp) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) : (fun θ : Fin (2 * n) → ℝ => f (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))))) ∈
      SpecialUnitaryTorusPolynomials n e :=
  loc_grad (SpecialUnitaryTorusPolynomials n) (one_mem_specialUnitaryTorusPolynomials n) (fun L L' x y hx hy => mul_mem_specialUnitaryTorusPolynomials hx hy) (fun L L' h => specialUnitaryTorusPolynomials_mono h)
    (precompAlgHom (fun θ : Fin (2 * n) → ℝ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))))
    (fun s k => compA_PLX_mem_SzSU hsp ζ hζ s k) e f hf

theorem locPoly_restrict_mem_symplecticTorusPolynomials {n : ℕ} {sp : Prop} (hsp : ¬ sp) (ζ : ℂ) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) : (fun θ : Fin n → ℝ => f (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ))))) ∈
      SymplecticTorusPolynomials n e :=
  loc_grad (SymplecticTorusPolynomials n) (one_mem_symplecticTorusPolynomials n) (fun L L' x y hx hy => mul_mem_symplecticTorusPolynomials hx hy) (fun L L' h => symplecticTorusPolynomials_mono h)
    (precompAlgHom (fun θ : Fin n → ℝ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))))
    (fun s k => compA_PLX_mem_SzC hsp ζ s k) e f hf

end ArtinGaloisProofs.a12_l7n_triv7
