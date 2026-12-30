import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ScaleDataExist
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.PolynomialExtension
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.CoordinateBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.FreeFrame

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU (yK yA frm Bas Fre)
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
abbrev yS (X : Tow Φ K N) : MvPolynomial (Fin n) K →+* TowerFunctionSubring X := (yK Φ K).codRestrict (MumfordTateTateForms.LU.TowerCoordinateSubring X) (MumfordTateTateForms.LU.coordinateEval_mem_baseChange_towerRing X)
structure Lv1 {X : Tow Φ K N} (B : X.Frame t s) (m u δ D : ℕ) (Ax : Type) where
  fr : X.G × Fin δ → TowerFunctionSubring X
  fr_eq : ∀ x, (fr x).1 = frm B m x
  h : TowerFunctionSubring X
  h_eq : h.1 = bd Φ ^ u * B.h.1
  a : Option (X.G × Fin δ) → Matrix (X.G × Fin δ) (X.G × Fin δ) (MvPolynomial (Fin n ⊕ Ax) (𝓞 K))
  a_eq : ∀ c i, .C h * c.elim 1 (fun x => .C (fr x)) * .C (fr i) = ∑ i', yA (yS X) Ax ((a c i' i).map (algebraMap _ K)) * .C (fr i')
  deg : ∀ c i i' v, ((a c i' i).map (algebraMap _ K)).degreeOf v ≤ v.elim (fun _ => D) 0
  hs : ∀ c x, HasEntriesOfHouseLe D ((a c).map (·.coeff x))
  ok : IsDomain (MvPolynomial Ax (TowerFunctionSubring X)) ∧ (.C h : MvPolynomial Ax _) ≠ 0 ∧ MumfordTateTateForms.LU.Tay (yA (yS X) Ax) ∧ Fre (yA (yS X) Ax) fun x => .C (fr x)
theorem lv1 (h : Std Φ K l) {X : Tow Φ K N} (B : X.Frame t s) {m u δ D : ℕ} (Ax : Type) [Fintype Ax] (b : Bas Φ K δ) {φ : X.S →+* ℂ} (T : B.Tame X φ)
    (H : ∀ (c : Option (X.G × Fin δ)) (i : X.G × Fin δ), ∃ P : X.G × Fin δ → MvPolynomial (Fin n) (𝓞 K),
      bd Φ ^ u * B.h.1 * c.elim 1 (frm B m) * frm B m i = ∑ i', yK Φ K ((P i').map (algebraMap _ K)) * frm B m i' ∧
      ∀ i', (P i').totalDegree ≤ D ∧ ∀ μ (σ : K →+* ℂ), ‖σ ((P i').coeff μ : 𝓞 K)‖ ≤ 2 ^ D) : Nonempty (Lv1 B m u δ D Ax) := by
  choose P e d z using H
  have dm : IsDomain (TowerFunctionSubring X) := MumfordTateTateForms.LU.sk_dom h X
  have hm : bd Φ ^ u * B.h.1 ∈ TowerFunctionSubring X := Subring.subset_closure (.inl (mul_mem (pow_mem (X.le (pol_le (bd_mem h))) _) B.h.2))
  refine ⟨{ fr := fun x => ⟨_, MumfordTateTateForms.LU.frm_mem h B m x⟩, fr_eq := fun _ => rfl, h := ⟨_, hm⟩, h_eq := rfl, a := fun c i' i => (P c i i').rename Sum.inl
            a_eq := fun c i => ?_, deg := fun c i i' v => ?_, hs := fun c x i' i σ => ?_
            ok := ⟨inferInstance, fun q => (T.1 1).2 ?_, (MumfordTateTateForms.LU.sk_tay h X).aux _ _, (MumfordTateTateForms.LU.baseChange_towerRing_free_frame h B m b T).aux _ _⟩ }⟩
  · simp only [MvPolynomial.map_rename, MumfordTateTateForms.LU.polynomialExtension_rename_inl, ← map_mul, ← map_sum]
    have := e c i
    cases c <;> simp only [Option.elim, mul_one, ← map_mul] at this ⊢ <;> exact congrArg _ (Subtype.ext (this.trans (map_sum (TowerFunctionSubring X).subtype (fun i' => yS X _ * ⟨_, MumfordTateTateForms.LU.frm_mem h B m i'⟩) _).symm))
  · rw [MvPolynomial.map_rename]
    cases v with
    | inl v =>
      exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((MvPolynomial.totalDegree_rename_le _ _).trans
        (le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) (d c i i')))
    | inr v =>
      exact MvPolynomial.degreeOf_le_iff.2 fun μ q => by
        obtain ⟨w, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.1 q)
        exact (Finsupp.mapDomain_notin_range _ _ (by simp)).le
  · change ‖σ (((P c i i').rename (Sum.inl : _ → _ ⊕ Ax)).coeff x : 𝓞 K)‖ ≤ _
    by_cases q : ((P c i i').rename (Sum.inl : _ → _ ⊕ Ax)).coeff x = 0
    · simp [q, Real.exp_nonneg]
    obtain ⟨w, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ q
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective, ← Real.exp_one_pow]
    exact (z c i i' w σ).trans (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _)
  · have q' : bd Φ ^ u * B.h.1 = 0 := congrArg Subtype.val (MvPolynomial.C_eq_zero.1 q)
    have : B.h = 0 := Subtype.ext (funext fun τ => (mul_eq_zero.1 (congrFun q' τ)).resolve_left (pow_ne_zero _ (bd_ne h.fam τ)))
    rw [this, map_zero, map_zero]

end TranscendenceDegreeOne.E
