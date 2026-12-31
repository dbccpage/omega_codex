import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.CyclicPolynomials

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP MvPolynomial
namespace Vl
variable {k G V ι κ σ ν ν' μ : Type} [CommRing k] [Group G] [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ] [Fintype σ] [Fintype μ]
  [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ] [DecidableEq μ] {M : FiniteLengthSystem.{0} k} {α : FiniteLengthSystem.Act G M}
  {e n N : V → ℕ}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {ψ : PolynomialModuleStructure V k ν} {x : M.Sub σ} {θ : Matrix κ σ (MvPolynomial V k)} {u : M.Sub (ι × ExponentBox₅ e)}
theorem le_pi_map {S : μ → M.Sub σ} (t : Matrix κ (σ × μ) k) (q) : (S q).map (.of fun y s => t y (s, q)) ≤ (Sub.pi S).map t := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨fun p => if p.2 = q then z p.1 else 0, Sub.mem_pi.2 fun m => ?_, _root_.funext fun y => by simp [act_apply, Fintype.sum_prod_type]⟩
  by_cases h : m = q
  · subst h; simpa using hz
  · simp only [h, if_false]; exact Submodule.zero_mem _
theorem val_iSup {J : Sort*} {x : J → M.Sub σ} {Y} (h : ∀ i, Val θ (x i) ψ ≤ Y) : Val θ (⨆ i, x i) ψ ≤ Y := pi_map_le fun q =>
  Sub.map_le_iff.2 (iSup_le fun i => Sub.map_le_iff.1 ((le_pi_map (S := fun _ => x i) _ q).trans (h i)))
theorem val_rn (g) : Val θ (rnR α g x) ψ = rnR α g (Val θ x ψ) := by rw [rnR, rnR, Hom.app_map, Hom.app_pi]
theorem val_cst (t : Matrix κ ι k) : Val (gen k κ e) (u.map (t ⊗ₖ (1 : Matrix (ExponentBox₅ e) (ExponentBox₅ e) k)) : M.Sub _) ψ = (Val (gen k ι e) u ψ).map (atM ψ (t.map C)) := by
  rw [val_map, Sub.map_map, ← atM_mul]
  refine congrArg (Val · u ψ) (Matrix.ext fun i s => ?_)
  rw [mul_gen]
  exact gen_mul (fun c => by simp [one_apply, coeff_monomial, mon_inj, eq_comm]) fun _ => lt_of_coeff fun v => by simp
theorem monomialMatrix_eq_gen_mul {t : Matrix (ι × ExponentBox₅ N) σ k} {g : σ → V →₀ ℕ} {f : σ → ι} {θ : Matrix ι σ (MvPolynomial V k)}
    (h : ∀ y s, t y s = (θ y.1 s).coeff (mon y.2)) (h' : ∀ i s, θ i s = if i = f s then monomial (g s) 1 else 0) (i s) (z : ¬¬∀ v, g s v < N v) :
    θ i s = (gen k ι N * t.map C : Matrix ι σ _) i s := (gen_mul (fun c => h (i, c) s) fun m a => by
  rw [h'] at a
  split_ifs at a
  · rw [coeff_monomial] at a
    exact (by_contra fun u => a (if_neg u) : g s = m) ▸ not_not.1 z
  · simp at a).symm
theorem value_monomial_layer {t : Matrix (ι × ExponentBox₅ N) σ k} {g : σ → V →₀ ℕ} {f : σ → ι} {θ : Matrix ι σ (MvPolynomial V k)}
    (h : ∀ y s, t y s = (θ y.1 s).coeff (mon y.2)) (h' : ∀ i s, θ i s = if i = f s then monomial (g s) 1 else 0) (z : x ≤ vanishingOnSubmodule M fun s => ¬∀ v, g s v < N v) :
    Val (gen k ι N) (x.map t : M.Sub _) ψ = Val θ x ψ := by
  rw [val_map]
  exact le_antisymm (val_congr z fun i s a => (monomialMatrix_eq_gen_mul h h' i s a).symm) (val_congr z (monomialMatrix_eq_gen_mul h h'))
theorem coeffMatrix_eq_zero_of_not_in_box {t : Matrix (ι × ExponentBox₅ N) σ k} {g : σ → V →₀ ℕ} {f : σ → ι} {θ : Matrix ι σ (MvPolynomial V k)}
    (h : ∀ y s, t y s = (θ y.1 s).coeff (mon y.2)) (h' : ∀ i s, θ i s = if i = f s then monomial (g s) 1 else 0) (s)
    (z : ¬∀ v, g s v < N v) (y) : t y s = 0 := by
  rw [h, h']; split_ifs
  · rw [coeff_monomial, if_neg fun a => z fun v => by rw [a]; exact (y.2 v).2]
  · simp
theorem value_map_truncatedMul {θ : Matrix κ ι (MvPolynomial V k)} {d : V → ℕ} (h : ∀ i s v, (θ i s).degreeOf v ≤ d v) (z : u ≤ vanishingOnSubmodule M fun s => ¬∀ v, s.2 v < e v - d v) :
    Val (gen k κ e) (u.map (truncatedMulMatrix e e θ) : M.Sub _) ψ = (Val (gen k ι e) u ψ).map (atM ψ θ) := by
  rw [val_map, Sub.map_map, ← atM_mul]
  have := fun i (s : ι × ExponentBox₅ e) (z : ¬¬∀ v, s.2 v < e v - d v) => generators_mul_mulCoeffMatrix (N := e) (θ := θ) (i := i) (s := s) fun v => by
    have := h i s.1 v; have := not_not.1 z v; omega
  exact le_antisymm (val_congr z this) (val_congr z fun i s a => (this i s a).symm)
theorem card_le_length_vanishingOnSubmodule (m : M.mass = 1) {B : σ → Prop} {f : μ → σ} (i : f.Injective) (h : ∀ a, ¬B (f a)) : (card μ : ℝ) ≤ lg (vanishingOnSubmodule M B) := by
  have := length_map_of_leftInverse (x := (⊤ : M.Sub μ)) (transpose_indexMatrix_mul_self (k := k) i)
  rw [length_top_eq, m, mul_one] at this
  refine this.ge.trans (sub_length_mono ?_)
  rintro _ ⟨z, -, rfl⟩
  exact mem_vanishingOnSubmodule.2 fun a l => Finset.sum_eq_zero fun s _ => by rw [mx, if_neg fun e : a = f s => h s (e ▸ l), _root_.zero_smul]
theorem pi_map_swap_le_iSup {S : μ → M.Sub (ι × σ)} : (Sub.pi S).map (mx k fun a => ((a.1.1, a.2), a.1.2)) ≤
    ⨆ m, ((S m).map ((mx k fun i => (i, m)) ⊗ₖ (1 : Matrix σ σ k)) : M.Sub _) := pi_map_le fun m => le_iSup_of_le m (congrArg (Sub.map · _) (by
  ext ⟨y, a⟩ s; by_cases h : a = s.2 <;> simp [mx, one_apply, h])).le
theorem length_iSup_le_sum (S : μ → M.Sub σ) : lg (⨆ m, S m) ≤ ∑ m, lg (S m) := by
  rw [← length_pi₂]
  refine (sub_length_mono (iSup_le fun m => le_trans ?_ (le_pi_map (mx k Prod.fst) m))).trans (length_map_le₆ _ _)
  exact (Sub.map_one _).ge.trans (congrArg (Sub.map · _) functionMatrix_id₃).ge
def Fm.sup (F : μ → Fm V ι M) : Fm V ι M where
  Φ ψ := ⨆ m, (F m).Φ ψ
  hom _ _ c h := Sub.map_le_iff.2 (iSup_le fun m => Sub.map_le_iff.1 (le_iSup_of_le m ((F m).hom _ _ c h)))
  tri ψ _ d c h := Sub.map_le_iff.2 (iSup_le fun m => Sub.map_le_iff.1 (((F m).tri _ _ d c h).trans (gradedPiece_mono₂ (le_iSup (fun m => (F m).Φ ψ) m))))
theorem val_gr {d : ι → ℕ} {ρ : ι → G} : Val (gen k ι e) (gradedTranslateSubmodule α (fun a => d a.1) (fun a => ρ a.1) u) ψ ≤
    gradedTranslateSubmodule α (fun a => d a.1) (fun a => ρ a.1) (Val (gen k ι e) u ψ) := val_iSup fun a => pi_map_le fun q => by
  refine le_trans ?_ (le_grR (a.1, q))
  rw [← Hom.app_map]
  refine Hom.mono _ ((map_gradedPiece_le_of_triangular fun y s => ?_).trans (gradedPiece_mono₂ (le_pi_map (S := fun _ => u) (atM ψ (gen k ι e)) q)))
  by_cases h : y.1 = s.1 <;> simp [atM, gen, h]
theorem projection_kronecker_one (E : ι → Prop) : pjR k E ⊗ₖ (1 : Matrix σ σ k) = pjR k fun y => E y.1 := by
  ext ⟨i, q⟩ ⟨i', q'⟩
  by_cases h : q = q'
  · subst h; exact (congrArg _ (one_apply_eq q)).trans ((mul_one _).trans (by unfold pjR; congr 1; simp))
  · exact (mul_eq_zero_of_right _ (one_apply_ne h)).trans (if_neg fun a => h (congrArg Prod.snd a.1)).symm
theorem map_coordProjection_graded_le_gradedPiece {d : σ → ℕ} {c} : (gradedTranslateSubmodule α d (fun _ => 1) x).map (pjR k (d · = c)) ≤ pcR d c x := Sub.map_le_iff.2 (iSup_le fun a => (α.one _ _).trans_le fun z hz => by
  rw [Sub.mem_comap]
  by_cases h : d a = c
  · rw [show act M.W _ z = z from _root_.funext fun s => by rw [act_pjR]; split_ifs with u; exacts [rfl, (mem_vanishingOnSubmodule.1 (gradedPiece_le_vanishingOnSubmodule hz) s (h ▸ u)).symm]]; exact h ▸ hz
  · rw [show act M.W _ z = 0 from _root_.funext fun s => by rw [act_pjR]; split_ifs with u; exacts [mem_vanishingOnSubmodule.1 (gradedPiece_le_vanishingOnSubmodule hz) s fun l => h (l.symm.trans u), rfl]]
    exact Submodule.zero_mem _)
theorem familyRelation_grading [Nonempty (ExponentBox₅ e)] {d : ι → ℕ} {ρ : ι → G} {m P} (h : (Fm.of (gradedTranslateSubmodule α (fun a => d a.1) (fun _ => 1) u)).IsLeadingTermSubmodule m ψ P) :
    (Fm.of (gradedTranslateSubmodule α (fun a => d a.1) (fun a => ρ a.1) u)).IsLeadingTermSubmodule m ψ (gradedTranslateSubmodule α (fun a => d a.1) (fun a => ρ a.1) P) := Fm.familyRelation_iSup fun a =>
  ((h.map ((pjR k (d · = d a.1)).map C)).rn (α := α) (ρ a.1)).mono (Hom.mono _ (by rw [evalAtModule_map_C, projection_kronecker_one]; exact Sub.map_mono _ inf_le_left)) fun _ _ _ ψ => by
    refine (congrArg (rnR α _) (val_cst _).symm).trans_le ((val_rn _).ge.trans (val_mono ?_))
    rw [projection_kronecker_one]
    exact (Hom.mono _ map_coordProjection_graded_le_gradedPiece).trans (le_grR (d := fun a : ι × ExponentBox₅ e => d a.1) (ρ := fun a => ρ a.1) (a.1, Classical.arbitrary _))
theorem Fm.le_gr (α : FiniteLengthSystem.Act G M) (F : Fm V ι M) {ψ₀ : PolynomialModuleStructure V k ν} {d : ν → ℕ} (h : ∀ p, Tri d d (ψ p) (ψ₀ p)) : F.Φ ψ₀ ≤ gradedTranslateSubmodule α (fun y => d y.2) (fun _ => 1) (F.Φ ψ) := by
  have a : ∀ c, pcR (fun y => d y.2) c (F.Φ ψ₀) ≤ (F.Φ ψ₀).map (oneKronecker ι (pjR k (d · = c))) := fun c => by rw [kronecker_coordProjection]; exact Sub.map_mono _ inf_le_left
  have l : gradedTranslateSubmodule α (fun y => d y.2) (fun _ => 1) (F.Φ ψ₀) ≤ F.Φ ψ₀ := iSup_le fun y => (α.one _ _).trans_le ((a (d y.2)).trans
    (F.hom ψ₀ ψ₀ _ fun p => projection_comm_of_triangular (h p) (d y.2)))
  rw [← ValLat.eq_of_le_of_val_le l (length_graded_over_ring fun _ _ _ => rfl).ge]
  exact iSup_mono fun y => Hom.mono _ ((a (d y.2)).trans (F.tri ψ ψ₀ d (d y.2) h))
theorem bd_hom {ψ : μ → PolynomialModuleStructure V k ν} {Ψ : PolynomialModuleStructure V k (ν × μ)} (h : ∀ p, Ψ p = blockDiagonal fun q => ψ q p) (q p) :
    (mx k fun a => (a, q))ᵀ * Ψ p = ψ q p * (mx k fun a => (a, q))ᵀ := by
  ext a ⟨a', q'⟩
  refine Matrix.mul_apply.trans (Eq.trans ?_ Matrix.mul_apply.symm)
  rw [Finset.sum_eq_single (a, q) (fun _ _ z => mul_eq_zero_of_left (if_neg z) _) (by simp),
    Finset.sum_eq_single a' (fun _ _ z => mul_eq_zero_of_right _ (if_neg fun e => z (congrArg Prod.fst e).symm)) (by simp)]
  by_cases u : q = q' <;> simp [h, mx, blockDiagonal_apply, u, eq_comm]
theorem as_le {P : M.Sub (ι × ν × μ)} : P.map (mx k fun a => ((a.1, a.2.1), a.2.2)) ≤ Sub.pi fun q => P.map (oneKronecker ι (mx k fun a => (a, q))ᵀ) :=
  map_le_pi fun q => (congrArg (Sub.map · _) (by ext ⟨i, a⟩ ⟨i', a', q'⟩; by_cases u : i = i' <;> simp [mx, u, eq_comm])).le
theorem gr_pi {S : μ → M.Sub σ} {d : μ → ℕ} : gradedTranslateSubmodule α (fun a => d a.2) (fun _ => 1) (Sub.pi S) ≤ Sub.pi S := iSup_le fun a => (α.one _ _).trans_le fun z hz => by
  obtain ⟨y, hy, -, h⟩ := mem_gradedPiece_iff.1 hz
  refine Sub.mem_pi.2 fun m => ?_
  by_cases u : d m = d a.2 <;> simp only [h, u, if_true, if_false]
  exacts [Sub.mem_pi.1 hy m, Submodule.zero_mem _]
end Vl

end JetModuleSystems
