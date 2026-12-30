import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.InducedCellOperators

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

section
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {h : m + m' = n} {τ : Irr v m} {τ' : Irr v m'} {e : Level v} {I : Adm v n} {x : I.V}
  {ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} {y : τ.V ⊗[ℂ] τ'.V} {L : Place v}
namespace ParabolicInducedRepresentation
theorem Tl_zero_eq_avg : I.HeckeLinearMap₂ e L 0 = I.avg e := by rw [Adm.HeckeLinearMap₂, half_zero, partialScalar_zero, map_one, mul_one, one_smul]
theorem heckeLinearMap_top_eq_central_smul_avg : τ.HeckeLinearMap₂ e L m = τ.central L.ϖ • τ.avg e := LinearMap.ext fun x => by
  rw [Adm.heckeLinearMap_apply₂, Adm.T_eq, half_of_le le_rfl, one_smul, τ.scalarMatrix_action_eq_central_smul, map_smul, LinearMap.smul_apply]
theorem eq_central {c} (a : τ.Exponent L m c) : c = τ.central L.ϖ := have ⟨e, x, b⟩ := a.2
  smul_left_injective ℂ b.2.1 (b.2.2.symm.trans (by rw [← Adm.heckeLinearMap_apply₂, heckeLinearMap_top_eq_central_smul_avg, LinearMap.smul_apply, τ.avg_of_fixed e b.fixed]))
theorem norm_res_top (h : m + m' = n) (z : Blk n m' → kv v) : ‖res (Fourth m 0 m') z‖ = ‖z‖ := (norm_res ..).antisymm <|
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => norm_le_pi_norm (res (Fourth m 0 m') z) ⟨p, Nat.zero_le _, h ▸ p.1.2.2⟩
end ParabolicInducedRepresentation
open ParabolicInducedRepresentation
theorem Adm.IsInduced.T_ball (H : I.IsInduced h τ τ' ℓ) (S : IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x) (hy : y ∈ leviFixed τ τ' e) :
    I.T L m' e x = τ'.central L.ϖ • x := by
  have hx := H.fixed_ball S hy
  have c (z : Blk n m' → kv v) (d : ‖e.1‖ < ‖res (Fourth m 0 m') z‖) : ℓ (I.ρ (shuffleElement v m.zero_le h.le * uni z) x) = 0 :=
    (S.value z).trans (by rw [ite_eq_right (norm_res_top h z ▸ d.not_ge), zero_smul])
  refine H.section_unique (isSection_iff.2 ⟨fun g d => ?_, fun z => ?_⟩) (S.smul_right _)
  · rw [T_upper hx, map_smul, map_smul]
    refine smul_eq_zero_of_right _ (apply_mean_upper (ℓ ∘ₗ I.ρ g) fun z _ => ?_)
    rw [← rep_mul]
    exact S.off (mul_mem (parab_of_upper _ (uni_mem_upper z)) (mem_diagBlocks.1 (dia_mem_diagBlocks_all _ _ _)).1) g d
  · split_ifs with d
    · have t : ℓ (I.ρ (shuffleElement v m.zero_le h.le) x) = y := by simpa [uni_zero, swapUnit] using S.value 0
      rw [rep_mul, I.T_fixed e L m' x _ (uni_mem_grp.2 d), one_smul, swapUnit, T_centre H _ _ (zero_add _) hx c, t, Tl_zero_eq_avg, heckeLinearMap_top_eq_central_smul_avg, TensorProduct.map_smul_right,
        ← mean_leviRep τ τ' (e.compact m) (e.compact m') e.level_le_maximalCompact e.level_le_maximalCompact, LinearMap.smul_apply, mean_of_fixed (smooth_leviRep τ τ') ((e.compact m).prod (e.compact m')) hy]
    · rw [not_le, ← norm_res_top h] at d
      rw [zero_smul]
      exact T_outside H _ _ (zero_add _) hx d fun z' t => c z' (t ▸ d.trans_le (le_div_self (norm_nonneg _) (norm_pos_iff.2 L.ϖ.ne_zero) (norm_unif_lt L.unif).le))
theorem Adm.IsInduced.eigen (H : I.IsInduced h τ τ' ℓ) (S : IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x) (hy : y ∈ leviFixed τ τ' e) (hx : x ≠ 0) :
    I.Eigenvector L m' (τ'.central L.ϖ) e x := ⟨τ'.central_ne_zero _, hx, H.T_ball S hy⟩
end

theorem s_induced {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_induced L :=
  fun _ _ _ h τ τ' => ⟨ParabolicInducedRepresentation.exists_induced h τ τ', fun _ _ H =>
    { value := ⟨H.jacquet, H.surjective⟩
      frobenius := H.frobenius
      sections := fun _ y a b => existsUnique_of_exists_of_unique (H.exists_section a b y) fun _ _ => H.section_unique
      generate := fun S a => H.generate S fun e y hy x b => (eq_or_ne x 0).elim (· ▸ zero_mem _) fun c => a e y x _ b (H.eigen b hy c)
      eigen := fun _ _ _ _ S a b c => ParabolicInducedRepresentation.eq_central c ▸ H.eigen S ((mem_leviFixed τ τ').2 b) fun d => a (by simpa [d] using (S.value 0).symm) }⟩

end GeneralLinearForms.LocalBijection
