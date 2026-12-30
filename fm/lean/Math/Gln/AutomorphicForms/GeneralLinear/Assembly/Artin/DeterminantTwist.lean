import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

theorem name_roots {d : ℕ} (U : unitaryGroup (Fin d) ℂ) (c : ℂ) : (c • U.val).charpoly.roots = U.val.charpoly.roots.map (· * c) := by
  obtain ⟨V, l, h, -, e⟩ := uni_diag U
  have : c • U.val = V * diagonal (fun i => l i * c) * Vᴴ := by
    rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 3
    funext i
    exact mul_comm _ _
  rw [this, e, roots_conj h, roots_conj h, Multiset.map_map]
  rfl

theorem name_twist {H : Type} [Group H] [TopologicalSpace H] {d e : ℕ} (ρ : Param H d) (δ : Param H e) : ∃ ρ' : Param H d, ∀ u, (ρ' u).val = (δ u).val.det • (ρ u).val := by
  have m : ∀ u, (δ u).val.det • (ρ u).val ∈ unitaryGroup (Fin d) ℂ := fun u => by
    rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, (det_of_mem_unitary (δ u).2).2, (ρ u).2.2, one_smul]
  refine ⟨⟨⟨⟨fun u => ⟨_, m u⟩, Subtype.ext (by simp)⟩, fun a b => Subtype.ext ?_⟩, Continuous.subtype_mk ?_ _⟩, fun _ => rfl⟩
  · simp [smul_smul, mul_comm]
  · exact (continuous_subtype_val.comp δ.continuous).matrix_det.smul (continuous_subtype_val.comp ρ.continuous)

theorem s_name : St_name := by
  intro X tot F K _ _ i b
  have := F.tg
  have := (numberFieldPlaces_residueCard_holds K).2.1
  have hl := exact_transfers_aux_one K
  obtain ⟨σ, hσ, hκ⟩ := s_ExactTransfers_St_hkA K K
  obtain ⟨κ, hκ, -⟩ := hκ 1
  simp only [Nat.cast_one, one_mul] at hκ
  obtain ⟨θ, -, h1, h2⟩ := id hκ
  have cκ : Chr κ := ⟨θ, fun v _ => h1 v⟩
  have lκ : HasIsobaricInfinitesimalCharacter₂ (ch κ) fun τ => {σ τ} := by
    obtain ⟨L, a, e⟩ := hl.2.2.2.1 θ (ch κ) (.of_forall h1)
    rwa [funext fun τ => e τ _ (h2 τ)]
  obtain ⟨d, δ, hδ⟩ := (F.repIff K _).1 ((((endAll F.toFrame3 K).1 i b).1 (ch κ)).2
    (IsUnimodularCuspidalOff.wa ⟨cκ, fun v _ z hz => by rw [Multiset.mem_singleton.1 hz]; exact (s_chr K).norm κ cκ v⟩))
  obtain rfl : d = 1 := by
    obtain ⟨v, ⟨u, hu⟩, e⟩ := ((F.exK K).and hδ).exists
    rw [← uni_card (δ u), e u hu]; rfl
  have : Finite (F.Z ⧸ F.sub K) := Nat.finite_of_card_ne_zero ((F.indexK K).trans_ne Module.finrank_pos.ne')
  have := Fintype.ofFinite (F.Z ⧸ F.sub K)
  have mem : ∀ g ζ, g⁻¹ * F.w ζ * g ∈ F.sub K := fun g ζ => by simpa only [inv_inv, Frame.w] using F.conj_mem K g⁻¹ (expUnit₃ ζ)
  let wH : F.Z ⧸ F.sub K → ℂ → F.sub K := fun x ζ => ⟨_, mem x.out ζ⟩
  have tot' : ∀ d (ρ : Param (F.sub K) d) α L, HasEig (F.Frob K) ρ α → HasIsobaricInfinitesimalCharacter₂ α L → ∀ ζ, ∑ x, (ρ (wH x ζ)).val.trace = ∑ τ, tx (L τ) ζ := fun d ρ α L a c ζ => by
    rw [← tot F K i d ρ α L a c ζ, inducedClassFunction, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun x _ => by rw [dif_pos (mem _ _)]
  have wm : ∀ x ζ ζ', wH x (ζ + ζ') = wH x ζ * wH x ζ' := fun x ζ ζ' => Subtype.ext (by
    simp only [wH, X.w_add, Subgroup.coe_mul]; group)
  have w0 : ∀ x, wH x 0 = 1 := fun x => by simpa using wm x 0 0
  have e := X.chars (Finset.univ.val.map fun x ζ => (δ (wH x ζ)).val.det) (Finset.univ.val.map fun τ => ex (σ τ)) (fun χ m => by
      rcases Multiset.mem_add.1 m with m | m <;> obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 m
      · exact ⟨by simp only [w0, map_one]; exact det_one, fun ζ ζ' => by simp only [wm, map_mul]; exact det_mul _ _⟩
      · exact ⟨by simp [ex], X.add_r _⟩) (funext fun ζ => by
      have := tot' 1 δ _ _ hδ lκ ζ
      simpa [tx, trace_fin_one] using this)
  have inj := X.inj.comp hσ
  choose c _ hc using fun x => Multiset.mem_map.1 (e ▸ Multiset.mem_map_of_mem (fun x ζ => (δ (wH x ζ)).val.det) (Finset.mem_univ_val x))
  have bij : Function.Bijective c := ⟨fun x y h => Multiset.inj_on_of_nodup_map (e ▸ Finset.univ.nodup.map inj) x (Finset.mem_univ_val x) y (Finset.mem_univ_val y)
      ((hc x).symm.trans (h ▸ hc y)), fun τ => by
    obtain ⟨x, -, h⟩ := Multiset.mem_map.1 (e ▸ Multiset.mem_map_of_mem (fun τ => ex (σ τ)) (Finset.mem_univ_val τ))
    exact ⟨x, inj ((hc x).trans h)⟩⟩
  refine ⟨Equiv.ofBijective c bij, fun d ρ α L hρ hL => ?_⟩
  have tws : ∀ j : ℕ, ∃ (ρ' : Param (F.sub K) d) (α' : Sys K) (L' : _), HasEig (F.Frob K) ρ' α' ∧ HasIsobaricInfinitesimalCharacter₂ α' L' ∧ (∀ τ ζ, tx (L' τ) ζ = ex (σ τ) ζ ^ j * tx (L τ) ζ) ∧
      ∀ u, (ρ' u).val.trace = (δ u).val.det ^ j * (ρ u).val.trace := fun j => by
    induction j with
    | zero => exact ⟨ρ, α, L, hρ, hL, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨ρ', α', L', a1, a2, a3, a4⟩ := ih
      obtain ⟨ρ'', h⟩ := name_twist ρ' δ
      refine ⟨ρ'', tw α' κ, _, (a1.and hδ).mono fun v ⟨p, r⟩ u hu => ?_, hl.2.2.2.2.2 _ _ _ _ a2 hκ, fun τ ζ => ?_, fun u => ?_⟩
      · rw [h, name_roots, p u hu, det_eq_prod_roots_charpoly, r u hu, ch, Multiset.prod_singleton, tw]
      · rw [pow_succ', mul_assoc, ← a3, tx, tx, Multiset.map_map, mul_comm, ← Multiset.sum_map_mul_right]
        simp only [Function.comp_def, X.add_l]
      · rw [h, trace_smul, a4, smul_eq_mul, pow_succ', mul_assoc]
  have key : ∀ x, (fun ζ => (ρ (wH x ζ)).val.trace) = tx (L (c x)) := fun x => by
    refine Continuous.ext_on (X.dense _ (σ ∘ c) (hσ.comp bij.1)) ?_ (continuous_multiset_sum _ fun z _ => X.cont z) fun ζ hζ => ?_
    · exact (continuous_subtype_val.comp (ρ.continuous.comp
        (((continuous_const.mul (X.w_cont F.toFrame)).mul continuous_const).subtype_mk _))).matrix_trace
    refine sub_eq_zero.1 (vandermonde_moment_uniqueness.1 _ Finset.univ (fun x => ex (σ (c x)) ζ) (fun x => (ρ (wH x ζ)).val.trace - tx (L (c x)) ζ)
      (Function.Injective.injOn hζ) (fun j => ?_) x (Finset.mem_univ x))
    obtain ⟨ρ', α', L', a1, a2, a3, a4⟩ := tws j
    have := tot' d ρ' α' L' a1 a2 ζ
    rw [← bij.sum_comp] at this
    simp only [a3, a4, ← congrFun (hc _) ζ] at this
    simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]
  have tr1 : ∀ (g : F.Z) ζ (x : F.sub K), x.val = g⁻¹ * F.w ζ * g → (ρ x).val.trace = tx (L (c g)) ζ := fun g ζ x hx => by
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul (F.sub K) g
    have : wH g ζ = h⁻¹ * (x * h) := Subtype.ext (by
      simp only [wH, eh, Subgroup.coe_mul, Subgroup.coe_inv, hx]; group)
    rw [← congrFun (key g) ζ, this, map_mul, Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel_right]
  intro g ζ x hx
  refine vandermonde_moment_uniqueness.2 _ _ (fun z => ?_) fun j _ => ?_
  · rcases Multiset.mem_add.1 z with z | z
    · simpa using s_uni _ _ 0 z
    · obtain ⟨y, -, h⟩ := Multiset.mem_map.1 z
      exact exp_ne_zero _ h
  · rw [uni_pow, ← map_pow, tr1 g (j * ζ) (x ^ j) (by
      rw [Subgroup.coe_pow, hx, X.w_pow]; simpa only [inv_inv, Frame.w] using conj_pow (a := g⁻¹) (b := F.w ζ) (i := j)), tx, Multiset.map_map]
    simp only [X.pow]
    rfl

end GeneralLinearForms.LanglandsGroupStatements
