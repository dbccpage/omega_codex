import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.ConjugateCones
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.CohomologyParameters

open NumberField Filter GaussianFoundations GaussianFoundations.Integers GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil Matrix Setting Ground ComplexConjugate
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers
open VarietiesAutomorphy DeRham

theorem Rep.rootsOn_card [Ground] {P : Factor} {V : Submodule ℂ (Coh P)} {z} (h : ∀ y ∈ V, ac P z y ∈ V) : (rootsOn z V).card = Module.finrank ℂ V := by
  rw [rootsOn, dite_eq_left h, IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]

theorem Rep.rootsOn_sum [Ground] {P : Factor} {V : Submodule ℂ (Coh P)} {z} (h : ∀ y ∈ V, ac P z y ∈ V) : (rootsOn z V).sum = ((ac P z).restrict h).trace ℂ V := by
  rw [rootsOn, dite_eq_left h, Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]

theorem s_rep : St_rep := by
  intro h1 h2 h3 _ s comp K _ _ i d c S hS α hα j l X
  obtain ⟨P, W, C, f, mo, lin, hV, ev⟩ := comp K i d c S hS
  let V (j) := dg P j ⊓ LinearMap.ker (pl f + 1)
  have X0 : 0 ∉ X := fun h => h.1 rfl
  obtain ⟨dec, rank, tr⟩ : Decomposes X j ∧ Module.finrank ℂ (V j) = betti X j ∧ ∀ z : ℂˣ, (rootsOn (s.ψ (s.g * s.ι (FiniteCoverTheory.toWeil z) * s.g⁻¹)) (V j)).sum =
      ∑ p ∈ Finset.range (j + 1), hodge X j p * (z.val ^ p * conj z.val ^ (j - p)) := by
    obtain cp | cp := s.compares <;> obtain ⟨k, hk⟩ := Rep.exists_iso h1 h3 mo lin cp j <;> obtain ⟨a, b, t⟩ := h2 h1 _ _ X j k _ _ X0 hk <;> refine ⟨a, b, fun z => ?_⟩
    · obtain ⟨h, t⟩ := t z
      exact (Rep.rootsOn_sum h).trans t
    · obtain ⟨z, rfl⟩ := star_involutive.surjective z
      obtain ⟨h, t⟩ := t z
      rw [(Rep.rootsOn_sum h).trans t, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun p m => ?_
      have m := Finset.mem_range_succ_iff.1 m
      rw [Nat.add_sub_cancel, (h1 _ X j X0).2.2.1 p m, Nat.sub_sub_self m, Units.coe_star, mul_comm (z.val ^ _)]
      simp
  refine ⟨dec, ?_⟩
  let ψ := s.ψ
  have ψm (u v) : ψ (u * v) = ψ v * ψ u := Prod.ext (by simp [ψ, s.ψ_eq, s.Y.pos_mul, mul_comm]) (by simp [ψ, s.ψ_eq])
  have ψp (u) (n : ℕ) : ψ (u ^ n) = ψ u ^ n := Prod.ext (by simp [ψ, s.ψ_eq, s.Y.pos_pow, ← ofAdd_nsmul]) (by simp [ψ, s.ψ_eq])
  have ψc : Continuous ψ := (funext s.ψ_eq : ψ = _) ▸ (continuous_ofAdd.comp s.Y.continuous_pos).prodMk s.e.continuous.inv
  have ψa (u) : (ψ u).1.toAdd = s.Y.pos u := by simp [ψ, s.ψ_eq]
  let H : Subgroup Setting.Z := ⟨⟨⟨{z | ∀ a, gal z (i a) = i a}, fun a b x => by rw [map_mul]; exact (congrArg _ (b x)).trans (a x)⟩, fun x => by rw [map_one]; rfl⟩,
    fun {z} a x => by rw [map_inv]; exact (gal z).symm_apply_eq.2 (a x).symm⟩
  have op : IsOpen (H : Set Setting.Z) := by
    convert isOpen_iInter_of_finite fun k => (isLocallyConstant_gal (i (integralBasis K k))).isOpen_fiber (i (integralBasis K k))
    refine Set.ext fun z => Iff.trans ⟨fun h k => h _, fun h => ?_⟩ Set.mem_iInter.symm
    exact LinearMap.congr_fun (f := (mv z i).toRatAlgHom.toLinearMap) (g := i.toRatAlgHom.toLinearMap) ((integralBasis K).ext h)
  obtain ⟨m, ρ, hρ⟩ := exists_matrices (V := V j) inf_le_left H fun z h => hV j z (RingHom.ext h)
  have ψ1 : ψ 1 = 1 := by simpa using ψp 1 0
  let T : Subgroup s.Y := ⟨⟨⟨ψ ⁻¹' H, fun a b => by rw [Set.mem_preimage, ψm]; exact mul_mem b a⟩, by rw [Set.mem_preimage, ψ1]; exact one_mem H⟩,
    fun {u} a => by rw [Set.mem_preimage, eq_inv_of_mul_eq_one_left (show ψ u⁻¹ * ψ u = 1 by rw [← ψm, mul_inv_cancel, ψ1])]; exact inv_mem a⟩
  let π : T →ₜ* unitaryGroup (Fin m) ℂ := ⟨MonoidHom.mk' (fun u => ⟨(ρ ⟨ψ u, u.2⟩).valᵀ, transpose_mem_unitaryGroup_iff.2 (ρ _).2⟩) fun u v => Subtype.ext (by
      rw [show (⟨ψ (u * v).1, (u * v).2⟩ : H) = ⟨ψ v, v.2⟩ * ⟨ψ u, u.2⟩ from Subtype.ext (ψm u v)]; simp [-MulMemClass.mk_mul_mk]),
    .subtype_mk (continuous_subtype_val.comp (ρ.continuous.comp ((ψc.comp continuous_subtype_val).subtype_mk _))).matrix_transpose _⟩
  have hπ (u : T) : (π u).val.charpoly.roots = (rootsOn (ψ u) (V j)).map (· / Complex.exp (s.Y.pos u * (j / 2))) := by
    change (ρ _).valᵀ.charpoly.roots = _
    rw [charpoly_transpose, hρ, ψa]
  obtain rfl : betti X j = m := by
    have := congrArg Multiset.card (hρ 1)
    rw [Multiset.card_map, Rep.rootsOn_card (V := V j) (z := (1 : H).1) (hV j _ (mv_one i)), IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    exact rank.symm.trans this.symm
  refine ⟨T, π, fun ζ => ⟨⟨_, FiniteCoverTheory.Join.conj_mem (H := T) (op.preimage ψc) (s.ι.comp FiniteCoverTheory.toWeil) s.g (LanglandsGroupStatements.expUnit₃ ζ)⟩, rfl, ?_⟩, fun u h => RingHom.congr_fun h, ?_⟩
  · obtain ⟨Fr, -, hc⟩ := s.infinite
    have ps (w) : s.Y.pos (s.g * s.ι w * s.g⁻¹) = Real.log (‖w.1.val‖ ^ 2) := by simpa [s.Y.pos_mul, QuaternionForms.WeilReal.pos] using hc.pos w
    have p2 : s.Y.pos (s.g * s.ι (FiniteCoverTheory.toWeil (LanglandsGroupStatements.expUnit₃ ζ)) * s.g⁻¹) = 2 * ζ.re := by
      rw [ps, VH.nz, Real.log_pow]
      change _ * Real.log ‖Complex.exp ζ‖ = _
      rw [Complex.norm_exp, Real.log_exp, Nat.cast_ofNat]
    rw [Matrix.trace_eq_sum_roots_charpoly, hπ, Rep.exponents_hodge_sum_formula, ← p2]
    simp only [div_eq_inv_mul]
    rw [Multiset.sum_map_mul_left, Multiset.map_id']
    exact congrArg _ (tr _)
  filter_upwards [likely_of ev, tendsto_fst_likely.eventually (Maass.Legs.eventually_primesAbove.2 hα)] with x h a w o θ m lg
  obtain ⟨fix, k⟩ := h (ψ θ) ((congrArg Real.exp ((ψa θ).trans lg)).trans (Real.exp_log (by exact_mod_cast x.1.2.pos))) (s.fixes _ θ m) w o
  rw [← ψp] at fix k
  have pos : s.Y.pos (θ ^ LanglandsGroupTheory.primeDegree w) = Real.log (Ideles.pnorm w) := by rw [s.Y.pos_pow, lg, LanglandsGroupTheory.pnorm_eq_pow o.mem]; simp
  refine ⟨⟨_, RingHom.congr_fun fix⟩, rfl, ?_⟩
  rw [hπ]
  dsimp only
  rw [(s_count K _ S).2 d w _ _ (a w o.mem) k j l]
  congr 2 with y
  congr 1
  rw [pos, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot))]
  push_cast
  congr 1
  rw [Ideles.pnorm]
  ring

end GeneralLinearForms.Link.BettiHodgeNumbers
