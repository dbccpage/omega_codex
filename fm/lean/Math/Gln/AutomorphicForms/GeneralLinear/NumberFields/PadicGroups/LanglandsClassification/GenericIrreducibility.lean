import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.IrreducibleSubquotients

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace WhittakerIrreducibility
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}
theorem exists_compact (S : Finset (GLv v n)) : ∃ C : Subgroup (GLv v n), IsCompact (C : Set (GLv v n)) ∧ (∀ u ∈ C, Uni u) ∧ ∀ u ∈ S, Uni u → u ∈ C := by
  obtain ⟨M, hM⟩ := ((S ×ˢ (Finset.univ : Finset (Fin n × Fin n))).image fun p => ‖p.1.val p.2.1 p.2.2‖).bddAbove
  obtain ⟨e, he⟩ := Level.exists_lt (v := v) (inv_pos.2 (lt_max_of_lt_left (b := 1) (c := M) one_pos))
  let s := Units.mk0 e.1 e.2.1
  let d : GLv v n := dg fun a => s ^ (-a.val : ℤ)
  refine ⟨(KO v n).comap (MulAut.conj d).toMonoidHom ⊓ uniGrp, IsCompact.inter_right ?_ isClosed_uni, fun _ h => h.2, fun u hu h => ⟨Pairs.mem_integralGL_iff_norm_det_eq_one.2 ⟨fun a b => ?_, ?_⟩, h⟩⟩
  · exact ((Homeomorph.mulLeft d).trans (Homeomorph.mulRight d⁻¹)).isCompact_preimage.2 Pairs.isCompact_integralGL₇
  · show ‖(d * u * d⁻¹).val a b‖ ≤ 1
    rcases le_or_gt b a with c | c
    · rw [Pairs.unipotent_diag_conj h _ a b c]; split_ifs <;> simp
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (show a.val < b.val from c)
      have m : ‖u.val a b‖ ≤ max 1 M := le_max_of_le_right (hM (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(u, a, b), by simpa using hu, rfl⟩)))
      rw [diagonalUnit_conj_apply, div_eq_mul_inv, ← _root_.zpow_sub, show (-a.val : ℤ) - -b.val = (j + 1 : ℕ) by omega, zpow_natCast, Units.val_pow_eq_pow_val, norm_mul, norm_pow, pow_succ, mul_assoc]
      refine mul_le_one₀ (pow_le_one₀ (norm_nonneg _) e.2.2.le) (by positivity) ((mul_le_mul he.le m (norm_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity)))
  · exact (congrArg _ (Pairs.uni_det (Pairs.unipotent_diag_conj h _))).trans norm_one
variable (L : Place v)
theorem charOn {C : Subgroup (GLv v n)} (h : ∀ u ∈ C, Uni u) : CharOn C fun u => L.ψ (sup 0 u) := by
  refine ⟨fun a i b j => by rw [Pairs.sup_mul (h a i) (h b j), AddChar.map_add_eq_mul], ?_⟩
  have : Continuous fun u : GLv v n => sup 0 u := by simp only [Pairs.sup_eq_trace]; exact (continuous_const.matrix_mul Units.continuous_val).matrix_trace
  exact ((L.self.locallyConstant.comp_continuous this).eventually_eq 1).mono fun u e _ => by simpa [Pairs.sup_one] using e
theorem extend {π σ : Adm v n} (f : σ.ρ.IntertwiningMap π.ρ) (hf : Function.Injective f) {Λ} (h : σ.Whittaker L Λ) : ∃ Λ', π.Whittaker L Λ' ∧ ∀ x, Λ' (f x) = Λ x := by
  let r (p : {u : GLv v n // Uni u} × π.V) := π.ρ p.1 p.2 - L.ψ (sup 0 p.1.1) • p.2
  let R := Submodule.span ℂ (Set.range r)
  obtain ⟨l, hl⟩ := exists_factor (R.mkQ ∘ₗ f.toLinearMap) Λ fun x hx => by
    obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((Submodule.Quotient.mk_eq_zero R).1 hx)
    obtain ⟨C, a, b, d⟩ := exists_compact (c.support.image (·.1.1))
    have : (charOn L b).mean σ.ρ x = 0 := hf <| by
      rw [map_zero, show f _ = _ from (charOn L b).map_mean σ.smooth a π.smooth f.toLinearMap (fun κ _ => f.isIntertwining _ _ κ) x, ← e, Finsupp.sum, map_sum]
      exact Finset.sum_eq_zero fun p hp => by rw [map_smul, map_sub, (charOn L b).mean_move π.smooth a (d _ (Finset.mem_image_of_mem _ hp) p.1.2), map_smul, sub_self, smul_zero]
    rw [← (charOn L b).apply_mean_const σ.smooth a Λ fun κ i => h κ x (b κ i), this, map_zero]
  refine ⟨l ∘ₗ R.mkQ, fun u x hu => ?_, hl⟩
  rw [← smul_eq_mul, ← map_smul]
  exact congrArg l ((Submodule.Quotient.eq R).2 (Submodule.subset_span ⟨(⟨u, hu⟩, x), rfl⟩))
theorem comp {π σ : Adm v n} (f : σ.ρ.IntertwiningMap π.ρ) {Λ} (h : π.Whittaker L Λ) : σ.Whittaker L (Λ ∘ₗ f.toLinearMap) := fun u x hu => (congrArg Λ (f.isIntertwining _ _ u x)).trans (h u _ hu)
theorem generic (π : Adm v n) (pos : 0 < n) (_ : Nontrivial π.V) (h : ∀ σ : Irr v n, π.Subquotient σ.toAdm → ∃ Λ ≠ 0, σ.Whittaker L Λ) : ∃ Λ x, Λ x ≠ 0 ∧ π.Whittaker L Λ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π.V)
  obtain ⟨σ, S, a, f, b⟩ := IrreducibleSubquotients.quotient π x pos hx
  have s : Function.Surjective f := σ.surjective (f := f.toLinearMap) (f.isIntertwining _ _) (DFunLike.ne_iff.2 ⟨_, b⟩)
  obtain ⟨Λ, c, d⟩ := h σ ⟨S, f, s⟩
  obtain ⟨Λ', i, j⟩ := extend L (π.incl S) (π.incl_injective S) (comp L (σ := π.sub S) f d)
  obtain ⟨y, hy⟩ := s.exists.1 (DFunLike.ne_iff.1 c)
  exact ⟨Λ', _, (j y).trans_ne hy, i⟩
end WhittakerIrreducibility

open WhittakerIrreducibility in
theorem s_irreducible {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_irreducible L := by
  refine fun n I pos nt one h => isIrreducible_iff.2 ⟨nt, fun S a => by_contra fun b => ?_⟩
  obtain ⟨Λ, x, c, d⟩ := generic L (I.sub S) pos (I.nontrivial_sub S a) fun σ i => h σ ((I.subquotient_sub S).trans i)
  obtain ⟨Λ', x', c', d'⟩ := generic L (I.quot S) pos (I.nontrivial_quot S b) fun σ i => h σ ((I.subquotient_quot S).trans i)
  obtain ⟨y, rfl⟩ := I.proj_surjective S x'
  obtain ⟨l, i, j⟩ := extend L (I.incl S) (I.incl_injective S) d
  obtain ⟨z, rfl⟩ := (one _ (comp L (I.proj S) d') (DFunLike.ne_iff.2 ⟨y, c'⟩) l).1 i
  refine c ((j x).symm.trans ?_)
  show z • Λ' (I.proj S x.1) = 0
  rw [(I.proj_eq_zero S).2 x.2, map_zero, smul_zero]

end GeneralLinearForms.LocalBijection
