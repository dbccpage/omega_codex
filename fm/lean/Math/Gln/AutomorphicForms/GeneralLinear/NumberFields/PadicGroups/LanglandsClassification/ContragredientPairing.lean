import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Contragredient
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Theorem

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place)

namespace PairingLemmas
open JacquetInducedEmbedding JacquetExponents LanglandsClassification
theorem pow_tendsto {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) (h : ∀ c ∈ spectrum ℂ a, ‖c‖ < 1) : Tendsto (a ^ ·) atTop (𝓝 (0 : A)) := by
  obtain _ | _ := subsingleton_or_nontrivial A
  · simp [Subsingleton.elim (a ^ _) 0]
  obtain ⟨r, r0, b, c⟩ := ENNReal.lt_iff_exists_real_btwn.1 (spectrum.spectralRadius_lt_of_forall_lt a (r := 1) h)
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one r0 (by simpa using c))
  filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_lt_const b, eventually_ne_atTop 0] with j d z
  rw [← Real.rpow_inv_natCast_pow (norm_nonneg (a ^ j)) z, ← one_div]
  exact pow_le_pow_left₀ (by positivity) ((ENNReal.ofReal_le_ofReal_iff r0).1 d.le) j
section
variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {T : Module.End ℂ E}
open scoped Matrix.Norms.Operator in
theorem end_tendsto (h : ∀ c, T.HasEigenvalue c → ‖c‖ < 1) (l : Module.Dual ℂ E) (x : E) : Tendsto (fun j : ℕ => l ((T ^ j) x)) atTop (𝓝 0) := by
  let φ := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ E)
  have := FiniteDimensional.complete ℂ (Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ)
  have a := pow_tendsto (φ T) fun c z => h c (Module.End.hasEigenvalue_iff_mem_spectrum.2 (AlgEquiv.spectrum_eq φ _ ▸ z))
  simpa [Function.comp_def] using ((l ∘ₗ LinearMap.applyₗ x ∘ₗ φ.symm.toLinearMap).continuous_of_finiteDimensional.tendsto 0).comp a
theorem converge {N : Submodule ℂ E} (h : ∀ x, T x - x ∈ N) (eig : ∀ (c : ℂ), ∀ x ∈ N, x ≠ 0 → T x = c • x → ‖c‖ < 1) (x : E) :
    ∃ y, x - y ∈ N ∧ (x ∈ N → y = 0) ∧ ∀ l : Module.Dual ℂ E, Tendsto (fun j : ℕ => l ((T ^ j) x)) atTop (𝓝 (l y)) := by
  have a : ∀ x ∈ N, T x ∈ N := fun x b => by simpa using N.add_mem (h x) b
  have b : ∀ x ∈ N, T x = x → x = 0 := fun x b c => by_contra fun z => by simpa using eig 1 x b z (by simpa using c)
  obtain ⟨z, c⟩ := LinearMap.surjective_of_injective (f := T.restrict a - 1)
    ((injective_iff_map_eq_zero _).2 fun x c => Subtype.ext (b _ x.2 (sub_eq_zero.1 (congrArg Subtype.val c)))) ⟨_, h x⟩
  have d : T (x - z) = x - z := by rw [map_sub, sub_eq_sub_iff_sub_eq_sub]; exact (congrArg Subtype.val c).symm
  refine ⟨x - z, by simp, fun e => b _ (N.sub_mem e z.2) d, fun l => ?_⟩
  have := (end_tendsto (T := T.restrict a) (fun c e => have ⟨y, i⟩ := e.exists_hasEigenvector
    eig c y y.2 (fun o => i.2 (Subtype.ext o)) (congrArg Subtype.val i.apply_eq_smul)) (l ∘ₗ N.subtype) z).const_add (l (x - z))
  rw [add_zero] at this
  refine this.congr fun j => ?_
  rw [← (Module.End.pow_apply T j _).trans (Function.iterate_fixed d j), Module.End.pow_restrict]
  simp
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {L : Place v} {h : m + m' = n} {x : ℝ} (τ : Irr v m) (τ' : Irr v m')
def tensorDual : τ'.dual.V ⊗[ℂ] τ.dual.V →ₗ[ℂ] Module.Dual ℂ (τ.V ⊗[ℂ] τ'.V) :=
  TensorProduct.dualDistrib ℂ _ _ ∘ₗ TensorProduct.map (Submodule.subtype _) (Submodule.subtype _) ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap
theorem tensorDual_tmul (l' l y y') : tensorDual τ τ' (l' ⊗ₜ l) (y ⊗ₜ y') = l.1 y * l'.1 y' := rfl
theorem tensorDual_levi (a b y z) : tensorDual τ τ' (levi τ'.dual τ.dual b a y) (levi τ τ' a b z) = tensorDual τ τ' y z := by
  have : (tensorDual τ τ').compl₁₂ (levi τ'.dual τ.dual b a) (levi τ τ' a b) = tensorDual τ τ' := TensorProduct.ext' fun l' l => TensorProduct.ext' fun y y' => by
    rw [LinearMap.compl₁₂_apply, levi_tmul, levi_tmul, map_smul, map_smul, LinearMap.smul_apply, tensorDual_tmul, tensorDual_tmul, sqrtDelta_swap a b, smul_inv_smul₀ (sqrtDelta_ne_zero a b),
      Adm.dual_ρ, Adm.dual_ρ]
    simp
  exact LinearMap.congr_fun₂ this y z
theorem tensorDual_injective : Function.Injective (tensorDual τ τ') := (injective_iff_map_eq_zero _).2 fun y a => by_contra fun z => by
  have := tensor_eq_top τ'.dual τ.dual (S := LinearMap.ker (tensorDual τ τ')) z fun b c => LinearMap.ext <| (levi_bijective c b τ τ').2.forall.2 fun w => by
    rw [tensorDual_levi, a]; rfl
  obtain ⟨⟨y, a⟩, y', a'⟩ := And.intro (exists_ne (0 : τ.V)) (exists_ne (0 : τ'.V))
  obtain ⟨⟨l, b, c⟩, l', b', c'⟩ := And.intro (τ.exists_smooth_functional a) (τ'.exists_smooth_functional a')
  simpa [c, c', LinearMap.ker_eq_top.1 this] using tensorDual_tmul τ τ' ⟨l', b'⟩ ⟨l, b⟩ y y'
theorem mem_range (e : Level v) (f : Module.Dual ℂ (τ.V ⊗[ℂ] τ'.V)) (hf : ∀ a ∈ e.grp m, ∀ b ∈ e.grp m', ∀ z, f (levi τ τ' a b z) = f z) : f ∈ LinearMap.range (tensorDual τ τ') := by
  obtain ⟨w, a⟩ := (TensorProduct.dualDistribEquiv ℂ (τ.fixed e) (τ'.fixed e)).surjective (f ∘ₗ TensorProduct.mapIncl _ _)
  have : f = TensorProduct.dualDistribEquiv ℂ _ _ w ∘ₗ TensorProduct.map (τ.toFixed e) (τ'.toFixed e) := TensorProduct.ext' fun y y' => by
    rw [a, ← apply_mean (smooth_leviRep τ τ') (C := (e.sub m).prod (e.sub m')) ((e.compact m).prod (e.compact m')) f fun κ b => hf _ b.1 _ b.2 _,
      mean_leviRep τ τ' (e.compact m) (e.compact m') e.level_le_maximalCompact e.level_le_maximalCompact]
    rfl
  rw [this]
  clear a this
  induction w with
  | tmul l l' => exact ⟨⟨l' ∘ₗ τ'.toFixed e, smooth_dual_iff.2 ⟨e, fun _ b y => congrArg l' (τ'.toFixed_move e b y)⟩⟩ ⊗ₜ
      ⟨l ∘ₗ τ.toFixed e, smooth_dual_iff.2 ⟨e, fun _ b y => congrArg l (τ.toFixed_move e b y)⟩⟩, TensorProduct.ext' fun y y' => (tensorDual_tmul ..).trans (by simp [mul_comm])⟩
  | add _ _ a b => rw [map_add, LinearMap.add_comp]; exact add_mem a b

variable {τ τ'} {π : Irr v n} {ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V}
variable (L π m) in
def term (c : ℂ) (j : ℕ) : π.dual.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ := (half v n m / c) ^ j • π.pairing.flip.compl₂ (π.ρ (blockScalarDiagonal m L.ϖ ^ j))
theorem term_apply (c j l y) : term m L π c j l y = (half v n m / c) ^ j * l.1 (π.ρ (blockScalarDiagonal m L.ϖ ^ j) y) := rfl
theorem pow_T (c : ℂ) (e : Level v) (y : π.fixed e) (j : ℕ) : ((c⁻¹ • π.HeckeOnFixed e L m) ^ j) y = (half v n m / c) ^ j • π.avg e (π.ρ (blockScalarDiagonal m L.ϖ ^ j) y) := by
  induction j with
  | zero => simpa using (π.avg_of_fixed e y.2).symm
  | succ j a =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.smul_apply, Submodule.coe_smul, Adm.coe_heckeOnFixed, Adm.T_eq, a, map_smul, map_smul, fixed_step L _ e y.2, smul_smul, smul_smul]
    congr 1; ring
variable [AdeleTopologyProperties K] (a : τ.Pure L x) (b : τ'.Above L x) (j : π.IsJacquet h τ τ' ℓ) (z : ℓ ≠ 0)
include a b j z
theorem term_tendsto {e : Level v} {y} (hy : Fixed π.ρ (e.grp n) y) : ∃ y', Fixed π.ρ (e.grp n) y' ∧ ℓ y' = ℓ y ∧ (ℓ y = 0 → y' = 0) ∧
    ∀ l, Fixed π.dual.ρ (e.grp n) l → Tendsto (term m L π (τ.central L.ϖ) · l y) atTop (𝓝 (l.1 y')) := by
  have c0 := τ.central_ne_zero L.ϖ
  obtain ⟨y', c, d, f⟩ := converge (T := (τ.central L.ϖ)⁻¹ • π.HeckeOnFixed e L m) (N := LinearMap.ker (ℓ ∘ₗ (π.fixed e).subtype))
    (fun y => by simp [apply_T (eigenmap_of_jacquet L j) y.2, c0]) (fun c y i i' k => by
      obtain rfl | o := eq_or_ne c 0
      · simp
      obtain ⟨i, j, c₁, c₂, rfl, r, s, s', u⟩ := geometric j (fun _ => π.exists_apply_ne z) (k := m) (by omega) (c := τ.central L.ϖ * c) (e := e) (y := y)
        ⟨mul_ne_zero c0 o, by simpa using i', by simpa [inv_smul_eq_iff₀ c0, smul_smul] using congrArg Subtype.val k⟩
      have := (a _ _ s).1
      have := b _ _ (u rfl i) s'
      rw [order_mul c0 o, order_central a, Nat.cast_add] at r
      simpa using (lt_order (v := v) o (x := 0)).1 (by linarith)) ⟨y, hy⟩
  refine ⟨y', y'.2, (by simpa [sub_eq_zero] using c : ℓ y = ℓ y').symm, fun o => congrArg Subtype.val (d o), fun l i => (f (l.1 ∘ₗ (π.fixed e).subtype)).congr fun j => ?_⟩
  rw [term_apply]
  simp [pow_T, π.apply_avg e l.1 fun κ o => π.fixed_smoothDual.1 i κ o _]
theorem exists_limit : ∃ B : π.dual.V →ₗ[ℂ] Module.Dual ℂ (τ.V ⊗[ℂ] τ'.V), B ≠ 0 ∧ (∀ u ∈ lower m, ∀ l, B (π.dual.ρ u l) = B l) ∧
    ∀ g g' l w, B (π.dual.ρ (bd h (g, g')) l) (levi τ τ' g g' w) = B l w := by
  have k l y : ∃ s, Tendsto (term m L π (τ.central L.ϖ) · l y) atTop (𝓝 s) ∧ (ℓ y = 0 → s = 0) := by
    obtain ⟨e, c⟩ := π.exists_level y
    obtain ⟨e', d, d'⟩ := π.dual.exists_level_le e (Set.finite_singleton l)
    obtain ⟨y', -, -, f, f'⟩ := term_tendsto a b j z (c.mono (Level.mono d))
    exact ⟨_, f' l (d' l rfl), fun o => by rw [f o, map_zero]⟩
  choose s c d using k
  let β := LinearMap.mk₂ ℂ s (fun _ _ _ => tendsto_nhds_unique (c ..) (by simpa using (c ..).add (c ..))) (fun r _ _ => tendsto_nhds_unique (c ..) (by simpa using (c ..).const_mul r))
    (fun _ _ _ => tendsto_nhds_unique (c ..) (by simpa using (c ..).add (c ..))) fun r _ _ => tendsto_nhds_unique (c ..) (by simpa using (c ..).const_mul r)
  obtain ⟨B, f⟩ := exists_factor ℓ β.flip fun y o => LinearMap.ext fun l => d l y o
  replace f l y : B.flip l (ℓ y) = s l y := LinearMap.congr_fun (f y) l
  have su := j.surjective z
  refine ⟨B.flip, fun o => z (LinearMap.ext fun y => by_contra fun o' => ?_), fun u hu l => LinearMap.ext <| su.forall.2 fun y => ?_, fun g g' l => su.forall.2 fun y => ?_⟩
  · obtain ⟨e, i⟩ := π.exists_level y
    obtain ⟨y', i, i', -, k⟩ := term_tendsto a b j z i
    obtain ⟨l, r, r'⟩ := π.exists_functional e i fun w => o' (by rw [← i', w, map_zero]; rfl)
    simpa [o, r, tendsto_nhds_unique (c _ y) (k ⟨l, smooth_dual_iff.2 ⟨e, r'⟩⟩ (π.fixed_smoothDual.2 r'))] using f ⟨l, smooth_dual_iff.2 ⟨e, r'⟩⟩ y
  · obtain ⟨e, i⟩ := π.exists_level y
    rw [f, f]
    refine tendsto_nhds_unique_of_eventuallyEq (c ..) (c ..) ?_
    filter_upwards [contract_lower (norm_unif_lt L.unif) e isCompact_singleton (Set.singleton_subset_iff.2 ((lowerGrp m).inv_mem hu))] with r k
    rw [term_apply, term_apply, Adm.dual_ρ, i.move k _ rfl]
  · rw [← j _ _ _ _ (blocks_bd h g g'), f, f]
    refine tendsto_nhds_unique ((c ..).congr fun r => ?_) (c ..)
    rw [term_apply, term_apply, Adm.dual_ρ, ← rep_mul, ← rep_mul, mul_assoc, pow_comm L (bd_mem_diagBlocks h g g'), inv_mul_cancel_left]
theorem embeds (h' : m' + m = n) : π.dual.Embeds h' τ'.dual τ.dual := by
  obtain ⟨B, c, d, f⟩ := exists_limit a b j z
  obtain ⟨Q, i⟩ := (tensorDual τ τ').exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (tensorDual_injective τ τ'))
  have k l : tensorDual τ τ' (Q (B l)) = B l := by
    obtain ⟨e, r⟩ := π.dual.exists_level l
    obtain ⟨y, s⟩ := mem_range τ τ' e (B l) fun g o g' o' w => by rw [← f g g' l w, r _ (bd_mem_grp.2 ⟨o, o'⟩)]
    rw [← s, ← Q.comp_apply, i]; rfl
  refine ⟨Q ∘ₗ B ∘ₗ π.dual.ρ (swapUnit v h), fun o => c (LinearMap.ext <| (π.dual.ρ.apply_bijective (swapUnit v h)).2.forall.2 fun l => ?_),
    fun g g' g'' l o => tensorDual_injective τ τ' (LinearMap.ext <| (levi_bijective g'' g' τ τ').2.forall.2 fun w => ?_)⟩
  · rw [← k, show Q (B (π.dual.ρ _ l)) = 0 from LinearMap.congr_fun o l, map_zero]; rfl
  · rw [tensorDual_levi]
    repeat rw [LinearMap.comp_apply]
    rw [k, k, ← f g'' g' _ w, ← d _ ((swapUnit_lower h).2 o.left) (π.dual.ρ (bd h _) _), ← swapUnit_bd h h', ← rep_mul, ← rep_mul, ← rep_mul]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
end PairingLemmas

theorem s_pairing {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_pairing L :=
  ⟨fun _ π => ⟨π.dual, π.dual_dual, fun _ => Irr.dual_iff⟩, fun _ _ _ _ _ _ _ _ _ _ _ ⟨a, b, _, z, j⟩ c d e =>
    (PairingLemmas.embeds a b j z _).congr (Irr.dual_iff.1 c) (Irr.dual_iff.1 e) (Irr.dual_iff.1 d)⟩

end GeneralLinearForms.LocalBijection
