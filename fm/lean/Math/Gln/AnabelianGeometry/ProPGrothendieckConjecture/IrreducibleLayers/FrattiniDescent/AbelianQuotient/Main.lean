import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.AbelianQuotient.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.TwistedConjugation

noncomputable section
namespace ProPGrothendieck.IR
open Matrix
open scoped commutatorElement
section
variable {K N : Type} [Field K] [CharZero K] [Group N] {r : ℕ} (ρ : N →* Matrix (Fin r) (Fin r) K) (sp : Submodule.span K (Set.range ρ) = ⊤)
include sp
theorem eq_zero_of_commute_of_trace_eq_zero {b} (h : ∀ g, ρ g * b = b * ρ g) (t : b.trace = 0) : b = 0 := by
  obtain ⟨c, rfl⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight K b) (LinearMap.mulLeft K b))).2
    (by rintro _ ⟨g, rfl⟩; exact h g) (sp.ge (Submodule.mem_top (x := single i j 1)))
  obtain rfl | rfl : r = 0 ∨ c = 0 := by simpa using t
  exacts [Subsingleton.elim _ _, map_zero _]
theorem span_image_normal_eq_top_of_scalar_centralizer (M : Subgroup N) [nM : M.Normal] (h : ∀ b, (∀ m ∈ M, ρ m * b = b * ρ m) → b.trace = 0 → b = 0) : Submodule.span K (ρ '' M) = ⊤ := by
  obtain rfl | r0 := eq_or_ne r 0
  · exact Subsingleton.elim _ _
  have e : Subalgebra.toSubmodule (Algebra.adjoin K (ρ '' M)) = Submodule.span K (ρ '' M) := by
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun T : Submonoid _ => Submodule.span K (T : Set (Matrix (Fin r) (Fin r) K))) (Submonoid.closure_eq (M.toSubmonoid.map ρ))
  set A := Algebra.adjoin K (ρ '' M)
  have : IsSemisimpleModule A (Fin r → K) := by
    refine .of_sSup_simples_eq_top ((irreducible_of_span_end_eq_top (S := toLin'.toLinearMap '' Set.range ρ) (by rw [← Submodule.map_span, sp, Submodule.map_top, LinearEquiv.range])
      ((sSup {W : Submodule A (Fin r → K) | IsSimpleModule A W}).restrictScalars K) ?_).elim (fun z => ?_) (Submodule.restrictScalars_eq_top_iff ..).1)
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      refine HyperbolicCurves.mulVec_comp_mem_socle (.refl K) (ρ.toHomUnits g) A fun x o => e.ge ((Submodule.span_le (p := Submodule.comap (LinearMap.mulRight K (ρ g⁻¹) ∘ₗ LinearMap.mulLeft K (ρ g)) (Submodule.span K (ρ '' M)))).2 ?_ (e.le o))
      rintro _ ⟨m, o, rfl⟩
      exact Submodule.subset_span ⟨_, nM.conj_mem m o g, by simp⟩
    rw [Submodule.restrictScalars_eq_bot_iff] at z
    have := isArtinian_of_tower K (S := A) (M := Fin r → K) inferInstance
    exact (eq_bot_or_exists_atom_le (⊤ : Submodule A (Fin r → K))).elim (z.trans ·.symm) fun ⟨W, w, _⟩ => (w.1 (le_bot_iff.1 (z ▸ le_sSup (isSimpleModule_iff_isAtom.2 w)))).elim
  rw [← e, HyperbolicCurves.subalgebra_eq_top_of_centralizer_eq_bot₂ A (bot_unique fun b o => Algebra.mem_bot.2 ⟨b.trace / r, (sub_eq_zero.1 (h _ (fun m u => ?_) ?_)).symm⟩)]
  · rfl
  · rw [mul_sub, sub_mul, o _ (Algebra.subset_adjoin ⟨m, u, rfl⟩), Algebra.commutes]
  · rw [trace_sub, Algebra.algebraMap_eq_smul_one, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 r0), sub_self]
theorem span_image_commutator_eq_top (z : ∀ M : Subgroup N, M.Normal → (∀ g, g ^ r ∈ M) → ∀ b, (∀ m ∈ M, ρ m * b = b * ρ m) → ∀ g, ρ g * b = b * ρ g) : Submodule.span K (ρ '' commutator N) = ⊤ := by
  refine span_image_normal_eq_top_of_scalar_centralizer ρ sp _ fun b hb tb => by_contra fun b0 => ?_
  let L := AlgebraicClosure K
  let μ : Matrix (Fin r) (Fin r) K →ₐ[K] Matrix (Fin r) (Fin r) L := (Algebra.ofId K L).mapMatrix
  let η : N →* Matrix (Fin r) (Fin r) L := μ.toRingHom.toMonoidHom.comp ρ
  have iv : ∀ u, η u⁻¹ * η u = 1 := fun u => by rw [← map_mul, inv_mul_cancel, map_one]
  let σ (g) : Module.End L (Matrix (Fin r) (Fin r) L) := LinearMap.mulRight L (η g⁻¹) ∘ₗ LinearMap.mulLeft L (η g)
  have s : ∀ g x, σ g x = η g * x * η g⁻¹ := fun _ _ => rfl
  have sm : ∀ g h x, σ (g * h) x = σ g (σ h x) := fun g h x => by simp only [s, _root_.mul_inv_rev, map_mul, mul_assoc]
  let W : Submodule L (Matrix (Fin r) (Fin r) L) := ⟨⟨⟨{x | x.trace = 0 ∧ ∀ m ∈ commutator N, σ m x = x}, fun u v => ⟨by simp [u.1, v.1], fun m o => by rw [map_add, u.2 m o, v.2 m o]⟩⟩, by simp⟩,
    fun c x u => ⟨by simp [u.1], fun m o => by rw [map_smul, u.2 m o]⟩⟩
  obtain ⟨S, a, s0, st, mn⟩ := exists_minimal_invariant_submodule σ W (fun o => b0 (map_injective (algebraMap K L).injective (((Submodule.eq_bot_iff _).1 o (μ b) ⟨(AddMonoidHom.map_trace (algebraMap K L) b).symm.trans (by rw [tb, map_zero]), fun m u => by
      show μ _ * μ b * μ _ = _
      rw [← map_mul, ← map_mul, hb m u, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]⟩).trans (map_zero μ).symm)))
    fun g x u => ⟨by rw [s, trace_mul_comm, ← mul_assoc, iv, one_mul, u.1], fun m o => by
      rw [← sm, show m * g = g * (g⁻¹ * m * g) by group, sm, u.2 _ (Subgroup.Normal.conj_mem' inferInstance m o g)]⟩
  have := Submodule.nontrivial_iff_ne_bot.2 s0
  obtain ⟨x, xS, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s0
  have ei : ∀ g, ∃ c : L, η g * x = c • (x * η g) := fun g => by
    obtain ⟨c, o⟩ := Module.End.exists_eigenvalue ((σ g).restrict (st g))
    obtain ⟨w, o⟩ := o.exists_hasEigenvector
    have := (mn (S ⊓ (σ g).eigenspace c) inf_le_left fun h y u => ⟨st h y u.1, Module.End.mem_eigenspace_iff.2 (by
      rw [← map_smul, ← Module.End.mem_eigenspace_iff.1 u.2, ← sm, ← sm, show g * h = h * g * ⁅g⁻¹, h⁻¹⁆ by rw [commutatorElement_def]; group, sm, (a u.1).2 _ (Subgroup.commutator_mem_commutator trivial trivial)])⟩).resolve_left
      fun e => o.2 (Subtype.ext ((Submodule.eq_bot_iff _).1 e w ⟨w.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val o.apply_eq_smul)⟩))
    exact ⟨c, by rw [← smul_mul_assoc, ← Module.End.mem_eigenspace_iff.1 (this.ge xS).2, s, mul_assoc, iv, mul_one]⟩
  have dx : x.det ≠ 0 := fun o => by
    obtain ⟨v, v0, o⟩ := exists_vecMul_eq_zero_iff.2 o
    obtain ⟨k, vk⟩ := Function.ne_iff.1 v0
    have : ∀ y ∈ Submodule.span K (Set.range ρ), v ᵥ* (μ y * x) = 0 := fun y u => by
      induction u using Submodule.span_induction with
      | mem y u =>
        obtain ⟨g, rfl⟩ := u
        obtain ⟨c, e⟩ := ei g
        rw [show μ (ρ g) = η g from rfl, e, vecMul_smul, ← vecMul_vecMul, o, zero_vecMul, smul_zero]
      | zero => simp
      | add y y' _ _ u u' => rw [map_add, add_mul, vecMul_add, u, u', add_zero]
      | smul c y _ u => rw [map_smul, smul_mul_assoc, vecMul_smul, u, smul_zero]
    refine x0 (Matrix.ext fun i j => ?_)
    have := congrFun (this (single k i 1) (sp.ge trivial)) j
    rw [show μ (single k i 1) = single k i 1 from (map_single _ _ _ _).trans (by simp), ← vecMul_vecMul] at this
    simpa [vecMul, dotProduct, single_apply, ite_and, show v k ≠ 0 from vk] using this
  let M : Subgroup N := ⟨⟨⟨{g | σ g x = x}, fun u v => (sm _ _ x).trans (by rw [v, u])⟩, by simp [s]⟩, fun {g} u => by
    show σ _ x = x
    conv_lhs => rw [← u, ← sm, inv_mul_cancel, s, inv_one, map_one, one_mul, mul_one]⟩
  have := z M (.of_commutator_le _ (a xS).2) fun g => by
    obtain ⟨c, e⟩ := ei g
    have c1 : c ^ r = 1 := by
      have := congrArg det e
      rw [det_smul, det_mul, det_mul, Fintype.card_fin, mul_comm] at this
      exact mul_right_cancel₀ (mul_ne_zero dx (right_ne_zero_of_mul_eq_one ((det_mul _ _).symm.trans ((congrArg det (iv g)).trans det_one)))) (this.symm.trans (one_mul _).symm)
    have : ∀ n : ℕ, σ (g ^ n) x = c ^ n • x := fun n => by
      induction n with
      | zero => simp [s]
      | succ n i => rw [pow_succ', sm, i, map_smul, s, e, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, smul_smul, pow_succ]
    exact (this r).trans (by rw [c1, one_smul])
  refine x0 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff K _).1 fun l => congrFun (congrFun (eq_zero_of_commute_of_trace_eq_zero ρ sp (this (x.map l) fun m u => ?_) ?_) i) j)
  · have e : η m * x = x * η m := by conv_rhs => rw [← show σ m x = x from u, s, mul_assoc, iv, mul_one]
    ext i j
    have := congrArg l (congrFun (congrFun e i) j)
    simp only [mul_apply, map_sum, mul_comm (x _ _)] at this
    simp only [mul_apply, map_apply, mul_comm (l _), show ∀ (c : K) y, c * l y = l (algebraMap K L c * y) from fun c y => by rw [← Algebra.smul_def, map_smul, smul_eq_mul]]
    exact this
  · rw [← AddMonoidHom.map_trace, (a xS).1, map_zero]
end
open scoped MvPowerSeries.WithPiTopology
theorem normalSubgroupsSpanEqually_holds : ProPGrothendieck.IR.NormalSubgroupsSpanEqually := by
  intro p _ I K N _ _ _ _ _ r ρ d a M _ d0 ha sp
  have : CharZero K := (RingHom.charZero_iff ((algebraMap (MvPowerSeries I ℚ_[p]) K).comp MvPowerSeries.C).injective).1 inferInstance
  have tf : ∀ {G : Type} [Group G] (φ : G → ℂ_[p]), (∀ g h, φ (g * h) = φ g + φ h) → ∃ ψ : G →* Multiplicative ℂ_[p], (∀ g, ψ g = 1 ↔ φ g = 0) ∧ ∀ g n, 0 < n → φ (g ^ n) = 0 → φ g = 0 := fun φ h =>
    ⟨.mk' φ h, fun _ => .rfl, fun g n o e => (smul_eq_zero.1 ((map_pow (MonoidHom.mk' (M := _) (G := Multiplicative ℂ_[p]) φ h) g n).symm.trans e : n • φ g = 0)).resolve_left o.ne'⟩
  obtain rfl | r0 := Nat.eq_zero_or_pos r
  · exact fun _ => Subsingleton.elim _ _
  have ab : ∀ {G : Type} [Group G] (ι : G →* N), Submodule.span K (Set.range (ρ.comp ι)) = ⊤ → Submodule.span K (ρ.comp ι '' commutator G) = ⊤ := fun {G} _ ι s => span_image_commutator_eq_top _ s fun M _ o => by
    let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    exact commute_of_commute_on_normal_subgroup _ (a ∘ ι) d0 (fun u => ha _) (fun _ => continuous_of_discreteTopology) M fun φ _ k h => funext fun g => (tf φ h).choose_spec.2 g r r0 (k _ (o g))
  rintro (rfl | ⟨_, _, _, e, τ, cτ, rfl, ca⟩)
  · exact ab (.id N) sp
  obtain ⟨H, ⟨cl, ke, s⟩, mn⟩ := exists_closed_subgroup_pow_mem τ cτ (fun H => IsClosed (H : Set N) ∧ τ.ker ≤ H ∧ Submodule.span K (ρ '' H) = ⊤) ⟨isClosed_univ, le_top, by rw [Subgroup.coe_top, Set.image_univ, sp]⟩
  have s' : Submodule.span K (Set.range (ρ.comp H.subtype)) = ⊤ := by rw [← s, Set.image_eq_range]; rfl
  refine span_image_normal_eq_top_of_scalar_centralizer ρ sp _ fun b hb => eq_zero_of_commute_of_trace_eq_zero _ s' (commute_of_commute_on_normal_subgroup _ (a ∘ H.subtype) d0 (fun u => ha _) (fun k => (ca k).comp continuous_subtype_val) (τ.ker.subgroupOf H) (fun φ c k h => funext fun g => ?_) b fun m o => hb m o)
  obtain ⟨ψ, u, v⟩ := tf φ h
  have c1 : IsClosed (ψ.ker.map H.subtype : Set N) := cl.isClosedMap_subtype_val _ (by
    rw [show (ψ.ker : Set H) = φ ⁻¹' {0} from Set.ext u]; exact isClosed_singleton.preimage c)
  have c2 : τ.ker ≤ ψ.ker.map H.subtype := fun m o => ⟨⟨m, ke o⟩, (u _).2 (k _ o), rfl⟩
  obtain ⟨n, n0, t, o, w⟩ := mn _ (H.map_subtype_le _) ⟨c1, c2, top_unique ((ab _ s').ge.trans (Submodule.span_mono (by
    rintro _ ⟨m, o, rfl⟩
    exact ⟨m, ⟨m, Abelianization.commutator_subset_ker ψ o, rfl⟩, rfl⟩)))⟩ c1 c2 g g.2
  exact v g n n0 ((Subtype.ext w : t = g ^ n) ▸ (u t).1 o)
end ProPGrothendieck.IR
