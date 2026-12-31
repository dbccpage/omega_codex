import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.Integrality
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.AdditiveCharacterLocal
variable {k : Type} [Field k] [NumberField k] {ψ : AddChar (AdeleRing (𝓞 k) k) Circle} [DecidableEq (AdelicSymplecticBasics.Pl k)]

abbrev sg (v : AdelicSymplecticBasics.Pl k) (y : v.adicCompletion k) : FiniteAdeleRing (𝓞 k) k :=
  RestrictedProduct.single (fun w : AdelicSymplecticBasics.Pl k => w.adicCompletionIntegers k) v y

theorem eval_single_self₃ (v : AdelicSymplecticBasics.Pl k) (y : v.adicCompletion k) : AutomorphicRepresentationsGL.ev v (sg v y) = y := by
  rw [ev_single]; exact Pi.single_eq_same _ _
theorem eval_single_of_ne₃ {v u : AdelicSymplecticBasics.Pl k} (h : u ≠ v) (y : v.adicCompletion k) : AutomorphicRepresentationsGL.ev u (sg v y) = 0 := by
  rw [ev_single]; exact Pi.single_eq_of_ne h _

theorem reduce {c : ℕ} (hc' : ∀ e : AutomorphicRepresentationsGL.FiniteAdeles₄ k, (∀ u, ‖AutomorphicRepresentationsGL.ev u e‖ ≤ ‖AdelicSymplecticBasics.toV u (c : k)‖) → ψ (mk 0 e) = 1)
    (v : AdelicSymplecticBasics.Pl k) (f : AutomorphicRepresentationsGL.FiniteAdeles₄ k) (hf : ∀ u, u ≠ v → ‖AutomorphicRepresentationsGL.ev u f‖ ≤ ‖AdelicSymplecticBasics.toV u (c : k)‖) :
    ψ (mk 0 f) = ψ (mk 0 (sg v (AutomorphicRepresentationsGL.ev v f))) := by
  have e : f = sg v (AutomorphicRepresentationsGL.ev v f) + AutomorphicRepresentationsGL.upd v f 0 := AutomorphicRepresentationsGL.ext_ev fun u => by
    rw [map_add]
    by_cases h : u = v
    · subst h; rw [eval_single_self₃, AutomorphicRepresentationsGL.ev_update_self, add_zero]
    · rw [eval_single_of_ne₃ h, AutomorphicRepresentationsGL.ev_update_ne h, zero_add]
  have h0 : ψ (mk 0 (AutomorphicRepresentationsGL.upd v f 0)) = 1 := hc' _ fun u => by
    by_cases h : u = v
    · subst h; rw [AutomorphicRepresentationsGL.ev_update_self, norm_zero]; exact norm_nonneg _
    · rw [AutomorphicRepresentationsGL.ev_update_ne h]; exact hf u h
  calc ψ (mk 0 f) = ψ (mk 0 (sg v (AutomorphicRepresentationsGL.ev v f) + AutomorphicRepresentationsGL.upd v f 0)) := by rw [← e]
    _ = _ := by rw [← zero_add (0 : InfiniteAdeleRing k), ← mk_add, AddChar.map_add_eq_mul, h0, mul_one, add_zero]

theorem loc_cont (hc : Continuous ψ) (v : AdelicSymplecticBasics.Pl k) : Continuous fun y : v.adicCompletion k => ψ (mk 0 (sg v y)) := by
  obtain ⟨c, c0, hc'⟩ := exists_c hc
  have hn : 0 < ‖AdelicSymplecticBasics.toV v (c : k)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (by exact_mod_cast c0))
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [Metric.closedBall_mem_nhds x hn] with y hy
  have e : sg v y = sg v x + sg v (y - x) := AutomorphicRepresentationsGL.ext_ev fun u => by
    rw [map_add]
    by_cases h : u = v
    · subst h; rw [eval_single_self₃, eval_single_self₃, eval_single_self₃, add_sub_cancel]
    · rw [eval_single_of_ne₃ h, eval_single_of_ne₃ h, eval_single_of_ne₃ h, add_zero]
  have h1 : ψ (mk 0 (sg v (y - x))) = 1 := hc' _ fun u => by
    by_cases h : u = v
    · subst h; rw [eval_single_self₃, ← dist_eq_norm]; exact hy
    · rw [eval_single_of_ne₃ h, norm_zero]; exact norm_nonneg _
  show ψ (mk 0 (sg v y)) = ψ (mk 0 (sg v x))
  rw [e, ← zero_add (0 : InfiniteAdeleRing k), ← mk_add, AddChar.map_add_eq_mul, h1, mul_one, add_zero]

theorem loc_ne (hc : Continuous ψ) (hk : ∀ a : k, ψ (algebraMap k (AdeleRing (𝓞 k) k) a) = 1) (hne : ψ ≠ 1)
    (v : AdelicSymplecticBasics.Pl k) : ¬ ∀ y : v.adicCompletion k, ψ (mk 0 (sg v y)) = 1 := by
  intro h
  refine hne (key hc hk fun δ hδ => ?_)
  obtain ⟨c, c0, hc'⟩ := exists_c hc
  obtain ⟨m, a, ha, a0, hw⟩ := QuaternionJacquetLanglands.QuaternionWeakApproximation.exists_small v
  have ev : ∀ w : InfinitePlace k, ∀ᶠ n : ℕ in atTop, w ((c : k) * a ^ n) < δ := fun w => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (w.1.nonneg a) (hw w)).const_mul (w (c : k))
    rw [mul_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds hδ)] with n hn
    rwa [map_mul, map_pow]
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 ev).exists
  have c0' : (c : k) ≠ 0 := by exact_mod_cast c0
  refine ⟨(c : k) * a ^ n, mul_ne_zero c0' (pow_ne_zero _ a0), hn, fun s => ?_⟩
  rw [reduce hc' v _ fun u hu => ?_]
  · exact h _
  · rw [AutomorphicRepresentationsGL.ev_alg, map_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (int_away ha u hu)) (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one s))

end ArtinGaloisProofs.AdditiveCharacterLocal
