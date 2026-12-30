import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.LeadingTermOfPowers

noncomputable section
namespace ProPGrothendieck.IR
open Module Filter
theorem exists_closed_subgroup_pow_mem {p e : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (ρ : E →* Matrix (Fin e) (Fin e) ℤ_[p]) (cρ : Continuous ρ) (P : Subgroup E → Prop) (t : P ⊤) :
    ∃ H, P H ∧ ∀ H' ≤ H, P H' → IsClosed (H' : Set E) → ρ.ker ≤ H' → ∀ g ∈ H, ∃ n, 0 < n ∧ g ^ n ∈ H' := by
  classical
  let L (H : Subgroup E) : ℕ →o Set (Matrix (Fin e) (Fin e) (ZMod p)) := ⟨fun k => {a | ∃ g ∈ H, ∃ A : Matrix (Fin e) (Fin e) ℤ_[p], ρ g = 1 + (p : ℤ_[p]) ^ (k + 2) • A ∧ A.map PadicInt.toZMod = a}, monotone_nat_of_le_succ fun k => by
    rintro _ ⟨g, m, A, e, rfl⟩
    obtain ⟨B, f⟩ := HyperbolicCurves.one_add_smul_pow_leading_term (p := p) A k 1
    exact ⟨g ^ p ^ 1, pow_mem m _, _, by rw [map_pow, e, f], Matrix.ext fun i j => by simp⟩⟩
  obtain ⟨_, ⟨H, pH, rfl⟩, mn⟩ := wellFounded_lt.has_min ((fun H => ⋃ k, L H k) '' {H | P H}) ⟨_, ⊤, t, rfl⟩
  refine ⟨H, pH, fun H' le pH' cl ke g₀ m₀ => ?_⟩
  obtain ⟨c, hc⟩ := WellFoundedGT.monotone_chain_condition (L H')
  have eq : (⋃ k, L H' k) = ⋃ k, L H k := by_contra fun n => mn _ ⟨H', pH', rfl⟩ (lt_of_le_of_ne (Set.iUnion_mono fun k _ ⟨g, m, o⟩ => ⟨g, le m, o⟩) n)
  obtain ⟨n, n0, hn⟩ := (isOfFinOrder_of_finite (((PadicInt.toZModPow (c + 2)).mapMatrix.toMonoidHom.comp ρ).toHomUnits g₀)).exists_pow_eq_one
  refine ⟨n, n0, ?_⟩
  rw [← map_pow] at hn
  have m := pow_mem m₀ n
  generalize g₀ ^ n = g at hn m
  have k : ∀ n : ℕ, ∃ u ∈ H', ∃ A : Matrix (Fin e) (Fin e) ℤ_[p], ρ (g * u⁻¹) = 1 + (p : ℤ_[p]) ^ (c + n + 2) • A := fun n => by
    induction n with
    | zero =>
      obtain ⟨A, e⟩ := HyperbolicCurves.exists_matrix_eq_smul_of_dvd (q := p ^ (c + 2)) (A := ρ g - 1) fun i j => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
        exact congrFun (congrFun ((map_sub (PadicInt.toZModPow (c + 2)).mapMatrix (ρ g) 1).trans (sub_eq_zero.2 ((congrArg Units.val hn).trans (map_one _).symm))) i) j
      exact ⟨1, one_mem _, A, by rw [inv_one, mul_one, add_zero, ← e, add_sub_cancel]⟩
    | succ n i =>
      obtain ⟨u, hu, A, e⟩ := i
      obtain ⟨k, o⟩ := Set.mem_iUnion.1 (eq.ge (Set.mem_iUnion.2 ⟨c + n, _, mul_mem m (inv_mem (le hu)), A, e, rfl⟩))
      obtain ⟨t, mt, D, f, t2⟩ := ((hc _ (Nat.le_add_right c k)).symm.trans (hc _ (Nat.le_add_right c n))).le ((L H').mono (Nat.le_add_left k c) o)
      obtain ⟨C, w⟩ := HyperbolicCurves.exists_matrix_eq_smul_of_dvd (q := p) (A := A - D) fun i j => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun (congrFun t2 i) j).symm
      refine ⟨t * u, mul_mem mt hu, C * ρ t⁻¹, ?_⟩
      rw [mul_inv_rev, ← mul_assoc, map_mul, e, ← smul_mul_assoc, ← (map_mul ρ _ _).symm.trans ((congrArg ρ (mul_inv_cancel t)).trans ρ.map_one), ← add_mul,
        ← map_mul, mul_inv_cancel, map_one, f, sub_eq_iff_eq_add.1 w]
      congr 1
      match_scalars <;> ring
  choose u hu A e using k
  obtain ⟨t, mt, et⟩ : ρ g ∈ ρ '' H' := by
    refine (cl.isCompact.image cρ).isClosed.mem_of_tendsto (f := fun n => ρ (u n)) (b := atTop) (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
      (.of_forall fun n => ⟨_, hu n, rfl⟩)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p])) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl))
    rw [← inv_mul_cancel_right g (u n), map_mul, e, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply, sub_add_cancel_left, norm_neg, Matrix.smul_apply, smul_eq_mul,
      show c + n + 2 = n + (c + 2) by omega, pow_add, mul_assoc, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  simpa using mul_mem (ke (show g * t⁻¹ ∈ ρ.ker by rw [MonoidHom.mem_ker, map_mul, ← et, ← map_mul, mul_inv_cancel, map_one])) mt
variable {F E G : Type} [Field F] [AddCommGroup E] [Module F E]
theorem exists_minimal_invariant_submodule (σ : G → End F E) (W : Submodule F E) [FiniteDimensional F W] (w0 : W ≠ ⊥) (st : ∀ g, ∀ w ∈ W, σ g w ∈ W) :
    ∃ S ≤ W, S ≠ ⊥ ∧ (∀ g, ∀ w ∈ S, σ g w ∈ S) ∧ ∀ T ≤ S, (∀ g, ∀ w ∈ T, σ g w ∈ T) → T = ⊥ ∨ T = S := by
  obtain ⟨S, ⟨a, b, c⟩, mn⟩ := (measure fun S : Submodule F E => finrank F S).wf.has_min {S | S ≤ W ∧ S ≠ ⊥ ∧ ∀ g, ∀ w ∈ S, σ g w ∈ S} ⟨W, le_rfl, w0, st⟩
  have := Submodule.finiteDimensional_of_le a
  exact ⟨S, a, b, c, fun T l s => or_iff_not_imp_left.2 fun n => Submodule.eq_of_le_of_finrank_le l (not_lt.1 (mn T ⟨l.trans a, n, s⟩))⟩
variable [IsAlgClosed F] [Group G]
theorem exists_fixed_vector_of_unipotent₃ (σ : G → End F E) (m : ∀ g h, σ (g * h) = σ g * σ h) (W : Submodule F E) [FiniteDimensional F W] (w0 : W ≠ ⊥) (st : ∀ g, ∀ w ∈ W, σ g w ∈ W)
    (nl : ∀ g, ∃ k : ℕ, ∀ w ∈ W, ((σ g - 1) ^ k) w = 0) : ∃ w ∈ W, w ≠ 0 ∧ ∀ g, σ g w = w := by
  obtain ⟨S, a, b, c, d⟩ := exists_minimal_invariant_submodule σ W w0 st
  have := Submodule.finiteDimensional_of_le a
  let τ (g) : End F S := (σ g).restrict (c g)
  have ml : ∀ x ∈ insert 1 (Set.range τ), ∀ y ∈ insert 1 (Set.range τ), x * y ∈ insert 1 (Set.range τ) := by
    rintro x (rfl | ⟨g, rfl⟩) y o
    · rwa [one_mul]
    obtain rfl | ⟨h, rfl⟩ := o
    · exact .inr ⟨g, (mul_one _).symm⟩
    exact .inr ⟨g * h, LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun (m g h) w.1)⟩
  have sp := span_eq_top_of_irreducible_monoid (.inl rfl) ml fun T s => (d (T.map S.subtype) (S.map_subtype_le T) (by rintro g _ ⟨w, o, rfl⟩; exact ⟨_, s _ (.inr ⟨g, rfl⟩) w o, rfl⟩)).imp
    (fun o => Submodule.map_injective_of_injective S.subtype_injective (o.trans (Submodule.map_bot _).symm)) fun o => Submodule.map_injective_of_injective S.subtype_injective (o.trans S.map_subtype_top.symm)
  have tr : ∀ x ∈ insert 1 (Set.range τ), LinearMap.trace F S x = LinearMap.trace F S 1 := by
    rintro x (rfl | ⟨g, rfl⟩)
    · rfl
    obtain ⟨k, o⟩ := nl g
    have e : ∀ (n : ℕ) (w : S), (((τ g - 1) ^ n) w).1 = ((σ g - 1) ^ n) w.1 := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n i => exact fun w => by rw [pow_succ, pow_succ, End.mul_apply, i]; rfl
    rw [← sub_eq_zero, ← map_sub]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent ⟨k, LinearMap.ext fun w => Subtype.ext ((e k w).trans (o _ (a w.2)))⟩).eq_zero
  obtain ⟨w, o, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  refine ⟨w, a o, n, fun g => congrArg Subtype.val (LinearMap.congr_fun (sub_eq_zero.1 (eq_zero_of_trace_mul_eq_zero (a := τ g - 1) fun x => ?_)) ⟨w, o⟩ :)⟩
  refine (Submodule.span_le (p := LinearMap.ker (LinearMap.trace F S ∘ₗ LinearMap.mulRight F (τ g - 1)))).2 (fun y u => ?_) (sp.ge (Submodule.mem_top (x := x)))
  show LinearMap.trace F S (y * (τ g - 1)) = 0
  rw [mul_sub, mul_one, map_sub, tr _ u, tr _ (ml _ u _ (.inr ⟨g, rfl⟩)), sub_self]
theorem apply_eq_apply_one_of_unipotent_translates (f : G → F) (W P : Submodule F (G → F)) [FiniteDimensional F W] (hW : ∀ h, (fun g => f (g * h)) ∈ W) (k : ℕ)
    (nl : ∀ h, ∃ T : ℕ → ℕ → G → F, T 0 0 = f ∧ (∀ i j g, T i j (g * h) = T i j g + T (i + 1) j g + T i (j + 1) g + T (i + 1) (j + 1) g) ∧ ∀ i j, k ≤ i + j → T i j = 0)
    (hP : ∀ h, (fun g => f (g * h) - f h) ∈ P) (z : ∀ φ ∈ P, (∀ g h, φ (g * h) = φ g + φ h) → φ = 0) (g : G) : f g = f 1 := by
  let σ (h : G) : End F (G → F) := ⟨⟨fun φ g => φ (g * h) - φ h, fun _ _ => funext fun _ => by simp only [Pi.add_apply]; ring⟩, fun _ _ => funext fun _ => by simp [mul_sub]⟩
  have m : ∀ g h, σ (g * h) = σ g * σ h := fun g h => LinearMap.ext fun φ => funext fun x => by simp [σ, mul_assoc]
  have : FiniteDimensional F (Submodule.span F (Set.range fun h => σ h f)) := Submodule.finiteDimensional_of_le (S₂ := W.map (σ 1)) (Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩
    exact ⟨_, hW h, funext fun x => by simp [σ]⟩))
  by_contra n
  obtain ⟨φ, a, b, c⟩ := exists_fixed_vector_of_unipotent₃ σ m (Submodule.span F (Set.range fun h => σ h f))
    (fun o => n (by simpa [σ, sub_eq_zero] using congrFun ((Submodule.eq_bot_iff _).1 o _ (Submodule.subset_span ⟨1, rfl⟩)) g))
    (fun h w o => (Submodule.span_le (p := Submodule.comap (σ h) (Submodule.span F (Set.range fun h => σ h f)))).2 (by rintro _ ⟨u, rfl⟩; exact Submodule.subset_span ⟨h * u, LinearMap.congr_fun (m h u) f⟩) o) fun h => ⟨k, fun w o => (Submodule.span_le (p := LinearMap.ker ((σ h - 1) ^ k))).2 (by
      rintro _ ⟨u, rfl⟩
      obtain ⟨T, rfl, t, t0⟩ := nl (u⁻¹ * h * u)
      have e : ∀ n i j, k ≤ i + j + n → ((σ h - 1) ^ n) (σ u (T i j)) = 0 := fun n => by
        induction n with
        | zero => exact fun i j o => by rw [t0 i j o, map_zero, map_zero]
        | succ n ih =>
          intro i j o
          have : (σ h - 1) (σ u (T i j)) = σ u (T (i + 1) j) + σ u (T i (j + 1)) + σ u (T (i + 1) (j + 1)) := funext fun x => by
            have a := t i j (x * u)
            have b := t i j u
            rw [show x * u * (u⁻¹ * h * u) = x * h * u by group] at a
            rw [show u * (u⁻¹ * h * u) = h * u by group] at b
            simp only [σ, LinearMap.sub_apply, End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.add_apply, a, b]
            ring
          rw [pow_succ, End.mul_apply, this, map_add, map_add, ih, ih, ih, add_zero, add_zero] <;> omega
      exact e k 0 0 (by omega)) o⟩
  exact b (z φ (Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact hP h) a) fun g h => eq_add_of_sub_eq (congrFun (c h) g))
end ProPGrothendieck.IR
