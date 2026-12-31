import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Nilpotence
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.SingleLevel


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.S
open ProPGrothendieck.IR
open Module LinearMap
open Function (Injective Surjective)
open scoped Classical

theorem s2_of_atEveryPrime (lf : LFAtEveryPrime) (dc : ClosedMatrixGroupDescendingChain) : S2AtEveryPrime := by
  intro p hp V _ _ _ _ h r τ x p2 h13 r0 cτ su dn rk G _ _ _ _ κ J J0 cκ kτ Y
  by_contra! sc
  have r2 : ∀ ψ ∈ DiscFiniteOrderPoints τ, 2 ≤ finrank ℂ_[p] (ContinuousTwistedCocycles ψ) := fun ψ m => by rw [rk ψ m]; split_ifs <;> omega
  choose! S S1 S2 S3 using fun ψ (m : ψ ∈ DiscFiniteOrderPoints τ) => s2_S cκ (r2 ψ m) (let ⟨n, q⟩ := m; continuous_of_continuousAt_one ψ (continuousAt_const.congr ((Filter.eventually_all.2 fun i => (((continuous_apply i).comp cτ).tendsto' 1 0 (congrFun (map_one τ) i)).eventually
    (Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 hp.out.pos) _))).mono fun y o => (q y fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (mem_closedBall_zero_iff.1 (o i)))).symm)))
  choose y hy using fun j => su (.ofAdd (Pi.single j 1))
  have k : ∀ g z, (τ (κ g z)).toAdd = (Matrix.of fun i j => (τ (κ g (y j))).toAdd i).mulVec (τ z).toAdd := fun g z => by
    generalize hM : Matrix.of _ = M
    let K := MonoidHom.eqLocus (τ.comp (κ g).toMonoidHom) (M.mulVecLin.toAddMonoidHom.toMultiplicative.comp τ)
    obtain ⟨w, m, e⟩ : τ z ∈ K.map τ := (DenseRange.piMap fun _ => PadicInt.denseRange_natCast).induction_on (p := (Multiplicative.ofAdd · ∈ K.map τ)) _
      ((isClosed_eq (cτ.comp (cκ.comp (.prodMk_right g))) (continuous_const.matrix_mulVec cτ)).isCompact.image cτ).isClosed fun a => by
        rw [pi_eq_sum_univ' (Pi.map _ a), ofAdd_sum]
        exact prod_mem fun j _ => by rw [Pi.map_apply, Nat.cast_smul_eq_nsmul, ofAdd_nsmul]; exact (K.map τ).pow_mem ⟨y j, show _ = M.mulVec (τ (y j)).toAdd by rw [hy, ← hM]; ext; simp; rfl, hy j⟩ _
    rw [← e, show τ (κ g z) = τ (κ g w) by simpa [mul_inv_eq_one] using kτ g (z * w⁻¹) (by simp [e])]; exact m
  obtain ⟨_, ⟨T, rfl⟩, mi⟩ := dc p h G ⟨⟨fun g => .of fun i j => (τ (κ g (y j))).toAdd i, by ext; simp [hy, Matrix.one_apply, Pi.single_apply]⟩, fun g g' => Matrix.ext fun i j => (congrArg (fun e : MulAut V => (τ (e (y j))).toAdd i) (map_mul κ g g')).trans (congrFun (k g _) i)⟩
    (.range fun T : {T : Finset (V →* ℂ_[p]) // ↑T ⊆ DiscFiniteOrderPoints τ} => ⨅ ψ : T.1, S ψ) (continuous_matrix fun i j => (continuous_apply i).comp (cτ.comp (cκ.comp (.prodMk_left _)))) ⟨_, ⟨∅, by simp⟩, rfl⟩
    (Set.forall_mem_range.2 fun T => by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun ψ => S1 _ (T.2 ψ.2))
  obtain ⟨g, c, co, s1, s2⟩ := Y T T.2
  have u1 := hasSingleRootOnClasses_of_isScalar cκ (r2 1 ⟨0, fun _ _ => rfl⟩) s1
  refine co (lf p V h r τ x p2 h13 r0 cτ su dn rk (κ g) c (cκ.comp (.prodMk_right g)) (kτ g) u1 fun ψ m => (eq_or_ne ψ 1).elim (fun o => ⟨1, one_ne_zero, _, o ▸ (pow_one (κ g)).symm ▸ u1⟩) fun o => ?_)
  obtain ⟨n, n0, s, t, e⟩ := mi _ ⟨⟨insert ψ T, by simp [Set.insert_subset_iff, m, T.2]⟩, rfl⟩ (le_iInf fun χ => iInf_le_of_le ⟨χ, Finset.mem_insert_of_mem χ.2⟩ le_rfl) g (Subgroup.mem_iInf.2 fun χ => (S2 _ (T.2 χ.2) g).2 (s2 _ χ.2))
  replace t : s ∈ S ψ := Subgroup.mem_iInf.1 t ⟨ψ, Finset.mem_insert_self ..⟩
  obtain ⟨ν, q⟩ : ∃ ν, g ^ n = ν * s := ⟨_, (inv_mul_cancel_right _ s).symm⟩
  have ν1 : τ ∘ κ ν = τ := funext ((κ s).surjective.forall.2 fun z => Multiplicative.toAdd.injective (by simpa [q] using (k (g ^ n) z).trans ((congrArg (Matrix.mulVec · _) e).trans (k s z).symm)))
  have ν2 : ν ∈ characterStabilizer₆ ψ κ := funext fun z => by
    have := m.choose_spec (κ ν z * z⁻¹) (by simp [show τ (κ ν z) = _ from congrFun ν1 z])
    rw [Function.comp_apply, ← inv_mul_cancel_right (κ ν z) z, map_mul, this, one_mul]
  obtain ⟨a, ha⟩ := sc ψ m o ν ν1
  have w : ∀ j : ℕ, (ν * s) ^ j * (ν ^ j)⁻¹ ∈ S ψ := fun j => j.rec (by simp) fun j i => by simpa [pow_succ', mul_assoc] using S3 ψ m ν ν2 _ (mul_mem t i)
  obtain ⟨b, hb⟩ := (S2 ψ m _).1 (mul_mem (w J) ((S2 ψ m _).2 ⟨a, pow_mem ν2 J, fun u (i : u ∈ characterStabilizer₆ ψ κ) => by
    rw [eq_trace_stabilizerCohomologyAction cκ (mul_mem (pow_mem ν2 J) i), s2_mu cκ (pow_mem ν2 J) i, eq_trace_stabilizerCohomologyAction cκ i, show stabilizerCohomologyAction cκ (pow_mem ν2 J) = a • 1 from LinearMap.ext fun v => v.inductionOn fun c => (Submodule.Quotient.eq _).2 (ha c c.2)]; simp⟩))
  rw [inv_mul_cancel_right, ← q, ← pow_mul] at hb
  exact ⟨_, mul_ne_zero n0 J0, b, map_pow κ g _ ▸ hasSingleRootOnClasses_of_isScalar cκ (r2 ψ m) hb⟩

theorem s2_holds_atEveryPrime : S2AtEveryPrime := s2_of_atEveryPrime single_level_statement_holds_atEveryPrime closedMatrixGroupDescendingChain_holds

end ProPGrothendieck.MonodromyTensorLemmas.S
