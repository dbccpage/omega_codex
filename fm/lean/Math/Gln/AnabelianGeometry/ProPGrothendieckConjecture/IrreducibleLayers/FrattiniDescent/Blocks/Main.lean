import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.SplittingOnBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GramDeterminant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.QuotientCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries Multiplicative Module Submodule
open scoped MvPowerSeries.WithPiTopology
theorem powerSeries_constantCoeff_map {R S : Type} [CommRing R] [CommRing S] (A : R →+* S) (f : PowerSeries R) : PowerSeries.constantCoeff (PowerSeries.map A f) = A (PowerSeries.constantCoeff f) := rfl
set_option maxHeartbeats 800000 in
theorem g3_of (_f2 : F2) (f3 : F3) (bk : LinkedBlocksStatement) (sh : AbelianQuotientLayerCocycles) (ni : TranslateGramDetNeZero) : G3 := by
  intro p _ Q _ _ _ _ _ _ g a₀ b₀ G hp pp sf inn hG E _ _ _ _ κ M O O' h x χ ck eG cr cr' le u hM ir n mem nt _ cl
  classical
  obtain ⟨h', x', χ', u'⟩ := universalStatement_holds p Q g a₀ b₀ G hp pp sf inn hG O' cr'.1
  refine (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g a₀ b₀ G hp pp sf inn hG O' h' x' χ' cr' u').2 ?_
  obtain ⟨f1, f2, c0, dn, ⟨l₀, hl₀⟩, a, -, ha⟩ := layer_action_mem_functionStabilizer p Q g a₀ b₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨f1', f2', -, dn', ⟨l, hl⟩, a', nN, ha'⟩ := layer_action_mem_functionStabilizer p Q g a₀ b₀ G hp pp sf inn hG O' h' x' χ' cr' u'
  obtain ⟨nU, iU, pw, I, _, _, ψ, z, ψ0, z0, ψ1, ψ2⟩ := exists_quotient_characters_on_generators cr.1 cr' mem x (dn _) l₀ hl₀
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a₀ b₀ G hp pp sf inn hG O' h' x' χ' cr' u'
  replace f3 := f3 p Q g a₀ b₀ G hp pp sf inn hG O h x χ cr u
  replace ni := ni p Q g a₀ b₀ G hp pp sf inn hG E κ M O O' h x χ ck eG cr cr' le u hM ir nt I ψ
  set P := SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)
  have : IsDomain P := NoZeroDivisors.to_isDomain _
  let K := FractionRing P
  let A := algebraMap P K
  have i0 := IsFractionRing.injective P K
  have : CharZero K := charZero_of_injective_ringHom (A.comp C).injective
  let j := Subgroup.inclusion le
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have nj : j.range.Normal := Subgroup.inclusion_range le ▸ nU
  let Γ := functionStabilizer a χ
  let N := (functionStabilizer a' χ').subgroupOf Γ
  have ej : ∀ g y, j (a' g y) = a g (j y) := fun g y => Subtype.ext (((ha' g).1 y).trans ((ha g).1 (j y)).symm)
  have cC : Continuous (C : ℂ_[p] → P) := WithPiTopology.continuous_C
  let χ0 : O →* P := (map (zC p)).toMonoidHom.comp χ
  have cχ0 : Continuous χ0 := (continuous_map_of_continuous_ringHom continuous_padicInt_to_padicComplex₃).comp u.2.2.1
  let φ : I → O →* P := fun i => (C : ℂ_[p] →+* P).toMonoidHom.comp (ψ i)
  have cφ : ∀ i, Continuous (φ i) := fun i => cC.comp (ψ1 i).2.1
  have pψ : ∀ i y, ψ i y ^ p ^ n = 1 := fun i y => DFunLike.congr_fun (ψ1 i).1 y
  choose ev cev hev using fun i => exists_translated_substitution (fun k => ψ i (x k)) (fun k => pψ i _) X fun _ => constantCoeff_X _
  choose e₂ ce₂ he₂ using fun i => exists_translated_substitution (J := Fin h ⊕ Fin h) (fun k => ψ i (x k)) (fun k => pψ i _) 0 fun _ => map_zero _
  have q1 : ∀ i, (ev i).toMonoidHom.comp χ = χ0 * φ i := fun i => dn _ _ _ ((cev i).comp u.2.2.1) (cχ0.mul (cφ i)) fun k => by simp [u.2.2.2, hev, χ0, φ, mul_comm]
  have q2 : ∀ i, (e₂ i).toMonoidHom.comp χ = φ i := fun i => dn _ _ _ ((ce₂ i).comp u.2.2.1) (cφ i) fun k => by simp [u.2.2.2, he₂, φ]
  have φ1 : ∀ i y, φ i (j y) = 1 := fun i y => (congrArg C ((ψ1 i).2.2.1 (show j y ∈ O'.subgroupOf O from y.2))).trans (map_one _)
  let θ := χ0.comp j
  have hθ : ∀ i y, (χ0 * φ i) (j y) = θ y := fun i y => by rw [MonoidHom.mul_apply, φ1, mul_one]; rfl
  let k0 : Fin h := ⟨0, zero_lt_two.trans_le u.2.1.1⟩
  let y0 : O' := ⟨_, pw (x (.inl k0))⟩
  have t0 : θ y0 = (1 + X (.inl k0)) ^ p ^ n := by
    rw [show θ y0 = χ0 (x (.inl k0) ^ p ^ n) from rfl, map_pow]; simp [χ0, u.2.2.2]
  have h0 : θ y0 ≠ 1 := fun w => by
    have := mul_geom_sum (1 + X (.inl k0) : P) (p ^ n)
    rw [← t0, w, sub_self, add_sub_cancel_left, mul_eq_zero] at this
    rcases this with w | w
    · simpa using congrArg (coeff (.single (.inl k0) 1)) w
    · simpa [(Fact.out : p.Prime).ne_zero] using congrArg constantCoeff w
  have h1 : ∀ i, A ((χ0 * φ i) (j y0)) ≠ 1 := fun i w => h0 (i0 (by rw [← hθ i, w, map_one]))
  have h1' : ∀ i, A.comp (ev i) (χ (j y0)) ≠ 1 := fun i => by have := h1 i; rwa [← q1] at this
  choose k₁ w₁ using fun i => exists_map_X_ne_zero_of_ne_one u f1 (h1' i)
  have tr := fun i => And.intro (show cocycleImageSpan (A.comp (ev i)) χ = cocycleImageSpan A (χ0 * φ i) from q1 i ▸ cocycleImageSpan_comp_eq (ι := A) u f1 f2 (cev i) (w₁ i).isUnit)
    (trace_eq_of_linearIndependent_cocycles u f1 f2 (w₁ i) (commutatorValues K j) fun f m => commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan m) nj (y := y0) (h1' i))
  obtain ⟨b, b1, li, b2, b3⟩ := exists_block_basis_commutatorValues (K := K) (ρ := 2 * h - 2) cj nj hθ (fun i k w => ψ0 (MonoidHom.ext fun y => C_injective (σ := Fin h ⊕ Fin h) ((Group.isUnit y).map χ0 |>.mul_left_cancel (DFunLike.congr_fun w y))))
    (fun i => (tr i).1 ▸ ⟨(tr i).2.1, (tr i).2.2.1⟩) fun c m => by
      obtain ⟨w, hw⟩ : IsUnit ((O'.subgroupOf O).index : P) := by simpa using (Ne.isUnit (Nat.cast_ne_zero.2 iU)).map (C : ℂ_[p] →+* P)
      obtain ⟨f, s, r, t⟩ := sh O P (O'.subgroupOf O) I χ0 φ w (cr'.1.preimage continuous_subtype_val) cχ0 hw iU (fun i y m => φ1 i ⟨y, m⟩)
        (fun y => ⟨fun m => by simpa [hw, φ] using congrArg (C : ℂ_[p] → P) ((ψ2 y).1 m), fun m => by simpa [φ] using congrArg (C : ℂ_[p] → P) ((ψ2 y).2 m)⟩) (fun y => c ⟨y, y.2⟩)
        (mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun v w => (mem_Zc_iff_continuous_cocycle.1 m).2 ⟨v, v.2⟩ ⟨w, w.2⟩⟩)
      exact ⟨f, s, r, fun y => t ⟨j y, y.2⟩⟩
  have aχ : ∀ i (g : Γ) y, (χ0 * φ i) (a g y) = (χ0 * φ i) y := fun i g y => q1 i ▸ congrArg (ev i) (g.2 y)
  have az : ∀ (g : Γ) q, b q ∘ a g ∈ cocycleImageSpan A (χ0 * φ q.2) := fun g q => comp_mem_cocycleImageSpan (a g).toMonoidHom (ha _).2.1 (aχ _ g) (b1 q)
  have pi := fun g => action_commutatorValues (R := K) (a' g) (ej g)
  let aN := a'.comp (Γ.subtype.comp N.subtype)
  have li' := fun i => li.comp (·, i) (Prod.mk_left_injective i)
  choose σ σ1 using fun i => exists_matrix_rep_of_right_action (li' i) (fun g => g3π K (aN g)) (fun f => by rw [map_one]; rfl) (fun g g' f => by rw [map_mul]; rfl) fun g c => (b2 i).le ⟨_, az g (c, i), (pi _ _).symm⟩
  have σ1' : ∀ (g : N) i c, g3π K (a' g.1.1) (commutatorValues K j (b (c, i))) = ∑ d, σ i g c d • commutatorValues K j (b (d, i)) := fun g i => σ1 i g
  have σ2 : span K (Set.range fun g i => σ i g) = ⊤ := by
    obtain ⟨k, t, k1, k2, k3⟩ := ni ev n ψ0 fun i => ⟨(ψ1 i).1, (ψ1 i).2.1, cev i, fun k => by simp [hev]⟩
    have : ∀ m, ∃ g : N, a g = k m := fun m => by
      obtain ⟨⟨_, ⟨c, hc, rfl⟩, s⟩, r⟩ := k1 m
      obtain ⟨c1, c2⟩ := (hM c).1 hc
      have w : a ⟨c, c1⟩ = k m := funext fun y => Subtype.ext (((ha _).1 y).trans (s y).symm)
      exact ⟨⟨⟨⟨c, c1⟩, (ha _).2.2.1.2 (w ▸ ⟨⟨_, ⟨c, c1, rfl⟩, s⟩, r⟩)⟩, (ha' _).2.2.2 c2⟩, w⟩
    choose γ w using this
    refine top_unique ((span_eq_top_of_gram_det_ne_zero (∑ i, Matrix.traceLinearMap _ K K ∘ₗ LinearMap.proj i) (by simp [finrank_pi_fintype, finrank_matrix, sq]) (fun m i => σ i (γ m)) fun v => k3 (i0 ?_)).ge.trans
      (span_mono (Set.range_comp_subset_range γ fun g i => σ i g)))
    rw [map_zero, ← v, RingHom.map_det]
    congr 1
    ext c d
    obtain ⟨J, δ, s⟩ := k2 c d
    have s' : IsSurfaceCohomologyMatrix x χ (a (γ c * γ d).1) J (t c d) δ := by rwa [← w, ← w, ← MulAut.coe_mul, ← map_mul] at s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.of_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Eq.symm ((congrArg Matrix.trace (map_mul (σ i) (γ c) (γ d)).symm).trans ((tr i).2.2.2 (a (γ c * γ d).1) J _ δ s' (γ c * γ d).1.2 _ (fun c => b (c, i)) _ (fun c => (tr i).1 ▸ ⟨b1 (c, i), az _ (c, i)⟩) (li' i) (by simp) fun f => ?_))
    exact (pi (γ c * γ d).1.1 (b (f, i))).symm.trans (σ1' (γ c * γ d) i f)
  let lP : _ → O' → P := fun m y => C (zC p (l m y).toAdd)
  have sp : ∀ v : O' → P, Continuous v → (∀ s t, v (s * t) = v s + v t) → A ∘ v = ∑ m, A (v (x' m)) • A ∘ lP m := fun v c w => funext fun y => by
    have : T2Space (Multiplicative P) := inferInstanceAs (T2Space P)
    have : v y = ∑ m, v (x' m) * lP m y := DFunLike.congr_fun (dn' (Multiplicative P) (.mk' (fun y => ofAdd (v y)) w)
      (.mk' (fun y => ofAdd (∑ m, v (x' m) * lP m y)) fun s t => by simp [lP, mul_add, Finset.prod_mul_distrib, -Fintype.sum_sum_type, -Fintype.prod_sum_type])
      c (show Continuous fun y => ∑ m, v (x' m) * lP m y from continuous_finsetSum _ fun m _ => continuous_const.mul (cC.comp (continuous_padicInt_to_padicComplex₃.comp (hl m).1))) fun k => congrArg ofAdd (by
        simp [lP, (hl _).2, apply_ite, -Fintype.sum_sum_type])) y
    simp [this, -Fintype.sum_sum_type]
  let W := fun i k => splitDirections P j (A.toMonoidHom.comp θ) (cocycleImageSpan A (χ0 * φ i)) (span K ((fun q => commutatorValues K j (b q)) '' {q | q.2 ≠ k})) ((fun g => g3π K (a'.comp Γ.subtype g)) '' N)
  obtain ⟨d, hd⟩ := exists_int_combination_not_mem_submodules (fun q : {q : I × I // ∃ m, A ∘ lP m ∉ W q.1 q.2} => W q.1.1 q.1.2) _ fun q => q.2
  obtain ⟨e, ce, he⟩ := exists_deformed_substitution (fun m => χ (j (x' m))) (fun _ => c0 _) d
  have cθ : Continuous θ := cχ0.comp cj
  have c1 : Continuous (PowerSeries.constantCoeff.comp e) := (ce 0).congr fun f => PowerSeries.coeff_zero_eq_constantCoeff_apply _
  have q3 : (PowerSeries.constantCoeff.comp e).toMonoidHom.comp χ' = θ := dn' _ _ _ (c1.comp u'.2.2.1) cθ fun m => (congrArg PowerSeries.constantCoeff ((congrArg e (u'.2.2.2 m)).trans (he m))).trans (by simp [θ, χ0])
  have q4 : ∀ y, PowerSeries.constantCoeff (e (χ' y)) = θ y := DFunLike.congr_fun q3
  have h2 : A (PowerSeries.constantCoeff (e (χ' y0))) ≠ 1 := by rw [q4, ← hθ 1]; exact h1 1
  have q5 : cocycleImageSpan (PowerSeries.constantCoeff.comp ((PowerSeries.map A).comp e)) χ' = cocycleImageSpan A θ := by
    obtain ⟨k, w⟩ := exists_map_X_ne_zero_of_ne_one u' f1' (e := A.comp (PowerSeries.constantCoeff.comp e)) h2
    rw [← q3, ← cocycleImageSpan_comp_eq (ι := A) u' f1' f2' c1 w.isUnit]
    exact congrArg (cocycleImageSpan · χ') (RingHom.ext fun f => powerSeries_constantCoeff_map A (e f))
  let v : O' → P := fun y => PowerSeries.coeff 1 (e (χ' y)) * θ y⁻¹
  have iv : ∀ y, θ y * θ y⁻¹ = 1 := fun y => by rw [← map_mul, mul_inv_cancel, map_one]
  have cv : Continuous v := ((ce 1).comp u'.2.2.1).mul (cθ.comp continuous_inv)
  have v1 : ∀ y, PowerSeries.coeff 1 (e (χ' y)) = v y * θ y := fun y => by rw [mul_assoc, mul_comm _ (θ y), iv, mul_one]
  have hv : ∀ s t, v (s * t) = v s + v t := fun s t => ((Group.isUnit (s * t)).map θ).mul_right_cancel (by rw [← v1, map_mul, map_mul, powerSeries_coeff_one_mul₃, v1, v1, q4, q4, map_mul]; ring)
  have v2 : ∀ m, v (x' m) = d m := fun m => ((Group.isUnit (x' m)).map θ).mul_right_cancel (by rw [← v1, u'.2.2.2, he]; simp [θ, χ0, mul_comm, PowerSeries.coeff_one, -zsmul_eq_mul])
  obtain ⟨k, t, k1, k2⟩ := gram_det_ne_zero_of_linked_blocks u' f1' f2' bk aN (fun g => (ha' _).2.1) (fun g => g.2) (fun g => (jm _ ((ha' _).2.2.1.1 g.2)).1) ((PowerSeries.map A).comp e) ((powerSeries_constantCoeff_map A _).trans_ne h2) (fun q => b q ∘ j)
    (fun q => q5.ge (comp_mem_cocycleImageSpan j cj (hθ _) (b1 q))) li (by rw [q5]; exact b3) (fun g i => σ i g) σ1' σ2 (reflTransGen_of_closure_eq_top z0 cl fun r m r1 i s hs => by
      by_contra! w
      have w1 : A ∘ v ∈ W i (r * i) := mem_splitDirections_of_basis nj hθ h0 b1 li b2 cθ cv hv i (fun c y => PowerSeries.coeff 1 (s c y)) (fun c => ⟨(coeff_zero_one_mem_continuousWithDenominator ce (hs c).1).2, fun y y' => by
        have := congrArg (PowerSeries.coeff 1) (twisted_cocycle_of_mem_cocycleImageSpan (hs c).1 y y')
        rw [map_add, powerSeries_coeff_one_mul₃, show PowerSeries.constantCoeff (s c y') = _ from congrFun (hs c).2 y', ← add_assoc] at this
        simpa [powerSeries_constantCoeff_map, q4, v1] using this⟩) (by
          rintro _ ⟨g, o, rfl⟩
          exact ⟨_, fun c => ⟨σ1' ⟨g, o⟩ i c, w ⟨g, o⟩ c⟩⟩)
      have w2 : ∀ m, A ∘ lP m ∈ W i (r * i) := by
        by_contra! o
        refine hd ⟨(i, r * i), o⟩ ?_
        have v3 : ∀ m, A (v (x' m)) = d m := fun m => (congrArg A (v2 m)).trans (map_intCast A _)
        simpa only [sp v cv hv, v3, Int.cast_smul_eq_zsmul] using w1
      have : Module.Finite P (ContinuousTwistedCocycles (χ0 * φ i)) := q1 i ▸ finite_continuousTwistedCocycles₂ f1 (cev i)
      have : Module.Finite P (ContinuousTwistedCocycles (φ r)) := q2 r ▸ finite_continuousTwistedCocycles₂ f1 (ce₂ r)
      have il : φ r * (χ0 * φ i) = χ0 * φ (r * i) := MonoidHom.ext fun y => by simp [φ, mul_left_comm]
      refine m (ψ i) (χ0 * φ i) (φ r) (cχ0.mul (cφ i)) (cφ r) (ψ1 i).1 (fun k => ⟨by simp [χ0, φ, u.2.2.2, mul_comm], congrArg C ((ψ1 r).2.2.2 k)⟩)
        (hasInvariantCupProductPrimitives_of_basis cj nj hθ h0 b1 li b2 N (a.comp Γ.subtype) (a'.comp Γ.subtype) (fun g => ej g) (fun g => (ha _).2.1) (fun g => (ha' _).2.1) b3 (fun o => r1 (by simpa using o)) (cχ0.mul (cφ i)) (cφ r) (φ1 r) il aχ
          (fun g y => q2 r ▸ congrArg (e₂ r) (g.2 y)) (fun g i => σ i g) σ1' σ2 (fun v' m' c m => ?_) (fun v' m' => ?_) ?_)
      · obtain ⟨w, hw⟩ := obstruction_killed_by_denominator u.2.1.2.1 _ _ (mem_Zc_iff_continuous_cocycle.1 m).2 (mem_Zc_iff_continuous_cocycle.1 m').2 k0
        obtain ⟨e', ce', he'⟩ := exists_translated_substitution (I := (Fin h ⊕ Fin h) × Bool) (fun k => ψ (bif k.2 then i else r) (x k.1)) (fun k => pψ _ _) (fun k => bif k.2 then X k.1 else 0) (by rintro ⟨k, _ | _⟩ <;> simp)
        have o1 : ∀ y, ev i (χ y) = (χ0 * φ i) y := DFunLike.congr_fun (q1 i)
        have o2 : ∀ y, e₂ r (χ y) = φ r y := DFunLike.congr_fun (q2 r)
        obtain ⟨B, B1, B2, -⟩ := (f3 P e' (ev i) (e₂ r) _ c w ce' (cev i) (ce₂ r) (fun k => ⟨(he' _).trans (hev i k).symm, (he' _).trans (he₂ r k).symm⟩) (q1 i ▸ m)
          (smul_mem _ (φ r (x (.inl k0)) * (χ0 * φ i) (x (.inl k0)) - 1) (show v' ∈ ContinuousTwistedCocycles ((e₂ r).toMonoidHom.comp χ) from q2 r ▸ m'))).2 fun M o => hw M fun k => by rw [o, ← u.2.2.2, o1, o2]; rfl
        refine ⟨φ r (x (.inl k0)) * (χ0 * φ i) (x (.inl k0)) - 1, fun o => h0 ?_, B, B1, fun s t => by rw [B2, o1, o2]; rfl⟩
        rw [← hθ (r * i), ← il, show j y0 = x (.inl k0) ^ p ^ n from rfl, map_pow, MonoidHom.mul_apply, sub_eq_zero.1 o, one_pow]
      · rw [Function.comp_assoc, sp _ ((mem_Zc_iff_continuous_cocycle.1 m').1.comp cj) fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 m').2, φ1]]
        exact sum_mem fun m _ => smul_mem _ _ (w2 m)
      · rintro k ⟨⟨_, ⟨c, c1, rfl⟩, s⟩, o⟩
        have w : a ⟨c, c1⟩ = k := funext fun y => Subtype.ext (((ha _).1 y).trans (s y).symm)
        exact ⟨⟨⟨c, c1⟩, (ha _).2.2.1.2 (w ▸ ⟨⟨_, ⟨c, c1, rfl⟩, s⟩, o⟩)⟩, w.symm⟩)
  exact ⟨fun i => aN (k i), t, fun i => (ha' _).2.2.1.1 (k i).2, k1, k2⟩
end ProPGrothendieck.IR
