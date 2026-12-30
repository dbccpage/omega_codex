import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.TwoSidedComposition

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingCoefficientChoice

open Module Polynomial AnticommutingRightComposition AnticommutingRationalToPadic AnticommutingWordEvaluation AnticommutingTwoSidedComposition

variable {l : ℕ} [Fact l.Prime] (p : ℤ[X]) [hpl : Fact (Irreducible (p.map (Int.castRingHom ℚ_[l])))]
  {X Y : Type} [AddCommGroup X] [Module ℚ_[l] X] [AddCommGroup Y] [Module ℚ_[l] Y]
  (κl : AdjoinRoot (p.map (Int.castRingHom ℚ_[l])) →+* Module.End ℚ_[l] X)
  (hκ : ∀ (c : ℚ_[l]) w y, c • κl w y = κl (algebraMap ℚ_[l] _ c * w) y)
  (e0 : X) (hIu : ∀ c c', κl c e0 = κl c' e0 → c = c')
  {d : ℕ} (Φ : Fin d → Y →ₗ[ℚ_[l]] X) (hB : ∀ j, (∀ q, Φ q j = 0) → j = 0)
  (A : Module.End ℚ_[l] Y) (hΦA : ∀ q j, Φ q (A j) = κl (AdjoinRoot.root _) (Φ q j))
  (L' : AddSubgroup Y) (hId' : PreservesLinearIndependence l L') (hSaA : ∀ j, IsInSaturation L' j → IsInSaturation L' (A j))

include hκ hIu hB hΦA hId' hSaA in
theorem dep {n : ℕ} (u : Fin n → Y) (h : Fin n → Fin d → AdjoinRoot (p.map (Int.castRingHom ℚ_[l])))
    (hSa : ∀ t, IsInSaturation L' (u t)) (hu : ∀ t q, Φ q (u t) = κl (h t q) e0)
    (hFr : ∀ μ : Fin n → AdjoinRoot (p.map (Int.castRingHom ℚ)), ∑ t, ιr l p (μ t) • h t = 0 → ∀ t, μ t = 0) :
    LinearIndependent (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) h := by
  have hirr := hpl.out
  have hirrQ := irr_rat p hirr
  let pbl := AdjoinRoot.powerBasis hirr.ne_zero
  have hpbl : ∀ r : Fin pbl.dim, pbl.basis r = AdjoinRoot.root (p.map (Int.castRingHom ℚ_[l])) ^ (r : ℕ) :=
    fun r => by rw [pbl.basis_eq_pow]; rfl
  have hdl : pbl.dim = p.natDegree := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have hdr : (p.map (Int.castRingHom ℚ)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) p
  have hApow : ∀ (r : ℕ) j, IsInSaturation L' j → IsInSaturation L' ((A ^ r) j) := by
    intro r
    induction r with
    | zero => intro j hj; simpa using hj
    | succ r ih => intro j hj; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hSaA j hj)
  have hΦpow : ∀ q (r : ℕ) j, Φ q ((A ^ r) j) = κl (AdjoinRoot.root _ ^ r) (Φ q j) := by
    intro q r
    induction r with
    | zero => intro j; simp
    | succ r ih => intro j; rw [pow_succ, Module.End.mul_apply, ih, hΦA, pow_succ, map_mul, Module.End.mul_apply]
  have hcomp : ∀ (c : Fin n × Fin pbl.dim → ℚ_[l]) (q : Fin d),
      Φ q (∑ tr, c tr • (A ^ (tr.2 : ℕ)) (u tr.1)) =
        κl (∑ tr, algebraMap ℚ_[l] _ (c tr) * AdjoinRoot.root _ ^ (tr.2 : ℕ) * h tr.1 q) e0 := by
    intro c q
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun tr _ => ?_
    rw [map_smul, hΦpow, hu, ← Module.End.mul_apply, ← map_mul, hκ, mul_assoc]
  have hx : LinearIndependent ℚ_[l] (fun tr : Fin n × Fin pbl.dim => (A ^ (tr.2 : ℕ)) (u tr.1)) := by
    refine id_sa L' hId' _ (fun tr : Fin n × Fin pbl.dim => hApow (tr.2 : ℕ) (u tr.1) (hSa tr.1)) ?_
    intro z hz
    have hz' : ∑ tr, ((z tr : ℤ) : ℚ_[l]) • (A ^ (tr.2 : ℕ)) (u tr.1) = 0 := by
      simpa [Int.cast_smul_eq_zsmul] using hz
    have hq : ∀ q, ∑ tr, algebraMap ℚ_[l] (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) ((z tr : ℤ) : ℚ_[l]) *
        AdjoinRoot.root _ ^ (tr.2 : ℕ) * h tr.1 q = 0 := by
      intro q
      apply hIu
      rw [← hcomp _ q, hz', map_zero, map_zero, LinearMap.zero_apply]
    let μ : Fin n → AdjoinRoot (p.map (Int.castRingHom ℚ)) :=
      fun t => ∑ r : Fin pbl.dim, ((z (t, r) : ℤ) : AdjoinRoot (p.map (Int.castRingHom ℚ))) *
        AdjoinRoot.root _ ^ (r : ℕ)
    have hμ : ∑ t, ιr l p (μ t) • h t = 0 := by
      funext q
      have h1 := hq q
      rw [Fintype.sum_prod_type] at h1
      rw [Finset.sum_apply, Pi.zero_apply, ← h1]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [μ, map_sum, map_mul, map_intCast, map_pow, ιr_root, Finset.sum_mul]
    have hμ0 := hFr μ hμ
    intro tr
    obtain ⟨t, r⟩ := tr
    have h1 := pow_indep (p.map (Int.castRingHom ℚ)) hirrQ.ne_zero pbl.dim (by rw [hdl, hdr])
      (fun r => ((z (t, r) : ℤ) : ℚ)) (by
        rw [← hμ0 t]
        simp only [μ]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Algebra.smul_def]
        simp) r
    exact_mod_cast h1
  rw [Fintype.linearIndependent_iff]
  intro lam hlam t0
  let lc : Fin n × Fin pbl.dim → ℚ_[l] := fun tr => pbl.basis.repr (lam tr.1) tr.2
  have hlt : ∀ t, lam t = ∑ r : Fin pbl.dim, algebraMap ℚ_[l] _ (lc (t, r)) * AdjoinRoot.root _ ^ (r : ℕ) := by
    intro t
    conv_lhs => rw [← pbl.basis.sum_repr (lam t)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hpbl, Algebra.smul_def]
  have hz : ∑ tr, lc tr • (A ^ (tr.2 : ℕ)) (u tr.1) = 0 := by
    apply hB
    intro q
    rw [hcomp lc q]
    have h2 : ∑ tr, algebraMap ℚ_[l] _ (lc tr) * AdjoinRoot.root _ ^ (tr.2 : ℕ) * h tr.1 q = 0 := by
      have h3 := congrFun hlam q
      rw [Finset.sum_apply, Pi.zero_apply] at h3
      rw [← h3, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, hlt t, Finset.sum_mul]
    rw [h2, map_zero, LinearMap.zero_apply]
  have hl0 := (Fintype.linearIndependent_iff.mp hx) lc hz
  rw [hlt t0]
  exact Finset.sum_eq_zero fun r _ => by rw [hl0 (t0, r), map_zero, zero_mul]

include hκ hIu hB hΦA hId' hSaA in
theorem choose_c (U1 : Y → Prop) (Hf : Y → Fin d → AdjoinRoot (p.map (Int.castRingHom ℚ_[l])))
    (hU1 : ∀ v, U1 v → IsInSaturation L' v ∧ ∀ q, Φ q v = κl (Hf v q) e0) (v0 : Y) (hv0 : U1 v0) (hv0ne : v0 ≠ 0) :
    ∃ cF : Fin d → AdjoinRoot (p.map (Int.castRingHom ℚ_[l])),
      (∀ v, U1 v → ∃ ν : AdjoinRoot (p.map (Int.castRingHom ℚ)), ∑ q, Hf v q * cF q = ιr l p ν) ∧
      ∃ v, U1 v ∧ ∑ q, Hf v q * cF q = 1 := by
  classical
  have _ : Fact (Irreducible (p.map (Int.castRingHom ℚ))) := ⟨irr_rat p hpl.out⟩
  let Good : ℕ → Prop := fun n => ∃ u : Fin n → Y, (∀ t, U1 (u t)) ∧
    (∀ μ : Fin n → AdjoinRoot (p.map (Int.castRingHom ℚ)), ∑ t, ιr l p (μ t) • Hf (u t) = 0 → ∀ t, μ t = 0)
  have hdep : ∀ n (u : Fin n → Y), (∀ t, U1 (u t)) →
      (∀ μ : Fin n → AdjoinRoot (p.map (Int.castRingHom ℚ)), ∑ t, ιr l p (μ t) • Hf (u t) = 0 → ∀ t, μ t = 0) →
      LinearIndependent (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) (fun t => Hf (u t)) :=
    fun n u hu hFr => dep p κl hκ e0 hIu Φ hB A hΦA L' hId' hSaA u (fun t => Hf (u t))
      (fun t => (hU1 _ (hu t)).1) (fun t q => (hU1 _ (hu t)).2 q) hFr
  have hbound : ∀ n, Good n → n ≤ d := by
    rintro n ⟨u, hu, hFr⟩
    have := (hdep n u hu hFr).fintype_card_le_finrank
    simpa using this
  have hIsAdmissibleAlteration : Good 0 := ⟨Fin.elim0, fun t => t.elim0, fun μ _ t => t.elim0⟩
  set n0 := Nat.findGreatest Good d with hn0
  have hGn0 : Good n0 := Nat.findGreatest_spec (P := Good) (Nat.zero_le d) hIsAdmissibleAlteration
  have hnot : ¬ Good (n0 + 1) := by
    intro h
    have hle := hbound _ h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self n0) hle h
  obtain ⟨u, hu, hFr⟩ := hGn0
  have hrat : ∀ v, U1 v → ∃ ν : Fin n0 → AdjoinRoot (p.map (Int.castRingHom ℚ)),
      Hf v = ∑ t, ιr l p (ν t) • Hf (u t) := by
    intro v hv
    have hfam : ∀ t, U1 (Fin.snoc (α := fun _ => Y) u v t) := by
      intro t
      refine Fin.lastCases ?_ (fun i => ?_) t
      · simpa using hv
      · simpa using hu i
    have : ¬ ∀ μ : Fin (n0 + 1) → AdjoinRoot (p.map (Int.castRingHom ℚ)),
        ∑ t, ιr l p (μ t) • Hf (Fin.snoc (α := fun _ => Y) u v t) = 0 → ∀ t, μ t = 0 := fun h => hnot ⟨_, hfam, h⟩
    push Not at this
    obtain ⟨μ, hμ, t1, ht1⟩ := this
    rw [Fin.sum_univ_castSucc] at hμ
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hμ
    have hlast : μ (Fin.last n0) ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_smul, add_zero] at hμ
      have h2 := hFr (fun t => μ (Fin.castSucc t)) hμ
      apply ht1
      exact Fin.lastCases h0 (fun i => h2 i) t1
    refine ⟨fun t => -(μ (Fin.castSucc t)) / μ (Fin.last n0), ?_⟩
    have hl' : ιr l p (μ (Fin.last n0)) ≠ 0 := (_root_.map_ne_zero _).mpr hlast
    have e2 : ιr l p (μ (Fin.last n0)) • Hf v = -∑ t, ιr l p (μ (Fin.castSucc t)) • Hf (u t) :=
      eq_neg_of_add_eq_zero_right hμ
    have e3 : Hf v = (ιr l p (μ (Fin.last n0)))⁻¹ • (-∑ t, ιr l p (μ (Fin.castSucc t)) • Hf (u t)) := by
      rw [← e2, smul_smul, inv_mul_cancel₀ hl', one_smul]
    rw [e3, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul, ← neg_smul, map_div₀, map_neg]
    congr 1
    field_simp
  have hn0 : 0 < n0 := by
    rcases Nat.eq_zero_or_pos n0 with h0 | h0
    · exfalso
      obtain ⟨ν, hν⟩ := hrat v0 hv0
      apply hv0ne
      apply hB
      intro q
      rw [(hU1 v0 hv0).2 q]
      have : Hf v0 = 0 := by
        haveI : IsEmpty (Fin n0) := by rw [h0]; infer_instance
        rw [hν]; exact Fintype.sum_empty _
      rw [this, Pi.zero_apply, map_zero, LinearMap.zero_apply]
    · exact h0
  have hω := hdep n0 u hu hFr
  let t0 : Fin n0 := ⟨0, hn0⟩
  let B := Basis.span hω
  obtain ⟨Gf, hGf⟩ := LinearMap.exists_extend (B.coord t0)
  have hGω : ∀ t, Gf (Hf (u t)) = if t = t0 then 1 else 0 := by
    intro t
    have e1 : Gf (Hf (u t)) = (Gf.comp (Submodule.span _ (Set.range fun t => Hf (u t))).subtype) (B t) := by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply]
    rw [e1, hGf, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  let cF : Fin d → AdjoinRoot (p.map (Int.castRingHom ℚ_[l])) := fun q => Gf (Pi.single q 1)
  have hGsum : ∀ x : Fin d → AdjoinRoot (p.map (Int.castRingHom ℚ_[l])), Gf x = ∑ q, x q * cF q := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e1 : Pi.single q (x q) = x q • (Pi.single q 1 : Fin d → AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) := by
      ext j; by_cases h : j = q <;> simp [Pi.single_apply, h]
    rw [e1, map_smul, smul_eq_mul]
  refine ⟨cF, fun v hv => ?_, u t0, hu t0, ?_⟩
  · obtain ⟨ν, hν⟩ := hrat v hv
    refine ⟨ν t0, ?_⟩
    rw [← hGsum, hν, map_sum]
    simp only [map_smul, hGω, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  · rw [← hGsum, hGω]
    simp

end AnticommutingCoefficientChoice
end PadicSections.G.LocalCurveModels
