import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.LocalExpansion.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A A₂ U : CurveWithCusps X} {e e₁ e₂ : X.Au → ℤ_[p]}
theorem hz_of_zo {η : ℕ → Qb p} {d : SheetWithZero 2 X} (hη : IsCompatibleRootsOfUnity₃ 2 η) (z : IsSimpleZeroOffCusps A e d) : A.IsPadicClass p e := (z.1 η hη).2.2.1.2.2.1
theorem hz_apply_pow (h : A.IsPadicClass p e) {s} (m : s ∈ A.J) (k : ℕ) : e (s ^ k) = k * e s := by
  induction k with
  | zero =>
    have := h.1 1 A.J.one_mem 1 A.J.one_mem
    rw [mul_one, left_eq_add] at this
    rw [pow_zero, this, Nat.cast_zero, zero_mul]
  | succ k ih => rw [pow_succ, h.1 _ (pow_mem m k) _ m, ih]; push_cast; ring
theorem residue_ne_zero_on_covering (p2 : p ≠ 2) (l : A.IsCoveringWithSameCusps A₂) (h : A.IsPadicClass p e) {j : ℕ} (i : Set.indicator A₂.J e = p ^ j • e₂) {V} (n : ¬ A.Z0 V e) : ¬ A₂.Z0 V e₂ := fun o => n fun s m f => by
  obtain ⟨k, k0, -, a⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (relIndex_ne_zero_of_Op p2 l.1) m
  have t := congrFun i (s ^ k)
  rw [Set.indicator_of_mem (show s ^ k ∈ (A₂.J : Set X.Au) from a.1), Pi.smul_apply, o _ a.1 (pow_mem (show s ∈ MulAction.stabilizer _ V from f) k), smul_zero, hz_apply_pow h m] at t
  exact (mul_eq_zero.1 t).resolve_left (Nat.cast_ne_zero.2 k0.ne')
theorem level_iff_dvd_primitive_part {j m : ℕ} (jm : j ≤ m) (i : Set.indicator A₂.J e = p ^ j • e₂) (l : U.J ≤ A₂.J) (mU : ∀ u, u ∈ U.J ↔ u ∈ A₂.J ∧ (p : ℤ_[p]) ^ m ∣ e u) (iU : Set.indicator U.J e = p ^ m • e₁) :
    (∀ u, u ∈ U.J ↔ u ∈ A₂.J ∧ (p : ℤ_[p]) ^ (m - j) ∣ e₂ u) ∧ Set.indicator U.J e₂ = p ^ (m - j) • e₁ := by
  have p0 : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have pm : (p : ℤ_[p]) ^ m = p ^ j * p ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' jm]
  have a : ∀ u ∈ A₂.J, e u = p ^ j * e₂ u := fun u h => by
    have := congrFun i u
    rwa [Set.indicator_of_mem (show u ∈ (A₂.J : Set X.Au) from h), Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at this
  refine ⟨fun u => (mU u).trans (and_congr_right fun h => by rw [a u h, pm, mul_dvd_mul_iff_left p0]), funext fun u => ?_⟩
  have b := congrFun iU u
  rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at b ⊢
  by_cases h : u ∈ U.J
  · rw [Set.indicator_of_mem (show u ∈ (U.J : Set X.Au) from h)] at b ⊢
    rw [a u (l h), pm, mul_assoc] at b
    exact mul_left_cancel₀ p0 b
  · rw [Set.indicator_of_notMem (show u ∉ (U.J : Set X.Au) from h)] at b ⊢
    rw [(mul_eq_zero.1 b.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)), mul_zero]
theorem exists_common_covering (p2 : p ≠ 2) {r : ℕ} (B : Fin r → CurveWithCusps X) (h : ∀ i, A.IsCoveringWithSameCusps (B i)) (k : ∀ i, K.ProPQuotientKernel₂ A ≤ (B i).J) : ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ K.ProPQuotientKernel₂ A ≤ A₁.J ∧ ∀ i, (B i).IsCoveringWithSameCusps A₁ := by
  induction r with
  | zero => exact ⟨A, curveWithCusps_le_refl A, sInf_le ⟨(curveWithCusps_le_refl A).1, by rw [Subgroup.subgroupOf_self]; infer_instance, 0, by simp⟩, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨A₁, a1, a2, a3⟩ := ih (fun i => B i.castSucc) (fun i => h _) fun i => k _
    obtain ⟨A₂, l, e⟩ := exists_level_group_eq_of_op p2 (op_inf_group_of_le a1 (h (Fin.last r)).1)
    have a := K.k_tr a1 l
    exact ⟨A₂, a, e ▸ le_inf (k _) a2, Fin.lastCases (K.k_le (h _) a (e ▸ inf_le_left)) fun i => K.k_tr (a3 i) l⟩
theorem zeroValuesNotAffine_of_singleZeroCase (gz : FirstTailReductionStatement) (nz : SingleZeroCase) (rv : SecondTailReductionStatement) : ZeroValuesNotAffineHolds := by
  intro p hp X p2 A η e r d hη hy cc zf n0
  choose B₁ B b1 b2 b3 b4 using fun i => gz p X p2 A e (d i) cc (zf i).1
  obtain ⟨A₁, a1, a2, a3⟩ := exists_common_covering p2 B₁ b1 b2
  refine ⟨A₁, a1, a2, fun A₂ l₂ => ?_⟩
  have l : A.IsCoveringWithSameCusps A₂ := K.k_tr a1 l₂
  obtain rfl | r0 := eq_or_ne r 0
  · refine Eventually.of_forall fun m U e₁ lU _ hz i => ?_
    obtain ⟨d₃, z₃, -⟩ := (localExpansionLemma_holds p X p2 A e 0 d U zf (K.k_tr l lU)).2 m e₁ hz i
    exact rv p X p2 U η e₁ _ d₃ hη z₃ fun i => (Fin.cast (zero_mul _) i).elim0
  have L := localExpansionLemma_holds p X p2 A e r d A₂ zf l
  obtain ⟨j, e₂, h₂, s₂, i₂⟩ := L.1 r0
  obtain ⟨d₂, z₂, y₂⟩ := L.2 j e₂ h₂ i₂
  choose c hc using y₂
  have he : A.IsPadicClass p e := hz_of_zo hη (zf ⟨0, r0.bot_lt⟩).1
  have N := fun i => nz p X p2 A₂ e₂ (d₂ i) (B (c i)) (Hy_of_Le l hy) (z₂ i).1 s₂ (fun V v => residue_ne_zero_on_covering p2 l he i₂ (n0 V (l.2 ▸ v))) (b3 (c i))
    (b4 (c i) A₂ e₂ (d₂ i) (K.k_tr (a3 (c i)) l₂) (z₂ i).1 (hc i))
  filter_upwards [(tendsto_sub_atTop_nat j).eventually (eventually_all.2 N), eventually_ge_atTop j] with m hm jm U e₁ lU mU hz iU
  obtain ⟨q1, q2⟩ := level_iff_dvd_primitive_part jm i₂ lU.1.1 mU iU
  obtain ⟨d₃, z₃, y₃⟩ := (localExpansionLemma_holds p X p2 A₂ e₂ _ d₂ U z₂ lU).2 (m - j) e₁ hz q2
  have R := rv p X p2 U η e₁ _ d₃ hη z₃ fun i N sN => (y₃ i).elim fun i' y => hm i' U e₁ (d₃ i) N lU q1 q2 (z₃ i).1 y sN
  rwa [mul_assoc, mul_comm (A₂.J.relIndex A.J), Subgroup.relIndex_mul_relIndex _ _ _ lU.1.1 l.1.1] at R
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
