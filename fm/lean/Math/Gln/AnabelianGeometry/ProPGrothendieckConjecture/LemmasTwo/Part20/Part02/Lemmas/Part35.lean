import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Values
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.LocalLemma

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {g g' : X.Au}
theorem normalizes_mul (h : A.NormalisesGroupAndCusps g) (h' : A.NormalisesGroupAndCusps g') : A.NormalisesGroupAndCusps (g * g') :=
  ⟨fun s => by rw [show g * g' * s * (g * g')⁻¹ = g * (g' * s * g'⁻¹) * g⁻¹ by group]; exact (h.1 _).trans (h'.1 s),
    fun V => by rw [mul_smul]; exact (h.2 _).trans (h'.2 V)⟩

theorem aux_condition_zero_class_mul (h : IsInertiaFixingClasses A e (0 : X.Au → ℤ_[2]) g) (h' : IsInertiaFixingClasses A e (0 : X.Au → ℤ_[2]) g') : IsInertiaFixingClasses A e (0 : X.Au → ℤ_[2]) (g * g') :=
  ⟨normalizes_mul h.1 h'.1, by rw [map_mul]; exact mul_mem h.2.1 h'.2.1, fun m => by rw [map_mul, AlgEquiv.mul_apply, h'.2.2.1, h.2.2.1],
    by rw [cj_mul₂, h'.2.2.2.1, h.2.2.2.1], map_zero _⟩

theorem tw_i1 : IsInertiaFixingClasses A e (0 : X.Au → ℤ_[2]) 1 :=
  ⟨⟨fun s => by simp, fun V => by simp⟩, by simp [one_mem], fun m => by simp, funext fun s => by simp [cj], map_zero _⟩

theorem tw_k1 {r : ℕ} [Fact r.Prime] {ζ : ℕ → Qb p} {x : ℂ_[p]} (h : x ≠ 0) : HasKummerExponent ζ (X.res 1) x (0 : ℤ_[r]) := ⟨h, fun m y _ => by rw [map_one, show (1 : padicAbsGaloisGroup p) • y = y from instMulSemiringActionAbsGaloisPadicComplex.one_smul y]; simp⟩

theorem tw_one (p2 : p ≠ 2) {η : ℕ → Qb p} (zη : IsCompatibleRootsOfUnity₃ 2 η) {d : SheetWithZero 2 X} (zo : IsSimpleZeroOffCusps A e d) (gi : AutomorphismAuxCondition A g) {x : ℤ_[p]} (v : HasValuesAtZero A η e 0 d g x 0) :
    ∃ n ≠ 0, ∀ k : ℕ, n ∣ k → ∀ᶠ m in atTop, ∀ χ : X.Au → ZMod (p ^ m * p), (∀ s ∈ A.J, ∀ a : ℤ, χ s = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ e s - a) →
      ∃ v : SheetVertexData X, IsArtinSchreierVertex A v χ ∧ v.P ⊆ d.P ∧ ∀ u ∈ A.J, e u = k * x → v.ShiftsReductionBy (u⁻¹ * g ^ k) 0 := by
  have ok := zo.1 η zη
  have hz : A.IsPadicClass p e := ok.2.2.1.2.2.1
  have iw : IsInertiaFixingClasses A e (0 : X.Au → ℤ_[2]) g := ⟨gi.1, gi.2.1, gi.2.2.1, gi.2.2.2 e hz, map_zero _⟩
  have iwk : ∀ k, IsInertiaFixingClasses A e (0 : X.Au → ℤ_[2]) (g ^ k) := fun k => by
    induction k with
    | zero => simpa using tw_i1
    | succ k ih => rw [pow_succ]; exact aux_condition_zero_class_mul ih iw
  have vh := (kummer_vertex_values_of_lemma levelsRanksParameters_holds p X p2 A 2 η e 0 d p2.symm zη ok).2
  obtain ⟨u, ju, a, a', a'', bs, k1, k2, k3, -, -⟩ := id v
  have v0 : HasValuesAtZero A η e 0 d 1 0 0 := ⟨1, one_mem _, 0, 0, 0, ⟨by simp, fun n => by simp⟩, tw_k1 k1.1, tw_k1 k2.1, tw_k1 k3.1, by simp [map_one_eq_zero_of_hom hz], by simp⟩
  have vk : ∀ k : ℕ, HasValuesAtZero A η e 0 d (g ^ k) (k * x) 0 := fun k => by
    induction k with
    | zero => simpa using v0
    | succ k ih =>
      have := (vh _ _ _ _ _ _ (iwk k) iw ih v).1
      rw [pow_succ]
      convert this using 1
      · push_cast; ring
      · simp
  have fφ : ∀ k, X.res g • d.φ k = d.φ k := fun k => by
    have := res_smul_coeff_eq_of_isInertiaFixingClasses p2 ok (Iw_mul_left hz ok.2.2.2.1.2.1 (inv_mem ju) iw) bs.1 (bs.2 1) k
    rwa [map_mul, res_eq_one_of_mem_J (inv_mem ju), one_mul] at this
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (ser (th (th d.φ)) d.z) two_pos
  obtain ⟨U, hU⟩ := VX_holds p X p2 A 2 η e 0 d p2.symm zη ok w hw
  have ρ0 : 0 < ‖d.ρ‖ := (norm_pos_iff.2 ok.2.2.2.2.2.1).trans_le ok.2.2.2.2.1
  have ri := (henselSimpleZeros_holds p p2 d.φ d.φ ‖d.ρ‖ ρ0 ok.2.2.1.1 ok.2.2.1.1).2.2 d.c d.z w ok.2.2.2.2.1 ok.2.2.2.2.2 hw (⨅ k, MulAction.stabilizer _ (d.φ k))
    fun σ hσ k => Subgroup.mem_iInf.1 hσ k
  obtain ⟨n1, n10, -, m1⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero ri (a := X.res g) (Subgroup.mem_iInf.2 fφ)
  obtain ⟨n2, n20, -, m2⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (X.res g)
  refine ⟨n1 * n2, (mul_pos n10 n20).ne', fun k ⟨c, hc⟩ => (hU 0).mono fun m hm => ?_⟩
  rw [show 2 ^ 0 * p ^ m * p = p ^ m * p by simp] at hm
  intro χ hχ
  obtain ⟨v', a1, a2, a3⟩ := hm χ fun s js t => by rw [hχ s js t]; simp
  refine ⟨v', a1, a2, fun u ju eu => a3 (g ^ k) (k * x) 0 (iwk k) ?_ ?_ (vk k) u ju (by rw [eu, sub_self]; exact dvd_zero _) (by simp)⟩
  · rw [map_pow, hc, mul_comm n1 n2, mul_assoc, pow_mul]
    exact U.toSubgroup.pow_mem m2 _
  · have := pow_mem m1.1 (n2 * c)
    rw [← pow_mul, ← mul_assoc, ← hc, ← map_pow] at this
    exact congrArg Prod.snd (MulAction.mem_stabilizer_iff.1 this)
end

theorem tw_holds : TailsForPower := by
  intro p _ X p2 A η e r d g x zη zf gi hv
  choose n n0 hn using fun i => tw_one p2 zη (zf i).1 gi (hv i)
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.2 fun i _ => n0 i, fun k hk =>
    (eventually_all.2 fun i => hn i k ((Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans hk)).mono fun m hm χ hχ => ?_⟩
  choose v hv' using fun i => hm i χ hχ
  exact ⟨v, hv'⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
