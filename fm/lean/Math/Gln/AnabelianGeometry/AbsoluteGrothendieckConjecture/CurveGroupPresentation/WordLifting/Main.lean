import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.WordLifting.LiftedWordValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.CosetOrbits

namespace AbsoluteGrothendieck.CurveGroupType.WordLifting
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues AbsoluteGrothendieck.CrossedProductTowers.CP
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {U : Subgroup F}
  [Finite (F ⧸ U)]

theorem exists_lt_relIndex_mul_inv_mem (hU : IsOpen (U : Set F)) (t x : F) {z : F} (hz : z ∈ Cyc x) :
    ∃ j < U.relIndex (Subgroup.zpowers (t * x * t⁻¹)), t * z * (t * x ^ j)⁻¹ ∈ U := by
  obtain ⟨m, hm⟩ := exists_zpow_inv_mul_conj_mem_of_mem_cyc x U hU hz t⁻¹
  have hc := mul_comm_of_mem_cyc₃ x hz ((Cyc x).inv_mem ((Cyc x).zpow_mem
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)) m))
  have h0 := relIndex_zpowers_pos_of_isOpen hU (t * x * t⁻¹)
  have h1 := pow_relIndex_zpowers_mem (U := U) (t * x * t⁻¹)
  generalize U.relIndex (Subgroup.zpowers (t * x * t⁻¹)) = k at h0 h1
  have hk : (0 : ℤ) < k := by exact_mod_cast h0
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m hk.ne')
  have hj' := Int.emod_lt_of_pos m hk
  refine ⟨j, by omega, ?_⟩
  have e : m = k * (m / k) + j := by rw [← hj, Int.mul_ediv_add_emod]
  generalize m / k = q at e
  rw [inv_inv, mul_assoc t, ← hc] at hm
  have h2 := U.mul_mem hm (U.zpow_mem h1 q)
  rw [conj_pow, conj_zpow, e] at h2
  convert h2 using 1
  group

theorem cuspWordLifting_statement : Lift_Cut := by
  intro F _ _ _ _ _ _ ι e n v x U N σ pt s n1 cb tb hQ hx hU hT hS hL
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  obtain ⟨hv1, hv2⟩ := (nodup_flatten_ofFn_iff v).1 hQ.1
  have hs : ∀ (c : Fin n) (j : ℕ), x c ^ j ∈ Cyc (x c) := fun c j =>
    Subgroup.le_topologicalClosure _ (Subgroup.npow_mem_zpowers _ j)
  refine ⟨fun b : Fin n1 => liftWordPow e pt (tb b) (x (cb b)) (v (cb b))
    (U.relIndex (Subgroup.zpowers (tb b * x (cb b) * (tb b)⁻¹))), ⟨(nodup_flatten_ofFn_iff _).2 ⟨fun b => ?_, ?_⟩, ?_⟩, fun b => ?_⟩
  · exact p_nodup hT _ _ (hv1 _) _ fun j h0 hj => pow_not_mem_of_lt_relIndex _ h0 hj
  · intro b b' a h h'
    obtain ⟨j, -, h⟩ := mem_liftWordPow_iff.1 h
    obtain ⟨j', -, h'⟩ := mem_liftWordPow_iff.1 h'
    have hb := hv2 _ _ _ (proj_mem_of_mem_liftWord h) (proj_mem_of_mem_liftWord h')
    rw [← hb] at h'
    have hu := (hT.1 _ _).1 (cosetIndex_eq_of_mem_liftWord hT (hv1 _) h h')
    refine (hL (cb b) (tb b * x (cb b) ^ j)).unique ⟨rfl, 1, U.one_mem, _, hs _ j, by rw [one_mul]⟩
      ⟨hb.symm, _, hu, _, hs _ j', by group⟩
  · rintro b ⟨t, i⟩ ε h
    obtain ⟨j, -, h⟩ := mem_liftWordPow_iff.1 h
    obtain ⟨c, hc⟩ := hQ.2 _ _ _ (proj_mem_of_mem_liftWord h)
    obtain ⟨f, hf⟩ := exists_mem_liftWord (e := e) hT hc t
    obtain ⟨b', ⟨rfl, u, hu, z, hz, rfl⟩, -⟩ := hL c f
    obtain ⟨j', hj', h2⟩ := exists_lt_relIndex_mul_inv_mem hU (tb b') _ hz
    refine ⟨b', mem_liftWordPow_iff.2 ⟨j', hj', ?_⟩⟩
    rwa [← liftWord_congr hT ((hT.1 (u * tb b' * z) _).2 (by simpa only [mul_assoc] using U.mul_mem hu h2))]
  · refine ⟨⟨σ (pt (tb b)) * (tb b)⁻¹, (hT.1 _ _).1 (hT.2 _)⟩, ?_⟩
    have h1 := pow_relIndex_zpowers_mem (U := U) (tb b * x (cb b) * (tb b)⁻¹)
    rw [wordValue_liftWordPow hT hS _ (hx _), cu]
    rw [conj_pow] at h1 ⊢
    rw [(hT.1 _ _).2 h1]
    group

end
end AbsoluteGrothendieck.CurveGroupType.WordLifting
