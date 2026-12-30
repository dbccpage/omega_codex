import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs

namespace AbsoluteGrothendieck.LeglessGraphSystems.DistinguishedOperator
open Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_dvd_one_add_prime_pow_mul (k : ℕ) : ∃ c : ℕ, ∀ o : ℕ, o ≤ k → ¬ p ∣ o → o ∣ 1 + p ^ k * c := by
  have hc : Nat.Coprime (ordCompl[p] k.factorial) (p ^ k) :=
    (Nat.coprime_ordCompl hp.out k.factorial_ne_zero).symm.pow_right k
  have h1 := Nat.ModEq.pow_totient hc
  have hpos : 1 ≤ ordCompl[p] k.factorial ^ (p ^ k).totient :=
    Nat.one_le_pow _ _ (Nat.ordCompl_pos p k.factorial_ne_zero)
  obtain ⟨c, hc'⟩ := (Nat.modEq_iff_dvd' hpos).1 h1.symm
  refine ⟨c, fun o ho hd => ?_⟩
  have e : 1 + p ^ k * c = ordCompl[p] k.factorial ^ (p ^ k).totient := by omega
  have o0 : 0 < o := Nat.pos_of_ne_zero fun h => hd (h ▸ dvd_zero p)
  rw [e]
  exact (Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_factorial o0 ho) hd).trans
    (dvd_pow_self _ (Nat.totient_pos.2 (pow_pos hp.out.pos k)).ne')

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]

theorem exists_primaryPart_decomposition (s : E) : ∃ σ τ : E, σ * τ = s ∧ (∀ S : Subgroup E, IsClosed (S : Set E) → s ∈ S → σ ∈ S) ∧
    ∀ U ∈ 𝓝 (1 : E), (∃ a : ℕ, ∀ b : ℕ, a ≤ b → σ ^ p ^ b ∈ U ∧ (σ ^ p ^ b)⁻¹ ∈ U) ∧
      ∃ o : ℕ, ¬ p ∣ o ∧ τ ^ o ∈ U := by
  choose c hc using exists_dvd_one_add_prime_pow_mul (p := p)
  let z : ℕ → E × E := fun k => (s ^ (1 + p ^ k * c k), (s ^ (p ^ k * c k))⁻¹)
  obtain ⟨⟨σ, τ⟩, hz⟩ := exists_clusterPt_of_compactSpace (Filter.map z atTop)
  have hz' : MapClusterPt (σ, τ) atTop z := hz
  refine ⟨σ, τ, ?_, fun S hS hs => ?_, fun U hU => ?_⟩
  · have cl : IsClosed {w : E × E | w.1 * w.2 = s} := isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
    refine cl.mem_of_mapClusterPt hz' (Eventually.of_forall fun k => ?_)
    show s ^ (1 + p ^ k * c k) * (s ^ (p ^ k * c k))⁻¹ = s
    rw [pow_add, pow_one, mul_inv_cancel_right]
  · exact (hS.preimage continuous_fst).mem_of_mapClusterPt hz' (Eventually.of_forall fun k => S.pow_mem hs _)
  · obtain ⟨U', hU', ho, h1⟩ := mem_nhds_iff.1 hU
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
    have hWU : ∀ y ∈ W.toOpenSubgroup.toSubgroup, y ∈ U := fun y hy => hU' (hW hy)
    have hWo : IsOpen (W.toOpenSubgroup.toSubgroup : Set E) := W.toOpenSubgroup.isOpen
    have hWn : W.toOpenSubgroup.toSubgroup.Normal := W.isNormal'
    generalize W.toOpenSubgroup.toSubgroup = K at hWU hWo hWn
    have hfin := K.quotient_finite_of_isOpen hWo
    obtain ⟨a, o, hd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (K.index_ne_zero_of_finite) p hp.out.ne_one
    have hm : ∀ n : ℕ, p ^ a * o ∣ n → s ^ n ∈ K := by
      rintro _ ⟨d, rfl⟩
      rw [pow_mul, ← e]
      exact K.pow_mem (K.pow_index_mem s) d
    have cK := K.isClosed_of_isOpen hWo
    have cl : IsClosed {w : E × E | w.1 ^ p ^ a ∈ K ∧ w.2 ^ o ∈ K} :=
      (cK.preimage (continuous_fst.pow _)).inter (cK.preimage (continuous_snd.pow _))
    have key := cl.mem_of_mapClusterPt hz' ((eventually_ge_atTop (max a o)).mono fun k hk => by
      refine ⟨?_, ?_⟩
      · show (s ^ (1 + p ^ k * c k)) ^ p ^ a ∈ K
        rw [← pow_mul, mul_comm]
        exact hm _ (mul_dvd_mul_left _ (hc k o (le_of_max_le_right hk) hd))
      · show ((s ^ (p ^ k * c k))⁻¹) ^ o ∈ K
        rw [inv_pow, ← pow_mul]
        exact K.inv_mem (hm _ (mul_dvd_mul_right ((pow_dvd_pow p (le_of_max_le_left hk)).mul_right _) o)))
    refine ⟨⟨a, fun b hb => ?_⟩, o, hd, hWU _ key.2⟩
    have : σ ^ p ^ b ∈ K := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [pow_add, pow_mul]
      exact K.pow_mem key.1 _
    exact ⟨hWU _ this, hWU _ (K.inv_mem this)⟩

omit [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem char_pow_pred_eq_one_of_prime_to_p (χ : E →* ℤ_[p]ˣ) (hχ : Continuous fun e : E => (χ e : ℤ_[p])) {τ : E}
    (h : ∀ U ∈ 𝓝 (1 : E), ∃ o : ℕ, ¬ p ∣ o ∧ τ ^ o ∈ U) : (χ τ : ℤ_[p]) ^ (p - 1) = 1 := by
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have hr : (p : ℝ) ^ (-(k : ℤ)) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have ho := (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p]) hr).preimage hχ
  obtain ⟨o, hd, hm⟩ := h _ (ho.mem_nhds (by
    simp only [Set.mem_preimage, map_one, Units.val_one]
    exact Metric.mem_closedBall_self (by positivity)))
  rw [Set.mem_preimage, mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hm
  let v : (ZMod (p ^ k))ˣ := Units.map (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)).toMonoidHom (χ τ)
  have v1 : v ^ o = 1 := Units.ext (by simpa [v] using hm)
  have v2 : v ^ (p ^ k * (p - 1)) = 1 := by
    have t := ZMod.pow_totient v
    rcases k with _ | k
    · exact Subsingleton.elim (α := (ZMod 1)ˣ) _ _
    · rw [Nat.totient_prime_pow_succ hp.out] at t
      rw [show p ^ (k + 1) * (p - 1) = p ^ k * (p - 1) * p by ring, pow_mul, t, one_pow]
  have hco : Nat.Coprime (orderOf v) (p ^ k) :=
    (((Nat.Prime.coprime_iff_not_dvd hp.out).2 hd).symm.pow_right k).coprime_dvd_left (orderOf_dvd_of_pow_eq_one v1)
  have v3 : v ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1
    (hco.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one v2))
  simpa [v] using congrArg Units.val v3

end
end AbsoluteGrothendieck.LeglessGraphSystems.DistinguishedOperator
