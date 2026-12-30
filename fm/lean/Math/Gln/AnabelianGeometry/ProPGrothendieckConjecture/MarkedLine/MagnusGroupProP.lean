import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries Filter Topology
theorem exists_prod_single_sub_one_eq_zero_of_isPGroup (p : ℕ) [hp : Fact p.Prime] (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) :
    ∃ N, ∀ w : List P, w.length = N → (w.map fun g => (MonoidAlgebra.single g 1 - 1 : MonoidAlgebra (ZMod p) P)).prod = 0 := by
  set B := MonoidAlgebra (ZMod p) P
  let d : P → B := fun g => MonoidAlgebra.single g 1 - 1
  have up : ∀ k (b : B), (∀ w : List P, w.length = k → (w.map d).prod * b = 0) → ∀ w : List P, w.length = k + 1 → (w.map d).prod * b = 0 := by
    intro k b h w hw
    cases w with
    | nil => simp at hw
    | cons a w => rw [List.map_cons, List.prod_cons, mul_assoc, h w (by simpa using hw), mul_zero]
  let A : ℕ → Submodule B B := fun k =>
    { carrier := {b | ∀ w : List P, w.length = k → (w.map d).prod * b = 0}
      add_mem' := fun ha hb w h => by rw [mul_add, ha w h, hb w h, add_zero]
      zero_mem' := fun _ _ => mul_zero _
      smul_mem' := fun c b hb w h => by
        rw [smul_eq_mul]
        induction c using MonoidAlgebra.induction_on with
        | of g =>
          have := up k b hb (w ++ [g]) (by simp [h])
          simpa [d, mul_sub, sub_mul, hb w h, mul_assoc] using this
        | add x y hx hy => rw [add_mul, mul_add, hx, hy, add_zero]
        | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx, smul_zero] }
  have : Finite B := Module.finite_of_finite (ZMod p)
  have : Finite (Submodule B B) := Finite.of_injective _ SetLike.coe_injective
  by_contra hn
  refine not_strictMono_of_wellFoundedGT A (strictMono_nat_of_lt_succ fun k => lt_of_le_not_ge (up k) fun hk => ?_)
  let _ : MulAction P (B ⧸ A k) := MulAction.compHom _ (MonoidAlgebra.of (ZMod p) P)
  have h1 : (A k).mkQ 1 ≠ 0 := fun h => hn ⟨k, fun w hw => by simpa using ((Submodule.Quotient.mk_eq_zero _).1 h : _ ∈ A k) w hw⟩
  have h2 : p • (A k).mkQ 1 = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
  have : Finite (B ⧸ A k) := Finite.of_surjective _ (A k).mkQ_surjective
  obtain ⟨b, hb, h0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point (B ⧸ A k) ((addOrderOf_eq_prime h2 h1).symm.dvd.trans (addOrderOf_dvd_natCard ((A k).mkQ 1))) (a := 0)
    fun g => smul_zero (MonoidAlgebra.of (ZMod p) P g)
  obtain ⟨b, rfl⟩ := (A k).mkQ_surjective b
  refine h0 ((Submodule.Quotient.mk_eq_zero _).2 (hk fun w hw => ?_)).symm
  obtain ⟨w, g, rfl⟩ := (List.eq_nil_or_concat' w).resolve_left (by rintro rfl; simp at hw)
  have h3 : MonoidAlgebra.of (ZMod p) P g • (A k).mkQ b = (A k).mkQ b := hb g
  rw [← map_smul, ← sub_eq_zero, ← map_sub] at h3
  have := ((Submodule.Quotient.mk_eq_zero _).1 h3 : _ ∈ A k) w (by simpa using hw)
  simpa [d, sub_mul, mul_assoc] using this
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
def noncommConstantCoeff : NoncommPowerSeries p n →+* ℤ_[p] := ⟨⟨⟨fun f => f [], rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
theorem pow_sub_length_dvd_coeff_pow_prime_pow_sub_one (f : NoncommPowerSeries p n) (hf : noncommConstantCoeff f = 1) (k : ℕ) : ∀ w : List (Fin n), (p : ℤ_[p]) ^ (k - w.length) ∣ (f ^ p ^ k - 1) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro w
    rw [pow_succ, pow_mul, ← geom_sum_mul, mul_apply]
    refine Finset.dvd_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    by_cases h : i = 0
    · have : (∑ i ∈ Finset.range p, (f ^ p ^ k) ^ i) [] = p := by
        show noncommConstantCoeff (∑ i ∈ Finset.range p, (f ^ p ^ k) ^ i) = _
        simp [hf]
      subst h
      rw [List.take_zero, this, List.drop_zero]
      exact (pow_dvd_pow _ (by omega)).trans ((pow_succ' _ _).dvd.trans (mul_dvd_mul_left _ (ih w)))
    · exact ((pow_dvd_pow _ (by rw [List.length_drop]; omega)).trans (ih _)).mul_left _
theorem tendsto_pow_prime_pow_one_of_constantCoeff_eq_one (f : NoncommPowerSeries p n) (hf : noncommConstantCoeff f = 1) : Tendsto (fun k => f ^ p ^ k) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun w => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p])) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)).comp (tendsto_sub_atTop_nat w.length)))
  obtain ⟨c, hc⟩ := pow_sub_length_dvd_coeff_pow_prime_pow_sub_one f hf k w
  refine (congrArg norm hc).le.trans ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) c.norm_le_one
variable (p n) in
def magnusGroup₂ : Subgroup (NoncommPowerSeries p n)ˣ := (noncommConstantCoeff.toMonoidHom.comp (Units.coeHom _)).ker
instance magnusGroup_compactSpace : CompactSpace (magnusGroup₂ p n) :=
  isCompact_iff_compactSpace.1 (isClosed_eq ((continuous_noncommSeries_apply []).comp Units.continuous_val) continuous_const).isCompact
instance magnusGroup_totallyDisconnected : TotallyDisconnectedSpace (magnusGroup₂ p n) :=
  ⟨isTotallyDisconnected_of_image (f := fun u => u.1.1) (Units.continuous_val.comp continuous_subtype_val).continuousOn
    (fun _ _ h => Subtype.ext (Units.ext h)) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
theorem magnusGroup_openSubgroup_index_eq_prime_pow (U : OpenSubgroup (magnusGroup₂ p n)) : ∃ e, U.toSubgroup.index = p ^ e := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  have he : IsEmbedding (fun u : magnusGroup₂ p n => u.1.1) :=
    ((Units.continuous_val.comp continuous_subtype_val).isClosedEmbedding fun _ _ h => Subtype.ext (Units.ext h)).isEmbedding
  have hG : IsPGroup p (magnusGroup₂ p n ⧸ N.toSubgroup) := fun g => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    have : Tendsto (fun k => g ^ p ^ k) atTop (𝓝 1) := he.tendsto_nhds_iff.2 (by simpa [Function.comp_def] using tendsto_pow_prime_pow_one_of_constantCoeff_eq_one g.1.1 g.2)
    obtain ⟨k, hk⟩ := (this.eventually (N.isOpen.mem_nhds N.one_mem)).exists
    exact ⟨k, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hG
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).1 ((Subgroup.index_dvd_of_le (hN : N.toSubgroup ≤ U.toSubgroup)).trans he.dvd)
  exact ⟨i, hi⟩
end ProPGrothendieck.MarkedLine
