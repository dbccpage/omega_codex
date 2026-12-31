import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Crossing

namespace Grand.Mirror
open Filter Topology 𝔸 Matrix Far

noncomputable section
variable {n N : ℕ} {p : Nat.Primes} {g g' k : GL (Fin n) 𝔸} {x : 𝔸}

theorem exists_unitAt (p : Nat.Primes) : ∃ e : 𝔸f, (∀ N : ℕ, ¬(p : ℕ) ∣ N → e ∈ multiples N) ∧ ∀ y, (∀ N : ℕ, ¬(p : ℕ) ∣ N → y ∈ multiples N) → y * e = y := by
  obtain ⟨q, m, c⟩ := isCompact_Zhat.exists_mapClusterPt (f := divisible) (u := fun M => ((p : ℕ) : 𝔸f) ^ M)
    (tendsto_principal.2 (.of_forall fun _ => pow_mem (natCast_mem ..) _))
  have cl {N : ℕ} (n : N ≠ 0) := AddSubgroup.isClosed_of_isOpen _ (isOpen_multiples (Nat.cast_ne_zero.2 n))
  have b k : q ∈ multiples (p ^ k : ℕ) := (cl (pow_ne_zero k p.2.ne_zero)).mem_of_mapClusterPt c ⟨k + 1, by simp, fun M z d => by
    simpa using intCast_mem_multiples (Int.natCast_dvd_natCast.2 (pow_dvd_pow p.1 (Nat.le_of_succ_le (Nat.le_of_dvd z.bot_lt d))))⟩
  refine ⟨1 - q, fun N d => ?_, fun y h => ?_⟩
  · have n : N ≠ 0 := by rintro rfl; simp at d
    refine ((cl n).preimage (f := fun q : 𝔸f => 1 - q) (by fun_prop)).mem_of_mapClusterPt c ⟨N.totient, by simpa, ?_⟩
    rintro _ z ⟨k, rfl⟩
    simpa [pow_mul] using intCast_mem_multiples ((Nat.ModEq.pow_totient (p.2.coprime_iff_not_dvd.2 d)).pow k).dvd
  have e : q * y = 0 := eq_zero_of_multiples fun N n => by
    obtain ⟨k, N, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n p p.2.ne_one
    rw [Nat.cast_mul]; exact mul_mem_multiples (b k) (h N d)
  linear_combination -e

def unitAt (p : Nat.Primes) : 𝔸 := (0, (exists_unitAt p).choose)

theorem unitAt_mem (h : ¬(p : ℕ) ∣ N) : (unitAt p).2 ∈ multiples N := (exists_unitAt p).choose_spec.1 N h

theorem mul_unitAt (z : x.1 = 0) (h : ∀ N : ℕ, ¬(p : ℕ) ∣ N → x.2 ∈ multiples N) : x * unitAt p = x :=
  Prod.ext (by simp [z]) ((exists_unitAt p).choose_spec.2 _ h)

theorem unitAt_mul_self : unitAt p * unitAt p = unitAt p := mul_unitAt rfl fun _ => unitAt_mem

def forget (p : Nat.Primes) : 𝔸 →+* 𝔸 ⧸ Ideal.span {unitAt p} := Ideal.Quotient.mk _

theorem forget_eq_zero : forget p x = 0 ↔ x * unitAt p = x := by
  rw [forget, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  exact ⟨by rintro ⟨y, rfl⟩; rw [mul_assoc, unitAt_mul_self], fun h => ⟨x, h⟩⟩

theorem forget_pole : forget p (pole p) = forget p (algebraMap ℚ 𝔸 ((p : ℕ) : ℚ)⁻¹) := by
  have a : forget p ((p : ℕ) * (pole p).1 - 1) = 0 := forget_eq_zero.2 (mul_unitAt (by simp [p.2.ne_zero]) fun _ => pole_mem_multiples)
  have b := congr(forget p (algebraMap ℚ 𝔸 $(inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℚ).2 p.2.ne_zero))))
  simp only [map_sub, map_mul, map_natCast, _root_.map_one] at a b
  linear_combination forget p (algebraMap ℚ 𝔸 ((p : ℕ) : ℚ)⁻¹) * a - forget p (pole p) * b

theorem eventually_forget {U : Set 𝔸} (u : U ∈ 𝓝 0) : ∀ᶠ p in cofinite, ∀ x, forget p x = 0 → x.2 ∈ Zhat → x ∈ U := by
  obtain ⟨M, z, l⟩ := hasBasis_multiples.mem_iff.1 ((Continuous.prodMk_right (0 : ℝ)).tendsto 0 u)
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop M)] with p b x e m
  rw [← forget_eq_zero.1 e]
  convert Set.mem_preimage.1 (l (a := x.2 * (unitAt p).2) (by
    simpa using mul_mem_multiples (mem_multiples_one.2 m) (unitAt_mem (Nat.not_dvd_of_pos_of_lt z.bot_lt b)))) using 1
  exact Prod.ext (mul_zero _) rfl

abbrev forgetGL (p : Nat.Primes) := GeneralLinearGroup.map (n := Fin n) (forget p)

structure Agree (p : Nat.Primes) (g g' : GL (Fin n) 𝔸) : Prop where
  integral : finiteGL g ∈ integralGL _
  integral' : finiteGL g' ∈ integralGL _
  eq : forgetGL p g = forgetGL p g'

namespace Agree

theorem refl (h : finiteGL g ∈ integralGL _) : Agree p g g := ⟨h, h, rfl⟩

variable (a : Agree p g g')
include a

theorem symm : Agree p g' g := ⟨a.2, a.1, a.3.symm⟩

theorem trans (b : Agree p g' k) : Agree p g k := ⟨a.1, b.2, a.3.trans b.3⟩

theorem mul_left (h : finiteGL k ∈ integralGL _) : Agree p (k * g) (k * g') :=
  ⟨map_mul finiteGL k g ▸ mul_mem h a.1, map_mul finiteGL k g' ▸ mul_mem h a.2, by rw [map_mul, map_mul, a.3]⟩

theorem div : Agree p (g * g'⁻¹) 1 := ⟨by simpa using mul_mem a.1 (inv_mem a.2), by simp, by rw [map_mul, map_inv, a.3, mul_inv_cancel, _root_.map_one]⟩

theorem entry (i j) : forget p (g.1 i j - g'.1 i j) = 0 := (map_sub ..).trans (sub_eq_zero.2 congr($(a.3).1 i j))

theorem real_eq : realGL g = realGL g' := Units.ext <| Matrix.ext fun i j =>
  sub_eq_zero.1 (congr($(forget_eq_zero.1 (a.entry i j)).1).symm.trans (mul_zero _))

theorem density_eq : density g = density g' := by
  rw [density, density, ← joinGL_parts g, absDet_joinGL _ a.1, a.real_eq, ← absDet_joinGL _ a.2, joinGL_parts]

theorem real_address (t) : real (address g t) = real (address g' t) := by
  simp only [address_apply, real_mulVec, realMap_apply]
  exact congr(WithLp.toLp 2 ($(a.real_eq).1 *ᵥ _))

end Agree

theorem tendsto_of_agree {I : Type} {l : Filter I} {p : I → Nat.Primes} (t : Tendsto p l cofinite) {g g' : I → GL (Fin n) 𝔸}
    (a : ∀ i, Agree (p i) (g i) (g' i)) : Tendsto (fun i => g i * (g' i)⁻¹) l (𝓝 1) := by
  have key {k : I → GL (Fin n) 𝔸} (a : ∀ i, Agree (p i) (k i) 1) : Tendsto (fun i => (k i).1) l (𝓝 1) :=
    tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun s => tendsto_sub_nhds_zero_iff.1 fun U u => (t.eventually (eventually_forget u)).mono fun i h =>
      h _ ((a i).entry r s) (sub_mem ((mem_integralGL.1 (a i).1).1 r s) ((mem_integralGL.1 (a i).2).1 r s))
  exact Units.isInducing_embedProduct.tendsto_nhds_iff.2 ((key fun i => (a i).div).prodMk_nhds
    ((MulOpposite.continuous_op.tendsto _).comp (key (k := fun i => (g i * (g' i)⁻¹)⁻¹) fun i => by simpa using (a i).symm.div)))

theorem eventually_agree {U : Set (GL (Fin n) 𝔸)} (u : U ∈ 𝓝 1) : ∀ᶠ p in cofinite, ∀ g g', Agree p g g' → g * g'⁻¹ ∈ U :=
  (eventually_comap.1 (tendsto_of_agree (I := {x : _ × GL (Fin n) 𝔸 × _ // Agree x.1 x.2.1 x.2.2}) (p := (·.1.1)) tendsto_comap Subtype.prop u)).mono
    fun p h g g' a => h ⟨(p, g, g'), a⟩ rfl

end
end Grand.Mirror
