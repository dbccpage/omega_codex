import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BanachRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.PrincipalUnits
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} {T : Λ}
variable {x y : BanachPoint j T} {I : Ideal x.R}

def BanachPoint.Rat (x : BanachPoint j T) (I : Ideal x.R) : Prop := ∃ m : ℕ, ∀ b : x.R, ‖b‖ ≤ 1 → ∃ a, x.e T ^ m * b - x.e a ∈ I

theorem BanachPoint.Rat.frac (h : x.Rat I) (b : x.R) : ∀ᶠ m : ℕ in atTop, ∃ a, x.e T ^ m * b - x.e a ∈ I := by
  obtain ⟨m, h⟩ := h
  rw [← map_add_atTop_eq_nat m, eventually_map]
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one x.scale.lt).mul_const b).norm.eventually_le_const (u := 1) (by simp)] with k le
  rw [add_comm, pow_add, mul_assoc]; exact h _ le

namespace Ch
theorem pos (x : BanachPoint j T) : 0 < ‖x.e T‖ := norm_pos_iff.2 x.scale.unit.ne_zero

theorem norm_zpow {R : Type} [NormedCommRing R] [Nontrivial R] {u : Rˣ} (h : IsScale u.1) (n : ℤ) (b : R) : ‖(u ^ n).1 * b‖ = ‖u.1‖ ^ n * ‖b‖ := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using StrictBoundaryNorm.scale_pow_mul h n b
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, eq_inv_mul_iff_mul_eq₀ (by simp), ← StrictBoundaryNorm.scale_pow_mul h, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]

theorem bound {g : x.R →+* y.R} (e : g (x.e T) = y.e T) {α ε M : ℝ} (a0 : 0 < α) (ha : ‖x.e T‖ ^ α = ‖y.e T‖) (e0 : 0 < ε)
    (h : ∀ b, ‖b‖ ≤ ε → ‖g b‖ ≤ M) : ∃ M, ∀ b, ‖g b‖ ≤ M * ‖b‖ ^ α := by
  have t0 := pos x
  refine ⟨M / (ε * ‖x.e T‖) ^ α, fun b => ?_⟩
  obtain rfl | ne := eq_or_ne b 0
  · simp [Real.zero_rpow a0.ne']
  have b0 := norm_pos_iff.2 ne
  obtain ⟨n, l, u⟩ := exists_mem_Ico_zpow (div_pos e0 b0) ((one_lt_inv₀ t0).2 x.scale.lt)
  rw [inv_zpow', le_div_iff₀ b0] at l
  rw [zpow_add_one₀ (inv_ne_zero t0.ne'), inv_zpow', div_lt_iff₀ b0, mul_right_comm, lt_mul_inv_iff₀ t0] at u
  generalize -n = n at l u
  have k := h _ ((norm_zpow (u := x.scale.unit.unit) x.scale n b).trans_le l)
  have q : g (x.scale.unit.unit ^ n).1 = (y.scale.unit.unit ^ n).1 := by
    rw [show y.scale.unit.unit = Units.map g.toMonoidHom x.scale.unit.unit from Units.ext e.symm, ← map_zpow]; rfl
  rw [map_mul, q, norm_zpow y.scale, IsUnit.unit_spec, ← ha, Real.rpow_zpow_comm t0.le] at k
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  calc _ ≤ (‖x.e T‖ ^ n * ‖b‖) ^ α * ‖g b‖ := by gcongr ?_ ^ α * _
    _ ≤ _ := by rw [Real.mul_rpow (by positivity) b0.le, mul_right_comm]; gcongr

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] {e : Λ →+* R} (le : ∀ a, ‖e a‖ ≤ 1)

def ball (s : ℝ) (h : 0 ≤ s) : Ideal Λ where
  carrier := {a | ‖e a‖ ≤ s}
  zero_mem' := by simpa
  add_mem' a b := ArtinSoluble.L.Pow.add_le a b (map_add ..)
  smul_mem' r _ a := by simpa using norm_mul_le_of_le (le r) a

include le in
theorem isPoint {s : ℝ} (s0 : 0 < s) (s1 : s < 1) (h : ∀ a ∈ nonunits Λ, ∃ n : ℕ, ‖e (a ^ n)‖ ≤ s) : IsPoint e := by
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal Λ) (J := ball le s s0.le) h (IsNoetherian.noetherian _)
  obtain ⟨ρ, r0, r1, q⟩ : ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ ρ ^ (N + 1) = s :=
    ⟨_, by positivity, Real.rpow_lt_one s0.le s1 (by positivity), Real.rpow_inv_natCast_pow s0.le N.succ_ne_zero⟩
  refine ⟨s⁻¹, ρ, r0.le, r1, fun k => ?_⟩
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  obtain l | l := le_total k (N + 1)
  · exact fun a _ => (le a).trans ((one_le_inv_mul₀ s0).2 (q ▸ pow_le_pow_of_le_one r0.le r1.le l))
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  rw [pow_add _ _ k, pow_add _ _ k, q, mul_left_comm]
  refine (Ideal.mul_le (K := ball le (s * (s⁻¹ * ρ ^ k)) (by positivity))).2 fun a ha b hb => ?_
  exact (congrArg _ (map_mul e a b)).trans_le (norm_mul_le_of_le (hN (Ideal.pow_le_pow_right N.le_succ ha)) (ih k (by omega) b hb))

variable (j) in
def pnt [CompleteSpace R] [Nontrivial R] (s : IsScale (e T)) (pr : ‖e p‖ < 1) (h : ∀ a ∈ nonunits Λ, ∃ n : ℕ, ‖e (a ^ n)‖ ≤ ‖e T‖) : BanachPoint j T :=
  letI := (e.comp j).toAlgebra
  haveI : Coef p R := ⟨‹_›, ‹_›, fun _ => le _, by simpa using pr, s.unit.unit, s.lt, s.mul⟩
  { R, e, point := isPoint le (norm_pos_iff.2 s.unit.ne_zero) s.lt h, unr := fun _ => rfl, scale := s }

variable {Q : Type} [CommRing Q] [Nontrivial Q] {F : Λ →+* Q}

open Bdry in
theorem exists_ring (m : T ∈ nonunits Λ) (u : IsUnit (F T)) : ∃ (R : Type) (_ : NormedCommRing R) (_ : IsUltrametricDist R) (_ : CompleteSpace R)
    (e : Λ →+* R) (π : R →+* Q), (∀ a, π (e a) = F a) ∧ (∀ a, F a = 0 → e a = 0) ∧ IsUnit (e T) ∧ ‖e T‖ < 1 ∧ ∀ b, ‖b‖ ≤ 1 ↔ ∃ a, e a = b := by
  obtain ⟨B, _, _, q, g, s, i, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (q : Λ →+* B) (g : B →+* Q),
      Function.Surjective q ∧ Function.Injective g ∧ g.comp q = F :=
    ⟨F.range, inferInstance, isCNL_of_surjective_of_nontrivial _ F.rangeRestrict_surjective, F.rangeRestrict, F.range.subtype, F.rangeRestrict_surjective, Subtype.val_injective, rfl⟩
  have := IsLocalHom.of_surjective q s
  have : IsAdicComplete (Ideal.span {q T}) B :=
    CA.isAdicComplete_of_le ((Ideal.span_singleton_le_iff_mem (maximalIdeal B)).2 (map_nonunit q T m)) (IsNoetherian.noetherian _)
  have : Bdry.Regular ⊥ (q T) := ⟨fun k a h => by
    cases k
    · simp
    · rw [Ideal.bot_pow (by omega), Ideal.mem_bot, ← map_eq_zero_iff g i] at h ⊢
      exact u.mul_right_eq_zero.1 ((map_mul g _ _).symm.trans h)⟩
  obtain ⟨v, hv, -⟩ := BoundedBanachRing.exists_unit_T ⊥ (q T) 0
  obtain ⟨π, hπ⟩ : ∃ π : Bdry ⊥ (q T) →+* Q, ∀ a, π (algebraMap B _ a) = g a := Bdry.exists_lift ⊥ g Ideal.map_bot.le u
  refine ⟨BoundedBanachRing ⊥ (q T) 0, inferInstance, inferInstance, inferInstance, (BoundedBanachRing.of ⊥ (q T) 0).comp q, π.comp BoundedBanachRing.out, ?_⟩
  simp only [RingHom.comp_apply, BoundedBanachRing.out_of, hπ, implies_true, true_and]
  refine ⟨fun a h => ?_, ?_, ?_, fun b => ⟨fun h => ?_, ?_⟩⟩
  · rw [(map_eq_zero_iff g i).1 h, map_zero]
  · exact ⟨v, hv⟩
  · exact (BoundedBanachRing.norm_T_le (I := ⊥) (T := q T) (c := 0)).trans_lt (by norm_num)
  · obtain ⟨a, ha⟩ := over_iff.1 ((BoundedBanachRing.norm_le_two_pow (x := b) (m := 0)).1 (by rwa [pow_zero])) 0
    obtain ⟨a, rfl⟩ := s a
    rw [zero_add 1, pow_one, Bdry.ideal, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at ha
    exact ⟨a, BoundedBanachRing.out_injective (by simp [ha])⟩
  · rintro ⟨a, e⟩; rw [← e]; exact BoundedBanachRing.norm_of_le (q a)

variable (j) in
theorem exists_of (char : (p : A) ∈ nonunits A) (m : T ∈ nonunits Λ) (u : IsUnit (F T)) (nil : ∀ a, f a ∈ nonunits A → IsNilpotent (F a))
    (dim : maximalIdeal Λ ≤ (Ideal.span {T} ⊔ RingHom.ker F).radical) (k : ℕ) :
    ∃ (x : BanachPoint j T) (π : x.R →+* Q), Function.Injective π ∧ (∀ a, π (x.e a) = F a) ∧ x.Rat ⊥ ∧ x.Close f k := by
  obtain ⟨R, _, _, _, e, π, eq, ker, ⟨v, hv⟩, lt, un⟩ := exists_ring m u
  have := π.domain_nontrivial
  obtain ⟨s, hs⟩ := ((maximalIdeal A).comap f).fg_of_isNoetherianRing
  obtain ⟨O, b, bl, small⟩ := StrictBoundaryNorm.big_exists ((StrictBoundaryNorm.big_ball R).and ((eventually_all_finset s (p := fun a O => (v ^ (k + 1))⁻¹.1 * e a ∈ O)).2 fun a h => by
    obtain ⟨n, hn⟩ := nil a (hs.le (Ideal.subset_span h))
    exact StrictBoundaryNorm.big_root n.succ_pos (.of_forall fun O => by
      rw [mul_pow, pow_succ (e a), ← map_pow, ker _ (by simpa), zero_mul, mul_zero]; exact zero_mem _)))
  obtain ⟨S, _, g, _, c1, c2, one, sc⟩ := StrictBoundaryNorm.exists_gauge b bl v (bl _ (hv ▸ lt.le)) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hv ▸ lt)) one_half_pos one_half_lt_one
  have := g.injective.nontrivial
  have : CompleteSpace S := (UniformEquiv.mk g.toEquiv (uniformContinuous_addMonoidHom_of_continuous c1 :)
    (uniformContinuous_addMonoidHom_of_continuous c2 :)).completeSpace_iff.1 ‹_›
  have nT : ‖g v‖ = 1 / 2 := by simpa [(one_le_norm_one S).antisymm' (by simpa using one 1 O.one_mem)] using sc 1
  replace sc : IsScale (g (e T)) := hv ▸ ⟨v.isUnit.map g, nT ▸ one_half_lt_one, nT ▸ sc⟩
  have le (a) : ‖g.toRingHom.comp e a‖ ≤ 1 := one _ (bl _ ((un _).2 ⟨a, rfl⟩))
  have cl : ∀ a, f a ∈ nonunits A → ‖g (e a)‖ ≤ ‖g (e T)‖ ^ (k + 1) := hs.ge.trans (c := ball le (‖g (e T)‖ ^ (k + 1)) (by positivity)) (Ideal.span_le.2 fun a h => by
    have := mul_le_of_le_one_right (a := ‖g (e T)‖ ^ (k + 1)) (by positivity) (one _ (small a h))
    rwa [← StrictBoundaryNorm.scale_pow_mul sc, ← map_pow, ← map_mul, ← hv, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left, hv] at this)
  obtain ⟨x, π, eq, ker, rat, cl⟩ : ∃ (x : BanachPoint j T) (π : x.R →+* Q), (∀ a, π (x.e a) = F a) ∧ (∀ a, F a = 0 → x.e a = 0) ∧ x.Rat ⊥ ∧ x.Close f k := by
    refine ⟨pnt j le sc ((cl p (by simpa)).trans_lt (pow_lt_one₀ (norm_nonneg _) sc.lt k.succ_ne_zero)) fun a h => (dim h).imp fun n h => ?_,
      π.comp g.symm.toRingHom, fun a => (congrArg π (g.symm_apply_apply _)).trans (eq a), fun a h => (congrArg g (ker a h)).trans (map_zero g), ?_,
      fun a h => (cl a h).trans (pow_le_pow_of_le_one (norm_nonneg _) sc.lt.le k.le_succ)⟩
    · obtain ⟨b, c, hc, q⟩ := Ideal.mem_span_singleton_sup.1 h
      simpa [← q, ker c hc] using norm_mul_le_of_le (le b) (le_refl ‖g (e T)‖)
    · obtain ⟨ε, e0, h⟩ := Metric.continuous_iff.1 c2 0 1 one_pos
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 sc.lt
      simp only [map_zero, dist_zero_right] at h
      refine ⟨n, fun (b : S) (hb : ‖b‖ ≤ 1) => ((un _).1 (h (g (e T) ^ n * b) ?_).le).imp fun a q => sub_eq_zero.2 (g.eq_symm_apply.1 q).symm⟩
      rw [StrictBoundaryNorm.scale_pow_mul sc]; exact (mul_le_of_le_one_right (by positivity) hb).trans_lt hn
  refine ⟨x, π, (injective_iff_map_eq_zero π).2 fun b h => ?_, eq, rat, cl⟩
  obtain ⟨n, a, q⟩ := (rat.frac b).exists
  rw [Ideal.mem_bot, sub_eq_zero] at q
  exact (x.scale.unit.pow n).mul_right_eq_zero.1 (q.trans (ker a (by rw [← eq, ← q, map_mul, h, mul_zero])))

omit [Nontrivial Q] in
theorem mem_radical {a b : Λ} {n : ℕ} (h : IsNilpotent (F (a ^ n - T * b))) : a ∈ (Ideal.span {T} ⊔ RingHom.ker F).radical :=
  Ideal.mem_radical_of_pow_mem (m := n) ((Submodule.sub_mem_iff_left _ (Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 ⟨b, rfl⟩)))).1
    (h.imp fun k e => Ideal.mem_sup_right ((map_pow F _ k).trans e)))

end Ch

theorem BanachPoint.Rat.lift (h : x.Rat I) (y : BanachPoint j T) (k : ∀ a, x.e a ∈ I → y.e a = 0) :
    ∃ g : x.R →+* y.R, Continuous g ∧ (∀ a, g (x.e a) = y.e a) ∧ ∀ b ∈ I, g b = 0 := by
  have u := x.scale.unit.map (Ideal.Quotient.mk I)
  obtain ⟨φ, hφ⟩ : ∃ φ : Localization.Away T →+* x.R ⧸ I, ∀ a, φ (algebraMap Λ _ a) = Ideal.Quotient.mk I (x.e a) :=
    ⟨_, IsLocalization.Away.lift_eq (g := (Ideal.Quotient.mk I).comp x.e) T u⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Localization.Away T →+* y.R, ∀ a, ψ (algebraMap Λ _ a) = y.e a := ⟨_, IsLocalization.Away.lift_eq T y.scale.unit⟩
  have s : Function.Surjective φ := Ideal.Quotient.mk_surjective.forall.2 fun b => by
    obtain ⟨n, a, q⟩ := (h.frac b).exists
    refine ⟨IsLocalization.mk' (M := .powers T) _ a ⟨T ^ n, n, rfl⟩, (u.pow n).mul_left_cancel ?_⟩
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq.2 q, ← map_pow, ← hφ, ← hφ, ← map_mul]
    exact congrArg φ (IsLocalization.mk'_spec'_mk ..)
  obtain ⟨g, hg⟩ : ∃ g : x.R ⧸ I →+* y.R, ∀ b, g (φ b) = ψ b := ⟨φ.liftOfSurjective s ⟨ψ, fun b (hb : φ b = 0) => by
    obtain ⟨n, a, q⟩ := IsLocalization.Away.surj T b
    have := k a (by rw [← Ideal.Quotient.eq_zero_iff_mem, ← hφ, ← q, map_mul, hb, zero_mul])
    rwa [← hψ, ← q, map_mul, map_pow, hψ, (y.scale.unit.pow n).mul_left_eq_zero] at this⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  obtain ⟨g, e, z⟩ : ∃ g : x.R →+* y.R, (∀ a, g (x.e a) = y.e a) ∧ ∀ b ∈ I, g b = 0 :=
    ⟨g.comp (Ideal.Quotient.mk I), by simp [← hφ, hg, hψ], fun b m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m]⟩
  obtain ⟨m, h⟩ := h
  obtain ⟨M, _, -, -, le⟩ := y.point
  have a0 := Real.logb_pos_of_base_lt_one (Ch.pos x) x.scale.lt (Ch.pos y) y.scale.lt
  obtain ⟨M, hM⟩ := Ch.bound (M := M / ‖y.e T‖ ^ m) (e T) a0 (Real.rpow_logb (Ch.pos x) x.scale.lt.ne (Ch.pos y)) one_pos fun b hb => by
    obtain ⟨a, q⟩ := h b hb
    rw [le_div_iff₀' (pow_pos (Ch.pos y) m), ← StrictBoundaryNorm.scale_pow_mul y.scale, show y.e T ^ m * g b = y.e a by simpa [e, sub_eq_zero] using z _ q]
    simpa using le 0 a
  refine ⟨g, continuous_of_tendsto_nhds_zero g (squeeze_zero_norm hM ?_), e, z⟩
  simpa [Real.zero_rpow a0.ne'] using ((tendsto_norm_zero (E := x.R)).rpow_const (.inr a0.le)).const_mul M

variable (K) in
theorem BanachPoint.bound {g : x.R →+* y.R} (c : Continuous g) (e : ∀ a, g (x.e a) = y.e a) :
    ∃ M : ℝ, ∀ b, ‖g b‖ ≤ M * ‖b‖ ^ (p : ℝ) ^ (y.ctr K - x.ctr K) := by
  obtain ⟨ε, e0, h⟩ := Metric.continuous_iff.1 c 0 1 one_pos
  simp only [map_zero, dist_zero_right] at h
  exact Ch.bound (e T) (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos p)) _)
    (BlockBoundary.rpow_centre (norm_pos_iff.2 (mul_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne') (NeZero.ne _))) (Ch.pos x) x.scale.lt (Ch.pos y) y.scale.lt)
    (half_pos e0) fun b l => (h b (by linarith)).le

variable (j) in
theorem exists_point_rat_close (h : AtEdge f r) (m : T ∈ nonunits Λ) (u : IsUnit (f T)) (n k : ℕ) :
    ∃ (x : BanachPoint j T) (π : x.R →+* A ⧸ maximalIdeal A ^ (n + 1)), Function.Injective π ∧ (∀ a, π (x.e a) = Ideal.Quotient.mk _ (f a)) ∧
      x.Rat ⊥ ∧ x.Close f k := by
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Ideal.pow_le_self n.succ_ne_zero))
  have nil (a) (h : f a ∈ maximalIdeal A) : IsNilpotent ((Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))).comp f a) :=
    ⟨n + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow h _)⟩
  exact Ch.exists_of j (F := (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))).comp f) h.char m (u.map (Ideal.Quotient.mk _)) nil
    (fun a ha => have ⟨_, _, e⟩ := h.curve T u a ha; Ch.mem_radical (nil _ e)) k

end ArtinAllFields.EF.MC.CohomologyPosition
