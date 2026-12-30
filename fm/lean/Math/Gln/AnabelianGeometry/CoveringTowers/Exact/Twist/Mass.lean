import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Cohomology
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Order

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix Traces Topology

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {V : Family p Φ.group} {N : Subgroup Φ.group} {e : Φ.group}

namespace Mass

variable (ρ e) in
theorem exists_classMass_eq [hn : N.Normal] (hN : IsOpenIn N Φ.kernel) :
    ∃ c : PadicAlgCl p, c ≠ 0 ∧ ∀ V a, IsIntegralOn ρ Φ V → IsClassMeasure ρ V e a →
      algebraMap ℤ_[p] _ (classMass Φ a e N hN) = c * lefschetz ρ V N e := by
  classical
  have hi := hN.finiteIndex Φ.isClosed_kernel
  have := Subgroup.fintypeOfIndexNeZero hi.1
  obtain ⟨S, hS⟩ : ∃ S, S = Set.range fun y : Φ.kernel =>
    (QuotientGroup.mk (y * MulAut.conjNormal e y⁻¹) : Φ.kernel ⧸ N.subgroupOf Φ.kernel) := ⟨_, rfl⟩
  let f (x : Φ.kernel) : PadicAlgCl p := if QuotientGroup.mk x ∈ S then 1 else 0
  have hf : Periodic (N.subgroupOf Φ.kernel) f := fun y hy x => by
    simp only [f, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y).2 hy, one_mul]
  have hc : IsTwistedClassFunction e f := fun y x => if_congr (by
    rw [hS, Set.mem_range, (mul_left_surjective y).exists]
    refine exists_congr fun z => ?_
    simp only [_root_.mul_inv_rev, map_mul, QuotientGroup.mk_mul, ← mul_assoc, mul_left_inj]
    simp only [mul_assoc, mul_right_inj]) rfl rfl
  refine ⟨average (PadicAlgCl p) (N.subgroupOf Φ.kernel) f, ?_, fun V a hV ha => ?_⟩
  · refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 hi.1)) ?_
    simp only [finsum_eq_sum_of_fintype, f, QuotientGroup.out_eq', Finset.sum_boole, Nat.cast_ne_zero]
    exact Finset.card_ne_zero_of_mem ((Finset.mem_filter_univ _).2 (hS.ge ⟨1, rfl⟩))
  refine .trans ?_ ((ha N hN f hf hc).trans ?_)
  · rw [classMass, ← hS, integral]
    simp only [finsum_eq_if, finsum_eq_sum_of_fintype, map_sum, f, QuotientGroup.out_eq']
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    exacts [Algebra.algebraMap_eq_smul_one _, by rw [map_zero, smul_zero]]
  rw [pairing_eq_average, average_mul]
  congr 1 with x
  by_cases hx : QuotientGroup.mk x ∈ S
  · obtain ⟨y, hy⟩ := hS.le hx
    have ht := hV.isClassFunction_lefschetz hN
    rw [← (ht.periodic_mul Φ.kernel e).eq hy, ← ht.conj y e]
    simp [mul_assoc]
  · simp only [f, hx, ite_false, zero_mul]

theorem agreeOnIrreducibleMembers (h : Setting ρ Φ) (hV : IsTwist ρ Φ V) {a b : Iwasawa p Φ.kernel}
    (ha : IsClassMeasure ρ V e a) (hb : IsClassMeasure ρ (homologyTrace p) e b) :
    AgreeOnIrreducibleMembers ρ Φ e a b := by
  rintro n θ hθ _ hn hs ⟨B, rfl⟩ hB - hi
  have h₁ := ne_one_of_one_lt hn hs
  rw [hV.trace_eval ha hθ hs h₁ hB, (isIntegralOn_homologyTrace h).trace_eval hb hθ hs h₁ hB]
  exact orderStep h V hV n θ (cohomologyStep h n θ hθ hn hs hi) (e, B) hB

theorem exists_abelianization (h : Setting ρ Φ) :
    ∃ f : Φ.kernel →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]), Function.Surjective f ∧
      (∀ x, f x = 1 → x.1 ∈ derived Φ.kernel 1) ∧
      ∀ e x, (f (MulAut.conjNormal e x)).toAdd = ρ.hom (Φ.proj e) *ᵥ (f x).toAdd := by
  obtain ⟨X, ⟨π⟩⟩ := Φ.exists_level 1
  obtain ⟨f, hf, hρ⟩ := (h.standing π le_rfl).liesOver
  refine ⟨f.comp π.kernelMap, hf.comp π.kernelMap_surjective, fun x hx => ?_, fun e x => ?_⟩
  · exact π.ker_eq_derived_of_surface.le
      (X.derived_kernel_eq_bot.le (Level.mem_derived_of_apply_eq_one hf (π.kernelMap x) hx))
  · simpa only [← π.kernelMap_conjNormal, π.proj_hom, ContinuousMonoidHom.comp_toFun] using
      hρ (π.hom e) (π.kernelMap x)

theorem eventually_conj (h : Setting ρ Φ) (he : (ρ.hom (Φ.proj e) - 1).det ≠ 0) [hn : N.Normal]
    (hN : IsOpenIn N Φ.kernel) : ∀ᶠ x : Φ.kernel in 𝓝 1,
      ∃ y, ∃ m ∈ N ⊓ derived Φ.kernel 1, x * e = m * (y * e * y⁻¹) := by
  obtain ⟨f, hf, hk, hρ⟩ := exists_abelianization h
  have hd := mul_ne_zero (Nat.cast_ne_zero.2 (hN.relIndex_ne_zero Φ.isClosed_kernel)) he
  have hi (i) : Filter.Tendsto (fun x => (f x).toAdd i) (𝓝 1) (𝓝 0) :=
    ((continuous_apply i).comp (continuous_toAdd.comp (map_continuous f))).tendsto' _ _ (by simp)
  filter_upwards [hN.isOpen.mem_nhds (one_mem _), Filter.eventually_all.2 fun i => (hi i).eventually_mem
    ((IsDedekindDomain.isOpen_of_ne_bot (mt Ideal.span_singleton_eq_bot.1 hd)).mem_nhds (zero_mem _))]
    with x hx hv
  choose v hv using fun i => Ideal.mem_span_singleton.1 (hv i)
  obtain ⟨y, hy, hxy⟩ : ∃ y : Φ.kernel, y.1 ∈ N ∧ (f x).toAdd = (ρ.hom (Φ.proj e) - 1) *ᵥ (f y).toAdd := by
    obtain ⟨w, hw⟩ := hf (.ofAdd ((ρ.hom (Φ.proj e) - 1).adjugate *ᵥ v))
    refine ⟨w ^ N.relIndex Φ.kernel, (N.subgroupOf Φ.kernel).pow_index_mem w, funext fun i => ?_⟩
    rw [map_pow, hw, toAdd_pow, toAdd_ofAdd, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec,
      one_mulVec, hv]
    simp [mul_assoc]
  refine ⟨y.1⁻¹, (x * (MulAut.conjNormal e y)⁻¹ * y : Φ.kernel),
    ⟨N.mul_mem (N.mul_mem hx (N.inv_mem (hn.conj_mem _ hy e))) hy, hk _ ?_⟩, by simp [mul_assoc]⟩
  rw [← toAdd_eq_zero, map_mul f, map_mul f, map_inv f, toAdd_mul, toAdd_mul, toAdd_inv, hρ, hxy, sub_mulVec,
    one_mulVec]
  abel

end Mass

theorem massStep (h : Setting ρ Φ) (hc : ClassStep ρ Φ) : MassStep ρ Φ := by
  intro hg hΦ V hV e he N hn hN
  have hW := isIntegralOn_homologyTrace h
  let P (s : Set Φ.kernel) := ∃ N₀ ≤ N, N₀.Normal ∧ IsOpenIn N₀ Φ.kernel ∧ N ⊓ derived Φ.kernel 1 ≤ N₀ ∧
    ∀ x ∈ s, ∀ N₁ ≤ N₀, N₁.Normal → IsOpenIn N₁ Φ.kernel → N ⊓ derived Φ.kernel 1 ≤ N₁ →
      lefschetz ρ V N₁ (x * e) ^ (p - 1) = lefschetz ρ (homologyTrace p) N₁ (x * e) ^ (p - 1)
  suffices P .univ by
    obtain ⟨N₀, h₁, h₂, h₃, h₄, h₅⟩ := this
    exact ⟨N₀, h₁, h₂, h₃, fun x hx => h₅ ⟨x, hx⟩ trivial N₀ le_rfl h₂ h₃ h₄⟩
  refine isCompact_univ.induction_on ⟨N, le_rfl, hn, hN, inf_le_left, fun _ => False.elim⟩ ?_ ?_ fun x _ => ?_
  · rintro s t hs ⟨N₀, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨N₀, h₁, h₂, h₃, h₄, fun x hx => h₅ x (hs hx)⟩
  · rintro s t ⟨N₀, h₁, _, h₃, h₄, h₅⟩ ⟨N₀', -, _, h₃', h₄', h₅'⟩
    exact ⟨N₀ ⊓ N₀', inf_le_left.trans h₁, inferInstance, h₃.inf h₃', le_inf h₄ h₄', fun x hx N₁ hle =>
      hx.elim (h₅ x · N₁ (hle.trans inf_le_left)) (h₅' x · N₁ (hle.trans inf_le_right))⟩
  have hx : IsGeneral ρ (Φ.proj (x * e)) := by rwa [map_mul, Φ.mem_kernel.1 x.2, one_mul]
  obtain ⟨a, ha⟩ := hV.exists_isClassMeasure (x * e)
  obtain ⟨b, hb⟩ := hW.exists_isClassMeasure (x * e)
  obtain ⟨N₀, h₁, h₂, h₃, h₄, h₅⟩ :=
    hc hg h.prime h.liesOver hΦ _ a b hx (Mass.agreeOnIrreducibleMembers h hV ha hb) N hN
  have hs := ((continuous_mul_const x⁻¹).tendsto' x 1 (mul_inv_cancel x)).eventually
    (Mass.eventually_conj (e := x.1 * e) h (by simpa only [pow_one] using (hx 1 one_pos).1) hN)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hs, N₀, h₁, h₂, h₃, h₄, ?_⟩
  rintro z ⟨y, m, hm, hz⟩ N₁ hle _ hN₁ hge
  rw [Subgroup.coe_mul, mul_assoc, Subgroup.coe_inv, inv_mul_cancel_left] at hz
  obtain ⟨c, hc₀, hc⟩ := Mass.exists_classMass_eq ρ (x.1 * e) hN₁
  have ht := hV.isClassFunction_lefschetz hN₁
  have ht' := hW.isClassFunction_lefschetz hN₁
  rw [hz, ht.periodic m (hge hm), ht'.periodic m (hge hm), ht.conj, ht'.conj,
    ← mul_right_inj' (pow_ne_zero (p - 1) hc₀), ← mul_pow, ← mul_pow, ← hc V a hV.1 ha, ← hc _ b hW hb,
    ← map_pow, ← map_pow, h₅ N₁ hN₁ hle hge]

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
