import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Central
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.ClassSize
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Span
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Weierstrass

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix Traces Filter

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

namespace Growth

section Quotient

variable {K H A : Type} [Field K] [CharZero K] [Group H] [Ring A] [Algebra K A] {L M : Subgroup H} [M.Normal]

theorem periodic_comp_mk (h : L ≤ M) {α : Type*} (f : H ⧸ M → α) : Periodic L fun x => f x := fun n hn x =>
  congrArg f (by simpa using h hn)

variable (L) in
def quotientAction (θ : H →* A) (b : MonoidAlgebra K (H ⧸ M)) : A :=
  (M.index : K) • average K L fun x => b.coeff (↑x)⁻¹ • θ x

variable [L.Normal] [L.FiniteIndex] {θ : H →* A} (hLM : L ≤ M) (hθ : L ≤ θ.ker)
include hLM hθ

omit [CharZero K] [L.Normal] [L.FiniteIndex] in
theorem periodic_coeff_smul (b : MonoidAlgebra K (H ⧸ M)) : Periodic L fun x => b.coeff (↑x)⁻¹ • θ x :=
  fun y hy x => congrArg₂ _ (periodic_comp_mk hLM (b.coeff ·⁻¹) y hy x) (periodic_of_le_ker hθ y hy x)

theorem quotientAction_mul (a b : MonoidAlgebra K (H ⧸ M)) :
    quotientAction L θ a * quotientAction L θ b = quotientAction L θ (b * a) := by
  have := Subgroup.finiteIndex_of_le hLM
  have := Fintype.ofFinite (H ⧸ M)
  obtain ⟨P, hP⟩ : ∃ P : MonoidAlgebra K (H ⧸ M) →ₗ[K] A, ∀ b, P b = average K L fun x => b.coeff (↑x)⁻¹ • θ x :=
    ⟨average K L fun x => (coeffForm (x : H ⧸ M)⁻¹).smulRight (θ x),
      fun b => map_average (N := L) (LinearMap.applyₗ (R := K) (M₂ := A) b)
        fun x => (coeffForm (K := K) (x : H ⧸ M)⁻¹).smulRight (θ x)⟩
  have hmul (y : H) : P a * θ y = P (.single (↑y)⁻¹ 1 * a) := by
    rw [hP, hP, average_mul, ← average_mul_right (periodic_coeff_smul hLM hθ (_ * a)) y]
    simp
  let f (y : H ⧸ M) := b.coeff y⁻¹ • P (.single y⁻¹ 1 * a)
  have : P a * P b = average K M fun x => f x := by
    simp only [hP b, mul_average, mul_smul_comm, hmul]
    exact average_comp (.id _) Function.surjective_id (periodic_comp_mk hLM f) (periodic_comp_mk le_rfl f)
  simp only [quotientAction, ← hP]
  rw [smul_mul_smul_comm, mul_smul, this, average,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero), finsum_eq_sum_of_fintype]
  conv_rhs => rw [← sum_coeff_smul b, ← Equiv.sum_comp (Equiv.inv _)]
  simp only [QuotientGroup.out_eq', Finset.sum_mul, map_sum, smul_mul_assoc, map_smul]
  rfl

theorem commute_quotientAction (φ : MulAut H) (hφ : ∀ x, (φ x : H ⧸ M) = x) {u : A}
    (hu : ∀ x, θ (φ x) * u = u * θ x) (a : MonoidAlgebra K (H ⧸ M)) : Commute u (quotientAction L θ a) := by
  have h (x : H) : a.coeff (↑(φ x))⁻¹ • θ (φ x) * u = u * a.coeff (↑x)⁻¹ • θ x := by simp [hφ, hu]
  have hper := periodic_coeff_smul hLM hθ a
  refine .smul_right ?_ _
  rw [commute_iff_eq, mul_average, average_mul, ← funext h]
  exact average_comp φ.toMonoidHom φ.surjective (f := fun x : H => a.coeff (↑x)⁻¹ • θ x * u)
    (fun y hy x => (h _).trans ((congrArg _ (hper y hy x)).trans (h x).symm)) (hper.mul fun _ _ _ => rfl)

end Quotient

variable {V W : Family p Φ.group} {L M : Subgroup Φ.group} [L.Normal] [M.Normal] {c : Φ.group}
  {χ : Φ.kernel →* PadicAlgCl p} {Δ : Type} [Group Δ]

theorem isTwistedClassFunction_comp {q : Φ.kernel →* Δ} (hc : c ∈ fixer q) {f : Δ → PadicAlgCl p}
    (hf : ∀ x y, f (x * y) = f (y * x)) : IsTwistedClassFunction c fun x => f (q x) := fun y x => by
  dsimp only
  rw [map_mul, hc, hf, ← map_mul, inv_mul_cancel_left]

theorem isTwistedClassFunction_mul (hc : c ∈ fixer χ) {f : Φ.kernel → PadicAlgCl p}
    (hf : IsTwistedClassFunction c f) : IsTwistedClassFunction c fun x => χ x * f x := fun y x =>
  congrArg₂ _ (by rw [map_mul, hc, mul_comm, ← map_mul, inv_mul_cancel_left]) (hf y x)

theorem pairing_sub_pairing (ρ : FullRepresentation p g G) {L : Subgroup Φ.group} (hL : IsOpenIn L Φ.kernel)
    (f : Φ.kernel → PadicAlgCl p) :
    pairing V L f c - pairing W L f c = pairing (lefschetz ρ V) L f c - pairing (lefschetz ρ W) L f c := by
  rw [pairing_lefschetz hL, pairing_lefschetz hL, sub_sub_sub_cancel_right]

variable (χ) in
def twistedCoeff (b : MonoidAlgebra (PadicAlgCl p) (Φ.kernel ⧸ M.subgroupOf Φ.kernel)) (x : Φ.kernel) :
    PadicAlgCl p := χ x * b.coeff (↑x)⁻¹

section Cover

variable (hM : IsOpenIn M Φ.kernel) (hL : IsOpenIn L Φ.kernel)
  (hLM : L.subgroupOf Φ.kernel ≤ M.subgroupOf Φ.kernel) (hχ : L.subgroupOf Φ.kernel ≤ χ.ker)

include hL hLM hχ

include hM in
theorem pairing_twistedCoeff (hV : IsIntegralOn ρ Φ V)
    {a b : MonoidAlgebra (PadicAlgCl p) (Φ.kernel ⧸ M.subgroupOf Φ.kernel)} (hb : b ∈ Submonoid.center _)
    (ha : ∀ (n : ℕ) (θ : Φ.kernel ⧸ M.subgroupOf Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (MonoidAlgebra.lift (PadicAlgCl p) _ _ θ a).trace =
        memberTrace V (twistBy χ (θ.comp (QuotientGroup.mk' _))) 1 c) :
    pairing V L (twistedCoeff χ b) c = (b * a).coeff 1 := by
  have := hM.finiteIndex Φ.isClosed_kernel
  have := Fintype.ofFinite (Φ.kernel ⧸ M.subgroupOf Φ.kernel)
  obtain ⟨m, d, θ, t, h⟩ := exists_eq_sum_trace hb
  have hθ (j) := hV.memberTrace_eq_pairing hL (θ := twistBy χ ((θ j).comp (QuotientGroup.mk' _)))
    (fun x hx => by
      simp [twistBy, show χ x = 1 from hχ hx, (QuotientGroup.eq_one_iff x).2 (hLM hx)]) 1
  simp only [h, ha, hθ, ← pairing_const_mul, ← pairing_sum hL]
  congr 1 with x
  simpa [twistedCoeff, twistBy, Finset.mul_sum, mul_left_comm] using congrArg (χ x * ·) (h (.single x 1))

theorem exists_action (hV : IsIntegralOn ρ Φ V) :
    ∃ (n : ℕ) (π : MonoidAlgebra (PadicAlgCl p) (Φ.kernel ⧸ M.subgroupOf Φ.kernel) → _)
      (σ : ↥(fixer χ ⊓ fixer (QuotientGroup.mk' (M.subgroupOf Φ.kernel))) →* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (∀ c a, Commute (σ c) (π a)) ∧ (∀ a b, π a * π b = π (b * a)) ∧
        ∀ b c, (π b * σ c).trace = M.relIndex Φ.kernel * pairing V L (twistedCoeff χ b) c := by
  have := hL.finiteIndex Φ.isClosed_kernel
  obtain ⟨n, r, hr, htr⟩ := hV.character L hL
  obtain ⟨θ, hθ⟩ : ∃ θ : Φ.kernel →* _, ∀ x, θ x = χ x • r x :=
    ⟨twistBy χ (r.toMonoidHom.comp Φ.kernel.subtype), fun _ => rfl⟩
  have hker : L.subgroupOf Φ.kernel ≤ θ.ker := fun x hx => by rw [MonoidHom.mem_ker, hθ, hχ hx, hr x hx, one_smul]
  refine ⟨n, quotientAction (L.subgroupOf Φ.kernel) θ, r.toMonoidHom.comp (Subgroup.subtype _),
    fun c => commute_quotientAction hLM hker (MulAut.conjNormal c.1) c.2.2 (u := r c) fun x => ?_,
    quotientAction_mul hLM hker, fun b c => ?_⟩
  · rw [hθ, hθ, c.2.1, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul, MulAut.conjNormal_apply,
      inv_mul_cancel_right]
  · rw [quotientAction, smul_mul_assoc, trace_smul, average_mul, ← traceLinearMap_apply _ (PadicAlgCl p),
      map_average]
    refine congrArg (_ * average _ _ ·) (funext fun x => ?_ : _ = fun x => twistedCoeff χ b x * V L (x * c))
    rw [traceLinearMap_apply, hθ, smul_smul, smul_mul_assoc, trace_smul, htr, map_mul, mul_comm _ (χ x)]
    rfl

theorem norm_pairing_twistedCoeff_one_le (hV : IsIntegralOn ρ Φ V)
    (hc : c ∈ fixer χ ⊓ fixer (QuotientGroup.mk' (M.subgroupOf Φ.kernel))) :
    ‖pairing (lefschetz ρ V) L (twistedCoeff (M := M) χ 1) c‖ ≤ 1 := by
  classical
  let f (y : Φ.kernel ⧸ M.subgroupOf Φ.kernel) := (1 : MonoidAlgebra (PadicAlgCl p) _).coeff y⁻¹
  have hf (y) : f y = if y = 1 then 1 else 0 := by simp [f, MonoidAlgebra.one_def, Finsupp.single_apply]
  refine hV.norm_pairing_le hL (f := fun x => χ x * f x) ((periodic_of_le_ker hχ).mul (periodic_comp_mk hLM f))
    (isTwistedClassFunction_mul hc.1 <| isTwistedClassFunction_comp (f := f) hc.2
      fun x y => by simp only [hf, mul_eq_one_comm (a := x)]) fun x => ?_
  have : IsOfFinOrder (χ x) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero
    (hL.relIndex_ne_zero Φ.isClosed_kernel), (map_pow χ ..).symm.trans (hχ (Subgroup.pow_index_mem _ x))⟩
  rw [hf]
  split_ifs <;> simp [this.norm_eq_one]

omit hLM [M.Normal] in
theorem pairing_character (hV : IsIntegralOn ρ Φ V) :
    pairing V L χ = memberTrace (homologyTrace p) (twistBy (n := 1) χ 1) 1 := by
  rw [← hV.memberTrace_twistBy_one (Subgroup.isOpen_mono hχ hL.isOpen),
    hV.memberTrace_eq_pairing hL fun x hx => by simp [twistBy, show χ x = 1 from hχ hx]]
  simp [twistBy]

end Cover

theorem eventually_norm_le (h : Setting ρ Φ) (hV : IsTwist ρ Φ V) (hM : IsOpenIn M Φ.kernel)
    (hc : c ∈ fixer (QuotientGroup.mk' (M.subgroupOf Φ.kernel))) (ν : Φ.kernel ⧸ M.subgroupOf Φ.kernel →* Δ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hν : ∀ y ∉ ν.ker, ‖((Subgroup.centralizer {y}).relIndex ν.ker : PadicAlgCl p)‖ ≤ δ)
    {f : Δ → PadicAlgCl p} (hf : ∀ x y, f (x * y) = f (y * x)) (hf₁ : ∀ x, ‖f x‖ ≤ 1) :
    ∀ᶠ χ : Φ.kernel →* PadicAlgCl p in cofinite, c ∈ fixer χ → ∀ L, L.Normal → IsOpenIn L Φ.kernel →
      L.subgroupOf Φ.kernel ≤ M.subgroupOf Φ.kernel → L.subgroupOf Φ.kernel ≤ χ.ker →
      ‖pairing V L (fun x => χ x * f (ν x)) c - pairing (homologyTrace p) L (fun x => χ x * f (ν x)) c‖ ≤
        δ * p ^ 3 := by
  have := hM.finiteIndex Φ.isClosed_kernel
  have := Fintype.ofFinite (Φ.kernel ⧸ M.subgroupOf Φ.kernel)
  have : NeZero (2 * g - 2) := ⟨by have := h.genus; omega⟩
  have hW := isIntegralOn_homologyTrace h
  obtain ⟨S, _, -, hS, hgerm⟩ := Large.exists_subgroup (hV.eventually_memberTrace_twistBy hM)
  filter_upwards [spanStep h M hM S hS] with χ hR hcχ L _ hL hLM hχ
  have hopen := Subgroup.isOpen_mono hχ hL.isOpen
  obtain ⟨R, hR₁, hR₂, hR₃⟩ := hR hopen
  have hR : AlmostSpans R (S.subgroupOf _) p := ⟨hR₁, hR₂⟩
  obtain ⟨n, π, σ, hσ, hπ, htr⟩ := exists_action hL hLM hχ hV.toIsIntegralOn
  have hof (f : Φ.kernel ⧸ M.subgroupOf Φ.kernel → _) : twistedCoeff χ (ofFunction f) = fun x => χ x * f x :=
    funext fun x => by rw [twistedCoeff, coeff_ofFunction, inv_inv]
  rw [← hof fun y => f (ν y)]
  refine hR.norm_sub_le hπ hσ (Nat.cast_ne_zero.2 (hM.relIndex_ne_zero Φ.isClosed_kernel)) htr
    (T' := fun b c => pairing (homologyTrace p) L (twistedCoeff χ b) c.1) (fun b hb c => ?_) (fun b hb s hs => ?_)
    (fun c => ?_) (fun c => ?_) ν hδ hν hf hf₁ ⟨c, hcχ, hc⟩
  · exact pairing_twistedCoeff hM hL hLM hχ hW hb (hR₃ · · c)
  · exact pairing_twistedCoeff hM hL hLM hχ hV.toIsIntegralOn hb fun n θ => (hR₃ n θ s).trans
      (hgerm hs n _ (fun x hx => by simp [(QuotientGroup.eq_one_iff x).2 hx]) χ hopen 1).symm
  · rw [pairing_sub_pairing ρ hL, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
      (norm_pairing_twistedCoeff_one_le hL hLM hχ hV.toIsIntegralOn c.2)
      ((norm_neg _).trans_le (norm_pairing_twistedCoeff_one_le hL hLM hχ hW c.2))
  · simp only [hof, Pi.one_apply, mul_one]
    rw [pairing_character hL hχ hV.toIsIntegralOn, pairing_character hL hχ hW]

open Polynomial in
theorem norm_le_of_eventually (h₂ : 2 < p) (hV : IsIntegralOn ρ Φ V) (hW : IsIntegralOn ρ Φ W)
    {v : Φ.kernel →ₜ* Multiplicative ℤ_[p]} (hv : v ≠ 1) (hc : c ∈ fixer v) (hM : IsOpenIn M Φ.kernel)
    {f : Φ.kernel → ℕ} (hper : Periodic (M.subgroupOf Φ.kernel) fun x => (f x : PadicAlgCl p))
    (hf : IsTwistedClassFunction c fun x => f x) {m : ℕ}
    (h : ∀ᶠ χ : Φ.kernel →* PadicAlgCl p in cofinite, c ∈ fixer χ → ∀ L, L.Normal → IsOpenIn L Φ.kernel →
      L.subgroupOf Φ.kernel ≤ M.subgroupOf Φ.kernel → L.subgroupOf Φ.kernel ≤ χ.ker →
      ‖pairing V L (fun x => χ x * f x) c - pairing W L (fun x => χ x * f x) c‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m) :
    ‖pairing V M (fun x => f x) c - pairing W M (fun x => f x) c‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m := by
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.1 hv
  obtain ⟨s, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (v x₀).toAdd) hx₀
    PadicInt.irreducible_p
  obtain ⟨k, hk⟩ := ((eventually_cofinite.1 h).eventually_all (l := atTop)
    (p := fun χ k => (∃ n, χ x₀ ^ p ^ n = 1) → χ x₀ ^ p ^ k = 1)).2 (fun χ _ =>
      eventually_imp_distrib_left.2 fun ⟨n, hn⟩ => (eventually_ge_atTop n).mono fun k hk => by
        rw [← pow_mul_pow_sub p hk, pow_mul, hn, one_pow]) |>.exists
  let w := (PadicInt.toZModPow (k + s + m)).toAddMonoidHom.toMultiplicative.comp v.toMonoidHom
  have hw : IsOpen (w.ker : Set Φ.kernel) := by
    have : IsOpen (RingHom.ker (PadicInt.toZModPow (p := p) (k + s + m)) : Set ℤ_[p]) := by
      rw [PadicInt.ker_toZModPow, ← Ideal.span_singleton_pow, ← PadicInt.maximalIdeal_eq_span_p]
      exact IsLocalRing.isOpen_maximalIdeal_pow _ _
    exact this.preimage (continuous_toAdd.comp v.continuous)
  obtain ⟨L, _, hL, hLw⟩ := exists_normal_le (U := w.ker ⊓ M.subgroupOf _) (hw.inter hM.isOpen)
  have hper' : Periodic (L.subgroupOf Φ.kernel) fun x => (f x : PadicAlgCl p) := fun n hn => hper n (hLw hn).2
  let χ {ζ : PadicAlgCl p} (hζ : ζ ^ p ^ (k + s + m) = 1) := (AddChar.zmodChar _ hζ).toMonoidHom.comp w
  have hχ {ζ} (hζ x) : @χ ζ hζ x = ζ ^ (w x).toAdd.val := rfl
  have hcχ {ζ} (hζ) : c ∈ fixer (@χ ζ hζ) := fun x =>
    congrArg (fun t : Multiplicative ℤ_[p] => ζ ^ (PadicInt.toZModPow (k + s + m) t.toAdd).val) (hc x)
  have hker {ζ} (hζ) : L.subgroupOf Φ.kernel ≤ (@χ ζ hζ).ker := fun x hx => by
    simp [hχ, show w x = 1 from (hLw hx).1]
  have hpoly {V} (hV : IsIntegralOn ρ Φ V) : ∃ P : ℤ_[p][X], ∀ ζ hζ,
      aeval ζ P = pairing (lefschetz ρ V) L (fun x => @χ ζ hζ x * f x) c := by
    obtain ⟨ι, _, x, a, ha⟩ := hV.exists_pairing_eq_sum hL c
    refine ⟨∑ i, a i • (X ^ (w (x i)).toAdd.val * (f (x i) : ℤ_[p][X])), fun ζ hζ => ?_⟩
    rw [ha _ ((periodic_of_le_ker (hker hζ)).mul hper') (isTwistedClassFunction_mul (hcχ hζ) hf)]
    simp only [map_sum, map_smul, map_mul, aeval_X_pow, map_natCast, hχ]
  obtain ⟨P, hP⟩ := hpoly hV
  obtain ⟨P', hP'⟩ := hpoly hW
  have hsub (ζ hζ) := (map_sub (aeval ζ) P P').trans
    ((congrArg₂ _ (hP ζ hζ) (hP' ζ hζ)).trans (pairing_sub_pairing ρ hL _).symm)
  have h₁ := hsub 1 (one_pow _)
  simp only [hχ, one_pow, one_mul] at h₁
  rw [hV.pairing_eq hM hL hper hper', hW.pairing_eq hM hL hper hper', ← h₁]
  refine norm_aeval_one_le h₂ (k := k + s) fun ζ hζ => not_imp_comm.1 fun hne => ?_
  have := hk (χ hζ) (fun h => hne <| hsub ζ hζ ▸
    h (hcχ hζ) L ‹_› hL (hLw.trans inf_le_right) (hker hζ))
    ⟨k + s + m, by rw [hχ, pow_right_comm, hζ, one_pow]⟩
  rw [← one_pow (PadicInt.toZModPow (k + s + m) u.1).val, ← this, hχ, ← pow_mul, ← pow_mul]
  refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).1 ?_) hζ
  have : (w x₀).toAdd * PadicInt.toZModPow (k + s + m) u.1 = p ^ s := by
    rw [← map_natCast (PadicInt.toZModPow (p := p) _) p, ← map_pow, ← hu, map_mul]
    rfl
  simp only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  linear_combination -p ^ k * this

theorem exists_pairing_eq (ρ : FullRepresentation p g G) (hM : IsOpenIn M Φ.kernel)
    (hc : c ∈ fixer (QuotientGroup.mk' (M.subgroupOf Φ.kernel))) (x : Φ.kernel) :
    ∃ f : Φ.kernel ⧸ M.subgroupOf Φ.kernel → ℕ, (∀ y z, f (y * z) = f (z * y)) ∧
      ∀ V, IsIntegralOn ρ Φ V → pairing V M (fun y => f y) c = V M (x * c) := by
  classical
  have := hM.finiteIndex Φ.isClosed_kernel
  have := Fintype.ofFinite (Φ.kernel ⧸ M.subgroupOf Φ.kernel)
  refine ⟨fun y => ∑ t, if t * (x : Φ.kernel ⧸ _) * t⁻¹ = y then 1 else 0, fun y z =>
    Fintype.sum_equiv (.mulLeft z) _ _ fun t => if_congr ?_ rfl rfl, fun V hV => ?_⟩
  · rw [← (MulAut.conj z).injective.eq_iff]
    simp [mul_assoc]
  have hVM := hV.isClassFunction hM
  have hper : Periodic (M.subgroupOf Φ.kernel) fun y => V M (y * c) := fun n hn y => by
    simpa [mul_assoc] using hVM.periodic n hn (y * c)
  have key (t : Φ.kernel ⧸ M.subgroupOf Φ.kernel) : V M ((t * (x : Φ.kernel ⧸ _) * t⁻¹).out * c) = V M (x * c) := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
    refine (hper.eq (y := t * x * MulAut.conjNormal c t⁻¹)
      ((QuotientGroup.out_eq' _).trans (congrArg (QuotientGroup.mk' (M.subgroupOf Φ.kernel) (t * x) * ·)
        (hc t⁻¹).symm))).trans ?_
    simpa [mul_assoc] using hVM.conj t (x * c)
  simp only [pairing, finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_mul, QuotientGroup.out_eq']
  rw [Finset.sum_comm]
  simp [key, Subgroup.relIndex, Subgroup.index]

end Growth

open Growth in
theorem growthStep (h : Setting ρ Φ) : GrowthStep ρ Φ := by
  intro V hV v hv e he N _ hN ε hε
  have hW := isIntegralOn_homologyTrace h
  have h₂ : 2 < p := by have := h.genus; have := h.prime; omega
  have hp : 0 < ‖(p : ℚ_[p])‖ := by rw [Padic.norm_p]; positivity
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
  obtain ⟨M, _, j, hM, hMN, hj, hc, hclass⟩ := exists_large_classes h e N hN (pow_pos hp (a + 3))
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ‖(j : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ ^ b :=
    ⟨padicValNat p j, by rw [Padic.norm_eq_zpow_neg_valuation (by simpa using hj.ne')]; simp⟩
  let ν := QuotientGroup.map (M.subgroupOf Φ.kernel) (N.subgroupOf Φ.kernel) (.id _) fun _ hx => hMN hx
  have hcN : e ^ j ∈ fixer (QuotientGroup.mk' (N.subgroupOf Φ.kernel)) := fun x => congrArg ν (hc x)
  refine ⟨j, hj, fun x hx => ?_⟩
  obtain ⟨f, hf, hfV⟩ := exists_pairing_eq ρ hN hcN ⟨x, hx⟩
  let f' (y) : PadicAlgCl p := f y
  have hf' (y z) : f' (y * z) = f' (z * y) := congrArg Nat.cast (hf y z)
  have hper := periodic_comp_mk (Subgroup.subgroupOf_mono _ hMN) f'
  have hχ := eventually_norm_le h hV hM hc ν (δ := ‖(p : ℚ_[p])‖ ^ (a + 3) * ‖(j : ℚ_[p])‖) (by positivity)
    (QuotientGroup.forall_mk.2 fun y hy => by
      rw [Growth.norm_natCast, show ν.ker = _ from QuotientGroup.ker_map ..]
      exact hclass y fun h => hy ((QuotientGroup.eq_one_iff y).2 h))
    hf' fun _ => IsUltrametricDist.norm_natCast_le_one _ _
  rw [show ‖(p : ℚ_[p])‖ ^ (a + 3) * ‖(j : ℚ_[p])‖ * p ^ 3 = ‖(p : PadicAlgCl p)‖ ^ (a + b) by
    rw [Growth.norm_natCast, hb, Padic.norm_p, pow_add, pow_add]; field_simp] at hχ
  rw [← hfV V hV.toIsIntegralOn, ← hfV _ hW, hV.pairing_eq hN hM (periodic_comp_mk le_rfl f') hper,
    hW.pairing_eq hN hM (periodic_comp_mk le_rfl f') hper]
  refine (norm_le_of_eventually h₂ hV.toIsIntegralOn hW hv (pow_mem he j) hM hper
    (isTwistedClassFunction_comp hcN hf') hχ).trans ?_
  rw [Growth.norm_natCast, pow_add, hb]
  gcongr

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
