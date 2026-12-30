import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.HeckeFunctionLevel
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1

theorem exists_prime_mem {L : Fld} [NumberField L] (w : Pl L) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ w.asIdeal := by
  haveI := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  haveI : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  refine ⟨ringChar (𝓞 L ⧸ w.asIdeal), CharP.char_is_prime (𝓞 L ⧸ w.asIdeal) _, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld}

theorem opp_c (hs : SplitE E₀ w) : Opp E₀ w (conjPlace k w) := by
  obtain ⟨p, hp, hw⟩ := exists_prime_mem w
  refine ⟨⟨p, hp, hw, ?_⟩, hs⟩
  change _ ∈ Ideal.comap _ _
  rw [Ideal.mem_comap, map_natCast]; exact hw

variable (J : Inc (C := C) ψ)
include J

theorem Inc.isUni_ι {g : GLw w N} : IsUni ψ (J.ι g) ↔ Uni g.val := by
  unfold IsUni; rw [J.splitComponent_inclusion]; exact ⟨fun h => h.2, fun h => ⟨J.atW g, h⟩⟩

theorem Inc.isUni_eq {n : UnitarySimilitudeGroupType B C} (h : IsUni ψ n) : n = J.ι (cwG ψ n) := J.isLocalAtPlace_iff.1 h.1

theorem Inc.uni_w {n : UnitarySimilitudeGroupType B C} (h : IsUni ψ n) : Uni (cwG ψ n).val := by
  rw [val_splitComponentGL]; exact h.2

theorem Inc.rest_one : J.rest 1 = 1 := by rw [Inc.rest, map_one, map_one, inv_one, one_mul]
theorem Inc.rest_inv (a : UnitarySimilitudeGroupType B C) : J.rest a⁻¹ = (J.rest a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← J.rest_mul, inv_mul_cancel, J.rest_one]

theorem Inc.actsTriviallyOnIgusa_of_isUnipotent (hs : SplitE E₀ w) {n : UnitarySimilitudeGroupType B C} (h : IsUni ψ n) : ActsTriviallyOnIgusa ψ E₀ n := by
  have hu := h.2
  refine ⟨fun i hi => by rw [hu i 0 (Or.inr rfl), if_neg hi], by rw [hu 0 0 (Or.inr rfl), if_pos rfl, map_one],
    fun i j hi _ => hu i j (Or.inl hi), fun u hu1 hu2 => ?_, ⟨1, ?_, ?_⟩⟩
  · obtain ⟨g, hg, e⟩ := h.1
    rw [← e]
    exact (mem_localUnitarySubgroup_iff₂ C).1 hg u hu1 fun e' => hu2 (e' ▸ opp_c hs)
  · obtain ⟨g, hg, e⟩ := h.1
    unfold Sim
    rw [← e, ← Algebra.TensorProduct.one_def, mul_one]
    simp only [Units.val_one, OneMemClass.coe_one]
    rw [← Algebra.TensorProduct.one_def]
    exact g.2
  · rw [show ((((1 : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k)) w = 1 from rfl, map_one]

theorem Inc.iwasawa_unitarySimilitude {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : GoodAt E₀ K ψ) (δ : UnitarySimilitudeGroupType B C) :
    ∃ n m κ : UnitarySimilitudeGroupType B C, IsUni ψ n ∧ m ∈ MM (C := C) ψ ∧ κ ∈ K ∧ δ = n * m * κ := by
  obtain ⟨m₀, n₀, k₀, hm, hn, hk, e⟩ := iwasawa_exists_levi_unipotent_integral_decomposition (cwG ψ δ)
  refine ⟨J.ι (m₀ * n₀ * m₀⁻¹), J.ι m₀ * J.rest δ, J.ι k₀, ?_, ?_, J.ι_K hK hk, ?_⟩
  · rw [J.isUni_ι]; exact uni_conj m₀ n₀ hm.1 (bd_inv' hm).1 hn
  · exact mul_mem (J.iota_mem_levi.2 hm) (J.rest_mem_levi₂ δ)
  · conv_lhs => rw [J.dec δ, e]
    rw [mul_assoc _ (J.ι m₀ * J.rest δ), mul_assoc (J.ι m₀), ← J.comm' k₀ δ, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul]
    congr 2; group

theorem Inc.levi_uniq {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : GoodAt E₀ K ψ) {X X' n n' : UnitarySimilitudeGroupType B C}
    (hX : X ∈ MM (C := C) ψ) (hX' : X' ∈ MM (C := C) ψ) (hn : IsUni ψ n) (hn' : IsUni ψ n')
    (e : ((n * X : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = ((n' * X' : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K)) : X⁻¹ * X' ∈ K := by
  rw [QuotientGroup.eq] at e
  have eκ : (n * X)⁻¹ * (n' * X') = X⁻¹ * (n⁻¹ * n') * X' := by group
  rw [eκ] at e
  have hν : IsUni ψ (n⁻¹ * n') := by
    rw [J.isUni_eq hn, J.isUni_eq hn', ← map_inv, ← map_mul, J.isUni_ι, Units.val_mul]
    exact uni_mul (uni_inv (J.uni_w hn)) (J.uni_w hn')
  have h1 := J.w_K hK e
  rw [map_mul, map_mul, map_inv] at h1
  have h2 := inv_mul_mem_integralGLSet_of_isBlockDiagonal (by rw [val_splitComponentGL]; exact (J.mem_levi_aux.1 hX)) (by rw [val_splitComponentGL]; exact (J.mem_levi_aux.1 hX'))
    (J.uni_w hν) h1
  have h3 := J.rest_K hK e
  rw [J.rest_mul, J.rest_mul, J.isUni_eq hν, J.rest_ι, mul_one] at h3
  rw [J.dec (X⁻¹ * X'), J.rest_mul]
  refine mul_mem (J.ι_K hK ?_) h3
  rwa [map_mul, map_inv]
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld}

theorem localComponent_inv_eq_one_of_isOppositeCentral {a : ℚ} {c : UnitarySimilitudeGroupType B C} (h : IsOppositeCentral E₀ w a c) : cw ψ c⁻¹ = 1 := by
  have := splitComponent_inv_mul ψ c; rwa [localComponent_eq_one_of_isOppositeCentral h, Matrix.mul_one] at this

variable (J : Inc (C := C) ψ)
include J

theorem Inc.u_diag {r : ℕ} {u : MM (C := C) ψ} {c : UnitarySimilitudeGroupType B C} (h : IsUOperatorElement ψ E₀ r u c) :
    cw ψ u.1 = Matrix.diagonal fun i => if i = 0 then cw ψ u.1 0 0 else 1 := by
  have hb := J.mem_levi_aux.1 u.2
  ext i j
  rw [Matrix.diagonal_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; simp
    · rw [hb.2 j hj, if_neg (Ne.symm hj)]
  · by_cases hj : j = 0
    · subst hj; rw [hb.1 i hi, if_neg hi]
    · rw [h.2.2.2 i j hi hj]; by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij]

theorem Inc.levi_element_localMatrix_aux {r : ℕ} {u : MM (C := C) ψ} {c : UnitarySimilitudeGroupType B C} (h : IsUOperatorElement ψ E₀ r u c) :
    cw ψ (u.1 * c⁻¹) = cw ψ u.1 := by rw [splitComponent_mul, localComponent_inv_eq_one_of_isOppositeCentral h.1, Matrix.mul_one]

theorem Inc.u_comm {r : ℕ} {u : MM (C := C) ψ} {c : UnitarySimilitudeGroupType B C} (h : IsUOperatorElement ψ E₀ r u c)
    (descentField1 : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) {m : UnitarySimilitudeGroupType B C} (hm : m ∈ MM (C := C) ψ) :
    u.1 * m = m * u.1 := by
  have hc : ∀ x, c * x = x * c := fun x => ((Subgroup.mem_center_iff.1 descentField1) x).symm
  set D := cwG ψ (u.1 * c⁻¹)
  have hu : u.1 = J.ι D * c := by rw [← J.isLocalAtPlace_iff.1 h.2.1, inv_mul_cancel_right]
  have hD : D * cwG ψ m = cwG ψ m * D := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_splitComponentGL, val_splitComponentGL, J.levi_element_localMatrix_aux h, J.u_diag h]
    exact dg0_comm (J.mem_levi_aux.1 hm)
  rw [hu, J.dec m, mul_assoc, hc, ← mul_assoc (J.ι D), ← mul_assoc (J.ι D), ← map_mul, hD, map_mul,
    mul_assoc (J.ι _), J.comm' D m]
  simp only [mul_assoc]

theorem Inc.exists_leviElement_of_isOppositeCentral (r : ℕ) {c : UnitarySimilitudeGroupType B C} (hc : IsOppositeCentral E₀ w (((qw w : ℚ) ^ r)⁻¹) c) :
    ∃ u : MM (C := C) ψ, IsUOperatorElement ψ E₀ r u c := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif (k := k) (w := w)
  have h0 : ϖ ≠ 0 := fun e => by rw [e, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  set S : (Ew k w)ˣ := (Units.mk0 ϖ h0)⁻¹ ^ r
  have hS : Valued.v S.val = WithZero.exp (r : ℤ) := by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, map_pow, map_inv₀, hϖ,
      ← WithZero.exp_neg, ← WithZero.exp_nsmul]; congr 1; simp
  set D : GLw w N := diagFirstEntries S 1
  have hD : D.val = Matrix.diagonal fun i => if i.val < 1 then S.val else 1 := rfl
  have hmem : J.ι D * c ∈ MM (C := C) ψ := by
    rw [J.mem_levi_aux, splitComponent_mul, J.splitComponent_inclusion, localComponent_eq_one_of_isOppositeCentral hc, Matrix.mul_one, hD]; exact bd_diag _
  refine ⟨⟨_, hmem⟩, hc, by rw [mul_inv_cancel_right]; exact J.atW D, ?_, fun i j hi hj => ?_⟩
  · simp only [splitComponent_mul, J.splitComponent_inclusion, localComponent_eq_one_of_isOppositeCentral hc, Matrix.mul_one, hD, Matrix.diagonal_apply_eq]
    rw [if_pos (by simp)]; exact hS
  · simp only [splitComponent_mul, J.splitComponent_inclusion, localComponent_eq_one_of_isOppositeCentral hc, Matrix.mul_one, hD, Matrix.diagonal_apply]
    have : ¬ i.val < 1 := fun h => hi (Fin.ext (by rw [Fin.val_zero]; omega))
    simp [this]
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ) (M : Model T E₀ K ψ) (v : Over k w) (hsm : T.sm K)

theorem inParabolic_one (ψ : Spl B N w) : InP ψ (1 : UnitarySimilitudeGroupType B C) := fun i hi => by rw [splitComponent_one, Matrix.one_apply_ne hi]

include J in
theorem inParabolic_of_mem_levi {m : UnitarySimilitudeGroupType B C} (hm : m ∈ MM (C := C) ψ) : InP ψ m := (J.mem_levi_aux.1 hm).1

include J hK hsm

theorem igusa_self_of_igusa {p p' : T.Pt} (h : M.Ig v p p') : M.Ig v p' p' := M.ig_trans v _ _ _ (M.ig_symm v _ _ h) h

theorem red_eq_of_igusa₂ {p p' : T.Pt} (h : M.Ig v p p') : M.red v p = M.red v p' :=
  (M.ig_red v p p' (M.ig_trans v _ _ _ h (M.ig_symm v _ _ h)) (igusa_self_of_igusa J hK M v hsm h)).2
    ⟨1, one_mem _, inParabolic_one ψ, by rw [T.act_one]; exact h⟩

theorem red_act_unipotent_mul_levi₂ (hs : SplitE E₀ w) {p : T.Pt} (hp : M.Ig v p p) {n m : UnitarySimilitudeGroupType B C} (hn : IsUni ψ n)
    (hm : m ∈ MM (C := C) ψ) : M.red v (T.act p (n * m)) = M.red v (T.act p m) := by
  have h1 := M.ig_N v p n (M.igusa_standard_line v p p hp).1 (J.actsTriviallyOnIgusa_of_isUnipotent hs hn)
  have h2 := M.ig_act v _ _ m h1 (inParabolic_of_mem_levi J hm)
  rw [T.act_mul]; exact (red_eq_of_igusa₂ J hK M v hsm h2).symm

theorem red_act_eq_of_igusa₂ {p p' : T.Pt} (h : M.Ig v p p') (δ : UnitarySimilitudeGroupType B C) :
    M.red v (T.act p δ) = M.red v (T.act p' δ) := by
  obtain ⟨n, m, κ, hn, hm, hκ, rfl⟩ := J.iwasawa_unitarySimilitude hK δ
  rw [T.act_mul p (n * m) κ, T.act_mul p' (n * m) κ, red_K M v hsm _ hκ, red_K M v hsm _ hκ]
  refine red_eq_of_igusa₂ J hK M v hsm (M.ig_act v _ _ _ h ?_)
  intro i hi
  rw [splitComponent_mul]; exact isBlockUpperTriangular_mul₂ (isBlockUpperTriangular_of_unipotent hn.2) (inParabolic_of_mem_levi J hm) i hi

theorem e0_mem {p : T.Pt} (hp : M.Ig v p p) {m : UnitarySimilitudeGroupType B C} (hm : m ∈ MM (C := C) ψ) :
    (Pi.single 0 1 : Fin N → Ew k w) ∈ M.W v (T.act p m) := by
  rw [M.W_act, Submodule.mem_comap, Matrix.mulVecLin_apply, (M.igusa_standard_line v p p hp).1]
  have : cw ψ m *ᵥ Pi.single 0 1 = cw ψ m 0 0 • (Pi.single 0 1 : Fin N → Ew k w) := by
    funext i
    have h1 : (cw ψ m *ᵥ Pi.single 0 1) i = cw ψ m i 0 := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, Pi.smul_apply, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [(J.mem_levi_aux.1 hm).1 i hi, if_neg hi, smul_zero]
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem frob_u {p : T.Pt} (hp : M.Ig v p p) {m : UnitarySimilitudeGroupType B C} (hm : m ∈ MM (C := C) ψ) {r : ℕ}
    {u : MM (C := C) ψ} {c : UnitarySimilitudeGroupType B C} (h : IsUOperatorElement ψ E₀ r u c) :
    v.Fr r (M.red v (T.act p m)) (M.red v (T.act p (m * u.1))) := by
  set t := cw ψ u.1 0 0
  have ht : Valued.v t = WithZero.exp (r : ℤ) := h.2.2.1
  have ht0 : t ≠ 0 := fun e => by rw [e, map_zero] at ht; exact WithZero.exp_ne_zero ht.symm
  set d : Fin N → Ew k w := fun i => if i = 0 then t else 1
  have hd : ∀ i, d i ≠ 0 := fun i => by simp only [d]; split_ifs <;> simp [ht0]
  have hcu : cw ψ (u.1 * c⁻¹) = Matrix.diagonal d := by rw [J.levi_element_localMatrix_aux h, J.u_diag h]
  have hinv : cw ψ (u.1 * c⁻¹)⁻¹ = Matrix.diagonal fun i => (d i)⁻¹ := by
    have e1 := splitComponent_inv_mul ψ (u.1 * c⁻¹)
    rw [hcu] at e1
    calc cw ψ (u.1 * c⁻¹)⁻¹ = cw ψ (u.1 * c⁻¹)⁻¹ * (Matrix.diagonal d * Matrix.diagonal fun i => (d i)⁻¹) := by
          rw [Matrix.diagonal_mul_diagonal]; simp [mul_inv_cancel₀ (hd _)]
      _ = _ := by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  have := M.frob v (T.act p m) (u.1 * c⁻¹) c r h.2.1 ?_ ?_ ?_ h.1
  · rwa [inv_mul_cancel_right, ← T.act_mul] at this
  · rw [hinv]; intro i j
    rw [Matrix.diagonal_apply]
    split_ifs with hij
    · simp only [d]; split_ifs with hi
      · rw [map_inv₀, ht, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      · simp
    · simp
  · intro y hy
    refine ⟨Function.update y 0 0, fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact hy i
    · have : Matrix.diagonal d *ᵥ y - Function.update y 0 0 = (t * y 0) • (Pi.single 0 1 : Fin N → Ew k w) := by
        funext i
        rw [Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply]
        by_cases hi : i = 0
        · subst hi; simp [d]
        · simp [d, hi]
      rw [hcu, this]; exact Submodule.smul_mem _ _ (e0_mem J hK M v hsm hp hm)
  · rw [hcu, Matrix.det_diagonal, Finset.prod_eq_single 0 (fun i _ hi => by simp [d, hi])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [d, ht]

def FixedPointInnerSum (φ : UnitarySimilitudeGroupType B C → ℤ) (r : ℕ) (z : Pts M.f v.toRes) (p : T.Pt) : ℤ :=
  ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, if v.Fr r (M.red v (T.act p δ.out)) z then φ δ.out else 0

omit hsm in
theorem fixedPointInnerSum_eq_of_igusa (hsm : T.sm K) {p p' : T.Pt} (h : M.Ig v p p') (φ : UnitarySimilitudeGroupType B C → ℤ) (r : ℕ) (z) :
    FixedPointInnerSum M v φ r z p = FixedPointInnerSum M v φ r z p' := by
  unfold FixedPointInnerSum; exact finsum_congr fun δ => by rw [red_act_eq_of_igusa₂ J hK M v hsm h]

theorem fixedPointInnerSum_act_of_mem {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) (r : ℕ) (z) (p : T.Pt) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) :
    FixedPointInnerSum M v φ r z (T.act p a) = FixedPointInnerSum M v φ r z p := by
  unfold FixedPointInnerSum
  have hF : IsRightInvariantUnder₂ K fun x => if v.Fr r (M.red v (T.act p x)) z then φ x else 0 := fun x b hb => by
    dsimp only; rw [T.act_mul, red_K M v hsm _ hb, hr K hφ x b hb]
  rw [← fs_lmul K hF a]
  exact finsum_congr fun δ => by rw [T.act_mul, hl K hφ a ha]
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ) (M : Model T E₀ K ψ) (v : Over k w) (hsm : T.sm K)
  (hs : SplitE E₀ w)

theorem finrank_e0 : Module.finrank (Ew k w) (Submodule.span (Ew k w) {(Pi.single 0 1 : Fin N → Ew k w)}) = 1 :=
  finrank_span_singleton (fun h => one_ne_zero (α := Ew k w) (by simpa using congrFun h 0))

include J hs in
theorem actsTriviallyOnIgusa_one₂ : ActsTriviallyOnIgusa ψ E₀ (1 : UnitarySimilitudeGroupType B C) := by
  have h1 : IsUni ψ (J.ι 1) := J.isUni_ι.2 (by rw [Units.val_one]; exact uni_one)
  rw [map_one] at h1
  exact J.actsTriviallyOnIgusa_of_isUnipotent hs h1

include J hK hs in
theorem exists_std (p : T.Pt) (h1 : Module.finrank (Ew k w) (M.W v p) = 1) :
    ∃ a ∈ K, M.Ig v (T.act p a) (T.act p a) := by
  obtain ⟨κ₀, hκ, he⟩ := exists_k (M.W v p) (M.W_ne v p)
  refine ⟨J.ι κ₀, J.ι_K hK hκ, ?_⟩
  have hmem : (Pi.single 0 1 : Fin N → Ew k w) ∈ M.W v (T.act p (J.ι κ₀)) := by
    rw [M.W_act, Submodule.mem_comap, Matrix.mulVecLin_apply, J.splitComponent_inclusion]; exact he
  have hsp : Submodule.span (Ew k w) {(Pi.single 0 1 : Fin N → Ew k w)} = M.W v (T.act p (J.ι κ₀)) :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
      (by rw [finrank_e0, finrank_act M v, h1])
  have := M.ig_N v (T.act p (J.ι κ₀)) 1 hsp.symm (actsTriviallyOnIgusa_one₂ J hs)
  rwa [T.act_one] at this

include J hK hsm hs in
theorem two_le_finrank_of_not_igusa {p : T.Pt} {z} (hz : M.red v p = z) (hn : ¬ ∃ p, M.Ig v p p ∧ M.red v p = z) :
    2 ≤ Module.finrank (Ew k w) (M.W v p) := by
  by_contra hc
  have h0 : Module.finrank (Ew k w) (M.W v p) ≠ 0 := fun e => M.W_ne v p (Submodule.finrank_eq_zero.1 e)
  obtain ⟨a, ha, hI⟩ := exists_std J hK M v hs p (by omega)
  exact hn ⟨_, hI, by rw [red_K M v hsm _ ha, hz]⟩

theorem fixedPointInnerSum_eq_zero_of_two_le_finrank {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) (hk : M.Kills v φ) {p : T.Pt}
    (hp : 2 ≤ Module.finrank (Ew k w) (M.W v p)) (r : ℕ) (z) : FixedPointInnerSum M v φ r z p = 0 :=
  fs_fibre (fun δ : UnitarySimilitudeGroupType B C ⧸ K => φ δ.out) hφ.2 (fun δ => M.red v (T.act p δ.out))
    (fun b => v.Fr r b z) (hk p hp)

include J hK hsm hs in
theorem fixedPointInnerSum_eq_of_red_eq {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) {p₀ p₁ : T.Pt} (h0 : M.Ig v p₀ p₀)
    (h01 : M.red v p₀ = M.red v p₁) (r : ℕ) (z) : FixedPointInnerSum M v φ r z p₁ = FixedPointInnerSum M v φ r z p₀ := by
  have h1 : Module.finrank (Ew k w) (M.W v p₁) = 1 := by
    rw [← M.W_red v p₀ p₁ h01, (M.igusa_standard_line v _ _ h0).1, finrank_e0]
  obtain ⟨a, ha, hI⟩ := exists_std J hK M v hs p₁ h1
  obtain ⟨b, hb, -, hIg⟩ := (M.ig_red v p₀ _ h0 hI).1 (by rw [red_K M v hsm _ ha]; exact h01)
  rw [← fixedPointInnerSum_act_of_mem J hK M v hsm hφ r z p₁ ha, ← fixedPointInnerSum_eq_of_igusa J hK M v hsm hIg, fixedPointInnerSum_act_of_mem J hK M v hsm hφ r z p₀ hb]

include J hK hsm hs in
theorem fixedPointSum_eq_aux {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) {p : T.Pt} (hp : M.Ig v p p) {r : ℕ}
    {u : MM (C := C) ψ} {c : UnitarySimilitudeGroupType B C} (hu : IsUOperatorElement ψ E₀ r u c) (descentField1 : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) (z) :
    FixedPointInnerSum M v φ r z p = ∑ᶠ a : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ),
      if M.red v (T.act p a.out.1) = z then ct K ψ φ (a.out * u⁻¹) else 0 := by
  choose nn mm κκ hnn hmm hκκ e using J.iwasawa_unitarySimilitude hK
  let mU : UnitarySimilitudeGroupType B C ⧸ K → MM (C := C) ψ := fun δ => ⟨mm δ.out, hmm _⟩ * u
  let Acl : UnitarySimilitudeGroupType B C ⧸ K → MM (C := C) ψ ⧸ K.subgroupOf (MM ψ) := fun δ => (mU δ : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ))
  let G : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ) → UnitarySimilitudeGroupType B C ⧸ K → ℤ := fun a δ =>
    if M.red v (T.act p a.out.1) = z then
      (if ∃ n, IsUni ψ n ∧ ((n * (a.out * u⁻¹).1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = δ then φ δ.out else 0) else 0
  have hout : ∀ δ : UnitarySimilitudeGroupType B C ⧸ K, ((nn δ.out * mm δ.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = δ := fun δ => by
    conv_rhs => rw [← QuotientGroup.out_eq' δ, e δ.out]
    rw [QuotientGroup.mk_mul_of_mem _ (hκκ _)]
  have huniq : ∀ (a : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ)) (δ : UnitarySimilitudeGroupType B C ⧸ K),
      (∃ n, IsUni ψ n ∧ ((n * (a.out * u⁻¹).1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = δ) ↔ a = Acl δ := by
    intro a δ
    constructor
    · rintro ⟨n, hn, hδ⟩
      have h1 := J.levi_uniq hK (a.out * u⁻¹).2 (hmm δ.out) hn (hnn _) (hδ.trans (hout δ).symm)
      have hc := J.u_comm hu descentField1 (mul_mem (inv_mem a.out.2) (hmm δ.out))
      rw [← QuotientGroup.out_eq' a]
      refine QuotientGroup.eq.2 ?_
      rw [Subgroup.mem_subgroupOf]
      have e1 : ((a.out⁻¹ * mU δ : MM (C := C) ψ) : UnitarySimilitudeGroupType B C) = (a.out * u⁻¹).1⁻¹ * mm δ.out := by
        simp only [mU, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
        have : u.1 * (a.out.1⁻¹ * mm δ.out) = (a.out.1⁻¹ * mm δ.out) * u.1 := hc
        rw [mul_assoc, this, mul_assoc]
      rw [e1]; exact h1
    · rintro rfl
      obtain ⟨κ, hκ, eκ⟩ := mk_out_mul (K.subgroupOf (MM ψ)) (mU δ)
      refine ⟨nn δ.out, hnn _, ?_⟩
      change ((nn δ.out * ((Acl δ).out * u⁻¹).1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = δ
      have hκ' : κ.1 ∈ K := Subgroup.mem_subgroupOf.1 hκ
      have hc := J.u_comm hu descentField1 κ.2
      have e2 : ((Acl δ).out * u⁻¹).1 = mm δ.out * κ.1 := by
        change ((mU δ : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ)).out * u⁻¹).1 = _
        rw [eκ]
        simp only [mU, Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_assoc (mm δ.out), hc, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      rw [e2, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hκ']
      exact hout δ
  have hT : ∀ a : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ),
      (if M.red v (T.act p a.out.1) = z then ct K ψ φ (a.out * u⁻¹) else 0) = ∑ᶠ δ, G a δ := by
    intro a
    by_cases h : M.red v (T.act p a.out.1) = z
    · simp only [G, if_pos h]; rfl
    · simp only [G, if_neg h, finsum_zero]
  simp_rw [hT]
  obtain ⟨s, hs'⟩ := hfin K hφ
  rw [fs_comm G (s.image Acl) s fun a δ hne => ?_]
  · unfold FixedPointInnerSum
    refine finsum_congr fun δ => ?_
    rw [finsum_eq_single (fun a => G a δ) (Acl δ) fun a ha => ?_]
    · have hred : M.red v (T.act p δ.out) = M.red v (T.act p (mm δ.out)) := by
        conv_lhs => rw [e δ.out]
        rw [T.act_mul p (nn δ.out * mm δ.out) (κκ δ.out), red_K M v hsm _ (hκκ _),
          red_act_unipotent_mul_levi₂ J hK M v hsm hs hp (hnn _) (hmm _)]
      have hout' : M.red v (T.act p (Acl δ).out.1) = M.red v (T.act p (mm δ.out * u.1)) := by
        obtain ⟨κ, hκ, eκ⟩ := mk_out_mul (K.subgroupOf (MM ψ)) (mU δ)
        change M.red v (T.act p (mU δ : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ)).out.1) = _
        rw [eκ, Subgroup.coe_mul, T.act_mul]
        exact red_K M v hsm _ (Subgroup.mem_subgroupOf.1 hκ)
      have hfr := frob_u J hK M v hsm hp (hmm δ.out) hu
      have hiff : v.Fr r (M.red v (T.act p δ.out)) z ↔ M.red v (T.act p (Acl δ).out.1) = z := by
        rw [hred, hout']
        exact ⟨fun h => fr_fun v hfr h, fun h => h ▸ hfr⟩
      simp only [G]
      by_cases h : M.red v (T.act p (Acl δ).out.1) = z
      · rw [if_pos (hiff.2 h), if_pos h, if_pos ((huniq _ δ).2 rfl)]
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
    · simp only [G]
      rw [if_neg (fun h => ha ((huniq a δ).1 h)), ite_self]
  · simp only [G] at hne
    by_cases h1 : M.red v (T.act p a.out.1) = z
    · rw [if_pos h1] at hne
      by_cases h2 : ∃ n, IsUni ψ n ∧ ((n * (a.out * u⁻¹).1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = δ
      · rw [if_pos h2] at hne
        have hδ := hs' δ hne
        exact ⟨by rw [(huniq a δ).1 h2]; exact Finset.mem_image_of_mem _ hδ, hδ⟩
      · rw [if_neg h2] at hne; exact absurd rfl hne
    · rw [if_neg h1] at hne; exact absurd rfl hne

include J hK hsm hs in
theorem fixedPoints_ordinaryFixedPointCount {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) (hk : M.Kills v φ) {r : ℕ} {u : MM (C := C) ψ}
    {c : UnitarySimilitudeGroupType B C} (hu : IsUOperatorElement ψ E₀ r u c) (descentField1 : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) :
    M.fix v φ r = M.ordinaryFixedPointCount v fun m => ct K ψ φ (m * u⁻¹) := by
  unfold Model.fix Model.ordinaryFixedPointCount
  refine finsum_congr fun z => ?_
  by_cases h : ∃ p, M.Ig v p p ∧ M.red v p = z
  · rw [dif_pos h]
    have h1 := h.choose_spec
    refine Eq.trans ?_ (fixedPointSum_eq_aux J hK M v hsm hs hφ h1.1 hu descentField1 z)
    exact fixedPointInnerSum_eq_of_red_eq J hK M v hsm hs hφ h1.1 (h1.2.trans ((M.red_surj v z).choose_spec).symm) r z
  · rw [dif_neg h]
    exact fixedPointInnerSum_eq_zero_of_two_le_finrank M v hφ hk (two_le_finrank_of_not_igusa J hK M v hsm hs ((M.red_surj v z).choose_spec) h) r z
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ} [NeZero N]

def IsSmallFirstColumn (g : Matrix (Fin N) (Fin N) (Ew k w)) : Prop := ∀ i, i ≠ 0 → Valued.v (g i 0) < 1

theorem lt_one_mul {a b : WithZero (Multiplicative ℤ)} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha
theorem lt_one_mul' {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem sc_mul {a b : Matrix (Fin N) (Fin N) (Ew k w)} (ia : IsIntegralLocalMatrix₂ a) (ib : IsIntegralLocalMatrix₂ b) (ha : IsSmallFirstColumn a) (hb : IsSmallFirstColumn b) :
    IsSmallFirstColumn (a * b) := fun i hi => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  rw [map_mul]
  by_cases hl : l = 0
  · subst hl; exact lt_one_mul (ha i hi) (ib 0 0)
  · exact lt_one_mul' (ia i l) (hb l hl)

theorem det_small {A : Matrix (Fin N) (Fin N) (Ew k w)} (ia : IsIntegralLocalMatrix₂ A) (hA : ∀ l, Valued.v (A l 0) < 1) :
    Valued.v A.det < 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun σ _ => ?_
  have hp : Valued.v (∏ i, A (σ i) i) < 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N)), map_mul, map_prod]
    exact lt_one_mul (hA _) (Finset.prod_le_one' fun i _ => ia _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, Valuation.map_neg]

theorem valuation_det_eq_one_of_mem_integralGLSet {g : GLw w N} (hg : g ∈ IntegralGLSet w N) : Valued.v g.val.det = 1 := by
  obtain ⟨a, ha⟩ := det_exp hg.2
  have h1 := det_le_one hg.1
  rw [ha, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  rw [ha, show (a : ℤ) = 0 by omega, WithZero.exp_zero]

theorem inv_entry (a : GLw w N) (i j : Fin N) :
    (a⁻¹).val i j = (a.val.det)⁻¹ * a.val.adjugate i j := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

theorem adj_int {A : Matrix (Fin N) (Fin N) (Ew k w)} (ia : IsIntegralLocalMatrix₂ A) : IsIntegralLocalMatrix₂ A.adjugate := fun i j => by
  rw [Matrix.adjugate_apply]
  refine det_le_one fun l m => ?_
  rw [Matrix.updateRow_apply]
  split_ifs with h
  · by_cases hm : m = i
    · subst hm; simp
    · simp [Pi.single_apply, hm]
  · exact ia l m

theorem inv_int {a : GLw w N} (ia : IsIntegralLocalMatrix₂ a.val) (hd : Valued.v a.val.det = 1) : IsIntegralLocalMatrix₂ (a⁻¹).val := fun i j => by
  rw [inv_entry, map_mul, map_inv₀, hd, inv_one, one_mul]
  exact adj_int ia i j

theorem sc_inv {g : GLw w N} (hg : g ∈ IntegralGLSet w N) (hs : IsSmallFirstColumn g.val) : IsSmallFirstColumn (g⁻¹).val := fun i hi => by
  rw [inv_entry, map_mul, map_inv₀, valuation_det_eq_one_of_mem_integralGLSet hg, inv_one, one_mul, Matrix.adjugate_apply]
  refine det_small (fun l m => ?_) fun l => ?_
  · rw [Matrix.updateRow_apply]
    split_ifs with h
    · by_cases hm : m = i
      · subst hm; simp
      · simp [Pi.single_apply, hm]
    · exact hg.1 l m
  · rw [Matrix.updateRow_apply]
    split_ifs with h
    · simp [Pi.single_apply, Ne.symm hi]
    · exact hs l h

def blockDiagonalPart₂ (g : Matrix (Fin N) (Fin N) (Ew k w)) : Matrix (Fin N) (Fin N) (Ew k w) :=
  Matrix.of fun i j => if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then 0 else g i j

theorem isBlockDiagonal_blockDiagonalPart (g : Matrix (Fin N) (Fin N) (Ew k w)) : IsBlockDiagonal₂ (blockDiagonalPart₂ g) :=
  ⟨fun i hi => by simp [blockDiagonalPart₂, hi], fun j hj => by simp [blockDiagonalPart₂, hj]⟩

theorem blockDiagonalPart_mul_right {g m : Matrix (Fin N) (Fin N) (Ew k w)} (hm : IsBlockDiagonal₂ m) : blockDiagonalPart₂ (g * m) = blockDiagonalPart₂ g * m := by
  refine Matrix.ext fun i j => ?_
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj
    have e0 : blockDiagonalPart₂ (g * m) 0 0 = (g * m) 0 0 := by simp [blockDiagonalPart₂]
    rw [e0, mul_zero_zero_of_isBlockUpperTriangular hm.1, mul_zero_zero_of_isBlockUpperTriangular hm.1]; simp [blockDiagonalPart₂]
  · subst hi
    have : (blockDiagonalPart₂ g * m) 0 j = 0 := (bd_mul (isBlockDiagonal_blockDiagonalPart g) hm).2 j hj
    rw [this]; simp [blockDiagonalPart₂, hj]
  · subst hj
    have : (blockDiagonalPart₂ g * m) i 0 = 0 := (bd_mul (isBlockDiagonal_blockDiagonalPart g) hm).1 i hi
    rw [this]; simp [blockDiagonalPart₂, hi]
  · simp only [blockDiagonalPart₂, Matrix.of_apply, hi, hj, false_and, and_false, or_self, if_false, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = 0
    · subst hl; rw [hm.2 j hj, mul_zero, mul_zero]
    · simp [hl, hi]

theorem blockDiagonalPart_mul_left {g m : Matrix (Fin N) (Fin N) (Ew k w)} (hm : IsBlockDiagonal₂ m) : blockDiagonalPart₂ (m * g) = m * blockDiagonalPart₂ g := by
  refine Matrix.ext fun i j => ?_
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj
    have e : ∀ x : Matrix (Fin N) (Fin N) (Ew k w), (m * x) 0 0 = m 0 0 * x 0 0 := fun x => by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun l _ hl => by rw [hm.2 l hl, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
    rw [e]; simp only [blockDiagonalPart₂, Matrix.of_apply]; simp [e]
  · subst hi
    have : (m * blockDiagonalPart₂ g) 0 j = 0 := (bd_mul hm (isBlockDiagonal_blockDiagonalPart g)).2 j hj
    rw [this]; simp [blockDiagonalPart₂, hj]
  · subst hj
    have : (m * blockDiagonalPart₂ g) i 0 = 0 := (bd_mul hm (isBlockDiagonal_blockDiagonalPart g)).1 i hi
    rw [this]; simp [blockDiagonalPart₂, hi]
  · simp only [blockDiagonalPart₂, Matrix.of_apply, hi, hj, false_and, and_false, or_self, if_false, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = 0
    · subst hl; rw [hm.1 i hi, zero_mul, zero_mul]
    · simp [hl, hj]

theorem valuation_det_blockDiagonalPart {g : Matrix (Fin N) (Fin N) (Ew k w)} (ig : IsIntegralLocalMatrix₂ g) (hs : IsSmallFirstColumn g) (hd : Valued.v g.det = 1) :
    Valued.v (blockDiagonalPart₂ g).det = 1 := by
  set g₁ := g.updateCol 0 (Pi.single 0 (g 0 0))
  set c : Fin N → Ew k w := fun i => if i = 0 then 0 else g i 0
  have e1 : g.det = g₁.det + (g.updateCol 0 c).det := by
    rw [← Matrix.det_updateCol_add]
    congr 1
    conv_lhs => rw [← Matrix.updateCol_eq_self g 0]
    congr 1
    funext i
    by_cases hi : i = 0
    · subst hi; simp [c]
    · simp [c, hi]
  have h2 : Valued.v (g.updateCol 0 c).det < 1 := by
    refine det_small (fun l m => ?_) fun l => ?_
    · rw [Matrix.updateCol_apply]
      split_ifs with h
      · simp only [c]; split_ifs
        · simp
        · exact ig l 0
      · exact ig l m
    · rw [Matrix.updateCol_apply, if_pos rfl]
      simp only [c]; split_ifs with h
      · simp
      · exact hs l h
  have h1 : Valued.v g₁.det = 1 := by
    have : g₁.det = g.det - (g.updateCol 0 c).det := by rw [e1]; ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [hd]; exact h2), hd]
  set r : Fin N → Ew k w := fun j => if j = 0 then 0 else g 0 j
  have hb : blockDiagonalPart₂ g = g₁.updateRow 0 (Pi.single 0 (g 0 0)) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.updateRow_apply]
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; simp [blockDiagonalPart₂]
      · simp [blockDiagonalPart₂, hj]
    · rw [if_neg hi]
      simp only [g₁, Matrix.updateCol_apply]
      by_cases hj : j = 0
      · subst hj; simp [blockDiagonalPart₂, hi]
      · simp [blockDiagonalPart₂, hi, hj]
  have e2 : g₁.det = (blockDiagonalPart₂ g).det + (g₁.updateRow 0 r).det := by
    rw [hb, ← Matrix.det_updateRow_add]
    congr 1
    conv_lhs => rw [← Matrix.updateRow_eq_self g₁ 0]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst hj; simp [g₁, r]
    · simp [g₁, r, hj, Matrix.updateCol_apply]
  have h3 : (g₁.updateRow 0 r).det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 fun i => by
    rw [Matrix.updateRow_apply]
    split_ifs with h
    · simp [r]
    · simp [g₁, Matrix.updateCol_apply, Pi.single_apply, h]
  rw [h3, add_zero] at e2
  rw [← e2, h1]

theorem exists_mem_KO_val_eq_bdp {g : GLw w N} (hg : g ∈ IntegralGLSet w N) (hs : IsSmallFirstColumn g.val) :
    ∃ x ∈ IntegralGLSet w N, IsBlockDiagonal₂ x.val ∧ x.val = blockDiagonalPart₂ g.val := by
  have hd := valuation_det_blockDiagonalPart hg.1 hs (valuation_det_eq_one_of_mem_integralGLSet hg)
  have h0 : (blockDiagonalPart₂ g.val).det ≠ 0 := fun e => by rw [e, map_zero] at hd; exact zero_ne_one hd
  have ib : IsIntegralLocalMatrix₂ (blockDiagonalPart₂ g.val) := fun i j => by
    simp only [blockDiagonalPart₂, Matrix.of_apply]; split_ifs
    · simp
    · exact hg.1 i j
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ h0, ⟨ib, inv_int ib hd⟩, isBlockDiagonal_blockDiagonalPart _, rfl⟩

theorem parahoric_doubleCoset_inter_levi_local {g₁ g₂ m m' : GLw w N} (h₁ : g₁ ∈ IntegralGLSet w N) (s₁ : IsSmallFirstColumn g₁.val) (h₂ : g₂ ∈ IntegralGLSet w N)
    (s₂ : IsSmallFirstColumn g₂.val) (hm : IsBlockDiagonal₂ m.val) (hm' : IsBlockDiagonal₂ m'.val) (e : g₁ * m = m' * g₂) :
    ∃ x ∈ IntegralGLSet w N, ∃ y ∈ IntegralGLSet w N, IsBlockDiagonal₂ x.val ∧ IsBlockDiagonal₂ y.val ∧ x * m = m' * y := by
  obtain ⟨x, hx, bx, ex⟩ := exists_mem_KO_val_eq_bdp h₁ s₁
  obtain ⟨y, hy, by', ey⟩ := exists_mem_KO_val_eq_bdp h₂ s₂
  refine ⟨x, hx, y, hy, bx, by', Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, ex, ey, ← blockDiagonalPart_mul_right hm, ← blockDiagonalPart_mul_left hm', ← Units.val_mul, ← Units.val_mul, e]
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ)

theorem parahoricLevel_le : LineStabiliser K ψ ≤ K := (Subgroup.closure_le _).2 fun _ h => h.1

include J in
theorem Inc.ext' {a b : UnitarySimilitudeGroupType B C} (h1 : cwG ψ a = cwG ψ b) (h2 : J.rest a = J.rest b) : a = b := by
  rw [J.dec a, J.dec b, h1, h2]

include J in
theorem Inc.rest_rest (a : UnitarySimilitudeGroupType B C) : J.rest (J.rest a) = J.rest a := by
  have := J.rest_ι_mul 1 (J.rest_w a); rwa [map_one, one_mul] at this

include J hK in
theorem isSmallFirstColumn_of_mem_parahoricLevel {a : UnitarySimilitudeGroupType B C} (ha : a ∈ LineStabiliser K ψ) : IsSmallFirstColumn (cw ψ a) := by
  have key : a ∈ K ∧ IsSmallFirstColumn (cw ψ a) := by
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨one_mem _, fun i hi => by rw [splitComponent_one, Matrix.one_apply_ne hi, map_zero]; exact zero_lt_one⟩
    | mul x y _ _ hx hy =>
      refine ⟨mul_mem hx.1 hy.1, ?_⟩
      rw [splitComponent_mul]; exact sc_mul (hK.1 x hx.1) (hK.1 y hy.1) hx.2 hy.2
    | inv x _ hx =>
      refine ⟨inv_mem hx.1, ?_⟩
      have := sc_inv (J.w_K hK hx.1) (by rw [val_splitComponentGL]; exact hx.2)
      rwa [← map_inv, val_splitComponentGL] at this
  exact key.2

include J in
theorem mem_parahoricLevel_of_mem_of_mem_levi {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) (hm : a ∈ MM (C := C) ψ) : a ∈ LineStabiliser K ψ :=
  Subgroup.subset_closure ⟨ha, fun i hi => by
    rw [(J.mem_levi_aux.1 hm).1 i hi, map_zero]; exact zero_lt_one⟩

include J hK in
theorem parahoricLevel_doubleCoset_inter_levi {a b m m' : UnitarySimilitudeGroupType B C} (ha : a ∈ LineStabiliser K ψ) (hb : b ∈ LineStabiliser K ψ) (hm : m ∈ MM (C := C) ψ)
    (hm' : m' ∈ MM (C := C) ψ) (e : m' = a * m * b) :
    ∃ x ∈ K, ∃ y ∈ K, x ∈ MM (C := C) ψ ∧ y ∈ MM (C := C) ψ ∧ m' = x * m * y := by
  have haK := parahoricLevel_le ha
  have hbK := parahoricLevel_le hb
  have hb' : b⁻¹ ∈ LineStabiliser K ψ := inv_mem hb
  have e1 : cwG ψ a * cwG ψ m = cwG ψ m' * cwG ψ b⁻¹ := by
    rw [e, map_mul, map_mul, map_inv, mul_inv_cancel_right]
  obtain ⟨x₀, hx, y₀, hy, bx, by', exy⟩ := parahoric_doubleCoset_inter_levi_local (J.w_K hK haK) (by rw [val_splitComponentGL]; exact isSmallFirstColumn_of_mem_parahoricLevel J hK ha)
    (J.w_K hK (parahoricLevel_le hb')) (by rw [val_splitComponentGL]; exact isSmallFirstColumn_of_mem_parahoricLevel J hK hb')
    (by rw [val_splitComponentGL]; exact J.mem_levi_aux.1 hm) (by rw [val_splitComponentGL]; exact J.mem_levi_aux.1 hm') e1
  have hy' : y₀⁻¹ ∈ IntegralGLSet w N := ⟨hy.2, by rw [inv_inv]; exact hy.1⟩
  refine ⟨J.ι x₀ * J.rest a, mul_mem (J.ι_K hK hx) (J.rest_K hK haK), J.ι y₀⁻¹ * J.rest b,
    mul_mem (J.ι_K hK hy') (J.rest_K hK hbK), mul_mem (J.iota_mem_levi.2 bx) (J.rest_mem_levi₂ a),
    mul_mem (J.iota_mem_levi.2 (bd_inv' by')) (J.rest_mem_levi₂ b), J.ext' ?_ ?_⟩
  · simp only [map_mul, J.splitComponentGL_inclusion, J.rest_w, mul_one]
    rw [exy, mul_inv_cancel_right]
  · simp only [J.rest_mul, J.rest_ι, one_mul, J.rest_rest]
    rw [e]; simp only [J.rest_mul]

def ctG (K : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) (φ : UnitarySimilitudeGroupType B C → ℤ) (X : UnitarySimilitudeGroupType B C) : ℤ :=
  ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, if ∃ n, IsUni ψ n ∧ ((n * X : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = δ then φ δ.out else 0

theorem constantTerm_levi_eq (φ : UnitarySimilitudeGroupType B C → ℤ) (m : MM (C := C) ψ) : ct K ψ φ m = ctG K ψ φ m.1 := rfl

theorem globalConstantTerm_mul_right₂ (φ : UnitarySimilitudeGroupType B C → ℤ) (X : UnitarySimilitudeGroupType B C) {κ : UnitarySimilitudeGroupType B C} (hκ : κ ∈ K) :
    ctG K ψ φ (X * κ) = ctG K ψ φ X := by
  unfold ctG
  refine finsum_congr fun δ => if_congr ?_ rfl rfl
  have : ∀ n : UnitarySimilitudeGroupType B C, ((n * (X * κ) : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = ((n * X : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) := fun n => by
    rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ hκ]
  simp only [this]

include J in
theorem isUni_conj {κ n : UnitarySimilitudeGroupType B C} (hκ : κ ∈ MM (C := C) ψ) (hn : IsUni ψ n) : IsUni ψ (κ * n * κ⁻¹) := by
  rw [J.isUni_eq hn, J.conj, J.isUni_ι]
  have hb : IsBlockDiagonal₂ (cwG ψ κ).val := by rw [val_splitComponentGL]; exact J.mem_levi_aux.1 hκ
  exact uni_conj _ _ hb.1 (bd_inv' hb).1 (J.uni_w hn)

include J in
theorem globalConstantTerm_mul_left₂ {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) (X : UnitarySimilitudeGroupType B C) {κ : UnitarySimilitudeGroupType B C} (hκ : κ ∈ K)
    (hκm : κ ∈ MM (C := C) ψ) : ctG K ψ φ (κ * X) = ctG K ψ φ X := by
  let F : UnitarySimilitudeGroupType B C → ℤ := fun x =>
    if ∃ n, IsUni ψ n ∧ ((n * (κ * X) : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = (x : UnitarySimilitudeGroupType B C ⧸ K) then φ x else 0
  have hF : IsRightInvariantUnder₂ K F := fun x a ha => by
    simp only [F, QuotientGroup.mk_mul_of_mem _ ha, hr K hφ x a ha]
  have h1 : ctG K ψ φ (κ * X) = ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, F δ.out := by
    unfold ctG; exact finsum_congr fun δ => by simp only [F, QuotientGroup.out_eq']
  rw [h1, ← fs_lmul K hF κ]
  unfold ctG
  refine finsum_congr fun δ => ?_
  simp only [F, hl K hφ κ hκ]
  refine if_congr ?_ rfl rfl
  have key : ∀ a b : UnitarySimilitudeGroupType B C, ((κ * a : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = ((κ * b : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) ↔
      (a : UnitarySimilitudeGroupType B C ⧸ K) = (b : UnitarySimilitudeGroupType B C ⧸ K) := fun a b => by
    rw [QuotientGroup.eq, QuotientGroup.eq]; simp [mul_assoc]
  constructor
  · rintro ⟨n, hn, e⟩
    refine ⟨κ⁻¹ * n * κ, by simpa using isUni_conj J (inv_mem hκm) hn, ?_⟩
    rw [← QuotientGroup.out_eq' δ, ← key]
    rw [show κ * (κ⁻¹ * n * κ * X) = n * (κ * X) by group, e]
  · rintro ⟨n, hn, e⟩
    refine ⟨κ * n * κ⁻¹, isUni_conj J hκm hn, ?_⟩
    rw [show κ * n * κ⁻¹ * (κ * X) = κ * (n * X) by group, key, e, QuotientGroup.out_eq']

theorem exists_unipotent_of_globalConstantTerm_ne_zero₂ {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) {X : UnitarySimilitudeGroupType B C} (h : ctG K ψ φ X ≠ 0) :
    ∃ n, IsUni ψ n ∧ φ (n * X) ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h (finsum_eq_zero_of_forall_eq_zero fun δ => ?_)
  split_ifs with h1
  · obtain ⟨n, hn, rfl⟩ := h1
    rw [isRightInvariantUnder_out K (hr K hφ)]; exact hc n hn
  · rfl
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ)
include J hK

theorem heckeFunction_constantTerm₂ {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) {r : ℕ} {u : MM (C := C) ψ} {c : UnitarySimilitudeGroupType B C}
    (hu : IsUOperatorElement ψ E₀ r u c) (descentField1 : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) :
    HFn (K.subgroupOf (MM ψ)) fun m => ct K ψ φ (m * u⁻¹) := by
  have hcomm : ∀ a : MM (C := C) ψ, a.1 * u.1⁻¹ = u.1⁻¹ * a.1 := fun a => by
    have := J.u_comm hu descentField1 a.2
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, this, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · have haK : a.1 ∈ K := Subgroup.mem_subgroupOf.1 ha
    dsimp only
    rw [constantTerm_levi_eq, constantTerm_levi_eq, show (a * g * u⁻¹).1 = a.1 * (g * u⁻¹).1 by simp [mul_assoc]]
    exact globalConstantTerm_mul_left₂ J hφ _ haK a.2
  · have haK : a.1 ∈ K := Subgroup.mem_subgroupOf.1 ha
    dsimp only
    rw [constantTerm_levi_eq, constantTerm_levi_eq, show (g * a * u⁻¹).1 = (g * u⁻¹).1 * a.1 by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, hcomm a]]
    exact globalConstantTerm_mul_right₂ φ _ haK
  · have hex : ∀ A : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ), ∃ δ : UnitarySimilitudeGroupType B C ⧸ K, ct K ψ φ (A.out * u⁻¹) ≠ 0 →
        φ δ.out ≠ 0 ∧ ∃ n, IsUni ψ n ∧ ((n * (A.out * u⁻¹).1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = δ := by
      intro A
      by_cases h : ct K ψ φ (A.out * u⁻¹) ≠ 0
      · obtain ⟨n, hn, h1⟩ := exists_unipotent_of_globalConstantTerm_ne_zero₂ hφ h
        exact ⟨((n * (A.out * u⁻¹).1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K), fun _ =>
          ⟨by rwa [isRightInvariantUnder_out K (hr K hφ)], n, hn, rfl⟩⟩
      · exact ⟨((1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K), fun h' => absurd h' h⟩
    choose Ψ hΨ using hex
    refine Set.Finite.of_finite_image (f := Ψ) (hφ.2.subset ?_) ?_
    · rintro _ ⟨A, hA, rfl⟩; exact (hΨ A hA).1
    · intro A hA A' hA' e
      obtain ⟨n, hn, h1⟩ := (hΨ A hA).2
      obtain ⟨n', hn', h2⟩ := (hΨ A' hA').2
      have h3 := J.levi_uniq hK (A.out * u⁻¹).2 (A'.out * u⁻¹).2 hn hn' (h1.trans (e.trans h2.symm))
      have hc := J.u_comm hu descentField1 (A.out⁻¹ * A'.out).2
      rw [← QuotientGroup.out_eq' A, ← QuotientGroup.out_eq' A']
      refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
      have e4 : ((A.out * u⁻¹).1)⁻¹ * (A'.out * u⁻¹).1 = (A.out⁻¹ * A'.out).1 := by
        have : u.1 * (A.out⁻¹ * A'.out).1 * u.1⁻¹ = (A.out⁻¹ * A'.out).1 := by
          rw [hc, mul_inv_cancel_right]
        rw [← this]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc]
      rwa [e4] at h3

omit hK in
theorem bound_mulR {A Bm : Matrix (Fin N) (Fin N) (Ew k w)} {E : WithZero (Multiplicative ℤ)}
    (hA : ∀ i j, Valued.v (A i j) ≤ E) (hB : IsIntegralLocalMatrix₂ Bm) (i j : Fin N) : Valued.v ((A * Bm) i j) ≤ E := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]; exact (mul_le_of_le_one_right' (hB l j)).trans (hA i l)

omit hK in
theorem bound_mulL {A Bm : Matrix (Fin N) (Fin N) (Ew k w)} {E : WithZero (Multiplicative ℤ)}
    (hA : IsIntegralLocalMatrix₂ A) (hB : ∀ i j, Valued.v (Bm i j) ≤ E) (i j : Fin N) : Valued.v ((A * Bm) i j) ≤ E := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]; exact (mul_le_of_le_one_left' (hA i l)).trans (hB l j)

theorem slope_bound {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) : ∃ R : ℕ, ∀ r, R ≤ r → ∀ (u : MM (C := C) ψ) (c : UnitarySimilitudeGroupType B C),
    IsUOperatorElement ψ E₀ r u c → c ∈ Subgroup.center (UnitarySimilitudeGroupType B C) → ∀ m : MM (C := C) ψ, ct K ψ φ (m * u⁻¹) ≠ 0 →
    Slope ψ m.1 := by
  obtain ⟨s, hs⟩ := hfin K hφ
  choose M₁ hM₁ using fun δ : UnitarySimilitudeGroupType B C ⧸ K => exists_bound fun r l => (cwG ψ δ.out).val r l
  choose M₂ hM₂ using fun δ : UnitarySimilitudeGroupType B C ⧸ K => exists_bound fun r l => ((cwG ψ δ.out)⁻¹).val r l
  set c₀ : ℕ := ∑ δ ∈ s, (M₁ δ + M₂ δ)
  have hc₀ : ∀ δ ∈ s, M₁ δ ≤ c₀ ∧ M₂ δ ≤ c₀ := fun δ hδ => by
    have h : M₁ δ + M₂ δ ≤ c₀ := Finset.single_le_sum (f := fun δ => M₁ δ + M₂ δ) (fun _ _ => Nat.zero_le _) hδ
    constructor <;> omega
  refine ⟨2 * c₀ + 1, fun r hrr u c hu descentField1 m hne => ?_⟩
  obtain ⟨n, hn, hφn⟩ := exists_unipotent_of_globalConstantTerm_ne_zero₂ hφ hne
  set X : UnitarySimilitudeGroupType B C := (m * u⁻¹).1 with hX
  have hXM : X ∈ MM (C := C) ψ := (m * u⁻¹).2
  set δ : UnitarySimilitudeGroupType B C ⧸ K := ((n * X : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) with hδd
  have hδ : δ ∈ s := hs δ (by rw [hδd, isRightInvariantUnder_out K (hr K hφ)]; exact hφn)
  obtain ⟨a, ha, e⟩ := mk_out_mul K (n * X)
  have hκ := J.w_K hK ha
  have hgκ : cwG ψ n * cwG ψ X = cwG ψ δ.out * (cwG ψ a)⁻¹ := by
    rw [hδd, e, map_mul, mul_inv_cancel_right, map_mul]
  have hE : ∀ {M : ℕ}, M ≤ c₀ → WithZero.exp (M : ℤ) ≤ WithZero.exp (c₀ : ℤ) := fun h =>
    WithZero.exp_le_exp.2 (by exact_mod_cast h)
  have hY : ∀ i j, Valued.v ((cwG ψ n * cwG ψ X).val i j) ≤ WithZero.exp (c₀ : ℤ) := fun i j => by
    rw [hgκ, Units.val_mul]
    exact bound_mulR J (fun i j => (hM₁ δ i j).trans (hE (hc₀ δ hδ).1)) hκ.2 i j
  have hY' : ∀ i j, Valued.v (((cwG ψ n * cwG ψ X)⁻¹).val i j) ≤ WithZero.exp (c₀ : ℤ) := fun i j => by
    rw [hgκ, mul_inv_rev, inv_inv, Units.val_mul]
    exact bound_mulL J hκ.1 (fun i j => (hM₂ δ i j).trans (hE (hc₀ δ hδ).2)) i j
  have bx : IsBlockDiagonal₂ (cwG ψ X).val := by rw [val_splitComponentGL]; exact J.mem_levi_aux.1 hXM
  have hν := J.uni_w hn
  have hxij : ∀ i j, i ≠ 0 → Valued.v ((cwG ψ X).val i j) ≤ WithZero.exp (c₀ : ℤ) := fun i j hi => by
    have h1 := bd_uni_bd (a := 1) (b := (cwG ψ X).val) (ν := (cwG ψ n).val) bd_one.1 bx.1 hν i j (Or.inl hi)
    simp only [Matrix.one_mul] at h1
    rw [← h1, ← Units.val_mul]; exact hY i j
  have hx00 : Valued.v (((cwG ψ X)⁻¹).val 0 0) ≤ WithZero.exp (c₀ : ℤ) := by
    have h1 := bd_uni_bd (a := ((cwG ψ X)⁻¹).val) (b := 1) (ν := ((cwG ψ n)⁻¹).val) (bd_inv' bx).1 bd_one.1
      (uni_inv hν) 0 0 (Or.inr rfl)
    simp only [Matrix.mul_one] at h1
    have h2 := hY' 0 0
    rwa [mul_inv_rev, Units.val_mul, h1] at h2
  have hprod : (cwG ψ X).val 0 0 * ((cwG ψ X)⁻¹).val 0 0 = 1 := by
    rw [← mul_zero_zero_of_isBlockUpperTriangular (bd_inv' bx).1, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  have hm : m.1 = X * u.1 := by simp [hX]
  have hcwm : cw ψ m.1 = (cwG ψ X).val * cw ψ u.1 := by rw [hm, splitComponent_mul, val_splitComponentGL]
  have hub := J.mem_levi_aux.1 u.2
  have e00 : cw ψ m.1 0 0 = (cwG ψ X).val 0 0 * cw ψ u.1 0 0 := by rw [hcwm, mul_zero_zero_of_isBlockUpperTriangular hub.1]
  have eij : ∀ i j, j ≠ 0 → cw ψ m.1 i j = (cwG ψ X).val i j := fun i j hj => by
    rw [hcwm, J.u_diag hu, Matrix.mul_diagonal, if_neg hj, mul_one]
  refine ⟨inParabolic_of_mem_levi J m.2, fun i j hi hj => ?_⟩
  have ht : Valued.v (cw ψ u.1 0 0) = WithZero.exp (r : ℤ) := hu.2.2.1
  rw [e00, eij i j hj, map_mul, ht]
  have h1 : 1 ≤ Valued.v ((cwG ψ X).val 0 0) * WithZero.exp (c₀ : ℤ) := by
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v ((cwG ψ X).val 0 0) * Valued.v (((cwG ψ X)⁻¹).val 0 0) := by
          rw [← map_mul, hprod, map_one]
      _ ≤ _ := by gcongr
  calc Valued.v ((cwG ψ X).val i j) ≤ WithZero.exp (c₀ : ℤ) := hxij i j hi
    _ < WithZero.exp ((r : ℤ) - c₀) := WithZero.exp_lt_exp.2 (by omega)
    _ = 1 * WithZero.exp ((r : ℤ) - c₀) := (one_mul _).symm
    _ ≤ Valued.v ((cwG ψ X).val 0 0) * WithZero.exp (c₀ : ℤ) * WithZero.exp ((r : ℤ) - c₀) := by gcongr
    _ = _ := by rw [mul_assoc, ← WithZero.exp_add]; congr 2; ring
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1

theorem norm_lt_one_iff {k : Fld} [NumberField k] {w : Pl k} (x : Ew k w) : ‖x‖ < 1 ↔ Valued.v x < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  have e : Valued.v x = WithZero.exp (WithZero.log (Valued.v x)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm
  rw [SymplecticTransfer.norm_of_val w e, e]
  have hq := SymplecticTransfer.one_lt_residueCard₇ w
  rw [zpow_lt_one_iff_right₀ hq, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.log_exp]

theorem finite_doubleCoset_of_isOpen_isCompact {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (H : Subgroup Γ)
    (ho : IsOpen (H : Set Γ)) (hc : IsCompact (H : Set Γ)) (y : Γ) :
    {x : Γ ⧸ H | ∃ a ∈ H, x = ((a * y : Γ) : Γ ⧸ H)}.Finite := by
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 hc
  let L : Subgroup H := (H.comap (MulAut.conj y⁻¹).toMonoidHom).subgroupOf H
  have hcont : Continuous fun x : Γ => y⁻¹ * x * y⁻¹⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hLo : IsOpen (L : Set H) := (ho.preimage hcont).preimage continuous_subtype_val
  haveI : Finite (H ⧸ L) := Subgroup.quotient_finite_of_isOpen L hLo
  refine (Set.finite_range fun q : H ⧸ L => ((q.out.1 * y : Γ) : Γ ⧸ H)).subset ?_
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨((⟨a, ha⟩ : H) : H ⧸ L), ?_⟩
  obtain ⟨l, hl, e⟩ := mk_out_mul L ⟨a, ha⟩
  have hl' : y⁻¹ * l.1 * y ∈ H := by
    have := Subgroup.mem_subgroupOf.1 hl
    simpa using this
  dsimp only
  rw [e, Subgroup.coe_mul, QuotientGroup.eq]
  have : (a * l.1 * y)⁻¹ * (a * y) = (y⁻¹ * l.1 * y)⁻¹ := by group
  rw [this]; exact inv_mem hl'

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)}

theorem isOpen_parahoricLevel_of_continuous [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] (hc : Continuous (cwG (C := C) ψ)) (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) :
    IsOpen (LineStabiliser K ψ : Set (UnitarySimilitudeGroupType B C)) := by
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  have h1 : ∀ i : Fin N, IsOpen {a : UnitarySimilitudeGroupType B C | i ≠ 0 → Valued.v (cw ψ a i 0) < 1} := fun i => by
    by_cases hi : i = 0
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, forall_const]
      have : Continuous fun a : UnitarySimilitudeGroupType B C => cw ψ a i 0 :=
        (continuous_apply_apply i 0).comp (Units.continuous_val.comp hc)
      have h2 : IsOpen {x : Ew k w | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
      have h3 := h2.preimage this
      simpa only [Set.preimage_setOf_eq, norm_lt_one_iff] using h3
  have h2 : IsOpen ((K : Set (UnitarySimilitudeGroupType B C)) ∩ ⋂ i : Fin N, {a : UnitarySimilitudeGroupType B C | i ≠ 0 → Valued.v (cw ψ a i 0) < 1}) :=
    ho.inter (isOpen_iInter_of_finite h1)
  refine Filter.mem_of_superset (h2.mem_nhds ⟨one_mem _, Set.mem_iInter.2 fun i hi => ?_⟩) ?_
  · rw [splitComponent_one, Matrix.one_apply_ne hi, map_zero]; exact zero_lt_one
  · rintro a ⟨ha, ha'⟩
    exact Subgroup.subset_closure ⟨ha, fun i hi => Set.mem_iInter.1 ha' i hi⟩

theorem isCompact_parahoricLevel_of_continuous [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] (hc : Continuous (cwG (C := C) ψ)) (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C)))
    (hk : IsCompact (K : Set (UnitarySimilitudeGroupType B C))) : IsCompact (LineStabiliser K ψ : Set (UnitarySimilitudeGroupType B C)) :=
  hk.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_parahoricLevel_of_continuous hc ho)) parahoricLevel_le
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ)

def PP (K : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) (g : UnitarySimilitudeGroupType B C) : Prop :=
  ∃ m : MM (C := C) ψ, Slope ψ m.1 ∧ ∃ a ∈ LineStabiliser K ψ, ∃ b ∈ LineStabiliser K ψ, g = a * m.1 * b

def LeviFunctionExtension (K : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) (f : MM (C := C) ψ → ℤ) (g : UnitarySimilitudeGroupType B C) : ℤ :=
  if h : PP K ψ g then f h.choose else 0

include J hK

theorem leviFunction_aux_eq {f : MM (C := C) ψ → ℤ} (hf : HFn (K.subgroupOf (MM ψ)) f) {g : UnitarySimilitudeGroupType B C} {m : MM (C := C) ψ}
    (hm : Slope ψ m.1) {a b : UnitarySimilitudeGroupType B C} (ha : a ∈ LineStabiliser K ψ) (hb : b ∈ LineStabiliser K ψ) (e : g = a * m.1 * b) :
    LeviFunctionExtension K ψ f g = f m := by
  have hP : PP K ψ g := ⟨m, hm, a, ha, b, hb, e⟩
  rw [LeviFunctionExtension, dif_pos hP]
  obtain ⟨-, a₀, ha₀, b₀, hb₀, e₀⟩ := hP.choose_spec
  set m₀ := hP.choose
  have e1 : m₀.1 = (a₀⁻¹ * a) * m.1 * (b * b₀⁻¹) := by
    have : a₀ * m₀.1 * b₀ = a * m.1 * b := e₀.symm.trans e
    calc m₀.1 = a₀⁻¹ * (a₀ * m₀.1 * b₀) * b₀⁻¹ := by group
      _ = _ := by rw [this]; group
  obtain ⟨x, hx, y, hy, xm, ym, e2⟩ := parahoricLevel_doubleCoset_inter_levi J hK (mul_mem (inv_mem ha₀) ha) (mul_mem hb (inv_mem hb₀))
    m.2 m₀.2 e1
  have e3 : m₀ = (⟨x, xm⟩ : MM (C := C) ψ) * m * ⟨y, ym⟩ := Subtype.ext e2
  have hxK : (⟨x, xm⟩ : MM (C := C) ψ) ∈ K.subgroupOf (MM ψ) := Subgroup.mem_subgroupOf.2 hx
  have hyK : (⟨y, ym⟩ : MM (C := C) ψ) ∈ K.subgroupOf (MM ψ) := Subgroup.mem_subgroupOf.2 hy
  rw [e3, (hf.1 _ hyK _).2, (hf.1 _ hxK _).1]

theorem leviFunction_aux_ne {f : MM (C := C) ψ → ℤ} {g : UnitarySimilitudeGroupType B C} (h : LeviFunctionExtension K ψ f g ≠ 0) : PP K ψ g := by
  by_contra hc; exact h (by rw [LeviFunctionExtension, dif_neg hc])

theorem ext_exists [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] (hc : Continuous (cwG (C := C) ψ))
    (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hk : IsCompact (K : Set (UnitarySimilitudeGroupType B C))) {f : MM (C := C) ψ → ℤ}
    (hf : HFn (K.subgroupOf (MM ψ)) f) (hsl : ∀ m, f m ≠ 0 → Slope ψ m.1) : ∃ F, Ext K ψ f F := by
  have hinv : ∀ {a g : UnitarySimilitudeGroupType B C}, a ∈ LineStabiliser K ψ → PP K ψ (a * g) → PP K ψ g := by
    rintro a g ha ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩
    exact ⟨m, hm, a⁻¹ * a₀, mul_mem (inv_mem ha) ha₀, b₀, hb₀, by
      have h : g = a⁻¹ * (a * g) := by group
      rw [h, e]; group⟩
  have hinv' : ∀ {a g : UnitarySimilitudeGroupType B C}, a ∈ LineStabiliser K ψ → PP K ψ (g * a) → PP K ψ g := by
    rintro a g ha ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩
    exact ⟨m, hm, a₀, ha₀, b₀ * a⁻¹, mul_mem hb₀ (inv_mem ha), by
      rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
  refine ⟨LeviFunctionExtension K ψ f, hf, hsl, ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩, fun m hm => ?_, fun g hg => ?_⟩
  · by_cases hP : PP K ψ g
    · obtain ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩ := hP
      rw [leviFunction_aux_eq J hK hf hm ha₀ hb₀ e, leviFunction_aux_eq J hK hf hm (mul_mem ha ha₀) hb₀ (by rw [e]; group)]
    · rw [LeviFunctionExtension, LeviFunctionExtension, dif_neg hP, dif_neg fun h => hP (hinv ha h)]
  · by_cases hP : PP K ψ g
    · obtain ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩ := hP
      rw [leviFunction_aux_eq J hK hf hm ha₀ hb₀ e, leviFunction_aux_eq J hK hf hm ha₀ (mul_mem hb₀ ha) (by rw [e]; group)]
    · rw [LeviFunctionExtension, LeviFunctionExtension, dif_neg hP, dif_neg fun h => hP (hinv' ha h)]
  · have hfin := hf.2.biUnion fun A _ => finite_doubleCoset_of_isOpen_isCompact (LineStabiliser K ψ) (isOpen_parahoricLevel_of_continuous hc ho) (isCompact_parahoricLevel_of_continuous hc ho hk) A.out.1
    refine hfin.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    obtain ⟨m, hm, a₀, ha₀, b₀, hb₀, e⟩ := leviFunction_aux_ne J hK hx
    rw [leviFunction_aux_eq J hK hf hm ha₀ hb₀ e] at hx
    refine Set.mem_biUnion (x := ((m : MM (C := C) ψ ⧸ K.subgroupOf (MM ψ)))) ?_ ?_
    · simp only [Set.mem_ofPred_eq]
      rwa [isRightInvariantUnder_out _ (hr _ hf)]
    · obtain ⟨κ, hκ, eκ⟩ := mk_out_mul (K.subgroupOf (MM ψ)) m
      have hκP : κ.1 ∈ LineStabiliser K ψ := mem_parahoricLevel_of_mem_of_mem_levi J (Subgroup.mem_subgroupOf.1 hκ) κ.2
      refine ⟨a₀, ha₀, ?_⟩
      rw [← QuotientGroup.out_eq' x, e, QuotientGroup.mk_mul_of_mem _ hb₀, eκ, Subgroup.coe_mul, ← mul_assoc,
        QuotientGroup.mk_mul_of_mem _ hκP]
  · exact leviFunction_aux_eq J hK hf hm (one_mem _) (one_mem _) (by simp)
  · obtain ⟨m, hm, a, ha, b, hb, e⟩ := leviFunction_aux_ne J hK hg
    exact ⟨a, ha, b, hb, m, hm, e⟩
end B1
end UnitarySimilitudeShimura
end
end
