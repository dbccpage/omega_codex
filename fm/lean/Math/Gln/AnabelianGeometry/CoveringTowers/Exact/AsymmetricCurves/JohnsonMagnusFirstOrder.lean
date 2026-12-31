import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model
import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.CupPrimitives
import Gln.AnabelianGeometry.CoveringTowers.First.Irreducible

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open Function Matrix First Characters Tower.Profinite
open PowerSeries (X constantCoeff coeff)
open scoped PowerSeries

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} {M : Model Φ}
  {c : Φ.group}

theorem bracket_mul (a x y : Φ.kernel) :
    M.bracket a (x * y) = M.bracket a x + Iwasawa.of p (Layer.mk _ x) • M.bracket a y := by
  rw [Model.bracket, Model.bracket, Model.bracket, ← M.inner, ← M.hom_conj, ← toAdd_mul, ← map_mul]
  exact congrArg (fun z => (M.hom z).toAdd) (Subtype.ext (by simp [mul_assoc]))

theorem bracket_swap (x y : Φ.kernel) : M.bracket x y = -M.bracket y x := by
  rw [Model.bracket, Model.bracket, ← toAdd_inv, ← map_inv]
  exact congrArg (fun z => (M.hom z).toAdd) (Subtype.ext (by simp [mul_assoc]))

theorem bracket_of_mem (a : Φ.kernel) {x y : Φ.kernel} (h : (x * y⁻¹).1 ∈ derived Φ.kernel 1) :
    M.bracket a x = (Iwasawa.of p (Layer.mk _ a) - 1) • (M.hom ⟨_, h⟩).toAdd + M.bracket a y := by
  conv_lhs => rw [← inv_mul_cancel_right x y, bracket_mul, Layer.mk_eq_one_iff.2 h, map_one, one_smul]
  rw [sub_smul, one_smul, ← M.inner, ← M.hom_conj, sub_eq_add_neg, ← toAdd_inv, ← toAdd_mul, ← map_inv, ← map_mul]
  rfl

theorem smul_bracket (a x y : Φ.kernel) : (Iwasawa.of p (Layer.mk _ a) - 1) • M.bracket x y =
    (Iwasawa.of p (Layer.mk _ x) - 1) • M.bracket a y - (Iwasawa.of p (Layer.mk _ y) - 1) • M.bracket a x := by
  have e : (x * y * (y * x)⁻¹).1 = x.1 * y.1 * x.1⁻¹ * y.1⁻¹ := by simp [mul_assoc]
  have h := bracket_of_mem (M := M) a (e ▸ commutator_mem_derived x.2 y.2)
  simp only [bracket_mul, e] at h
  rw [← Model.bracket] at h
  linear_combination (norm := module) -h

theorem exists_bracket_conj (hc : c ∈ torelli Φ) (a x : Φ.kernel) : ∃ v, M.bracket a (MulAut.conjNormal c x) =
    M.action.rep c (M.bracket a x) + (Iwasawa.of p (Layer.mk _ x) - 1) • v := by
  have e : M.action.rep c (M.bracket a x) = M.bracket (MulAut.conjNormal c a) (MulAut.conjNormal c x) := by
    rw [Model.bracket, ← M.hom_conj]
    exact congrArg (fun z => (M.hom z).toAdd) (Subtype.ext (by simp [mul_assoc]))
  have h : (MulAut.conjNormal c a * a⁻¹).1 ∈ derived Φ.kernel 1 :=
    Layer.mk_eq_one_iff.1 (by simp [mk_conj_of_mem_torelli hc])
  refine ⟨(M.hom ⟨_, h⟩).toAdd, ?_⟩
  rw [e, bracket_swap (MulAut.conjNormal c a), bracket_of_mem _ h, mk_conj_of_mem_torelli hc, bracket_swap a]
  abel

variable {ξ : Layer Φ.kernel →ₜ* Multiplicative ℤ_[p]}

theorem coeff_one_point_of (x : Layer Φ.kernel) : coeff 1 (point ξ (Iwasawa.of p x)) = (ξ x).toAdd.toZMod := by
  obtain ⟨u, hu, h⟩ := exists_point_of_sub_one ξ x
  simpa [h] using congr(coeff 1 $hu)

section Form

variable (κ : M.complex.module →ₛₗ[point ξ] (ZMod p)⟦X⟧) (a : Φ.kernel)

open PowerSeries.WithPiTopology in
theorem continuous_coeff_hom (j : ℕ) : Continuous fun y => coeff j (κ (M.hom y).toAdd) := by
  have : Continuous (point ξ) := continuous_of_continuousAt_zero _ <|
    (tendsto_iff_coeff_tendsto ..).2 fun d => tendsto_nhds_of_eventually_eq <|
      (eventually_pow_dvd_point ξ (d + 1)).mono fun a h => by
        simpa using PowerSeries.X_pow_dvd_iff.1 h d d.lt_succ_self
  exact (continuous_coeff _ j).comp <| (IsModuleTopology.continuous_of_linearMapₛₗ this κ).comp M.hom.continuous

theorem continuous_coeff_bracket (j : ℕ) : Continuous fun x => coeff j (κ (M.bracket a x)) :=
  (continuous_coeff_hom κ j).comp (Continuous.subtype_mk (by fun_prop) _)

def cocycleCharacter : Characters p Φ.kernel :=
  mk (fun x => constantCoeff (κ (M.bracket a x))) (by simpa using continuous_coeff_bracket κ a 0) fun x y => by
    simp [bracket_mul, constantCoeff_point]

theorem cocycleCharacter_apply (x : Φ.kernel) : cocycleCharacter κ a x = constantCoeff (κ (M.bracket a x)) := rfl

theorem cocycleCharacter_self : cocycleCharacter κ a a = 0 := by
  have : M.bracket a a = 0 := congrArg Multiplicative.toAdd ((M.hom_eq_one _).2 (by simp))
  simp [cocycleCharacter_apply, this]

variable {s : Characters p Φ.kernel} (hs : ∀ x, (ξ (Layer.mk _ x)).toAdd.toZMod = s x)
include hs

theorem isCupPrimitive_coeff : IsCupPrimitive s (cocycleCharacter κ a) fun x => coeff 1 (κ (M.bracket a x)) :=
  ⟨continuous_coeff_bracket κ a 1, fun x y => by
    simp [bracket_mul, PowerSeries.coeff_one_mul, constantCoeff_point, coeff_one_point_of, hs, cocycleCharacter_apply]
    ring⟩

variable {κ a}

theorem constantCoeff_eq_zero (ha : s a ≠ 0) (h : cocycleCharacter κ a = 0) (v : M.complex.module) :
    constantCoeff (κ v) = 0 := by
  replace h (x) : constantCoeff (κ (M.bracket a x)) = 0 := congr($h x)
  let u : Characters p (derived Φ.kernel 1) :=
    mk (fun y => constantCoeff (κ (M.hom y).toAdd)) (by simpa using continuous_coeff_hom κ 0) (by simp)
  obtain ⟨y, rfl⟩ := M.exists_hom_eq v
  refine u.mem_ker.1 <| (derived_one_le_iff (u.isOpenIn_ker.isClosed (isClosed_derived_kernel Φ 1))).2
    (fun x hx y hy => (u.mem_ker (x := ⟨_, commutator_mem_derived hx hy⟩)).2 ?_) y.2
  show constantCoeff (κ (M.bracket ⟨x, hx⟩ ⟨y, hy⟩)) = 0
  simpa [PowerSeries.coeff_one_mul, constantCoeff_point, coeff_one_point_of, hs, h, ha] using
    congr(coeff 1 (κ $(smul_bracket (M := M) a ⟨x, hx⟩ ⟨y, hy⟩)))

theorem apply_conj_eq (hc : c ∈ torelli Φ) {m : (ZMod p)⟦X⟧}
    (hm : ∀ v, ∃ b, κ (M.action.rep c v) = m * κ v + X ^ 2 * b) {h : Φ.kernel → ZMod p}
    (hh : IsCupPrimitive s (cocycleCharacter κ a) h) {x : Φ.kernel} (hx : s x = 0)
    (hx' : cocycleCharacter κ a x = 0) : h (MulAut.conjNormal c x) = h x := by
  by_cases! zero : ∀ y, cocycleCharacter κ a y = 0
  · exact character_conj hc (mk h hh.1 fun x y => by simpa [zero] using hh.2 x y) x
  choose b hm using hm
  choose v hv using exists_bracket_conj (M := M) hc a
  obtain ⟨y, hy⟩ := zero
  have one : constantCoeff m = 1 := (mul_eq_right₀ hy).1 <| by
    simpa [cocycleCharacter_apply, hv, hm, constantCoeff_point] using character_conj hc (cocycleCharacter κ a) y
  obtain ⟨u, hu⟩ := hh.exists_sub (isCupPrimitive_coeff κ a hs)
  rw [cocycleCharacter_apply] at hx'
  simpa [hu, hv, hm, PowerSeries.coeff_one_mul, PowerSeries.coeff_X_pow, constantCoeff_point, coeff_one_point_of,
    hs, hx, hx', one] using character_conj hc u x

end Form

variable [NeZero n] {H : Subgroup Φ.group} (V : FibreLattice M.action (point ξ) X H n)

theorem exists_equivariant : ∃ k : M.complex.module →ₛₗ[point ξ] Fin n ⊕ Fin n → (ZMod p)⟦X⟧,
    (∀ (e : H) v, k (M.action.rep e v) = V.rep e *ᵥ k v) ∧ ∃ v i, ¬X ∣ k v i := by
  by_cases! h : ∃ v i, ¬X ∣ V.hom v i
  · exact ⟨V.hom, V.hom_rep, h⟩
  choose k hk using h
  replace hk (v) : (X : (ZMod p)⟦X⟧) • k v = V.hom v := (funext (hk v)).symm
  have cancel := smul_right_injective (Fin n ⊕ Fin n → (ZMod p)⟦X⟧) (PowerSeries.X_ne_zero (R := ZMod p))
  refine ⟨⟨⟨k, fun v w => cancel (by simp [hk])⟩, fun a v => cancel (by simp [smul_comm X (point ξ a), hk])⟩,
    fun e v => cancel (by simp [← mulVec_smul, hk, V.hom_rep]), ?_⟩
  by_contra! h
  have : Submodule.span _ (Set.range V.hom) ≤
      Submodule.comap (LinearMap.proj (.inl 0)) (Ideal.span {(X : (ZMod p)⟦X⟧) * X}) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun v =>
      Ideal.mem_span_singleton.2 (hk v ▸ mul_dvd_mul_left X (h v _))
  exact PowerSeries.X_prime.not_dvd_one <|
    (mul_dvd_mul_iff_left PowerSeries.X_ne_zero).1 (Ideal.mem_span_singleton.1 (this (V.smul_mem 1)))

theorem apply_conj_eq_of_mem_level (hg : g = n + 1)
    (full : ∀ v, ∃ (e : H) (m : ZMod p), m ≠ 0 ∧ ScalarLevel.reduce (V.rep e) = m • Symplectic.transvection v 1)
    {s t : Characters p Φ.kernel} (hs : ∀ x, (ξ (Layer.mk _ x)).toAdd.toZMod = s x) {c : H}
    (hc : c.1 ∈ torelli Φ) (scalar : c ∈ ScalarLevel.level (F := ZMod p) V.rep 2) {h : Φ.kernel → ZMod p}
    (hh : IsCupPrimitive s t h) {a x : Φ.kernel} (ha : s a ≠ 0) (ha' : t a = 0) (hx : s x = 0) (hx' : t x = 0) :
    h (MulAut.conjNormal c.1 x) = h x := by
  obtain ⟨k, hk, v, i, hv⟩ := exists_equivariant V
  obtain ⟨κ, hκ⟩ : ∃ κ : (Fin n ⊕ Fin n → ZMod p) → M.complex.module →ₛₗ[point ξ] (ZMod p)⟦X⟧,
      ∀ l v, κ l v = PowerSeries.C ∘ l ⬝ᵥ k v :=
    ⟨fun l => ⟨⟨(PowerSeries.C ∘ l ⬝ᵥ k ·), by simp⟩, by simp⟩, fun _ _ => rfl⟩
  have reduce (l v) : constantCoeff (κ l v) = l ⬝ᵥ constantCoeff ∘ k v := by simp [hκ, dotProduct]
  let ψ : (Fin n ⊕ Fin n → ZMod p) →ₗ[ZMod p] Characters p Φ.kernel :=
    ⟨⟨fun l => cocycleCharacter (κ l) a, fun _ _ => by ext; simp [cocycleCharacter_apply, reduce]⟩,
      fun _ _ => by ext; simp [cocycleCharacter_apply, reduce]⟩
  have hψ : Injective ψ := (injective_iff_map_eq_zero ψ).2 fun l hl => by_contra fun h0 => by
    have zero (v) := (reduce l v).symm.trans (constantCoeff_eq_zero hs ha hl v)
    obtain ⟨u, hu⟩ := Symplectic.exists_form_eq_dotProduct l
    obtain ⟨w, hw, hw'⟩ := Symplectic.exists_isUnit_form (v := constantCoeff ∘ k v) (w := u)
      ⟨i, Ne.isUnit (mt PowerSeries.X_dvd_iff.2 hv)⟩ (Symplectic.exists_isUnit_of_ne_zero fun e =>
        h0 (dotProduct_eq_zero _ fun z => by simp [← hu, e, Symplectic.form]))
    obtain ⟨e, m, hm, he⟩ := full w
    have : constantCoeff ∘ k (M.action.rep e v) = ScalarLevel.reduce (V.rep e) *ᵥ (constantCoeff ∘ k v) :=
      hk e v ▸ funext (RingHom.map_mulVec _ _ _)
    rw [Symplectic.form_swap, hu, IsUnit.neg_iff] at hw'
    simpa [this, he, smul_mulVec, Symplectic.transvection_mulVec, zero v, hm, hw.ne_zero, hw'.ne_zero] using
      zero (M.action.rep e v)
  obtain ⟨l, rfl⟩ := mem_range_of_isCupPrimitive (by simp; omega) hψ ha (fun l => cocycleCharacter_self (κ l) a)
    (fun l => ⟨_, isCupPrimitive_coeff (κ l) a hs⟩) hh ha'
  obtain ⟨m, B, scalar⟩ := scalar
  exact apply_conj_eq (κ := κ l) (m := m) hs hc
    (fun v => ⟨PowerSeries.C ∘ l ⬝ᵥ B *ᵥ k v, by simp [hκ, hk, scalar, add_mulVec, smul_mulVec]⟩) hh hx hx'

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
