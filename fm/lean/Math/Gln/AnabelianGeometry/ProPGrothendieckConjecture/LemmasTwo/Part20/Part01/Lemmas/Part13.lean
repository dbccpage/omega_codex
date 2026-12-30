import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part12

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {O N : Subgroup Q}

theorem formEigenspace_apply_conj_pow {δ : Q} {θ : ℂ_[p]} {f : Q → ℂ_[p]} (hf : f ∈ formEigenspace N δ θ) (j : ℕ) (x : Q) :
    f (δ ^ j * x * (δ ^ j)⁻¹) = θ ^ j * f x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : δ ^ (j + 1) * x * (δ ^ (j + 1))⁻¹ = δ * (δ ^ j * x * (δ ^ j)⁻¹) * δ⁻¹ := by
      rw [pow_succ']; group
    rw [this, hf.2, ih, pow_succ']; ring

theorem j2_z0 {δ : Q} {θ : ℂ_[p]} {f : Q → ℂ_[p]} (hf : f ∈ formEigenspace N δ θ) (t : θ - 1 ≠ 0) {w : Q}
    (h : δ * w * δ⁻¹ = w) : f w = 0 := by
  have := hf.2 w
  rw [h] at this
  exact (mul_eq_zero.1 (by linear_combination -this : (θ - 1) * f w = 0)).resolve_left t

def cocycleOfForm (δ : Q) (θ : ℂ_[p]) (n : ℕ) (f : Q → ℂ_[p]) : O → ℂ_[p] := fun y =>
  ∑ k ∈ Finset.range n, θ ^ k * f ((δ ^ k)⁻¹ * y)

structure j2K (O N : Subgroup Q) (k : MulAut Q) : Prop where
  co : Continuous k
  oo : ∀ x, k x ∈ O ↔ x ∈ O
  nn : ∀ y ∈ O, k y * y⁻¹ ∈ N

theorem j2K.n {k : MulAut Q} (K : j2K O N k) (le : N ≤ O) (x : Q) : k x ∈ N ↔ x ∈ N :=
  ⟨fun h => by simpa using N.mul_mem (N.inv_mem (K.nn x ((K.oo x).1 (le h)))) h,
    fun h => by simpa using N.mul_mem (K.nn x (le h)) h⟩

theorem j2K.mul {k k' : MulAut Q} (K : j2K O N k) (K' : j2K O N k') : j2K O N (k * k') :=
  ⟨K.co.comp K'.co, fun x => ((K.oo _).trans (K'.oo x)), fun y hy => by
    have := N.mul_mem (K.nn _ ((K'.oo y).2 hy)) (K'.nn y hy)
    simpa [mul_assoc] using this⟩

theorem j2K.pow {k : MulAut Q} (K : j2K O N k) (b : ℕ) : j2K O N (k ^ b) := by
  induction b with
  | zero => exact ⟨continuous_id, fun _ => Iff.rfl, fun y _ => by simp⟩
  | succ b ih => rw [pow_succ]; exact ih.mul K

variable {ψ : O →* ℂ_[p]} {d : O} {θ : ℂ_[p]} {n : ℕ} (S : j2S O N ψ d θ n)
include S

theorem j2S.mem (y : O) (i : ℕ) : ((d : Q) ^ i)⁻¹ * y ∈ N ↔ ψ y = θ ^ i := by
  have := S.ke ((d ^ i)⁻¹ * y)
  have h0 : θ ^ i ≠ 0 := pow_ne_zero _ (S.pr.ne_zero (by have := S.n1; omega))
  rw [map_mul, map_inv, map_pow, S.dd, inv_mul_eq_one₀ h0] at this
  exact this.trans eq_comm

theorem cocycleOfForm_apply {f : Q → ℂ_[p]} (hf : f ∈ formEigenspace N (d : Q) θ) (y : O) (i : ℕ) (h : ψ y = θ ^ i) :
    cocycleOfForm (d : Q) θ n f y = θ ^ i * f (((d : Q) ^ i)⁻¹ * y) := by
  have hk0 : i % n < n := Nat.mod_lt _ (by have := S.n1; omega)
  have e0 : θ ^ (i % n) = θ ^ i := by
    conv_rhs => rw [← Nat.mod_add_div i n, pow_add, pow_mul, S.pr.pow_eq_one, one_pow, mul_one]
  unfold cocycleOfForm
  rw [Finset.sum_eq_single (i % n)]
  · rw [e0]
    congr 1
    have m1 := (S.mem y (i % n)).2 (h.trans e0.symm)
    have m2 := (S.mem y i).2 h
    have hw : ((d : Q) ^ (i % n))⁻¹ * y = (((d : Q) ^ (i % n))⁻¹ * (d : Q) ^ i) * (((d : Q) ^ i)⁻¹ * y) := by
      group
    have mw : ((d : Q) ^ (i % n))⁻¹ * (d : Q) ^ i ∈ N := by
      have := N.mul_mem m1 (N.inv_mem m2)
      simpa [mul_assoc] using this
    rw [hw, hf.1.2.2 _ mw _ m2, j2_z0 hf S.t1 (by group), zero_add]
  · intro k hk hne
    rw [hf.1.2.1 _ fun m => hne (S.pr.pow_inj (Finset.mem_range.1 hk) hk0
      (((S.mem y k).1 m).symm.trans (h.trans e0.symm))), mul_zero]
  · intro hn
    exact absurd (Finset.mem_range.2 hk0) hn

theorem cocycleOfForm_mem_cocycles {f : Q → ℂ_[p]} (hf : f ∈ formEigenspace N (d : Q) θ) : cocycleOfForm (O := O) (d : Q) θ n f ∈ ContinuousTwistedCocycles ψ := by
  refine mem_cocycles_iff_continuous_and_map_mul.2 ⟨continuous_finsetSum _ fun k _ => continuous_const.mul
    (hf.1.1.comp (continuous_const.mul continuous_subtype_val)), fun u v => ?_⟩
  obtain ⟨i, hi⟩ := S.im u
  obtain ⟨j, hj⟩ := S.im v
  rw [cocycleOfForm_apply S hf u i hi, cocycleOfForm_apply S hf v j hj,
    cocycleOfForm_apply S hf (u * v) (i + j) (by rw [map_mul, hi, hj, pow_add]), hi]
  have m1 := (S.mem u i).2 hi
  have m2 := (S.mem v j).2 hj
  have m3 : ((d : Q) ^ j)⁻¹ * (((d : Q) ^ i)⁻¹ * u) * (d : Q) ^ j ∈ N := by
    have := S.nm (inv_mem (pow_mem d.2 j)) m1
    simpa using this
  have e : ((d : Q) ^ (i + j))⁻¹ * ((u * v : O) : Q) =
      (((d : Q) ^ j)⁻¹ * (((d : Q) ^ i)⁻¹ * u) * (d : Q) ^ j) * (((d : Q) ^ j)⁻¹ * v) := by
    rw [pow_add, Subgroup.coe_mul]; group
  have h2 := formEigenspace_apply_conj_pow hf j (((d : Q) ^ j)⁻¹ * (((d : Q) ^ i)⁻¹ * u) * (d : Q) ^ j)
  rw [show (d : Q) ^ j * (((d : Q) ^ j)⁻¹ * (((d : Q) ^ i)⁻¹ * u) * (d : Q) ^ j) * ((d : Q) ^ j)⁻¹ =
    ((d : Q) ^ i)⁻¹ * u by group] at h2
  rw [e, hf.1.2.2 _ m3 _ m2, h2, pow_add]
  ring

theorem restrictExtendByZero_cocycleOfForm {f : Q → ℂ_[p]} (hf : f ∈ formEigenspace N (d : Q) θ) : j2R S.le (cocycleOfForm (d : Q) θ n f) = f := by
  funext x
  by_cases m : x ∈ N
  · rw [restrictExtendByZero_of_mem _ _ m, cocycleOfForm_apply S hf ⟨x, S.le m⟩ 0 (by rw [pow_zero]; exact (S.ke _).1 m)]
    simp
  · rw [restrictExtendByZero_of_not_mem _ _ m, hf.1.2.1 x m]

theorem j2_eq : ∃ Ξ : IR.TwistedFirstCohomology ψ ≃ₗ[ℂ_[p]] formEigenspace N (d : Q) θ,
    ∀ c : ContinuousTwistedCocycles ψ, (Ξ (Submodule.Quotient.mk c)).1 = j2R S.le c.1 := by
  let r : ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] formEigenspace N (d : Q) θ :=
    (j2R S.le ∘ₗ (ContinuousTwistedCocycles ψ).subtype).codRestrict _ fun c => restrictExtendByZero_mem_formEigenspace S c.2
  have hr : (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ) ≤ LinearMap.ker r := fun c hc =>
    LinearMap.mem_ker.2 (Subtype.ext ((j2_ker S c.2).2 hc))
  refine ⟨LinearEquiv.ofBijective (((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).liftQ r hr) ⟨?_, fun f => ?_⟩,
    fun c => rfl⟩
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ fun c hc =>
      (j2_ker S c.2).1 (congrArg Subtype.val (LinearMap.mem_ker.1 hc))
  · exact ⟨Submodule.Quotient.mk ⟨_, cocycleOfForm_mem_cocycles S f.2⟩, Subtype.ext (restrictExtendByZero_cocycleOfForm S f.2)⟩

theorem bounding_iff_restrictExtendByZero_eq_zero {A : Subgroup Q} (hA : ∃ z : O, z.1 ∈ A ∧ ψ z ≠ 1) {c : O → ℂ_[p]} (hc : c ∈ ContinuousTwistedCocycles ψ) :
    (∀ y z : O, y.1 ∈ A → z.1 ∈ A → c y * (ψ z - 1) = c z * (ψ y - 1)) ↔
      ∀ x ∈ A, j2R S.le c x = 0 := by
  obtain ⟨-, c2⟩ := mem_cocycles_iff_continuous_and_map_mul.1 hc
  constructor
  · intro h x hx
    by_cases m : x ∈ N
    · obtain ⟨z, hz, z1⟩ := hA
      have := h ⟨x, S.le m⟩ z hx hz
      rw [(S.ke ⟨x, S.le m⟩).1 m, sub_self, mul_zero] at this
      rw [restrictExtendByZero_of_mem _ _ m]
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 z1)
    · exact restrictExtendByZero_of_not_mem _ _ m
  · intro h y z hy hz
    have hk : (y * z * y⁻¹ * z⁻¹).1 ∈ N := (S.ke _).2 (by
      have hy := j2_ne ψ y
      have hz := j2_ne ψ z
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      field_simp)
    exact j2_cm c2 y z ((restrictExtendByZero_of_mem S.le c hk).symm.trans
      (h _ (A.mul_mem (A.mul_mem (A.mul_mem hy hz) (A.inv_mem hy)) (A.inv_mem hz))))

theorem comp_mem_cocycles_and_restrictExtendByZero_comp {k : MulAut Q} (K : j2K O N k) (ck : O → O) (h : ∀ y, (ck y).1 = k y) {c : O → ℂ_[p]}
    (hc : c ∈ ContinuousTwistedCocycles ψ) : c ∘ ck ∈ ContinuousTwistedCocycles ψ ∧ j2R S.le (c ∘ ck) = j2R S.le c ∘ k := by
  obtain ⟨c1, c2⟩ := mem_cocycles_iff_continuous_and_map_mul.1 hc
  have hm : ∀ u v, ck (u * v) = ck u * ck v := fun u v => Subtype.ext (by
    rw [h, Subgroup.coe_mul, Subgroup.coe_mul, h, h, map_mul])
  have hψ : ∀ u, ψ (ck u) = ψ u := fun u => by
    have := (S.ke (ck u * u⁻¹)).1 (by
      have := K.nn u u.2
      rwa [← h] at this)
    rwa [map_mul, map_inv, mul_inv_eq_one₀ (j2_ne ψ u)] at this
  have hcc : Continuous ck := Topology.IsInducing.subtypeVal.continuous_iff.2 (by
    exact (K.co.comp continuous_subtype_val).congr fun y => (h y).symm)
  refine ⟨mem_cocycles_iff_continuous_and_map_mul.2 ⟨c1.comp hcc, fun u v => ?_⟩, funext fun x => ?_⟩
  · simp only [Function.comp_apply, hm, c2, hψ]
  · by_cases m : x ∈ N
    · rw [restrictExtendByZero_of_mem _ _ m, Function.comp_apply, Function.comp_apply, restrictExtendByZero_of_mem _ _ ((K.n S.le x).2 m)]
      exact congrArg c (Subtype.ext (h _))
    · rw [restrictExtendByZero_of_not_mem _ _ m, Function.comp_apply, restrictExtendByZero_of_not_mem _ _ (mt (K.n S.le x).1 m)]

theorem j2_kl {k : MulAut Q} (K : j2K O N k) {f : Q → ℂ_[p]} (hf : f ∈ formEigenspace N (d : Q) θ) :
    f ∘ k ∈ formEigenspace N (d : Q) θ := by
  have := comp_mem_cocycles_and_restrictExtendByZero_comp S K (fun y => ⟨k y, (K.oo y).2 y.2⟩) (fun _ => rfl) (cocycleOfForm_mem_cocycles S hf)
  rw [← restrictExtendByZero_cocycleOfForm S hf, ← this.2]
  exact restrictExtendByZero_mem_formEigenspace S this.1
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
