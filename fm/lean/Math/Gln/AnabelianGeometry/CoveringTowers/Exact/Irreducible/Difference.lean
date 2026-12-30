import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Johnson
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.LatticeCocycle

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility.LatticeCocycle

open Characters MulAut

variable {p g k b : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}
  {N : Subgroup Φ.group} [N.Normal] {s η : DualModule Φ} (X : LatticeCocycle N s η k b)

theorem smul_pow_smul (r : X.R) (m : ℕ) (a : X.A) : r • X.t ^ m • a = X.t ^ m • r • a := by
  rw [smul_smul, smul_smul, (X.commute r).pow_left m]

theorem exists_nsmul_eq (a : X.A) : ∃ a' : X.A, p • a = X.t • X.t • a' := by
  obtain ⟨r, hr⟩ := X.sq_dvd
  exact ⟨r • a, by rw [← Nat.cast_smul_eq_nsmul X.R, hr, sq, mul_smul, mul_smul]⟩

theorem exists_eq_pow_smul (T : Module.End X.R X.A) (m : ℕ)
    (h : ∀ u, ∃ a, T (X.z u) = X.t ^ m • a) : ∃ B : Module.End X.R X.A, ∀ a, T a = X.t ^ m • B a := by
  let τ : Module.End X.R X.A := ⟨⟨(X.t ^ m • ·), smul_add _⟩, fun r a => (X.smul_pow_smul r m a).symm⟩
  have hT : ⊤ ≤ (LinearMap.range τ).comap T := X.span_eq_top.ge.trans <|
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun u => (h u).imp fun _ => Eq.symm
  let T' := T.codRestrict (LinearMap.range τ) fun _ => hT trivial
  exact ⟨(LinearEquiv.ofInjective τ (X.regular.pow m)).symm ∘ₗ T', fun a =>
    (LinearEquiv.ofInjective_symm_apply τ (h := X.regular.pow m) (T' a)).symm⟩

def functionals : Submodule (ZMod p) (X.A →+ ZMod p) where
  carrier := {ℓ | ∀ a, ℓ (X.t • a) = 0}
  zero_mem' _ := rfl
  add_mem' h h' a := by simp [h a, h' a]
  smul_mem' c _ h a := by simp [h a]

variable {X}

theorem apply_smul (ℓ : X.functionals) {r : X.R} {c : ZMod p} (h : X.t ∣ r - c.val) (a : X.A) :
    ℓ.1 (r • a) = c * ℓ.1 a := by
  obtain ⟨r', hr⟩ := h
  rw [eq_add_of_sub_eq hr, add_smul, map_add, mul_smul, ℓ.2, zero_add, Nat.cast_smul_eq_nsmul,
    map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem apply_pow_smul (ℓ : X.functionals) (a : X.A) : ∀ m : ℕ, ℓ.1 (X.t ^ m • a) = 0 ^ m * ℓ.1 a
  | 0 => by simp
  | m + 1 => by rw [pow_succ', mul_smul, ℓ.2]; simp

theorem exists_eq_smul {a : X.A} (h : ∀ ℓ : X.functionals, ℓ.1 a = 0) : ∃ a', a = X.t • a' := by
  let B := (DistribSMul.toAddMonoidHom X.A X.t).range
  let _ : Module (ZMod p) (X.A ⧸ B) := QuotientAddGroup.zmodModule fun a =>
    let ⟨_, e⟩ := X.exists_nsmul_eq a; ⟨_, e.symm⟩
  refine Exists.imp (fun _ => Eq.symm) ((QuotientAddGroup.eq_zero_iff (N := B) a).1 ?_)
  have sep (V : Type) [AddCommGroup V] [Module (ZMod p) V] (v : V)
      (hv : ∀ f : V →+ ZMod p, f v = 0) : v = 0 :=
    (Module.forall_dual_apply_eq_zero_iff (ZMod p) v).1 fun f => hv f.toAddMonoidHom
  refine sep (X.A ⧸ B) _ fun f => ?_
  exact h ⟨f.comp (QuotientAddGroup.mk' B), fun a' =>
    (congrArg f ((QuotientAddGroup.eq_zero_iff (N := B) _).2 ⟨a', rfl⟩)).trans f.map_zero⟩

def transpose (B : Module.End X.R X.A) (ℓ : X.functionals) : X.functionals :=
  ⟨ℓ.1.comp B.toAddMonoidHom, fun a => (congrArg ℓ.1 (B.map_smul _ a)).trans (ℓ.2 _)⟩

def coordinateOf {y : derived Φ.kernel 1 → X.A} {d : derived Φ.kernel 1 → derived Φ.kernel 1 → X.A}
    (hy : HasDefect (DistribSMul.toAddMonoidHom X.A X.t) y d) :
    X.functionals →ₗ[ZMod p] DualModule Φ where
  toFun ℓ := .mk (fun u => ℓ.1 (y u)) (hy.continuous _) fun u v => by
    rw [hy.map_mul, map_add, map_add]
    exact add_eq_left.2 (ℓ.2 _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (X)

theorem hasDefect : HasDefect (DistribSMul.toAddMonoidHom X.A X.t) X.z fun u v => X.δ u • X.z v :=
  ⟨X.regular, X.exists_nsmul_eq, X.continuous, X.map_mul⟩

def coordinate : X.functionals →ₗ[ZMod p] DualModule Φ := coordinateOf X.hasDefect

theorem rank_range_le (κ : X.functionals →ₗ[ZMod p] DualModule Φ) :
    Module.rank (ZMod p) (LinearMap.range κ) ≤ b :=
  (_root_.rank_range_le κ).trans ((Submodule.rank_le _).trans X.rank_le)

omit [Fact p.Prime] in
private theorem commutator_mem {c : Φ.group} (hc : c ∈ magnusCentralizer N) (u : derived Φ.kernel 1) :
    (conjNormal c u * u⁻¹ : derived Φ.kernel 1).1 ∈ normalFrattini p (derived Φ.kernel 1) :=
  mem_centralizerModulo.1 hc.1 u (derived_kernel_le Φ 1 u.2)

theorem exists_johnson_coordinate {c : Φ.group} (hc : c ∈ magnusCentralizer N) :
    ∃ B : Module.End X.R X.A, (∀ u, X.z (conjNormal c u * u⁻¹) = X.t • B (X.z u)) ∧
      ∀ ℓ, johnson c s (X.coordinate ℓ) = X.coordinate (transpose B ℓ) := by
  obtain ⟨T, hT⟩ := X.commutator c hc
  obtain ⟨B, hB⟩ := X.exists_eq_pow_smul T 1 fun u => by
    rw [← hT, pow_one]
    exact X.hasDefect.exists_eq (.refl _) (commutator_mem hc u)
  simp only [hB, pow_one] at hT
  refine ⟨B, hT, fun ℓ => Characters.ext fun u => Eq.symm ?_⟩
  refine (X.hasDefect.apply_eq_johnson (.refl _) hc.1 ℓ.1 ℓ.2 s (X.coordinate ℓ) 0 0
    (fun u v => ?_) (u := u) rfl (hT u)).trans (by simp)
  exact (apply_smul ℓ (X.dvd_sub u) _).trans (add_eq_left.2 (mul_zero _)).symm

theorem exists_johnson_difference {x : Φ.group} (hx : x ∈ N)
    (hfix : ∀ ℓ, act x (X.coordinate ℓ) = X.coordinate ℓ) {m : ℕ} (hm : m ≤ k)
    {y : derived Φ.kernel 1 → X.A} (hy : ∀ u, X.z (conjNormal x u) - X.z u = X.t ^ m • y u) :
    ∃ κ : X.functionals →ₗ[ZMod p] DualModule Φ, (∀ ℓ u, κ ℓ u = ℓ.1 (y u)) ∧
      ∀ c ∈ magnusCentralizer N, ∀ ℓ, ∃ ℓ₁ ℓ₂,
        johnson c s (κ ℓ) + johnson c ((0 : ZMod p) ^ (k - m) • (act x⁻¹ η - η)) (X.coordinate ℓ) =
          κ ℓ₁ + X.coordinate ℓ₂ ∧ ((∀ ℓ, johnson c s (X.coordinate ℓ) = 0) → ℓ₁ = 0) := by
  replace hfix (ℓ : X.functionals) (u) : ℓ.1 (X.z (conjNormal x u)) = ℓ.1 (X.z u) :=
    (act_eq_self_iff _).1 (hfix ℓ) u
  choose r hr hrη using X.conj_sub x hx
  have hd : HasDefect (DistribSMul.toAddMonoidHom X.A X.t) y fun u v =>
      X.δ u • y v + X.t ^ (k - m) • r u • X.z (conjNormal x v) := by
    refine ⟨X.regular, X.exists_nsmul_eq, X.continuous_difference x m y hy, fun u v => X.regular.pow m ?_⟩
    change X.t ^ m • y (u * v) = X.t ^ m • (y u + y v + X.t • _)
    rw [smul_add, smul_add, ← X.smul_pow_smul X.t, smul_add, ← X.smul_pow_smul (X.δ u),
      smul_smul (X.t ^ m), ← pow_add, Nat.add_sub_cancel' hm, smul_smul (X.t ^ k), ← hr]
    simp only [← hy, _root_.map_mul, X.map_mul, smul_add, smul_sub, sub_smul]
    abel
  refine ⟨coordinateOf hd, fun _ _ => rfl, fun c hc ℓ => ?_⟩
  obtain ⟨B, hB, hjB⟩ := X.exists_johnson_coordinate hc
  obtain ⟨B', hB', -⟩ := X.exists_johnson_coordinate
    (Subgroup.Normal.conj_mem (H := magnusCentralizer N) inferInstance c hc x)
  choose a ha using fun u => hd.exists_eq (.refl _) (commutator_mem hc u)
  have key (u) : (B' - B) (X.z (conjNormal x u)) = X.t ^ m • (a u - B (y u)) := X.regular <| by
    have e : conjNormal x (conjNormal c u * u⁻¹) =
        conjNormal (x * c * x⁻¹) (conjNormal x u) * (conjNormal x u)⁻¹ := by simp
    have h := hy (conjNormal c u * u⁻¹)
    rw [e, hB', hB, ha, DistribSMul.toAddMonoidHom_apply, ← X.smul_pow_smul] at h
    change X.t • _ = X.t • _
    rw [smul_sub, smul_sub, ← h, ← B.map_smul (X.t ^ m), ← hy]
    simp only [LinearMap.sub_apply, map_sub, smul_sub]
    abel
  obtain ⟨C, hC⟩ := X.exists_eq_pow_smul (B' - B) m
    ((conjNormal x).surjective.forall.2 fun u => ⟨_, key u⟩)
  refine ⟨transpose B ℓ, transpose C ℓ, Characters.ext fun u => ?_, fun h => ?_⟩
  · refine (hd.apply_eq_johnson (.refl _) hc.1 ℓ.1 ℓ.2 _ _ _ _ (fun u v => ?_) (u := u) rfl
      (ha u)).symm.trans ?_
    · rw [map_add, apply_smul ℓ (X.dvd_sub u), apply_pow_smul, apply_smul ℓ (hrη u), hfix, ← mul_assoc,
        ← act_inv_apply]
      rfl
    · rw [eq_add_of_sub_eq' (X.regular.pow m ((key u).symm.trans (hC _))), map_add]
      exact congrArg _ (hfix (transpose C ℓ) u)
  · obtain ⟨B₁, hB₁⟩ := X.exists_eq_pow_smul B 1 fun u => by
      rw [pow_one]
      exact exists_eq_smul fun ℓ => DFunLike.congr_fun ((hjB ℓ).symm.trans (h ℓ)) u
    rw [pow_one] at hB₁
    exact Subtype.ext (AddMonoidHom.ext fun a => (congrArg ℓ.1 (hB₁ a)).trans (ℓ.2 _))

theorem exists_difference_pow {x : Φ.group} {m : ℕ} {y : derived Φ.kernel 1 → X.A}
    (hy : ∀ u, X.z (conjNormal x u) - X.z u = X.t ^ m • y u)
    (hfix : ∀ (ℓ : X.functionals) u, ℓ.1 (y (conjNormal x u)) = ℓ.1 (y u)) (u : derived Φ.kernel 1) :
    ∃ a, X.z (conjNormal (x ^ p) u) - X.z u = X.t ^ (m + 1) • a := by
  have h (j : ℕ) : ∃ a, X.z (conjNormal (x ^ j) u) - X.z u = X.t ^ m • a ∧
      ∀ ℓ : X.functionals, ℓ.1 a = j * ℓ.1 (y u) := by
    induction j generalizing u with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨a, ha, hℓ⟩ := ih (conjNormal x u)
      refine ⟨a + y u, ?_, fun ℓ => by simp [hℓ, hfix, add_mul]⟩
      rw [smul_add, ← ha, ← hy, pow_succ, _root_.map_mul, MulAut.mul_apply, sub_add_sub_cancel]
  obtain ⟨a, ha, hℓ⟩ := h p
  obtain ⟨a, rfl⟩ := exists_eq_smul (a := a) fun ℓ => by simp [hℓ]
  exact ⟨a, by rw [ha, pow_succ, mul_smul]⟩

theorem coordinate_mem_and_exists_difference {S : Finset (DualModule Φ)}
    (hS : ∀ A : Submodule (ZMod p) (DualModule Φ), Module.rank (ZMod p) A ≤ (b + b : ℕ) →
      (∀ a ∈ johnsonOperators Φ (magnusCentralizer N) s, ∀ t ∈ A, a t ∈ A) → ∀ t ∈ A, t ∈ S)
    {x : Φ.group} (hx : x ∈ N) (hfix : ∀ j : ℕ, ∀ t ∈ S, act (x ^ j) t = t) :
    (∀ ℓ, X.coordinate ℓ ∈ S) ∧
      ∀ m ≤ k, ∀ u, ∃ a, X.z (conjNormal (x ^ p ^ m) u) - X.z u = X.t ^ m • a := by
  have mem (κ : X.functionals →ₗ[ZMod p] DualModule Φ)
      (hκ : ∀ c ∈ magnusCentralizer N, ∀ ℓ, ∃ ℓ₁ ℓ₂, johnson c s (κ ℓ) = κ ℓ₁ + X.coordinate ℓ₂) :
      ∀ t ∈ LinearMap.range κ ⊔ LinearMap.range X.coordinate, t ∈ S := by
    refine hS _ ((Submodule.rank_add_le_rank_add_rank _ _).trans ?_) ?_
    · rw [Nat.cast_add]
      exact add_le_add (X.rank_range_le _) (X.rank_range_le _)
    rintro _ ⟨c, hc, rfl⟩ t ht
    obtain ⟨_, ⟨ℓ, rfl⟩, _, ⟨ℓ', rfl⟩, rfl⟩ := Submodule.mem_sup.1 ht
    obtain ⟨ℓ₁, ℓ₂, e⟩ := hκ c hc ℓ
    obtain ⟨B, -, e'⟩ := X.exists_johnson_coordinate hc
    rw [map_add, e, e', add_assoc, ← map_add]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  have h₀ (ℓ) : X.coordinate ℓ ∈ S :=
    mem 0 (fun _ _ _ => ⟨0, 0, by simp⟩) _ (Submodule.mem_sup_right ⟨ℓ, rfl⟩)
  refine ⟨h₀, fun m hm => ?_⟩
  induction m with
  | zero => exact fun u => ⟨_, by rw [pow_zero X.t, one_smul]⟩
  | succ m ih =>
    choose y hy using ih (by omega)
    obtain ⟨κ, hκ, hj⟩ := X.exists_johnson_difference (N.pow_mem hx _) (fun ℓ => hfix _ _ (h₀ ℓ))
      (by omega) hy
    rw [pow_succ p, pow_mul]
    refine X.exists_difference_pow hy fun ℓ u => ?_
    rw [← hκ, ← hκ]
    refine (act_eq_self_iff _).1 (hfix _ _ (mem κ (fun c hc ℓ => ?_) _ (Submodule.mem_sup_left ⟨ℓ, rfl⟩))) u
    obtain ⟨ℓ₁, ℓ₂, e, -⟩ := hj c hc ℓ
    exact ⟨ℓ₁, ℓ₂, by simpa [zero_pow (show k - m ≠ 0 by omega)] using e⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility.LatticeCocycle
