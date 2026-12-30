import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.Defs
import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.HermiteTheorem

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations GaussianFoundations.Integers Filter Topology LanglandsGroupTheory
open GaussianFoundations.Ideles (Place primeClass)
open Maass.Legs (primesAbove CoverPoint eventually_primesAbove)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {Y Z : Flow} {N : Integers.Cover Θ Z} (Λ : Labels N F)

def incl : flow Λ →* Z := Λ.group.subtype

variable {Λ} in
theorem Unramified.mono {𝔭} {U V : Subgroup (flow Λ)} : Unramified 𝔭 U → U ≤ V → Unramified 𝔭 V :=
  fun ⟨p, _, _, x, a, l, f, h⟩ le => ⟨p, _, _, x, a, l, f, fun w m z => le (h w m z)⟩

variable [Integers.Large L]

theorem eventually_inf (ρ : flow Λ →ₜ* Y) (lie : Y.Lie) : ∀ᶠ 𝔭 in cofinite, ∀ U, Unramified 𝔭 U → Unramified 𝔭 (U ⊓ ρ.ker) := by
  obtain ⟨_, π, l, t, -⟩ := exists_through Λ.isOpen ρ Λ.cls lie lie_ideleClasses
  refine eventually_primesAbove.1 ((LanglandsGroupTheory.eventually_unramified N π l).mono fun q un 𝔭 b U ⟨p, _, _, x, a, l, f, h⟩ => ?_)
  obtain rfl := eq_of_primesAbove a b
  exact ⟨p, _, _, x, a, l, f, fun w m z => ⟨h w m z, (t 1 _ ((map_one π).trans (un x l _ m z).symm)).2.trans (map_one ρ)⟩⟩

theorem eventually_inertia : ∀ᶠ p in cofinite, ∀ V : Subgroup Z, V.FiniteIndex → (∀ g ∈ Λ.group, ∀ v ∈ V, g * v * g⁻¹ ∈ V) →
    (∀ 𝔭 ∈ primesAbove F p, Unramified 𝔭 (V.comap (incl Λ))) →
      ∀ (Ω : Lin) [Tensor Ω] (y : CoverPoint N Ω), Z.HasLength y.periods (Real.log p) → ∀ w ∈ y.periods, Z.pos w = 0 → w ∈ V.normalCore := by
  obtain ⟨_, π, lie, through, -⟩ := exists_through Λ.isOpen Λ.cls Λ.cls lie_ideleClasses lie_ideleClasses
  filter_upwards [Λ.eventually_good, LanglandsGroupTheory.eventually_unramified N π lie] with p good un V _ normal h Ω _ y l w m z g
  obtain ⟨j, pos, pow⟩ : ∃ j : ℕ, 0 < j ∧ ∀ z : Z, z ^ j ∈ V :=
    ⟨_, Nat.pos_of_ne_zero V.normalCore.index_ne_zero_of_finite, fun z => V.normalCore_le (V.normalCore.pow_index_mem z)⟩
  obtain ⟨θ, mθ, pθ⟩ := l.mem
  obtain ⟨𝔭, above, names⟩ := good.prime (IsFrobenius.conj ⟨pθ, _, _, y, mθ, l⟩ g)
  obtain ⟨q, _, _, x, a, k, ⟨u, mu, fu⟩, inert⟩ := h 𝔭 above
  obtain rfl := eq_of_primesAbove above a
  have same {a b} (m : a ∈ x.periods) (n : b ∈ x.periods) (e : Z.pos a = Z.pos b) : π a = π b ∧ (a ∈ V → b ∈ V) := by
    have m := mul_mem (inv_mem m) n
    have z : Z.pos (a⁻¹ * b) = 0 := by simp [e]
    have one := un x k _ m z
    exact ⟨by simpa [inv_mul_eq_one] using one, fun h => (V.mul_mem_cancel_left (inv_mem h)).1
      (inert ⟨_, (through 1 _ ((map_one π).trans one.symm)).1⟩ m z)⟩
  obtain ⟨τ, mτ, pτ⟩ := k.mem
  have fτ : IsFrobenius N p τ := ⟨pτ, _, _, x, mτ, k⟩
  have name {σ} (f : IsFrobenius N p σ) {a} {m n : ℕ} (pos : 0 < m) (t : Takes Λ.cls a ((primeClass 𝔭 : IdeleClasses F) ^ n)) (e : π a = π (σ ^ m)) :
      Λ.IsCycleOfPrime 𝔭 σ := have ⟨_, _, n⟩ := good.prime f; n.eq_of_takes pos (t.through through e) ▸ n
  obtain ⟨c, v, mv, pv, e⟩ := mem_classes k l pos (mul_mem (pow_mem mθ j) m) (by simp [pθ, z])
  have key : π ((g * θ * g⁻¹) ^ j) = π ((g * c * τ * (g * c)⁻¹) ^ j) := by
    have := congrArg π e
    simp only [map_mul, un y l w m z, mul_one, (same mv (pow_mem mτ j) (by simp [pv, pτ])).1] at this
    rw [conj_pow, conj_pow]
    simp only [map_mul, ← this, mul_inv_rev, mul_assoc]
  obtain ⟨i, mem⟩ := good.unique fτ
    (name fτ (n := 1) (primeDegree_pos 𝔭) ⟨u, rfl, by rw [fu.cls, pow_one]⟩ (same mu (pow_mem mτ _) (by simp [fu.pos, pτ, pnorm_eq_pow above])).1)
    (name (fτ.conj (g * c)) (Nat.mul_pos pos (primeDegree_pos 𝔭)) (names.takes.pow j) (by rw [pow_right_comm, pow_mul, map_pow, key, ← map_pow]))
  convert mul_mem (inv_mem (pow (g * θ * g⁻¹))) (normal _ mem _
    ((same (pow_mem mτ j) (mul_mem (mul_mem (inv_mem (zpow_mem mτ i)) mv) (zpow_mem mτ i)) (by simp [pv, pτ])).2 (pow τ))) using 1
  rw [conj_pow, eq_inv_mul_of_mul_eq e.symm]
  simp [mul_assoc]

theorem eventually_mem (eq : Equipped L) (abs : IsAbsolute N) {S : Set (Place F)} (fin : S ∈ cofinite) {n : ℕ} (ne : n ≠ 0) :
    ∀ᶠ z in 𝓝 1, ∀ V : Subgroup (flow Λ), V.Normal → IsOpen (V : Set (flow Λ)) → V.index ∣ n → (∀ 𝔭 ∈ S, Unramified 𝔭 V) → z ∈ V := by
  have emb : IsOpenEmbedding (incl Λ) := Λ.isOpen.isOpenEmbedding_subtypeVal
  filter_upwards [(emb.continuous.tendsto' 1 1 rfl).eventually (eventually_mem_of_unramified eq abs
    ((eventually_primesAbove.2 fin).and (eventually_inertia Λ)) (n * Module.finrank ℚ F).factorial_ne_zero)] with z h V normal o dvd un
  replace o : IsOpen (V.map (incl Λ) : Set Z) := emb.isOpenMap _ o
  have i := RayClassTheory.finiteIndex o
  refine (Subgroup.mem_map_iff_mem emb.injective).1 (Subgroup.normalCore_le _ (h _ inferInstance
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ o))) ?_
    fun p k => k.2 _ i ?_ fun 𝔭 m => (un 𝔭 (k.1 𝔭 m)).mono (V.le_comap_map _)))
  · rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker]
    refine (Subgroup.card_subgroup_dvd_card _).trans (Nat.card_perm.dvd.trans (Nat.factorial_dvd_factorial ?_))
    exact (Subgroup.index_map_subtype (H := Λ.group) V).trans_le (Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dvd) Λ.index.le)
  · rintro g m _ ⟨v, k, rfl⟩
    exact ⟨_, normal.conj_mem v k ⟨g, m⟩, rfl⟩

end FormsAsCovers.Close.Hermite
