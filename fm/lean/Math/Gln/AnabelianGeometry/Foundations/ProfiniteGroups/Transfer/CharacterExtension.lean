import Mathlib

namespace PadicSections
namespace G

theorem exists_mul_zpow_of_mem_sup_zpowers {G : Type} [Group G] (N : Subgroup G) [N.Normal] (g x : G)
    (hx : x ∈ N ⊔ Subgroup.zpowers g) : ∃ n ∈ N, ∃ i : ℤ, x = n * g ^ i := by
  have h : x ∈ ((N ⊔ Subgroup.zpowers g : Subgroup G) : Set G) := hx
  rw [Subgroup.normal_mul] at h
  obtain ⟨n, hn, z, hz, rfl⟩ := h
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  exact ⟨n, hn, i, rfl⟩

theorem map_mul_zpow_pow {G M : Type} [Group G] [CommGroup M] (N : Subgroup G) (g : G)
    (hc : ∀ n ∈ N, g * n = n * g) (k : ℕ) (hk : ∀ x : G, x ^ k ∈ N) (ψ : N →* M)
    (n : G) (hn : n ∈ N) (i : ℤ) :
    ψ ⟨(n * g ^ i) ^ k, hk _⟩ = ψ ⟨n, hn⟩ ^ k * ψ ⟨g ^ k, hk g⟩ ^ i := by
  have hcm : Commute n (g ^ i) := (Commute.symm (show Commute g n from hc n hn)).zpow_right i
  have hgi : (g ^ i) ^ k = (g ^ k) ^ i := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have e : (⟨(n * g ^ i) ^ k, hk _⟩ : N) = ⟨n, hn⟩ ^ k * ⟨g ^ k, hk g⟩ ^ i := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_zpow]
    rw [hcm.mul_pow, hgi]
  rw [e, map_mul, map_pow, map_zpow]

noncomputable def powerCharacterExtension {G M : Type} [Group G] [CommGroup M] (N : Subgroup G)
    (hN : N.Normal) (g : G) (hc : ∀ n ∈ N, g * n = n * g) (k : ℕ) (hk : ∀ x : G, x ^ k ∈ N)
    (ψ : N →* M) : (N ⊔ Subgroup.zpowers g : Subgroup G) →* M where
  toFun x := ψ ⟨(x : G) ^ k, hk _⟩
  map_one' := by
    have e : (⟨((1 : (N ⊔ Subgroup.zpowers g : Subgroup G)) : G) ^ k, hk _⟩ : N) = 1 :=
      Subtype.ext (by simp)
    rw [e, map_one]
  map_mul' x y := by
    have key : ∀ a b : G, a = b → ψ ⟨a ^ k, hk a⟩ = ψ ⟨b ^ k, hk b⟩ := by
      rintro a b rfl; rfl
    obtain ⟨n, hn, i, hx⟩ := exists_mul_zpow_of_mem_sup_zpowers N g x.1 x.2
    obtain ⟨m, hm, j, hy⟩ := exists_mul_zpow_of_mem_sup_zpowers N g y.1 y.2
    have e : ((x * y : (N ⊔ Subgroup.zpowers g : Subgroup G)) : G) = n * m * g ^ (i + j) := by
      have h1 : g ^ i * m = m * g ^ i := (Commute.zpow_left (show Commute g m from hc m hm) i).eq
      rw [Subgroup.coe_mul, hx, hy, zpow_add, mul_assoc n, ← mul_assoc (g ^ i), h1]
      simp only [mul_assoc]
    show ψ _ = ψ _ * ψ _
    rw [key _ _ e, key _ _ hx, key _ _ hy, map_mul_zpow_pow N g hc k hk ψ _ (N.mul_mem hn hm),
      map_mul_zpow_pow N g hc k hk ψ _ hn, map_mul_zpow_pow N g hc k hk ψ _ hm]
    rw [show (⟨n * m, N.mul_mem hn hm⟩ : N) = ⟨n, hn⟩ * ⟨m, hm⟩ from rfl, map_mul, mul_pow,
      zpow_add, mul_mul_mul_comm]

theorem powerCharacterExtension_inclusion {G M : Type} [Group G] [CommGroup M] (N : Subgroup G)
    (hN : N.Normal) (g : G) (hc : ∀ n ∈ N, g * n = n * g) (k : ℕ) (hk : ∀ x : G, x ^ k ∈ N)
    (ψ : N →* M) (n : N) :
    powerCharacterExtension N hN g hc k hk ψ (Subgroup.inclusion le_sup_left n) = ψ n ^ k := by
  rw [← map_pow]
  show ψ _ = ψ _
  congr 1

theorem isOpen_ker_powerCharacterExtension {G M : Type} [Group G] [CommGroup M] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G)
    (hN : N.Normal) (g : G) (hc : ∀ n ∈ N, g * n = n * g) (k : ℕ) (hk : ∀ x : G, x ^ k ∈ N)
    (hNo : IsOpen (N : Set G)) (ψ : N →* M) (hψ : IsOpen ((ψ.ker : Subgroup N) : Set N)) :
    IsOpen (((powerCharacterExtension N hN g hc k hk ψ).ker :
      Subgroup (N ⊔ Subgroup.zpowers g : Subgroup G)) : Set (N ⊔ Subgroup.zpowers g : Subgroup G)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hW : IsOpen (Subtype.val '' ((ψ.ker : Subgroup N) : Set N)) :=
    hNo.isOpenMap_subtype_val _ hψ
  have hV := hW.preimage (continuous_subtype_val (p := fun x => x ∈ N ⊔ Subgroup.zpowers g))
  refine Filter.mem_of_superset (hV.mem_nhds ⟨1, Subgroup.one_mem _, rfl⟩) ?_
  rintro x ⟨n, hn, hnx⟩
  have hx : x = Subgroup.inclusion le_sup_left n := Subtype.ext hnx.symm
  change powerCharacterExtension N hN g hc k hk ψ x = 1
  rw [hx, powerCharacterExtension_inclusion]
  rw [SetLike.mem_coe, MonoidHom.mem_ker] at hn
  rw [hn, one_pow]

end G
end PadicSections
