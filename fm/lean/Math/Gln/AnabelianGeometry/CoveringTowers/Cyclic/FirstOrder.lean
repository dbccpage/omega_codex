import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Coresolution
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.QuasiRegular

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Submodule

variable {S M V W : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup V] [Module S V]
  [AddCommGroup W] [Module S W] {σ : S ≃+* S} {p d : ℕ} {I J : Ideal S}

variable (σ p I J) in
structure IsFixedLocus : Prop extends IsRegularIdeal J where
  augmentation_ne_top : I ≠ ⊤
  sub_mem : ∀ a, σ a - a ∈ J
  sum_mem : ∀ t ∈ J, ∑ i ∈ .range p, σ^[i] t ∈ J ^ 2
  nakayama : ∀ A : Ideal S, (∀ a ∈ A, σ a ∈ A) → A ⊔ J = I → A = I
  no_root : ∀ α β : S, IsUnit α →
    ∃ (k : ℕ) (c : S), (p : S) ^ k - c * ∑ i ∈ .range p, α ^ i * β ^ (p - 1 - i) ∈ I

namespace FixedLocus

variable (hσ : ∀ a, σ a - a ∈ J)
include hσ

theorem map_mem_smul (Φ : V →ₛₗ[(σ : S →+* S)] W) {N : Submodule S V} {N' : Submodule S W}
    (hN : ∀ y ∈ N, Φ y ∈ N') : ∀ y ∈ J • N, Φ y ∈ J • N' := fun _ hy =>
  smul_induction_on hy (fun a ha y hy => by
    rw [map_smulₛₗ]
    exact smul_mem_smul ((J.sub_mem_iff_left ha).1 (hσ a)) (hN y hy))
    fun _ _ h h' => by rw [map_add]; exact add_mem h h'

theorem map_mem (Φ : V →ₛₗ[(σ : S →+* S)] W) :
    ∀ y ∈ J • (⊤ : Submodule S V), Φ y ∈ J • (⊤ : Submodule S W) :=
  map_mem_smul hσ Φ fun _ _ => trivial

omit hσ in
theorem map_mem_sup {Φ : V →ₛₗ[(σ : S →+* S)] V} {Ψ : W →ₛₗ[(σ : S →+* S)] W} {f : V →ₗ[S] W}
    (hf : ∀ y, Ψ (f y) = f (Φ y)) {N : Submodule S W} (hN : ∀ y ∈ N, Ψ y ∈ N) :
    ∀ y ∈ LinearMap.range f ⊔ N, Ψ y ∈ LinearMap.range f ⊔ N := fun _ hy => by
  obtain ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩ := mem_sup.1 hy
  rw [map_add, hf]
  exact add_mem_sup ⟨_, rfl⟩ (hN z hz)

theorem exists_linear {n : ℕ} (Φ : (Fin n → S) →ₛₗ[(σ : S →+* S)] W) :
    ∃ Ψ : (Fin n → S) →ₗ[S] W, ∀ y, Φ y - Ψ y ∈ J • (⊤ : Submodule S W) := by
  refine ⟨Fintype.linearCombination S fun i => Φ (Pi.single i 1), fun y => ?_⟩
  nth_rw 1 [pi_eq_sum_univ' y]
  simp only [map_sum, map_smulₛₗ, Fintype.linearCombination_apply, ← Finset.sum_sub_distrib, ← sub_smul]
  exact sum_mem fun i _ => smul_mem_smul (hσ _) trivial

theorem iterate_sub_mem {Φ : V →ₛₗ[(σ : S →+* S)] V} {N : Submodule S V} (hN : ∀ y ∈ N, Φ y ∈ N)
    {z : V} (hz : ∀ t ∈ J, t • z ∈ N) {β : S} (h : Φ z - β • z ∈ N) (i : ℕ) :
    Φ^[i] z - β ^ i • z ∈ N := by
  induction i with
  | zero => simp
  | succ i ih =>
    convert add_mem (add_mem (hN _ ih) (N.smul_mem (σ (β ^ i)) h))
      (N.smul_mem β (hz _ (hσ (β ^ i)))) using 1
    simp only [Function.iterate_succ_apply', map_sub, map_smulₛₗ, RingHom.coe_coe]
    module

end FixedLocus

namespace Coresolution

open FixedLocus

variable {F : Coresolution S M}

variable (F σ) in
structure ChainMap where
  zero : (Fin F.n₀ → S) →ₛₗ[(σ : S →+* S)] Fin F.n₀ → S
  one : (Fin F.n₁ → S) →ₛₗ[(σ : S →+* S)] Fin F.n₁ → S
  two : (Fin F.n₂ → S) →ₛₗ[(σ : S →+* S)] Fin F.n₂ → S
  one_d : ∀ u, one (F.d₀ u) = F.d₀ (zero u)
  two_d : ∀ y, two (F.d₁ y) = F.d₁ (one y)

variable (F) in
theorem exists_semilinear_chainMap (φ : M →ₛₗ[(σ : S →+* S)] M) :
    ∃ Φ : F.ChainMap σ, ∀ m, Φ.zero (F.ι m) = F.ι (φ m) := by
  obtain ⟨Φ₀, h₀⟩ := F.dual.exists_semilinear_comp σ (F.ι.comp φ) (by simp)
  obtain ⟨Φ₁, h₁⟩ := F.dual₀.exists_semilinear_comp σ (F.d₀.comp Φ₀) (by simp [h₀, F.dual₀.comp])
  obtain ⟨Φ₂, h₂⟩ := F.dual₁.exists_semilinear_comp σ (F.d₁.comp Φ₁) (by simp [h₁, F.dual₁.comp])
  exact ⟨⟨Φ₀, Φ₁, Φ₂, h₁, h₂⟩, h₀⟩

def ChainMap.IsOnto (Φ : F.ChainMap σ) (J : Ideal S) : Prop :=
  ∀ y, F.d₁ y ∈ J • (⊤ : Submodule S _) →
    ∃ y', F.d₁ y' ∈ J • (⊤ : Submodule S _) ∧ y - Φ.one y' ∈ LinearMap.range F.d₀ ⊔ J • ⊤

variable (F) in
theorem exists_isOnto (hσ : ∀ a, σ a - a ∈ J) (φ : M ≃+ M) (hφ : ∀ (a : S) m, φ (a • m) = σ a • φ m) :
    ∃ Φ : F.ChainMap σ, Φ.IsOnto J := by
  obtain ⟨Φ, hΦ⟩ := F.exists_semilinear_chainMap (σ := σ) ⟨⟨φ, by simp⟩, by simp [hφ]⟩
  obtain ⟨Ψ, hΨ⟩ := F.exists_semilinear_chainMap (σ := σ.symm)
    ⟨⟨φ.symm, φ.symm.map_add⟩, fun a m => φ.injective (by simp [hφ])⟩
  have : RingHomCompTriple (σ.symm : S →+* S) (σ : S →+* S) (.id S) := ⟨σ.comp_symm⟩
  obtain ⟨h₀, e₀⟩ := F.dual₀.exists_comp (.id - Φ.zero.comp Ψ.zero) fun m =>
    sub_eq_zero.2 (by rw [LinearMap.comp_apply, hΨ, hΦ]; exact congrArg F.ι (φ.apply_symm_apply m).symm)
  obtain ⟨h₁, e₁⟩ := F.dual₁.exists_comp (.id - Φ.one.comp Ψ.one - F.d₀ ∘ₗ h₀)
    (by simp [e₀, ChainMap.one_d])
  refine ⟨Φ, fun y hy => ⟨Ψ.one y, ?_, mem_sup.2 ⟨_, ⟨h₀ y, rfl⟩, _, map_mem_smul_top h₁ hy, by simp [e₁]⟩⟩⟩
  rw [← Ψ.two_d]
  exact map_mem (fun a => by simpa using J.neg_mem (hσ (σ.symm a))) _ _ hy

theorem range_le_ker : LinearMap.range F.d₀ ≤ LinearMap.ker F.d₁ := by
  rintro _ ⟨u, rfl⟩
  exact F.dual₁.comp u

theorem d_mem_smul {A : Ideal S} {y} (hy : y ∈ LinearMap.range F.d₀ ⊔ A • ⊤) :
    F.d₁ y ∈ A • (LinearMap.range F.d₁ ⊔ J • ⊤) := by
  obtain ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩ := mem_sup.1 hy
  exact smul_mono le_rfl le_sup_left (mem_smul_range.2 ⟨z, hz, by simp [F.dual₁.comp]⟩)

namespace Cone

variable (K : F.Cone p I J d)

include K in
theorem le : J ≤ I := le_sup_right.trans K.span_b.le

theorem dotProduct_mem (c : Fin d → S) : c ⬝ᵥ K.b ∈ I :=
  K.span_b.le (mem_sup_left (Ideal.mem_span_range_iff_exists_fun.2 ⟨c, rfl⟩))

theorem smul_mem_iff {s : S} : s • K.x ∈ LinearMap.range F.d₀ ⊔ J • ⊤ ↔ s ∈ I := by
  constructor
  · intro h
    obtain ⟨_, ⟨u, rfl⟩, z, hz, e⟩ := mem_sup.1 h
    obtain ⟨c, hc, -⟩ := K.exact₂ s u (by simpa [← e] using hz)
    exact (I.sub_mem_iff_left (K.dotProduct_mem c)).1 (K.le hc)
  · intro h
    obtain ⟨a, ha, t, ht, rfl⟩ := mem_sup.1 (K.span_b.ge h)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
    exact mem_sup.2 ⟨_, ⟨K.v c, rfl⟩, _, sub_mem (smul_mem_smul ht (mem_top (x := K.x))) (K.d_v c),
      by rw [dotProduct]; module⟩

theorem exists_sub {y} (hy : y ∈ J • (⊤ : Submodule S _)) : ∃ K' : F.Cone p I J d, K'.x = K.x - y :=
  ⟨{ K with
    x := K.x - y
    d_v c := by convert add_mem (K.d_v c) (smul_mem _ (c ⬝ᵥ K.b) hy) using 1; module
    d_x := by rw [map_sub]; exact sub_mem K.d_x (map_mem_smul_top _ hy)
    exact₂ s u h := K.exact₂ s u (by convert sub_mem h (smul_mem _ s hy) using 1; module)
    exact₃ z h := (K.exact₃ z h).imp fun s hs => by
      convert add_mem hs (mem_sup_right (smul_mem _ s hy)) using 1; module }, rfl⟩

variable [IsLocalRing S] (h : IsFixedLocus σ p I J) {Φ : F.ChainMap σ} (hΦ : Φ.IsOnto J)
include h hΦ

theorem isUnit {α : S} (hα : Φ.one K.x - α • K.x ∈ LinearMap.range F.d₀ ⊔ J • ⊤) : IsUnit α := by
  obtain ⟨y, hy, e⟩ := hΦ _ K.d_x
  obtain ⟨s, hs⟩ := K.exact₃ y hy
  have : 1 - σ s * α ∈ I := K.smul_mem_iff.1 <| by
    convert add_mem (add_mem e (map_mem_sup Φ.one_d (map_mem h.sub_mem _) _ hs))
      (smul_mem _ (σ s) hα) using 1
    simp only [map_sub, map_smulₛₗ, RingHom.coe_coe]
    module
  exact isUnit_of_mul_isUnit_right (IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _
    (IsLocalRing.le_maximalIdeal h.augmentation_ne_top this))

theorem exists_eigenvalue : ∃ α : S, IsUnit α ∧ Φ.one K.x - α • K.x ∈ LinearMap.range F.d₀ ⊔ J • ⊤ :=
  (K.exact₃ _ (Φ.two_d _ ▸ map_mem h.sub_mem _ _ K.d_x)).imp fun _ hα => ⟨K.isUnit h hΦ hα, hα⟩

theorem d_mem : F.d₁ K.x ∈ J • (LinearMap.range F.d₁ ⊔ J • ⊤) := by
  set N := LinearMap.range F.d₁ ⊔ J • ⊤
  have hJN : J • ⊤ ≤ N := le_sup_right
  have hN : ∀ y ∈ N, Φ.two y ∈ N := map_mem_sup Φ.two_d (map_mem h.sub_mem _)
  obtain ⟨α, hu, hα⟩ := K.exists_eigenvalue h hΦ
  obtain ⟨Ψ₁, h₁⟩ := exists_linear h.sub_mem Φ.one
  obtain ⟨Ψ₂, h₂⟩ := exists_linear h.sub_mem Φ.two
  obtain ⟨β, hβ⟩ := K.scalar Ψ₁ Ψ₂ fun y => by
    simpa [Φ.two_d] using sub_mem (map_mem_smul_top F.d₁ (h₁ y)) (h₂ (F.d₁ y))
  have hsum : ∀ ξ ∈ J • (J • ⊤ : Submodule S _).comap F.d₂,
      ∑ i ∈ .range p, β ^ (p - 1 - i) • Φ.two^[i] ξ ∈ J • N := fun ξ hξ => by
    refine smul_induction_on hξ (fun t ht z hz => ?_) fun _ _ a b => by
      simpa only [iterate_map_add, smul_add, Finset.sum_add_distrib] using add_mem a b
    have e (i : ℕ) : Φ.two^[i] (t • z) = σ^[i] t • Φ.two^[i] z ∧ σ^[i] t ∈ J := by
      induction i with
      | zero => exact ⟨rfl, ht⟩
      | succ i ih =>
        simp only [Function.iterate_succ_apply', ih.1]
        exact ⟨by simp, (J.sub_mem_iff_left ih.2).1 (h.sub_mem _)⟩
    have h₃ : (∑ i ∈ .range p, σ^[i] t) • β ^ (p - 1) • z ∈ J • N :=
      smul_mono le_rfl hJN (by rw [← mul_smul J, ← sq]; exact smul_mem_smul (h.sum_mem t ht) trivial)
    rw [← sub_mem_iff_left _ h₃, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine sum_mem fun i hi => ?_
    convert smul_mem _ (β ^ (p - 1 - i)) (smul_mem_smul (e i).2 (iterate_sub_mem h.sub_mem hN (z := z)
      (fun t ht => hJN (smul_mem_smul ht trivial)) (β := β)
      (by simpa using add_mem (hJN (h₂ z)) (hβ z hz)) i)) using 1
    rw [(e i).1, ← pow_sub_mul_pow β (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))]
    module
  have hγ : (∑ i ∈ .range p, α ^ i * β ^ (p - 1 - i)) • F.d₁ K.x ∈ J • N := by
    have h₃ := hsum (F.d₁ K.x) (by
      simpa using h.mem_smul_comap (k := 1) F.d₂ le_rfl (x := F.d₁ K.x) (by simpa using K.d_x)
        (by simp [F.dual₂.comp]))
    rw [← sub_mem_iff_right _ h₃, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    convert smul_mem _ (β ^ (p - 1 - i)) (iterate_sub_mem h.sub_mem (map_mem_smul h.sub_mem _ hN)
      (fun t ht => smul_mem_smul ht (hJN K.d_x)) (β := α)
      (by simpa [Φ.two_d, N] using d_mem_smul (J := J) hα) i) using 1
    module
  obtain ⟨k, c, hk⟩ := h.no_root α β hu
  have hp : (p : S) ^ k • F.d₁ K.x ∈ J • N := by
    convert add_mem (d_mem_smul (J := J) (K.smul_mem_iff.2 hk)) (smul_mem _ c hγ) using 1
    rw [map_smul]
    module
  have h₄ := h.mem_smul_comap (k := 1) ((p : S) ^ k • .id) hJN (x := F.d₁ K.x) (by simpa using K.d_x)
    (by rwa [pow_one])
  refine smul_mono (pow_one J).le (fun z (hz : (p : S) ^ k • z ∈ N) => ?_) h₄
  clear hk hp h₄
  induction k with
  | zero => simpa using hz
  | succ k ih => exact ih (K.torsionFree _ (by rwa [smul_smul, ← pow_succ']))

include K in
theorem smul_comap_le :
    J • (J • ⊤ : Submodule S _).comap F.d₁ ≤ LinearMap.range F.d₀ ⊔ J • J • ⊤ := by
  obtain ⟨K, hK⟩ : ∃ K : F.Cone p I J d, F.d₁ K.x ∈ J • J • (⊤ : Submodule S _) := by
    have := K.d_mem h hΦ
    rw [Submodule.smul_sup] at this
    obtain ⟨w, hw, z, hz, e⟩ := mem_sup.1 this
    obtain ⟨y, hy, rfl⟩ := mem_smul_range.1 hw
    exact (K.exists_sub hy).imp fun K' hK' => by simpa [hK', ← e] using hz
  set B := LinearMap.range F.d₀ ⊔ J • J • ⊤
  have hB : B ≤ LinearMap.range F.d₀ ⊔ J • ⊤ := sup_le_sup_left smul_le_right _
  have h₁ : ∀ y ∈ J • (J • ⊤ : Submodule S _).comap F.d₁, ∃ t ∈ J, y - t • K.x ∈ B := fun y hy => by
    refine smul_induction_on hy (fun t ht z hz => ?_) ?_
    · obtain ⟨s, hs⟩ := K.exact₃ z hz
      have := smul_mem_smul ht hs
      rw [Submodule.smul_sup, smul_sub, smul_smul t] at this
      exact ⟨t * s, J.mul_mem_right _ ht, mem_sup_of_mem_smul_sup this⟩
    · rintro y z ⟨s, hs, a⟩ ⟨t, ht, b⟩
      exact ⟨s + t, add_mem hs ht, by convert add_mem a b using 1; module⟩
  have h₂ : ∀ y ∈ LinearMap.range F.d₀ ⊔ J • ⊤, F.d₁ y ∈ J • J • (⊤ : Submodule S _) →
      ∃ t ∈ J, y - t • K.x ∈ B := fun y hy hd => by
    obtain ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩ := mem_sup.1 hy
    obtain ⟨t, ht, e⟩ := h₁ z (by
      simpa using h.mem_smul_comap (k := 1) F.d₁ le_rfl (x := z) (by simpa using hz)
        (by simpa [F.dual₁.comp] using hd))
    exact ⟨t, ht, by rw [add_sub_assoc]; exact add_mem (mem_sup_left ⟨u, rfl⟩) e⟩
  have hA : B.comap (LinearMap.toSpanSingleton S _ K.x) = I := by
    refine h.nakayama _ (fun a (ha : a • K.x ∈ B) => ?_)
      (le_antisymm (sup_le (fun s hs => K.smul_mem_iff.1 (hB hs)) K.le) fun s hs => ?_)
    · obtain ⟨α, -, hα⟩ := K.exists_eigenvalue h hΦ
      obtain ⟨t, -, e⟩ := h₂ _ hα (by
        rw [map_sub, map_smul, ← Φ.two_d]
        exact sub_mem (map_mem_smul h.sub_mem _ (map_mem h.sub_mem _) _ hK) (smul_mem _ _ hK))
      rw [sub_sub, ← add_smul] at e
      refine (B.smul_mem_iff_of_isUnit (K.isUnit h hΦ (hB e)) (x := σ a • K.x)).1 ?_
      convert sub_mem (map_mem_sup Φ.one_d (map_mem_smul h.sub_mem _ (map_mem h.sub_mem _)) _ ha)
        (B.smul_mem (σ a) e) using 1
      simp only [map_smulₛₗ, RingHom.coe_coe]
      module
    · obtain ⟨t, ht, e⟩ := h₂ _ (K.smul_mem_iff.2 hs) (by rw [map_smul]; exact smul_mem _ _ hK)
      exact mem_sup.2 ⟨s - t, by rwa [← sub_smul] at e, t, ht, by ring⟩
  intro y hy
  obtain ⟨t, ht, e⟩ := h₁ y hy
  exact (B.sub_mem_iff_left (hA.ge (K.le ht))).1 e

include K in
theorem mem_sup_pow {k : ℕ} {y} (hy : y ∈ LinearMap.range F.d₀ ⊔ J • ⊤)
    (hd : F.d₁ y ∈ J ^ k • (⊤ : Submodule S _)) : y ∈ LinearMap.range F.d₀ ⊔ J ^ k • ⊤ :=
  h.mem_sup_pow (m := 1) range_le_ker (by simpa [sq, mul_smul] using K.smul_comap_le h hΦ)
    (by rwa [pow_one]) hd

variable [IsNoetherianRing S]

include K in
theorem mem_range {y} (hy : y ∈ LinearMap.range F.d₀ ⊔ J • ⊤) (hd : F.d₁ y = 0) :
    y ∈ LinearMap.range F.d₀ :=
  h.mem_of_forall fun _ => K.mem_sup_pow h hΦ hy (hd ▸ zero_mem _)

include K in
theorem exists_cocycle : ∃ K' : F.Cone p I J d, F.d₁ K'.x = 0 := by
  have key (k : ℕ) : F.d₁ K.x ∈ J • LinearMap.range F.d₁ ⊔ J ^ (k + 1) • ⊤ := by
    induction k with
    | zero => exact mem_sup_right (by simpa using K.d_x)
    | succ k ih =>
      obtain ⟨w, hw, z, hz, e⟩ := mem_sup.1 ih
      obtain ⟨y, -, rfl⟩ := mem_smul_range.1 hw
      have hz' : z = F.d₁ (K.x - y) := by simp [← e]
      have := h.mem_of_forall_smul_mem (N := LinearMap.range F.d₁ ⊔ J • ⊤) le_sup_right hz fun s hs => by
        rw [hz', ← map_smul]
        refine d_mem_smul (K.mem_sup_pow h hΦ (mem_sup_right (smul_mem_smul hs trivial)) ?_)
        rw [map_smul, ← hz', pow_succ', mul_smul]
        exact smul_mem_smul hs hz
      rw [Submodule.smul_sup, ← mul_smul, ← pow_succ] at this
      exact e ▸ add_mem (mem_sup_left hw)
        (mem_sup_of_mem_smul_sup (J := J ^ k) (by rwa [← mul_smul, ← pow_succ]))
  obtain ⟨y, hy, e⟩ := mem_smul_range.1 (h.mem_of_forall (N := J • LinearMap.range F.d₁)
    (x := F.d₁ K.x) fun | 0 => by simp [Ideal.map_top] | k + 1 => key k)
  exact (K.exists_sub hy).imp fun K' hK' => by simp [hK', e]

end Cone

end Coresolution

end MainClauses.AnabelianReciprocity.Tower.Cyclic
