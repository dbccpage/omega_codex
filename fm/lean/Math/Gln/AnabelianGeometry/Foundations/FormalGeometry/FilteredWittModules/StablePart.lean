import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import Gln.AnabelianGeometry.Foundations.GroupTheory.Commutation.Swap

noncomputable section

namespace PadicSections
namespace G
namespace StablePart₂

open TruncatedWittModel

variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

theorem pow_val (T : Module.End R A) (L : Submodule R A) (h : ∀ x ∈ L, T x ∈ L) (m : ℕ) (z : L) :
    (((T.restrict h) ^ m) z : A) = (T ^ m) z.1 := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    rfl

theorem mem_stabOn_iff (T : Module.End R A) (L : Submodule R A) (h : ∀ x ∈ L, T x ∈ L) (x : A) :
    x ∈ StabOn T L ↔ ∃ hx : x ∈ L, (⟨x, hx⟩ : L) ∈ StableImageTrace.stab (T.restrict h) := by
  unfold StabOn StableImageTrace.stab
  simp only [Submodule.mem_iInf, Submodule.mem_map, LinearMap.mem_range]
  constructor
  · intro H
    obtain ⟨z, hz, hzx⟩ := H 0
    have hxL : x ∈ L := by simpa [← hzx] using hz
    refine ⟨hxL, fun m => ?_⟩
    obtain ⟨w, hw, hwx⟩ := H m
    exact ⟨⟨w, hw⟩, Subtype.ext (by rw [pow_val]; exact hwx)⟩
  · rintro ⟨hxL, H⟩ m
    obtain ⟨w, hw⟩ := H m
    refine ⟨w.1, w.2, ?_⟩
    rw [← pow_val T L h]; exact congrArg Subtype.val hw

theorem stabOn_le (T : Module.End R A) (L : Submodule R A) : StabOn T L ≤ L := by
  intro x hx
  unfold StabOn at hx
  rw [Submodule.mem_iInf] at hx
  obtain ⟨z, hz, rfl⟩ := hx 0
  simpa using hz

theorem indep (T : Module.End R A) (L1 L2 : Submodule R A) (n : ℕ) (h12 : L1 ≤ L2)
    (h21 : L2.map (T ^ n) ≤ L1) : StabOn T L1 = StabOn T L2 := by
  apply le_antisymm
  · exact iInf_mono fun m => Submodule.map_mono h12
  · intro x hx
    unfold StabOn at hx ⊢
    rw [Submodule.mem_iInf] at hx ⊢
    intro m
    obtain ⟨z, hz, hzx⟩ := hx (m + n)
    refine ⟨(T ^ n) z, h21 ⟨z, hz, rfl⟩, ?_⟩
    rw [← hzx, pow_add, Module.End.mul_apply]

theorem stable (T : Module.End R A) (L : Submodule R A) [IsArtinian R L] (h : ∀ x ∈ L, T x ∈ L) :
    ∃ n, L.map (T ^ n) ≤ StabOn T L := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (T.restrict h).eventually_iInf_range_pow_eq
  refine ⟨n, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  rw [mem_stabOn_iff T L h]
  have hx : (T ^ n) z ∈ L := by
    have := pow_val T L h n ⟨z, hz⟩
    rw [← this]; exact Subtype.property _
  refine ⟨hx, ?_⟩
  unfold StableImageTrace.stab
  rw [hn n le_rfl]
  exact ⟨⟨z, hz⟩, Subtype.ext (pow_val T L h n ⟨z, hz⟩)⟩

theorem image {R' A' : Type} [CommRing R'] [AddCommGroup A'] [Module R' A']
    (T' : Module.End R' A') (L' : Submodule R' A') [IsArtinian R' L'] (h' : ∀ x ∈ L', T' x ∈ L')
    (U : Module.End R A) (L : Submodule R A) (φ : A' → A) (hc : ∀ x, φ (T' x) = U (φ x))
    (hin : ∀ x ∈ L', φ x ∈ L) (hon : ∀ y ∈ L, ∃ x ∈ L', φ x = y) :
    (∀ x ∈ StabOn T' L', φ x ∈ StabOn U L) ∧ (∀ y ∈ StabOn U L, ∃ x ∈ StabOn T' L', φ x = y) := by
  have hcp : ∀ m x, φ ((T' ^ m) x) = (U ^ m) (φ x) := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [pow_succ', Module.End.mul_apply, hc, ih, pow_succ', Module.End.mul_apply]
  constructor
  · intro x hx
    unfold StabOn at hx ⊢
    rw [Submodule.mem_iInf] at hx ⊢
    intro m
    obtain ⟨z, hz, rfl⟩ := hx m
    exact ⟨φ z, hin z hz, (hcp m z).symm⟩
  · intro y hy
    obtain ⟨n, hn⟩ := stable T' L' h'
    have hy' := hy
    unfold StabOn at hy'
    rw [Submodule.mem_iInf] at hy'
    obtain ⟨w, hw, rfl⟩ := hy' n
    obtain ⟨z, hz, rfl⟩ := hon w hw
    exact ⟨(T' ^ n) z, hn ⟨z, hz, rfl⟩, hcp n z⟩

theorem swapOn (f g : Module.End R A) (M N : Submodule R A) [IsArtinian R M] [IsNoetherian R M]
    [IsArtinian R N] [IsNoetherian R N] (hf : ∀ x ∈ M, f x ∈ N) (hg : ∀ x ∈ N, g x ∈ M) :
    (∀ x ∈ StabOn (g * f) M, f x ∈ StabOn (f * g) N) ∧
    (∀ y ∈ StabOn (f * g) N, ∃ x ∈ StabOn (g * f) M, f x = y) ∧
    (∀ x ∈ StabOn (g * f) M, f x = 0 → x = 0) := by
  have hgf : ∀ x ∈ M, (g * f) x ∈ M := fun x hx => hg _ (hf x hx)
  have hfg : ∀ x ∈ N, (f * g) x ∈ N := fun x hx => hf _ (hg x hx)
  have e1 : (g.restrict hg) ∘ₗ (f.restrict hf) = (g * f).restrict hgf := LinearMap.ext fun x => rfl
  have e2 : (f.restrict hf) ∘ₗ (g.restrict hg) = (f * g).restrict hfg := LinearMap.ext fun x => rfl
  have B := StableImageCommutation.swap_holds R M N (f.restrict hf) (g.restrict hg)
  rw [e1, e2] at B
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxM, hs⟩ := (mem_stabOn_iff _ _ hgf x).mp hx
    have := B.1 hs
    exact (mem_stabOn_iff _ _ hfg _).mpr ⟨hf x hxM, this⟩
  · intro y hy
    obtain ⟨hyN, hs⟩ := (mem_stabOn_iff _ _ hfg y).mp hy
    obtain ⟨x, hx, hxy⟩ := B.2.2 hs
    refine ⟨x.1, (mem_stabOn_iff _ _ hgf _).mpr ⟨x.2, hx⟩, ?_⟩
    exact congrArg Subtype.val hxy
  · intro x hx h0
    obtain ⟨hxM, hs⟩ := (mem_stabOn_iff _ _ hgf x).mp hx
    have h0m : (⟨0, M.zero_mem⟩ : M) ∈ StableImageTrace.stab ((g * f).restrict hgf) := Submodule.zero_mem _
    have := B.2.1 hs h0m (Subtype.ext (by simpa using h0))
    exact congrArg Subtype.val this

theorem kern (T : Module.End R A) (L : Submodule R A) [IsArtinian R L] [IsNoetherian R L]
    (h : ∀ x ∈ L, T x ∈ L) (c : R) (x b : A) (hx : x ∈ StabOn T L) (hb : b ∈ L) (hxb : x = c • b) :
    ∃ s ∈ StabOn T L, x = c • s := by
  obtain ⟨hxL, hs⟩ := (mem_stabOn_iff T L h x).mp hx
  have hc := LinearMap.isCompl_iSup_ker_pow_iInf_range_pow (T.restrict h)
  have hmem : (⟨b, hb⟩ : L) ∈ (⨆ n, LinearMap.ker ((T.restrict h) ^ n)) ⊔
      ⨅ n, LinearMap.range ((T.restrict h) ^ n) := by rw [hc.sup_eq_top]; trivial
  obtain ⟨k, hk, t, ht, hkt⟩ := Submodule.mem_sup.mp hmem
  have hck : c • k = (⟨x, hxL⟩ : L) - c • t := by
    apply Subtype.ext
    have := congrArg Subtype.val hkt
    simp only [Submodule.coe_add] at this
    simp only [Submodule.coe_sub, Submodule.coe_smul, hxb, ← this, smul_add]
    abel
  have h1 : c • k ∈ StableImageTrace.stab (T.restrict h) := by
    rw [hck]; exact Submodule.sub_mem _ hs (Submodule.smul_mem _ c ht)
  have h2 : c • k ∈ ⨆ n, LinearMap.ker ((T.restrict h) ^ n) := Submodule.smul_mem _ c hk
  have h0 : c • k = 0 := (Submodule.disjoint_def.mp hc.disjoint) _ h2 h1
  refine ⟨t.1, (mem_stabOn_iff T L h _).mpr ⟨t.2, ht⟩, ?_⟩
  have := congrArg Subtype.val hkt
  simp only [Submodule.coe_add] at this
  rw [hxb, ← this, smul_add]
  have h0' : c • (k : A) = 0 := by simpa using congrArg Subtype.val h0
  rw [h0', zero_add]

end StablePart₂
end G
end PadicSections
