import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.DirectImage
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.SoftComplexes
set_option linter.unusedSectionVars false
variable {X X' Y A B : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [AddCommGroup A] [AddCommGroup B]
  {𝒞 : Cx X A} {𝒟 : Cx X' B} {Z : Set X} {Z' : Set X'} {g : X → Y} {g' : X' → Y} {k n : ℤ} {a : A} {T : A →+ B}

variable (𝒞 𝒟 Z Z' g g' n T) in
structure Over : Prop where
  chain : ∀ {k a}, 𝒞.Chain Z k a → 𝒟.Chain Z' (k + n) (T a)
  null : ∀ {k a y}, 𝒞.Chain Z k a → 𝒞.NullOn (Z ∩ g ⁻¹' {y}) a → 𝒟.NullOn (Z' ∩ g' ⁻¹' {y}) (T a)
  d : ∀ {k a}, 𝒞.Chain Z k a → 𝒟.NullOn Z' (𝒟.d (T a) - T (𝒞.d a))

theorem Over.id : Over 𝒞 𝒞 Z Z g g 0 (.id A) := ⟨by simp, by simp, by simp [Cx.NullOn]⟩
theorem Over.sub {T'} (t : Over 𝒞 𝒟 Z Z' g g' n T) (s : Over 𝒞 𝒟 Z Z' g g' n T') : Over 𝒞 𝒟 Z Z' g g' n (T - T') :=
  ⟨fun c => chain_sub (t.chain c) (s.chain c), fun c n x m => sub_mem (t.null c n x m) (s.null c n x m), fun c x m => meq (sub_mem (t.d c x m) (s.d c x m)) (by simp; abel)⟩

variable [T3Space X] [T3Space X'] [T3Space Y] (h𝒞 : 𝒞.IsSoft) (h𝒟 : 𝒟.IsSoft) (hZ : IsSpace Z) (hZ' : IsSpace Z') (hg : Continuous g) (hg' : Continuous g')
include h𝒞

include hZ hg in
theorem exact_foldr {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {T : ι → A →+ A} (t : ∀ i, Over 𝒞 𝒞 Z Z g g 0 (T i))
    (mono : ∀ y j c, 𝒞.Chain Z j c → 𝒞.Closed (Z ∩ g ⁻¹' {y}) j c → Monotone fun i => 𝒞.Exact (Z ∩ g ⁻¹' {y}) j (T i c))
    (kill : ∀ y, ∀ j ≤ k, ∀ c, 𝒞.Chain Z j c → 𝒞.Closed (Z ∩ g ⁻¹' {y}) j c → ∃ i, 𝒞.Exact (Z ∩ g ⁻¹' {y}) j (T i c))
    {m : ℕ} (hm : k < m) (h : 𝒞.Closed Z k a) : ∃ l : List ι, l.length = m ∧ 𝒞.Exact Z k (l.foldr (T · ·) a) := by
  have ch i {k a} (c : 𝒞.Chain Z k a) : 𝒞.Chain Z k (T i a) := add_zero k ▸ (t i).chain c
  refine (Fine.nilpotent (T := T) (fun i => ⟨ch i, (t i).null, fun _ c x m => (t i).d c x m.1⟩) (P := image Z h𝒞 hg) (from_zero h𝒞 hg) (k := k)
    (fun y j c h => ?_) (fun y j l c h => ?_) m (by omega) h.1 fun y => ⟨h.1, null_fibres.2 h.2 y⟩).imp
      fun l => And.imp_right (of_ex h𝒞 hg (Cx.Chain.deg (Z := Z) (l.rec h.1 fun i _ => ch i))) <;> simp only [bd_iff h𝒞 hg hZ (ch _ h.1)]
  exacts [mono y j c h.1 (of_cyc h), kill y j l c h.1 (of_cyc h)]

include hZ hg in
theorem exact_iterate {T : A →+ A} (t : Over 𝒞 𝒞 Z Z g g 0 T)
    (kill : ∀ y, ∀ j ≤ k, ∀ c, 𝒞.Chain Z j c → 𝒞.Closed (Z ∩ g ⁻¹' {y}) j c → 𝒞.Exact (Z ∩ g ⁻¹' {y}) j (T c))
    {m : ℕ} (hm : k < m) (h : 𝒞.Closed Z k a) : 𝒞.Exact Z k (T^[m] a) := by
  obtain ⟨l, rfl, e⟩ := exact_foldr h𝒞 hZ hg (fun _ : ℕ => t) (fun _ _ _ _ _ => monotone_const) (by simpa using kill) hm h
  rwa [List.foldr_const] at e

namespace Over
variable (t : Over 𝒞 𝒟 Z Z' g g' n T)
include t
theorem nullOn (c : 𝒞.Chain Z k a) (h : 𝒞.NullOn Z a) : 𝒟.NullOn Z' (T a) := null_fibres.1 fun y => t.null c (null_fibres.2 h y)
theorem closed (h : 𝒞.Closed Z k a) : 𝒟.Closed Z' (k + n) (T a) :=
  ⟨t.chain h.1, fun x m => meq (add_mem (t.d h.1 x m) (t.nullOn h𝒞 (chain_d h𝒞 h.1) h.2 x m))⟩
theorem exact (c : 𝒞.Chain Z k a) (h : 𝒞.Exact Z k a) : 𝒟.Exact Z' (k + n) (T a) := h.prim.elim fun b h =>
  ⟨(t.chain c).deg, T b, sub_add_eq_add_sub k 1 n ▸ t.chain h.1, fun x m => meq (sub_mem (t.nullOn h𝒞 (chain_sub c (closed_d h𝒞 h.1).1) h.2 x m) (t.d h.1 x m))⟩
theorem hom : (image Z h𝒞 hg).Hom ((image Z' h𝒟 hg').shift n) T := ⟨t.chain, t.null, fun _ c x m => t.d c x m.1⟩

include h𝒟 hZ hZ' hg hg'
theorem kills {s : ℤ} (high : ∀ y, ∀ j > s, 𝒞.Vanishes (Z ∩ g ⁻¹' {y}) j) (low : ∀ y, ∀ j < s + n, 𝒟.Vanishes (Z' ∩ g' ⁻¹' {y}) j)
    (kill : ∀ y c, 𝒞.Chain Z s c → 𝒞.Closed (Z ∩ g ⁻¹' {y}) s c → 𝒟.Exact (Z' ∩ g' ⁻¹' {y}) (s + n) (T c))
    (hk : s ≤ k) (h : 𝒞.Closed Z k a) : 𝒟.Exact Z' (k + n) (T a) := by
  obtain ⟨b, c, e⟩ := (t.hom h𝒞 h𝒟 hg hg').kills (m := -n) (fun j l => from_zero h𝒟 hg' (j + n) (by omega)) (fun j l => van h𝒞 hg hZ (high · j l))
    (fun j l y _ c => (bd_shift h𝒟 hg' hZ' c.1).2 (low y _ (by omega) _ (of_cyc (h𝒞 := h𝒟) (hg := hg') c)))
    (fun y _ c => (bd_shift h𝒟 hg' hZ' (t.chain c.1)).2 (kill y _ c.1 (of_cyc c))) hk h.1 fun y => ⟨h.1, null_fibres.2 h.2 y⟩
  exact ⟨(t.chain h.1).deg, b, sub_add_eq_add_sub k 1 n ▸ c, null_fibres.1 e⟩

theorem bij (inj : ∀ y, ∀ j ≤ k + 1, ∀ c, 𝒞.Chain Z j c → 𝒞.Closed (Z ∩ g ⁻¹' {y}) j c → 𝒟.Exact (Z' ∩ g' ⁻¹' {y}) (j + n) (T c) → 𝒞.Exact (Z ∩ g ⁻¹' {y}) j c)
    (surj : ∀ y, ∀ j ≤ k, ∀ e, 𝒟.Closed (Z' ∩ g' ⁻¹' {y}) (j + n) e →
      ∃ c, 𝒞.Chain Z j c ∧ 𝒞.NullOn (Z ∩ g ⁻¹' {y}) (𝒞.d c) ∧ 𝒟.Exact (Z' ∩ g' ⁻¹' {y}) (j + n) (e - T c)) : 𝒞.Bij 𝒟 T Z k Z' (k + n) := by
  have key i (l : i ≤ k + 1) a e := (t.hom h𝒞 h𝒟 hg hg').compare (k := i) (a := a) (e := e) (from_zero h𝒞 hg) (m' := -n) (fun j l => from_zero h𝒟 hg' (j + n) (by omega))
    (fun y j _ c h e => (bd_iff h𝒞 hg hZ h.1).2 (inj y j (by omega) c h.1 (of_cyc h) ((bd_shift h𝒟 hg' hZ' (t.chain h.1)).1 e)))
    fun y j _ e h => (surj y j (by omega) e (of_cyc (h𝒞 := h𝒟) (hg := hg') h)).imp fun c s =>
      ⟨⟨s.1, s.2.1⟩, (bd_shift h𝒟 hg' hZ' (chain_sub h.1 (t.chain s.1))).2 s.2.2⟩
  refine ⟨fun _ => t.closed h𝒞, fun a h => ⟨fun ⟨_, e, c, z⟩ => ?_, t.exact h𝒞 h.1⟩, fun e h => ?_⟩
  · rw [← sub_add_eq_add_sub] at c
    obtain ⟨b, c, z, -⟩ := key k (by omega) a e h.1 c fun y => ⟨null_fibres.2 h.2 y, null_fibres.2 z y⟩
    exact ⟨h.deg, b, c, null_fibres.1 z⟩
  · specialize key _ le_rfl 0 e (zero_mem _)
    simp only [add_sub_cancel_right, map_zero, zero_sub, neg_mem_iff, zero_mem, true_and] at key
    obtain ⟨b, c, z, f, hf, z'⟩ := key h.1 (null_fibres.2 h.2)
    exact ⟨b, ⟨c, null_fibres.1 z⟩, sub_mem h.deg (t.chain c).deg, f, sub_add_eq_add_sub k 1 n ▸ hf, null_fibres.1 z'⟩
end Over
end ArtinSoluble.L.BerkovichSpaces.SoftComplexes
