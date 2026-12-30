import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology Pointwise Filter

namespace ArtinGaloisProofs.a12_weil

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def ShiftedExhaustion (K : CompactExhaustion G) : ℕ → Set G
  | 0 => ∅
  | n + 1 => K n

lemma Ex_compact (K : CompactExhaustion G) (n : ℕ) : IsCompact (ShiftedExhaustion K n) := by
  cases n with
  | zero => exact isCompact_empty
  | succ n => exact K.isCompact n

lemma Ex_sub (K : CompactExhaustion G) (n : ℕ) : ShiftedExhaustion K n ⊆ interior (ShiftedExhaustion K (n + 1)) := by
  cases n with
  | zero => exact empty_subset _
  | succ n => exact K.subset_interior_succ n

lemma Ex_mono (K : CompactExhaustion G) : Monotone (ShiftedExhaustion K) :=
  monotone_nat_of_le_succ fun n => (Ex_sub K n).trans interior_subset

lemma Ex_pred_sub (K : CompactExhaustion G) (m : ℕ) : ShiftedExhaustion K (m - 1) ⊆ interior (ShiftedExhaustion K m) := by
  cases m with
  | zero => exact empty_subset _
  | succ m => exact Ex_sub K m

lemma Ex_cover (K : CompactExhaustion G) (g : G) : ∃ n, g ∈ ShiftedExhaustion K n := by
  obtain ⟨n, hn⟩ := K.exists_mem g
  exact ⟨n + 1, hn⟩

lemma Ex_superset (K : CompactExhaustion G) {s : Set G} (hs : IsCompact s) :
    ∃ n, s ⊆ ShiftedExhaustion K n := by
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hs
  exact ⟨n + 1, hn⟩

variable [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]

theorem bump_exists (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ β₀ : G → ℝ, Continuous β₀ ∧ (∀ g, 0 ≤ β₀ g) ∧ (∀ g, ∃ h : H, 0 < β₀ ((h : G) * g)) ∧
      (∀ L : Set G, IsCompact L → ∃ C : Set G, IsCompact C ∧
        ∀ h : H, ∀ x ∈ L, β₀ ((h : G) * x) ≠ 0 → (h : G) * x ∈ C) := by
  let K := CompactExhaustion.choice G
  let A : ℕ → Set G := fun m => ShiftedExhaustion K (m + 1) \ ((H : Set G) * interior (ShiftedExhaustion K m))
  let V : ℕ → Set G := fun m => interior (ShiftedExhaustion K (m + 2)) \ ((H : Set G) * ShiftedExhaustion K (m - 1))
  have hA : ∀ m, IsCompact (A m) := fun m =>
    (Ex_compact K (m + 1)).diff (isOpen_interior.mul_left)
  have hV : ∀ m, IsOpen (V m) := fun m =>
    isOpen_interior.sdiff (hH.mul_right_of_isCompact (Ex_compact K (m - 1)))
  have hAV : ∀ m, A m ⊆ V m := by
    intro m x ⟨hx1, hx2⟩
    refine ⟨Ex_sub K (m + 1) hx1, fun hx3 => hx2 ?_⟩
    exact Set.mul_subset_mul_left (Ex_pred_sub K m) hx3
  have hex : ∀ m, ∃ f : C(G, ℝ), EqOn f 1 (A m) ∧ EqOn f 0 (V m)ᶜ ∧ HasCompactSupport f ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := fun m =>
    exists_continuous_one_zero_of_isCompact (hA m) (hV m).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (hAV m))
  choose b hb1 hb0 _ hbI using hex
  have hbV : ∀ m x, b m x ≠ 0 → x ∈ V m := by
    intro m x hx
    by_contra hc
    exact hx (hb0 m hc)
  have hVout : ∀ m x, x ∈ V m → x ∉ ShiftedExhaustion K (m - 1) := by
    intro m x hx hx'
    refine hx.2 ⟨1, H.one_mem, x, hx', one_mul x⟩
  have hlf : LocallyFinite fun m => Function.support (b m) := by
    intro x
    obtain ⟨n, hn⟩ := Ex_cover K x
    refine ⟨interior (ShiftedExhaustion K (n + 1)), isOpen_interior.mem_nhds (Ex_sub K n hn), ?_⟩
    refine (Set.finite_le_nat (n + 1)).subset ?_
    rintro m ⟨y, hy1, hy2⟩
    show m ≤ n + 1
    by_contra hm
    push Not at hm
    have hsub : ShiftedExhaustion K (n + 1) ⊆ ShiftedExhaustion K (m - 1) := Ex_mono K (by omega)
    exact hVout m y (hbV m y hy1) (hsub (interior_subset hy2))
  refine ⟨fun x => ∑ᶠ m, b m x, continuous_finsum (fun m => (b m).continuous) hlf,
    fun x => finsum_nonneg fun m => (hbI m x).1, ?_, ?_⟩
  · intro g
    have hP : ∃ n, ∃ h : H, (h : G) * g ∈ ShiftedExhaustion K n := by
      obtain ⟨n, hn⟩ := Ex_cover K g
      exact ⟨n, 1, by simpa using hn⟩
    classical
    let n₀ := Nat.find hP
    obtain ⟨h, hh⟩ := Nat.find_spec hP
    have hn0 : n₀ ≠ 0 := by
      intro h0
      have : (h : G) * g ∈ ShiftedExhaustion K 0 := h0 ▸ hh
      exact this
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hxA : (h : G) * g ∈ A m := by
      refine ⟨by rw [show Nat.find hP = m + 1 from hm] at hh; exact hh, ?_⟩
      rintro ⟨h', hh', y, hy, hxy⟩
      have hlt : m < n₀ := by omega
      refine Nat.find_min hP hlt ⟨⟨h', hh'⟩⁻¹ * h, ?_⟩
      have : y = h'⁻¹ * ((h : G) * g) := by rw [← hxy]; group
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
      rw [← this]
      exact interior_subset hy
    refine ⟨h, ?_⟩
    have h1 : b m ((h : G) * g) = 1 := hb1 m hxA
    have hle : b m ((h : G) * g) ≤ ∑ᶠ i, b i ((h : G) * g) :=
      single_le_finsum m (hlf.point_finite _) fun j => (hbI j _).1
    linarith
  · intro L hL
    obtain ⟨n, hn⟩ := Ex_superset K hL
    refine ⟨ShiftedExhaustion K (n + 2), Ex_compact K (n + 2), ?_⟩
    intro h x hx hne
    have : ∃ m, b m ((h : G) * x) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (finsum_eq_zero_of_forall_eq_zero hc)
    obtain ⟨m, hm⟩ := this
    have hv := hbV m _ hm
    have hmn : m ≤ n := by
      by_contra hmn
      push Not at hmn
      refine hv.2 ⟨h, h.2, x, Ex_mono K (show n ≤ m - 1 by omega) (hn hx), rfl⟩
    exact Ex_mono K (by omega) (interior_subset hv.1)

end ArtinGaloisProofs.a12_weil
