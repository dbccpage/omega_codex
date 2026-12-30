import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TrivialIntersectionStatement

noncomputable section

namespace PadicSections
namespace G

open scoped BigOperators

def IteratedRightDifference {G : Type} [Group G] {M : Type} [AddCommGroup M] (φ : G → M) : List G → G → M
  | [] => φ
  | h :: hs => fun g => IteratedRightDifference φ hs (g * h) - IteratedRightDifference φ hs g

def HasDifferenceDegreeLt {G : Type} [Group G] {M : Type} [AddCommGroup M] (φ : G → M) (m : ℕ) : Prop :=
  ∀ hs : List G, hs.length = m → ∀ g, IteratedRightDifference φ hs g = 0

def IsInvariantUnderOpenProL (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] {M : Type} (φ : G → M) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (∃ k : ℕ, N.index = l ^ k) ∧
    ∀ g, ∀ n ∈ N, φ (g * n) = φ g

def FoxDerivativeDecomposition : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (d : ℕ) (x : Fin d → G), CgFreeOn l x →
    ∀ (m : ℕ) (φ : G → ZMod l), IsInvariantUnderOpenProL l φ → HasDifferenceDegreeLt φ (m + 1) →
    ∃ B : Fin d → Fin d → G → ZMod l,
      (∀ g, φ g - φ 1 = ∑ i, B i i g) ∧ (∀ i k, B i k 1 = 0) ∧
      (∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (∃ k : ℕ, N.index = l ^ k) ∧
        ∀ i k g, ∀ n ∈ N, B i k (g * n) = B i k g) ∧
      ∀ (χ : G →* Multiplicative (ZMod l)), IsOpen ((χ.ker : Subgroup G) : Set G) → ∀ i,
        HasDifferenceDegreeLt (fun y : χ.ker => ∑ k, Multiplicative.toAdd (χ (x k)) * B i k (y : G)) m

def InvariantFunctionFiniteDegree : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (G : Type) [Group G] (N : Subgroup G), N.Normal → ∀ k : ℕ,
    N.index = l ^ k → ∀ φ : G → ZMod l, (∀ g, ∀ n ∈ N, φ (g * n) = φ g) → ∃ m, HasDifferenceDegreeLt φ m

namespace FoxDerivativeFiniteDegree

theorem dif_comp {G G' : Type} [Group G] [Group G'] {M : Type} [AddCommGroup M] (ι : G →* G')
    (φ : G' → M) : ∀ (hs : List G) (g : G),
    IteratedRightDifference (fun y => φ (ι y)) hs g = IteratedRightDifference φ (hs.map ι) (ι g)
  | [], _ => rfl
  | h :: hs, g => by
    show IteratedRightDifference (fun y => φ (ι y)) hs (g * h) - IteratedRightDifference (fun y => φ (ι y)) hs g =
      IteratedRightDifference φ (hs.map ι) (ι g * ι h) - IteratedRightDifference φ (hs.map ι) (ι g)
    rw [dif_comp ι φ hs (g * h), dif_comp ι φ hs g, map_mul]

theorem degLt_comp {G G' : Type} [Group G] [Group G'] {M : Type} [AddCommGroup M] (ι : G →* G')
    (φ : G' → M) (m : ℕ) (h : HasDifferenceDegreeLt φ m) : HasDifferenceDegreeLt (fun y => φ (ι y)) m :=
  fun hs hl g => by rw [dif_comp]; exact h _ (by simp [hl]) _

theorem loc_comp {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {l : ℕ} (hl : l.Prime) (ι : G →* G') (hι : Continuous ι) {M : Type} (φ : G' → M)
    (N : Subgroup G') (hN : N.Normal) (hNo : IsOpen (N : Set G')) (k : ℕ) (hk : N.index = l ^ k)
    (hinv : ∀ g, ∀ n ∈ N, φ (g * n) = φ g) : IsInvariantUnderOpenProL l (fun y => φ (ι y)) := by
  refine ⟨N.comap ι, hN.comap ι, hNo.preimage hι, ?_, fun g n hn => by
    simp only [map_mul]; exact hinv _ _ hn⟩
  have := hN
  have h1 : (N.comap ι).index ∣ l ^ k := by
    rw [Subgroup.index_comap, ← hk]; exact Subgroup.relIndex_dvd_index_of_normal N _
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hl).1 h1
  exact ⟨i, hi⟩

theorem cont_of_open_ker {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : Type} [Group A] [TopologicalSpace A] [DiscreteTopology A] (χ : G →* A)
    (h : IsOpen ((χ.ker : Subgroup G) : Set G)) : Continuous χ := by
  rw [continuous_discrete_rng]
  intro b
  by_cases hb : ∃ a, χ a = b
  · obtain ⟨a, rfl⟩ := hb
    have : (⇑χ ⁻¹' {χ a}) = (fun y => a⁻¹ * y) ⁻¹' (χ.ker : Set G) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        map_mul, map_inv, inv_mul_eq_one]
      exact eq_comm
    rw [this]; exact h.preimage (continuous_const.mul continuous_id)
  · have : (⇑χ ⁻¹' {b}) = ∅ := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; exact fun hy => hb ⟨y, hy⟩
    rw [this]; exact isOpen_empty

end FoxDerivativeFiniteDegree

open FoxDerivativeFiniteDegree in
theorem freeOpenSubgroupsMeet_of_cut (hS : FoxDerivativeDecomposition) (hE : InvariantFunctionFiniteDegree) : FreeOpenSubgroupsMeet := by
  classical
  intro l hl F _ _ _ _ _ _ hF ι H ⟨i0, hi0⟩ hHo hfree hch
  have : NeZero l := ⟨hl.ne_zero⟩
  have : Fact l.Prime := ⟨hl⟩
  have hP : IsPGroup l (Multiplicative (ZMod l)) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])
  have key : ∀ m : ℕ, ∀ j, ∀ φ : H j → ZMod l, IsInvariantUnderOpenProL l φ → HasDifferenceDegreeLt φ m →
      ∀ f : F, f ∈ ⨅ j, H j → ∀ hf : f ∈ H j, φ ⟨f, hf⟩ = φ 1 := by
    intro m
    induction m with
    | zero =>
      intro j φ _ hφ f _ hf
      have h0 : ∀ g, φ g = 0 := fun g => hφ [] rfl g
      rw [h0, h0]
    | succ m ih =>
      intro j φ hloc hdeg f hfK hf
      obtain ⟨d, -, x, hx⟩ := hfree j
      obtain ⟨B, hB, hB1, ⟨N, hNn, hNo, ⟨k, hk⟩, hInvariantUnderN⟩, hBdeg⟩ :=
        hS l hl (H j) d x hx m φ hloc hdeg
      suffices hzero : ∀ i, B i i ⟨f, hf⟩ = 0 by
        have := hB ⟨f, hf⟩
        rw [Finset.sum_eq_zero (fun i _ => hzero i)] at this
        exact sub_eq_zero.mp this
      intro i
      obtain ⟨e, he_open, he⟩ := hx.2 (Multiplicative (ZMod l)) hP
        (fun k => Multiplicative.ofAdd (if k = i then (1 : ZMod l) else 0))
      obtain ⟨s, cf, chc, hchc, hsum⟩ := hch j e (cont_of_open_ker e he_open)
      have hexp : ∀ y : H j, B i i y =
          ∑ c ∈ s, cf c * ∑ k, Multiplicative.toAdd (chc c (x k)) * B i k y := by
        intro y
        calc B i i y = ∑ k, Multiplicative.toAdd (e (x k)) * B i k y := by
              simp [he]
          _ = ∑ k, (∑ c ∈ s, cf c * Multiplicative.toAdd (chc c (x k))) * B i k y := by
              simp_rw [hsum]
          _ = _ := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
      rw [hexp]
      refine Finset.sum_eq_zero fun c hc => ?_
      obtain ⟨hle, hkerc⟩ := hchc c hc
      have hfc : f ∈ H c := (Subgroup.mem_iInf.1 hfK) c
      let incl : H c →* H j := Subgroup.inclusion hle
      have hcont : Continuous incl :=
        (continuous_subtype_val.subtype_mk _ : Continuous fun y : H c => (⟨y.1, hle y.2⟩ : H j))
      let ψ : H j → ZMod l := fun y => ∑ k, Multiplicative.toAdd (chc c (x k)) * B i k y
      have hψ1 : ψ 1 = 0 := by simp [ψ, hB1]
      have hloc' : IsInvariantUnderOpenProL l (fun y : H c => ψ (incl y)) :=
        loc_comp hl incl hcont ψ N hNn hNo k hk (fun g n hn =>
          Finset.sum_congr rfl fun k' _ => by rw [hInvariantUnderN i k' g n hn])
      have hkeropen : IsOpen (((chc c).ker : Subgroup (H j)) : Set (H j)) := by
        have : (((chc c).ker : Subgroup (H j)) : Set (H j)) = Subtype.val ⁻¹' (H c : Set F) := by
          ext y; simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage]; exact hkerc y
        rw [this]; exact (hHo c).preimage continuous_subtype_val
      let κ : H c →* (chc c).ker :=
        incl.codRestrict (chc c).ker (fun y => MonoidHom.mem_ker.2 ((hkerc (incl y)).2 y.2))
      have hdegc : HasDifferenceDegreeLt (fun y : H c => ψ (incl y)) m :=
        degLt_comp κ (fun z : (chc c).ker => ψ z) m (hBdeg (chc c) hkeropen i)
      have h2 := ih c (fun y : H c => ψ (incl y)) hloc' hdegc f hfK hfc
      have h3 : ψ ⟨f, hf⟩ = 0 := by
        change ψ (incl ⟨f, hfc⟩) = ψ (incl 1) at h2
        rw [map_one, hψ1] at h2; exact h2
      change cf c * ψ ⟨f, hf⟩ = 0
      rw [h3, mul_zero]
  refine le_antisymm (fun f hfK => ?_) bot_le
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := ({f}ᶜ : Set F)) isOpen_compl_singleton (by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact Ne.symm hne)
  have hfV : f ∈ V.toSubgroup := by
    obtain ⟨k, hk⟩ := hF V.toSubgroup V.isNormal' V.isOpen'
    let φ0 : F → ZMod l := fun g => if g ∈ V.toSubgroup then 1 else 0
    have hinv : ∀ g, ∀ n ∈ V.toSubgroup, φ0 (g * n) = φ0 g := fun g n hn => by
      simp only [φ0, Subgroup.mul_mem_cancel_right _ hn]
    obtain ⟨m, hm⟩ := hE l hl F V.toSubgroup V.isNormal' k hk φ0 hinv
    have hfi : f ∈ H i0 := by rw [hi0]; exact Subgroup.mem_top f
    have h := key m i0 (fun y : H i0 => φ0 ((H i0).subtype y))
      (loc_comp hl (H i0).subtype continuous_subtype_val φ0 V.toSubgroup V.isNormal' V.isOpen' k hk
        hinv)
      (degLt_comp (H i0).subtype φ0 m hm) f hfK hfi
    by_contra hfV'
    simp [φ0] at h
    exact hfV' h
  exact hV hfV (Set.mem_singleton f)

end G
end PadicSections
