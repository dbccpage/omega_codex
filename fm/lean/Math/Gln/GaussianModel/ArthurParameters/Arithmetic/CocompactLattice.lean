import Gln.GaussianModel.ArthurParameters.Arithmetic.Points
import Gln.GaussianModel.ArthurParameters.Arithmetic.CMOrder

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open Matrix Topology
open scoped Pointwise
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)

namespace Arithmetic
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] {Γ : Subgroup X}

def Cocompact (Γ : Subgroup X) : Prop := ∃ Y, IsCompact Y ∧ ∀ g, ∃ γ ∈ Γ, g * γ ∈ Y

theorem Cocompact.exists_finite (h : Cocompact Γ) {J : Set X} (m : J ∈ 𝓝 1) : ∃ S : Set X, S.Finite ∧ ∀ g, ∃ γ ∈ Γ, ∃ s ∈ S, ∃ k ∈ J, g = γ * s * k := by
  obtain ⟨Y, c, h⟩ := h
  obtain ⟨S, -, cover⟩ := c.inv.elim_nhds_subcover (· • J) fun s _ => by simpa
  refine ⟨S, S.finite_toSet, fun g => (h g⁻¹).imp fun γ h => ⟨h.1, ?_⟩⟩
  obtain ⟨s, m, k, l, e : s * k = _⟩ := Set.mem_iUnion₂.1 (cover (Set.inv_mem_inv.2 h.2))
  exact ⟨s, m, k, l, by simp [mul_assoc, e]⟩

theorem Cocompact.fg [T2Space X] [DiscreteTopology Γ] (h : Cocompact Γ) {T : Set X} (k : IsCompact T) (gen : ∀ g, g ∈ Subgroup.closure T) : Γ.FG := by
  obtain ⟨Y, c, h⟩ := h
  let F := (insert 1 Y)⁻¹ * insert 1 (T ∪ T⁻¹) * Y ∩ Γ
  have key (g) : ∀ γ ∈ Γ, g * γ ∈ insert 1 Y → γ ∈ Subgroup.closure F := by
    have step (x) (m : x ∈ T ∪ T⁻¹) (g) (ih : ∀ γ ∈ Γ, g * γ ∈ insert 1 Y → γ ∈ Subgroup.closure F) (γ) (p : γ ∈ Γ) (q : x * g * γ ∈ insert 1 Y) :
        γ ∈ Subgroup.closure F := by
      obtain ⟨δ, u, v⟩ := h g
      refine inv_mem_iff.1 ((mul_mem_cancel_right (ih δ u (.inr v))).1 (Subgroup.subset_closure ⟨?_, mul_mem (inv_mem p) u⟩))
      exact ⟨_, Set.mul_mem_mul (Set.inv_mem_inv.2 q) (.inr m), _, v, by group⟩
    refine Subgroup.closure_induction_left (fun γ p q => ?_) (fun x m g _ => step x (.inl m) g) (fun x m g _ => step _ (.inr (by simpa)) g) (gen g)
    obtain rfl | q := one_mul γ ▸ q
    exacts [one_mem _, Subgroup.subset_closure ⟨⟨_, Set.mul_mem_mul (a := 1) (by simp) (.inl rfl), γ, q, by simp⟩, p⟩]
  refine Γ.fg_iff.2 ⟨F, le_antisymm (Γ.closure_le.2 Set.inter_subset_right) fun γ m => key γ⁻¹ γ m (by simp), ?_⟩
  exact ((((c.insert 1).inv.mul ((k.union k.inv).insert 1)).mul c).inter_right Γ.isClosed_of_discreteTopology).finite
    (.mono (s := Γ) ⟨‹_›⟩ Set.inter_subset_right)

end Arithmetic

namespace Chevalley
open Arithmetic

section
variable (O : Type) {K : Type} [CommRing O] [Field K] [Algebra O K]

structure IsLattice (Γ : Subgroup (GL n K)) : Prop where
  le : Γ ≤ G.points K
  fg : Γ.FG
  algebraic : ∀ γ ∈ Γ, ∀ a b, IsAlgebraic ℤ (γ a b)
  cocompact : ∃ S : Set (GL n K), S.Finite ∧ S ⊆ G.points K ∧
    ∀ g ∈ G.points K, ∃ γ ∈ Γ, ∃ s ∈ S, ∃ k ∈ G.points O, g = γ * s * GeneralLinearGroup.map (algebraMap O K) k

variable {O}

def IsDeep (c : O) (Γ : Subgroup (GL n K)) : Prop :=
  ∀ γ ∈ Γ, c • γ.1.trace ∈ (algebraMap O K).range → c • γ⁻¹.1.trace ∈ (algebraMap O K).range → γ = 1

theorem IsDeep.eq_one {c : O} {Γ : Subgroup (GL n K)} (h : IsDeep c Γ) {L : Type} [CommRing L] (f : K →+* L) (Δ : AddSubgroup L)
    (int : ∀ x, f x ∈ Δ → x ∈ (algebraMap O K).range) (g : GL n L) {γ} (m : γ ∈ Γ)
    (near : ∀ δ ∈ ({γ, γ⁻¹} : Set _), ∀ a b, f (algebraMap O K c) * (g⁻¹ * GeneralLinearGroup.map f δ * g) a b ∈ Δ) : γ = 1 := by
  suffices ∀ δ ∈ ({γ, γ⁻¹} : Set _), c • δ.1.trace ∈ (algebraMap O K).range from h γ m (this _ (.inl rfl)) (this _ (.inr rfl))
  refine fun δ k => int _ ?_
  rw [Algebra.smul_def, map_mul, AddMonoidHom.map_trace, ← trace_units_conj' g, trace, Finset.mul_sum]
  exact sum_mem fun a _ => near δ k a a
end

variable {p : ℕ} {O K : Type} [CommRing O] [IsLocalRing O] [NormedField K] [CharZero K] [Algebra O K] [IsFractionRing O K] [loc : IsLocal p O K]

theorem isLattice_of_cocompact (ne : p ≠ 0) {Γ : Subgroup (G.points K)} (h : Cocompact Γ) {c : O} (deep : IsDeep c (Γ.map (Subgroup.subtype _)))
    (alg : ∀ γ ∈ Γ, ∀ a b, IsAlgebraic ℤ (γ.1 a b)) : G.IsLattice O (Γ.map (Subgroup.subtype _)) := by
  have J : ∀ᶠ g : G.points K in 𝓝 1, ∀ a b, g.1 a b ∈ (algebraMap O K).range :=
    (loc.isOpen.matrix.preimage G.isClosedEmbedding_points.continuous).mem_nhds fun a b => ⟨(1 : Matrix n n O) a b, by simp [one_apply]⟩
  refine ⟨Subgroup.map_subtype_le _, ?_, Set.forall_mem_image.2 alg, ?_⟩
  · have tr : ∀ᶠ g : G.points K in 𝓝 1, c • g.1.1.trace ∈ (algebraMap O K).range := J.mono fun g h => (⊥ : Subalgebra O K).smul_mem (sum_mem fun a _ => h a a) c
    have : DiscreteTopology Γ := discreteTopology_of_isOpen_singleton_one <| isOpen_iff_mem_nhds.2 <| by
      rintro _ rfl
      exact ((continuous_subtype_val.tendsto (1 : Γ)).eventually (tr.and (inv_mem_nhds_one _ tr))).mono fun γ h =>
        Subtype.ext (Subtype.ext (deep _ ⟨_, γ.2, rfl⟩ h.1 h.2))
    let z (α : C.Root) (i) := Units.mk0 (p : K) (mod_cast ne) ^ α.co i
    let x (α) (c : K) : G.points K := ⟨_, G.x_mem α c⟩
    let T := ⋃ α, insert ⟨_, G.torus_mem (z α)⟩ (x α '' .range (algebraMap O K))
    have key (α c) : x α c ∈ Subgroup.closure T := by
      obtain ⟨k, h⟩ := ((Bdd.const (J := Unit) c).eventually O).exists
      induction k generalizing c with
      | zero => exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨α, .inr ⟨c, by simpa using h, rfl⟩⟩)
      | succ k ih =>
        have t : _ ∈ Subgroup.closure T := Subgroup.subset_closure (Set.mem_iUnion.2 ⟨α, .inl rfl⟩)
        rw [← mul_mem_cancel_left t]
        convert mul_mem (ih (p ^ 2 * c) fun _ => by convert mul_mem (natCast_mem _ p) (h ()) using 1; ring) t using 1
        exact Subtype.ext (by simp [x, torus_mul_x, z, zpow_ofNat])
    have := h.fg (T := T) (isCompact_iUnion fun α => (loc.compact.image (by fun_prop)).insert _) fun g =>
      (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 (G.points_le (H := (Subgroup.closure T).map (G.points K).subtype)
        (fun _ c => ⟨⟨_, key _ c, rfl⟩, _, key _ c, rfl⟩) g.2)
    obtain ⟨S, rfl, fin⟩ := Γ.fg_iff.1 this
    exact (Subgroup.fg_iff _).2 ⟨_, (MonoidHom.map_closure ..).symm, fin.image _⟩
  obtain ⟨S, fin, h⟩ := h.exists_finite J
  refine ⟨_, fin.image Subtype.val, Subtype.coe_image_subset .., fun g m => ?_⟩
  obtain ⟨γ, u, s, v, k, w, e⟩ := h ⟨g, m⟩
  obtain ⟨k, w, f⟩ := G.exists_of_entries _ (IsFractionRing.injective O K) (G.points_le_scheme k.2) w
  exact ⟨_, ⟨γ, u, rfl⟩, _, ⟨s, v, rfl⟩, k, G.scheme_eq_points.le w, f ▸ congr($e.1)⟩

end Chevalley
end ArthurParameters
