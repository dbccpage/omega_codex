import Gln.GaussianModel.AllRanks.Growth.ModelInvariants
import Gln.GaussianModel.AllRanks.Growth.Entropy
import Gln.GaussianModel.AllRanks.ShtukaField.Defs

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far Growth

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {W : AllFields τ L} {n : ℕ} [HasField n] {ι : Type} [Finite ι]

variable (W n) in
@[simps] def Sht.scaling : Count.Scaling (Sht.consts W n) where
  emb t := Sht.flow W n t.log
  emb_one := by simp
  emb_mul p q X := by rw [Real.log_mul p.ne' q.ne', Sht.flow_flow]
  emb_const := by rintro _ _ t _ ⟨C, -, rfl⟩; exact Sht.flow_const C _

def Far.ContinuousProfile.Lipschitz (ψ : ContinuousProfile n) : Prop :=
  ∃ N : ℕ, N ≠ 0 ∧ ∃ K : ℝ, ∀ u v, finite (u - v) ∈ lattice _ N → |ψ u - ψ v| ≤ K * ‖real (u - v)‖

theorem Far.ContinuousProfile.Lipschitz.eventually {ψ : ContinuousProfile n} (h : ψ.Lipschitz) :
    ∀ᶠ N : ℕ in divisible, ∀ᶠ K : ℝ in atTop, ∀ u v, finite (u - v) ∈ lattice _ N → |ψ u - ψ v| ≤ K * ‖real (u - v)‖ := by
  obtain ⟨N, ne, K, h⟩ := h
  filter_upwards [divisible_dvd ne] with M d
  filter_upwards [eventually_ge_atTop K] with _ l u v m using (h u v (lattice_le_of_dvd d m)).trans (by gcongr)

theorem Far.ContinuousProfile.Lipschitz.move {ψ : ContinuousProfile n} (h : ψ.Lipschitz) (g : GL (Fin n) 𝔸) : (ψ.move g).Lipschitz := by
  obtain ⟨N, ne, K, h⟩ := h
  obtain ⟨M, ne', sub⟩ := (divisible_ne_zero.and (eventually_lattice_subset (((isOpen_lattice (q := N) (mod_cast ne)).preimage
    (f := (g⁻¹.1.map Prod.snd *ᵥ ·)) (by fun_prop)).mem_nhds (by simp)))).exists
  refine ⟨M, ne', |K| * ‖realMap g⁻¹.1‖, fun u v m => (h _ _ ?_).trans ?_⟩ <;> rw [← mulVec_sub]
  · exact finite_mulVec g⁻¹.1 _ ▸ sub _ m
  · grw [real_mulVec, mul_assoc, ← ContinuousLinearMap.le_opNorm, ← le_abs_self]

namespace Growth

variable (L n ι) in
abbrev FarRule := Rule (Const L) Pos (Cond n) ι

def Rule.Gives (Y : FarRule L n ι) (X : (Sht W n).Sub ι) : Prop :=
  ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃j : SitedFieldEmbedding (Const L) Ω⦄ ⦃T⦄ (h : IsGeneric W j T), h.emb X = Y.val j T

variable (W) in
theorem Rule.exists_gives (Y : FarRule L n ι) : ∃ X : (Sht W n).Sub ι, Y.Gives X := by
  obtain ⟨x⟩ : Nonempty (GenericPoint W n) := inferInstance
  obtain ⟨X, -, e⟩ : x.isGeneric.emb.range (Y.val x.const x.model) := x.isGeneric.range_emb ▸ Y.invariants_val _ _
  exact ⟨X, fun _ _ _ _ _ h => by rw [← x.isGeneric.sameCounts_emb h X (x.isGeneric.sameCounts h), ← Y.emb_val (x.isGeneric.sameCounts h), ← e]⟩

def Rule.Lipschitz (Y : FarRule L n ι) : Prop := ∀ x ∈ Y.labels, x.2.1.Lipschitz

end Growth

namespace Sht

def Short : Class (Sht W n) where
  Mem {ι} _ X := ∃ Y : FarRule L n ι, Y.Lipschitz ∧ Y.Gives X
  top := ⟨.const ⊤, by simp [Rule.Lipschitz], fun _ _ _ _ _ _ => by simp⟩
  inf := fun ⟨Y, l, h⟩ ⟨Y', l', h'⟩ => ⟨Y.inf Y', by classical simpa only [Rule.Lipschitz, Rule.inf_labels, Finset.mem_union] using fun x => Or.rec (l x) (l' x),
    fun _ _ _ _ _ g => by simp [h g, h' g]⟩
  map {_ _ _ _ f _} := fun ⟨Y, l, h⟩ => ⟨Y.map f, l, fun _ _ _ _ _ g => by simp [h g]⟩
  comap {_ _ _ _ f _} := fun ⟨Y, l, h⟩ => ⟨Y.comap f, l, fun _ _ _ _ _ g => by simp [h g]⟩

variable {X : (Sht W n).Sub ι}

theorem short_const (C : (Const L).Sub ι) : Short (const W n C) := ⟨.const C, by simp [Rule.Lipschitz], fun _ _ _ _ _ _ => by simp⟩

theorem short_perm (g) : Short X → Short (perm g X)
  | ⟨Y, l, h⟩ => ⟨Y.move g, l, fun _ _ _ _ _ k => by simp [k.emb.map_perm, h k]⟩

theorem short_flow (ξ : ℝ) : Short X → Short (flow W n ξ X)
  | ⟨Y, l, h⟩ => ⟨Y.relabel (Pos.exp ξ * ·) (Real.exp ξ • ·), by
      simp only [Rule.Lipschitz, Rule.relabel_labels, Finset.forall_mem_image]
      exact fun x m => let ⟨N, ne, K, h⟩ := l x m; ⟨N, ne, ξ.exp * K, fun u v m => by
        simpa [← mul_sub, mul_assoc] using mul_le_mul_of_nonneg_left (h u v m) ξ.exp_nonneg⟩,
    fun _ _ _ _ _ k => (k.emb_flow X ξ).trans (h _)⟩

theorem short_act {g} (lin : g ∈ linearGL n) : Short X → Short (act W g X)
  | ⟨Y, l, h⟩ => ⟨Y.relabel (Pos.det g * ·) (Cond.move g), by
      simp only [Rule.Lipschitz, Rule.relabel_labels, Finset.forall_mem_image]; exact fun x m => (l x m).move g,
    fun _ _ _ _ _ k => (k.emb_act X lin).trans (h _)⟩

end Sht

end Grand
