import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.TensorFactorization
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.Semisimplicity
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.Semisimplification
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open CompactMatrixGroups
variable {E G : Type} [Field E] [Group G] {d e : ℕ}
theorem exists_dvd_index_sup_zpowers_eq (H S : Subgroup G) [H.Normal] (F : G) (hi : H.index ≠ 0) (ht : H ⊔ Subgroup.zpowers F = ⊤) (l : H ≤ S) :
    ∃ c : ℕ, c ∣ H.index ∧ (∀ k : ℤ, F ^ k ∈ S ↔ (c : ℤ) ∣ k) ∧ H ⊔ Subgroup.zpowers (F ^ c) = S ∧ (∀ g, ∃ j < c, F ^ j * g ∈ S) ∧ S.Normal := by
  let A : AddSubgroup ℤ := ⟨⟨⟨{k | F ^ k ∈ S}, fun a b => by simpa [_root_.zpow_add] using mul_mem a b⟩, by simp⟩, fun a => by simpa using a⟩
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic A
  have h1 : ∀ k : ℤ, F ^ k ∈ S ↔ (a.natAbs : ℤ) ∣ k := fun k => by
    rw [Int.natAbs_dvd, ← Int.mem_zmultiples_iff, AddSubgroup.zmultiples_eq_closure, ← ha]; rfl
  generalize a.natAbs = c at h1
  have h2 : c ∣ H.index := by exact_mod_cast (h1 H.index).1 (by simpa using l (H.pow_index_mem F))
  have h3 : ∀ g, ∃ k : ℤ, ∃ x ∈ H, g = F ^ k * x := fun g => by
    obtain ⟨_, ⟨k, rfl⟩, x, hx, e⟩ := (Subgroup.mem_sup_of_normal_right).1 (show g ∈ Subgroup.zpowers F ⊔ H by rw [sup_comm, ht]; trivial)
    exact ⟨k, x, hx, e.symm⟩
  have c0 : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_dvd_of_pos h2 (Nat.pos_of_ne_zero hi)
  refine ⟨c, h2, h1, le_antisymm (sup_le l (Subgroup.zpowers_le.2 (by simpa using (h1 c).2 dvd_rfl))) fun g hg => ?_, fun g => ?_, ⟨fun n hn g => ?_⟩⟩
  · obtain ⟨k, x, hx, rfl⟩ := h3 g
    obtain ⟨m, rfl⟩ := (h1 k).1 ((S.mul_mem_cancel_right (l hx)).1 hg)
    exact mul_mem (Subgroup.mem_sup_right ⟨m, by simp [_root_.zpow_mul]⟩) (Subgroup.mem_sup_left hx)
  · obtain ⟨k, x, hx, rfl⟩ := h3 g
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-k) c0.ne')
    refine ⟨j, by have := Int.emod_lt_of_pos (-k) c0; omega, ?_⟩
    rw [← mul_assoc, ← zpow_natCast, ← _root_.zpow_add, ← hj]
    exact mul_mem ((h1 _).2 (Int.dvd_of_emod_eq_zero (by simp))) (l hx)
  · obtain ⟨k, x, hx, rfl⟩ := h3 g
    obtain ⟨m, y, hy, e⟩ := h3 (x * n * x⁻¹)
    have : F ^ m ∈ S := (S.mul_mem_cancel_right (l hy)).1 (e ▸ mul_mem (mul_mem (l hx) hn) (inv_mem (l hx)))
    have := mul_mem this (l (Subgroup.Normal.conj_mem ‹_› y hy (F ^ k)))
    convert this using 1
    calc _ = F ^ k * (x * n * x⁻¹) * (F ^ k)⁻¹ := by group
      _ = _ := by rw [e]; group
theorem exists_irreducible_intertwiner [IsAlgClosed E] (hd : 1 ≤ d) (ρ : G →* Matrix (Fin d) (Fin d) E) : ∃ (e : ℕ) (σ : G →* Matrix (Fin e) (Fin e) E) (P : Matrix (Fin d) (Fin e) E),
    Submodule.span E (Set.range σ) = ⊤ ∧ P ≠ 0 ∧ ∀ x, ρ x * P = P * σ x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let R : Representation E G (Fin d → E) := toLinAlgEquiv'.toMonoidHom.comp ρ
  obtain ⟨W, ⟨a1, a2⟩, m⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule E (Fin d → E))) {A | (∀ g, A ≤ A.comap (R g)) ∧ A ≠ ⊥} ⟨⊤, by simp, top_ne_bot⟩
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 a2
  have hs := TraceDivisibilityCharacters.KOfA.burnside_span_range_eq_top (R.subrepresentation W a1) fun N hN => by
    by_contra n
    push Not at n
    refine m (N.map W.subtype) ⟨?_, fun h => n.1 (Submodule.map_injective_of_injective W.injective_subtype (by rw [h]; simp))⟩ ?_
    · rintro g _ ⟨v, hv, rfl⟩; exact ⟨_, hN g v hv, rfl⟩
    · simpa using Submodule.map_strictMono_of_injective W.injective_subtype n.2.lt_top
  let b := Module.finBasis E W
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (R.subrepresentation W a1), LinearMap.toMatrix b (Pi.basisFun _ _) W.subtype, ?_, fun h => a2 ?_, fun x => ?_⟩
  · have := congrArg (Submodule.map (LinearMap.toMatrix b b).toLinearMap) hs
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this
    exact this
  · rw [← W.range_subtype, (LinearEquiv.map_eq_zero_iff _).1 h]; simp
  · refine Eq.trans ?_ (LinearMap.toMatrix_comp b b _ _ _)
    refine Eq.trans ?_ (LinearMap.toMatrix_comp b (Pi.basisFun _ _) _ (toLin' (ρ x)) W.subtype).symm
    simp
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
