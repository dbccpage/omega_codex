import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Deck
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Discriminant

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Cyclic.Intertwiner

variable {p r : ℕ} [Fact p.Prime] {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C] {D : Data p r T T₀ C} {M : Type} [AddCommGroup M]
  [Module (Iwasawa p T) M]

variable (D) in
theorem Data.exists_independent : ∃ u : Fin (p * r) → D.base.module,
    ∀ a : Fin (p * r) → Iwasawa p T, ∑ i, Iwasawa.map p D.j (a i) • u i = 0 →
      ∀ i, Iwasawa.map p D.j (a i) = 0 := by
  have := D.cover.isFree_down
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := Iwasawa p T₀) (M := D.base.module)
    (n := r) (by rw [D.base.finrank_module, D.base_rank]; omega)
  obtain ⟨e⟩ : Nonempty (Fin p × Fin r ≃ Fin (p * r)) := ⟨finProdFinEquiv⟩
  refine ⟨fun i => D.cover.root ^ ((e.symm i).1 : ℕ) • v (e.symm i).2, fun a h i => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective i
  rw [← e.sum_comp, Fintype.sum_prod_type_right] at h
  simp only [Equiv.symm_apply_apply, smul_smul, ← Finset.sum_smul] at h
  exact D.cover.map_eq_zero_of_sum_root (Fintype.linearIndependent_iff.1 hv _ h k) i

theorem Model.exists_dualFamily (m : Model D M) {q : Ideal (Iwasawa p T)} (hq : IsGoodPrime D.j q) :
    ∃ s ∉ q, Nonempty (DualFamily M (p * r) s) :=
  have := D.cover.isFree_up
  have := m.finite
  have := m.reflexive
  have := hq.isPrime
  have := m.free q hq
  DualFamily.exists_of_free m.finrank q

theorem Model.nonempty_reduction (m : Model D M) : Nonempty (Reduction D M) := by
  have := D.cover.isFree_up
  have := D.cover.isFree_down
  have := m.finite
  have := m.reflexive
  have hn : p * r ≠ 0 := mul_ne_zero (NeZero.ne p) (by have := D.two_le; omega)
  obtain ⟨q, hq⟩ := D.cover.exists_isGoodPrime
  obtain ⟨s, hs, ⟨F⟩⟩ := m.exists_dualFamily hq
  replace hs : (Iwasawa.map p D.j).toRingHom s ≠ 0 := fun h => hs (hq.ker_le h)
  obtain ⟨φ, hφ, hφρ⟩ := exists_deck (σ := (Iwasawa.map p D.σ).toRingHom) F
    (ne_zero_of_map hs) m.finrank hn m.hasTrace D.hasCoprimeDiscriminants D.cover.map_deck_bijective
    D.map_deck_τ
  let ρ := MonoidAlgebra.lift (Iwasawa p T) (Module.End (Iwasawa p T) M) C m.rep
  have hρ (c a) : ρ (.single c a) = a • m.rep c := MonoidAlgebra.lift_single ..
  have htr (z) : F.trace (ρ z) = s * D.linearTrace z := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | single c a => rw [hρ, map_smul, F.trace_eq (m.hasTrace c), D.linearTrace_single, smul_eq_mul]; ring
  obtain ⟨t, ht₀, ht⟩ := D.exists_linearRep_eq_of_ne_zero
  obtain ⟨u, hu⟩ := D.exists_independent
  have hj := D.cover.finite.to_isIntegral
  obtain ⟨f, hf⟩ := exists_isGenerator (ρ := ρ) (ρ₀ := D.linearRep) hj F hs (m.finrank ▸ hn)
    (fun a v => by simp [D.linearRep_single])
    (fun z hz => by simp [htr, D.map_linearTrace (z := z) (a := 0) (by simp [hz])])
    (fun _ _ => ht _) ht₀ hu
  have hfρ (c v) : f (m.rep c v) = D.rep c (f v) := by
    simpa [hρ, D.linearRep_single] using hf.comm (.single c 1) v
  let g : M →ₛₗ[(Iwasawa.map p D.j).toRingHom] D.base.module :=
    ⟨⟨fun v => f (φ v), by simp only [map_add, implies_true]⟩, fun a v => by
      dsimp only
      rw [φ.map_smulₛₗ, f.map_smulₛₗ]
      exact congrArg (· • f (φ v)) (D.cover.map_map_deck a)⟩
  have hg (z v) : g (ρ z v) = D.linearRep z (g v) := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single c a =>
      have : g (m.rep c v) = D.rep c (g v) := (congrArg f (hφρ c v)).trans (hfρ ..)
      rw [hρ, D.linearRep_single, LinearMap.smul_apply, g.map_smulₛₗ, this]
      rfl
  refine ⟨m, .ofBijective φ hφ, φ.map_smulₛₗ, hφρ, f.toAddMonoidHom, f.map_smulₛₗ, hfρ,
    hf.exists_unit F hs (fun _ _ => ht _) ht₀ hg fun v => (hφ.2 v).imp fun _ => congrArg f, fun q hq => ?_⟩
  obtain ⟨s, hs, ⟨F⟩⟩ := m.exists_dualFamily hq
  obtain ⟨t, htq, ht⟩ := D.exists_linearRep_eq hq
  have := D.cover.isRegularLocalRing_quotient
  have : UniqueFactorizationMonoid (Iwasawa p T ⧸ RingHom.ker (Iwasawa.map p D.j).toRingHom) :=
    RegularLocal.uniqueFactorizationMonoid (Iwasawa p T ⧸ RingHom.ker (Iwasawa.map p D.j))
  refine ⟨s * t, hq.isPrime.mul_notMem hs htq, fun v => ?_, fun v hv => ?_⟩
  · rw [map_mul, mul_smul]
    exact hf.exists_eq_smul hj F (fun _ _ => ht _) v
  · rw [mul_comm, mul_smul, ← F.sum_eq]
    exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (mem_vanishing.1 (hf.mem_vanishing v hv) _) Submodule.mem_top

end MainClauses.AnabelianReciprocity.Tower.Cyclic
