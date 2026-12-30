import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Tw
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem gal_not_le {K k' : Fld} (h : ¬ k' ≤ K) : ∃ g ∈ Gal K, g ∉ Gal k' := by
  by_contra c
  push Not at c
  exact h fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (c g hg) x hx

theorem exists_gen {d : ℕ} (hd : d.Prime) {Γ : Type} [Group Γ] (ξ : Γ →* Multiplicative (ZMod d)) (g : Γ)
    (h : ξ g ≠ 1) : ∃ t, ξ t = Multiplicative.ofAdd 1 := by
  have : Fact d.Prime := ⟨hd⟩
  have a0 : Multiplicative.toAdd (ξ g) ≠ 0 := h
  refine ⟨g ^ (Multiplicative.toAdd (ξ g))⁻¹.val, ?_⟩
  rw [map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ a0, toAdd_ofAdd]

theorem cmp : SolubleTowers.Cmp := by
  intro k k' _ _ d s σ η C hd K K' _ _ h hK
  by_cases c : k' ≤ K
  · exact .inl c
  right
  obtain ⟨g, gK, gk'⟩ := gal_not_le c
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  obtain ⟨χ, hχ, hη⟩ := C.eta
  have inc := CharactersWithLocalConditions.Gal_anti h
  obtain ⟨⟨t, ht⟩, e⟩ := exists_gen hd (ξ.comp (Subgroup.inclusion inc)) ⟨g, gK⟩ fun e => gk' ((hξ _).1 e)
  have e' : ξ ⟨t, inc ht⟩ = Multiplicative.ofAdd 1 := e
  have hL : Gal K' = Gal K ⊓ Gal k' := by rw [hK, CharactersWithLocalConditions.Gal_sup]
  have hG : GalOver K K' := by
    have g1 := AutomorphicTensorProduct.galOver_of_cyc C
    refine ⟨hK ▸ le_sup_left, fun g hg h' hh => ?_⟩
    rw [hL] at hh ⊢
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
    exact Subgroup.mem_inf.2 ⟨(Gal K).mul_mem ((Gal K).mul_mem hg h1) ((Gal K).inv_mem hg), g1.2 g (inc hg) h' h2⟩
  let τ : K' ≃+* K' :=
    { toFun := fun a => ⟨t a, ClassFieldsTheory.I.map_mem hG ⟨t, ht⟩ a⟩
      invFun := fun a => ⟨t⁻¹ a, ClassFieldsTheory.I.map_mem hG ⟨t, ht⟩⁻¹ a⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  refine ⟨t, τ, ?_, hG.1, ht, fun a => rfl, ⟨ξ.comp (Subgroup.inclusion inc), fun g => ?_, e⟩,
    ⟨χ.comp (Subgroup.inclusion inc), fun g => ?_, AutomorphicTensorProduct.isArt_res h (AutomorphicTensorProduct.chi_cont hχ) hη⟩⟩
  · exact (hξ ((⟨t, inc ht⟩ : Gal k)⁻¹ * ⟨s, C.mem⟩)).1 (by rw [map_mul, map_inv, hs, e', inv_mul_cancel])
  · rw [MonoidHom.comp_apply, hξ, hL]
    exact ⟨fun h => ⟨g.2, h⟩, fun h => h.2⟩
  · rw [MonoidHom.comp_apply, hχ, hL]
    exact ⟨fun h => ⟨g.2, h⟩, fun h => h.2⟩

end SolubleTowers.Tw
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Tw
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem primeCyclicTowerLe_le {n : ℕ} {k K : Fld} (h : PrimeCyclicTowerLe n k K) : k ≤ K := by
  induction h with
  | refl n k => exact le_rfl
  | step n k k' k'' d s σ η C _ hd ih => exact ih.trans C.le

theorem primeCyclicTowerLe_finiteDimensional {n : ℕ} {k K : Fld} (h : PrimeCyclicTowerLe n k K) (f : FiniteDimensional ℚ k) : FiniteDimensional ℚ K := by
  cases h with
  | refl => exact f
  | step n k k' k'' d s σ η C _ hd => infer_instance

theorem primeCyclicTowerLe_mono {n : ℕ} {k K : Fld} (h : PrimeCyclicTowerLe n k K) : ∀ m, n ≤ m → PrimeCyclicTowerLe m k K := by
  induction h with
  | refl n k => exact fun m _ => .refl m k
  | step n k k' k'' d s σ η C _ hd ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .step m k k' k'' d s σ η C (ih m (by omega)) hd

theorem primeCyclicTowerLe_trans {n m : ℕ} {k K K' : Fld} (a : PrimeCyclicTowerLe n k K) (h : PrimeCyclicTowerLe m K K') : PrimeCyclicTowerLe (n + m) k K' := by
  induction h with
  | refl m K => exact primeCyclicTowerLe_mono a _ (by omega)
  | step m K k' k'' d s σ η C _ hd ih => exact .step (n + m) k k' k'' d s σ η C (ih a) hd

theorem primeCyclicTowerLe_sup {n : ℕ} {k K : Fld} (h : PrimeCyclicTowerLe n k K) (X : Fld) (fX : FiniteDimensional ℚ X) (fk : FiniteDimensional ℚ k) :
    PrimeCyclicTowerLe n (k ⊔ X) (K ⊔ X) := by
  induction h with
  | refl n k => exact .refl n _
  | step n k k' k'' d s σ η C t hd ih =>
    have ih := ih fk
    have n₁ : NumberField (k' ⊔ X : Fld) := CharactersWithLocalConditions.nf _
    have n₂ : NumberField (k'' ⊔ X : Fld) := CharactersWithLocalConditions.nf _
    have e : k'' ⊔ X = (k' ⊔ X) ⊔ k'' := by
      rw [sup_right_comm, sup_eq_right.2 C.le]
    rcases cmp k' k'' d s σ η C hd (k' ⊔ X) (k'' ⊔ X) le_sup_left e with c | ⟨u, τ, -, D⟩
    · have e' : k'' ⊔ X = k' ⊔ X := by rw [e]; exact sup_eq_left.2 c
      rw [e']
      exact primeCyclicTowerLe_mono ih _ (by omega)
    · exact .step n _ _ _ d u τ _ D ih hd

theorem sol_of {F L : Fld} (S : SolStep F L) : WeilDeligneTheory.B.Sol F L := by
  obtain ⟨le, fd, nm, ⟨m, hm⟩⟩ := S
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hm
  exact ⟨fd, ⟨le, fun g hg a ha => nm.conj_mem ⟨a, CharactersWithLocalConditions.Gal_anti le ha⟩ ha ⟨g, hg⟩⟩, m, fun g hg => hm hg⟩

theorem adm_step {k' k'' : Fld} [NumberField k'] [NumberField k''] {d : ℕ} {s : G} {σ : k'' ≃+* k''} {η : Hecke k'}
    (C : CycExt k' k'' d s σ η) (h : Adm k') : Adm k'' := by
  obtain ⟨F, L, nF, tr, a, b, S⟩ := h
  obtain ⟨ξ, hξ, -⟩ := C.hom
  obtain ⟨E, hS, hE⟩ := WeilDeligneTheory.B.core_field (sol_of S) (ξ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti b))) k''
    fun g hg => (hξ _).2 hg
  refine ⟨F, E, nF, tr, a.trans C.le, fun x hx => mem_of_fixed fun g hg => ?_, hS.step⟩
  obtain ⟨gL, f⟩ := (hE g).1 hg
  exact CharactersWithLocalConditions.mem_Gal.1 ((hξ _).1 (f 1 (one_mem _) ⟨g, gL⟩ (by simp))) x hx

theorem primeCyclicTowerLe_admissible {n : ℕ} {k K : Fld} (h : PrimeCyclicTowerLe n k K) (a : Adm k) : Adm K := by
  induction h with
  | refl n k => exact a
  | step n k k' k'' d s σ η C _ hd ih => exact adm_step C (ih a)

theorem exists_primeCyclicTowerLe_of_tower {a b : Fld} (h : UnitaryConverseTheorem.SolubleBaseChangeInduction.Tw a b) : ∃ n, PrimeCyclicTowerLe n a b := by
  induction h with
  | refl => exact ⟨0, .refl 0 _⟩
  | step k' k'' d s σ η C _ hd ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .step n _ k' k'' d s σ η C h hd⟩

end SolubleTowers.Tw
end
end
