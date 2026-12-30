import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.PrimeUnderPlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
set_option autoImplicit false
noncomputable section
open scoped NumberField Topology

namespace ArtinGaloisProofs.GrunwaldWangClassField
open IsDedekindDomain WeilDeligneTheory

section Ideles
variable {k : Type} [Field k] [NumberField k]

def CompletionPowers (l : HeightOneSpectrum (𝓞 k)) (m : ℕ) : Subgroup (l.adicCompletion k)ˣ :=
  (powMonoidHom m : (l.adicCompletion k)ˣ →* (l.adicCompletion k)ˣ).range

theorem mem_completionPowers {l : HeightOneSpectrum (𝓞 k)} {m : ℕ} {a : (l.adicCompletion k)ˣ} :
    a ∈ CompletionPowers l m ↔ ∃ y, y ^ m = a := Iff.rfl

theorem pow_mem_completionPowers (l : HeightOneSpectrum (𝓞 k)) (m : ℕ) (y : (l.adicCompletion k)ˣ) : y ^ m ∈ CompletionPowers l m :=
  ⟨y, rfl⟩

theorem isOpen_completionPowers (l : HeightOneSpectrum (𝓞 k)) {m : ℕ} (hm : m ≠ 0) : IsOpen (CompletionPowers l m : Set (l.adicCompletion k)ˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [pow_nhds l hm] with x ⟨y, hy⟩
  exact ⟨y, hy.symm⟩

def W0 (S : Set (HeightOneSpectrum (𝓞 k))) (l : HeightOneSpectrum (𝓞 k)) (m : ℕ) : Subgroup (IdeleGroup₄ k) :=
  IdelesUnitOutside₂ (S ∪ {l}) ⊓ (CompletionPowers l m).comap (evI l)

def SplitRayClassExponentSubgroup (S : Set (HeightOneSpectrum (𝓞 k))) (l : HeightOneSpectrum (𝓞 k)) (m : ℕ) : Subgroup (IdeleGroup₄ k) :=
  W0 S l m ⊔ (principalIdele₄ k).range

variable {S : Set (HeightOneSpectrum (𝓞 k))} {l : HeightOneSpectrum (𝓞 k)} {m : ℕ}

theorem mem_unitCompletionPowerIdeles_iff {a : IdeleGroup₄ k} : a ∈ W0 S l m ↔
    (∀ v, v ∉ S → v ≠ l → Valued.v (evI v a : v.adicCompletion k) = 1) ∧ evI l a ∈ CompletionPowers l m := by
  simp only [W0, Subgroup.mem_inf, mem_idelesUnitOutside₂, Subgroup.mem_comap, Set.mem_union, Set.mem_singleton_iff, not_or]
  exact and_congr_left' ⟨fun h v h1 h2 => h v ⟨h1, h2⟩, fun h v h' => h v h'.1 h'.2⟩

theorem isOpen_splitRayClassExponentSubgroup (hm : m ≠ 0) : IsOpen (SplitRayClassExponentSubgroup S l m : Set (IdeleGroup₄ k)) :=
  Subgroup.isOpen_mono le_sup_left ((isOpen_idelesUnitOutside _).inter ((isOpen_completionPowers l hm).preimage (continuous_ideleComponent₄ l)))

theorem principal_mem_splitRayClassExponentSubgroup (u : kˣ) : principalIdele₄ k u ∈ SplitRayClassExponentSubgroup S l m := Subgroup.mem_sup_right ⟨u, rfl⟩

theorem mem_splitRayClassExponentSubgroup_of_unitPower {a : IdeleGroup₄ k} (h : a ∈ W0 S l m) : a ∈ SplitRayClassExponentSubgroup S l m := Subgroup.mem_sup_left h

theorem ideleAt_mem_splitRayClassExponentSubgroup_of_mem (hl : l ∉ S) {v : HeightOneSpectrum (𝓞 k)} (hv : v ∈ S) (b : (v.adicCompletion k)ˣ) :
    F.atI v b ∈ SplitRayClassExponentSubgroup S l m := by
  have hvl : l ≠ v := fun e => hl (e ▸ hv)
  refine mem_splitRayClassExponentSubgroup_of_unitPower (mem_unitCompletionPowerIdeles_iff.2 ⟨fun w hw _ => ?_, ?_⟩)
  · have : w ≠ v := fun e => hw (e ▸ hv)
    rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne this]; simp
  · rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hvl]; exact one_mem _

theorem ideleAt_mem_splitRayClassExponentSubgroup_of_unit {v : HeightOneSpectrum (𝓞 k)} (hv : v ∉ S) (hvl : v ≠ l) (b : (v.adicCompletion k)ˣ)
    (hb : Valued.v (b : v.adicCompletion k) = 1) : F.atI v b ∈ SplitRayClassExponentSubgroup S l m := by
  refine mem_splitRayClassExponentSubgroup_of_unitPower (mem_unitCompletionPowerIdeles_iff.2 ⟨fun w _ _ => ?_, ?_⟩)
  · by_cases e : w = v
    · subst e; rw [ClassFieldsTheory.B.finiteComponent_localIdele]; exact hb
    · rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne e]; simp
  · rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne (Ne.symm hvl)]; exact one_mem _

theorem ideleAt_pow_mem_splitRayClassExponentSubgroup (y : (l.adicCompletion k)ˣ) : F.atI l (y ^ m) ∈ SplitRayClassExponentSubgroup S l m := by
  refine mem_splitRayClassExponentSubgroup_of_unitPower (mem_unitCompletionPowerIdeles_iff.2 ⟨fun w _ hw => ?_, ?_⟩)
  · rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hw]; simp
  · rw [ClassFieldsTheory.B.finiteComponent_localIdele]; exact pow_mem_completionPowers l m y

end Ideles
end ArtinGaloisProofs.GrunwaldWangClassField
