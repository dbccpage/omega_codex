import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.PowersInOpenSubgroup

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SL2E

open Nf0SL2A Nf0SL2B Nf0SL2 Nf0SL2C

variable {G : Type} [Group G]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

theorem exists_cjk_eq_conj {π : E →* G} {a e1 : E} (he1 : π e1 = π a)
    (hc1 : ∀ x ∈ π.ker, e1 * x * e1⁻¹ = x) : ∃ w : π.ker, ∀ z, kernelConjEquiv π a z = w * z * w⁻¹ := by
  have hw : e1⁻¹ * a ∈ π.ker := by simp [MonoidHom.mem_ker, he1]
  refine ⟨⟨e1⁻¹ * a, hw⟩, fun z => ?_⟩
  have hz : e1⁻¹ * a * (z : E) * (e1⁻¹ * a)⁻¹ ∈ π.ker := by
    simp [MonoidHom.mem_ker, he1, (MonoidHom.mem_ker).1 z.2]
  ext
  show a * (z : E) * a⁻¹ = e1⁻¹ * a * (z : E) * (e1⁻¹ * a)⁻¹
  have := hc1 _ hz
  calc a * (z : E) * a⁻¹ = e1 * (e1⁻¹ * a * (z : E) * (e1⁻¹ * a)⁻¹) * e1⁻¹ := by group
    _ = _ := this

theorem mem_Ga_one {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (y : D) :
    y ∈ NrLE.ClosedLowerCentralTerm D 1 := by
  unfold NrLE.ClosedLowerCentralTerm
  exact Subgroup.le_topologicalClosure _ (by simp)

variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem ld_oj_of_exists_conj (hCu : ConjugatePowerAutomorphismProperty) (hn : 3 ≤ n) [CompactSpace E'] [T2Space E'] {π : E →* G} {π' : E' →* G}
    [CompactSpace π'.ker] {c : Fin n → π.ker} {c' : Fin n → π'.ker}
    {ch : Fin (n - 1) → π'.ker →* Multiplicative ℤ_[l]}
    (hdok : GenusZeroNumberField.IsMarkedProLGroup l π'.ker (fun i : Fin (n - 1) => c' (Fin.castLE (Nat.sub_le n 1) i)) ch)
    (hu : ∀ i, IsUnit (Multiplicative.toAdd (ch i (c' ⟨n - 1, by omega⟩))))
    (be0 bt : π.ker ≃ₜ* π'.ker)
    (hb0 : ∀ i, CarriesOntoConjugate be0.toMulEquiv (GenusZeroNumberField.KernelMarkedClosure π.ker c i) (GenusZeroNumberField.KernelMarkedClosure π'.ker c' i))
    (hbt : ∀ i, CarriesOntoConjugate bt.toMulEquiv (GenusZeroNumberField.KernelMarkedClosure π.ker c i) (GenusZeroNumberField.KernelMarkedClosure π'.ker c' i))
    (h0 : ∃ f : π'.ker, be0 (c ⟨0, by omega⟩) = f * c' ⟨0, by omega⟩ * f⁻¹)
    (h1 : ∃ f : π'.ker, bt (c ⟨0, by omega⟩) = f * c' ⟨0, by omega⟩ * f⁻¹) :
    NrLE.ExistsConjugatorAtDepth (fun i : Fin (n - 1) => c' (Fin.castLE (Nat.sub_le n 1) i)) ⟨0, by omega⟩ 1
      (be0.symm.trans bt) := by
  have hZ : ∀ i : Fin n, ∃ f : π'.ker, (NrLE.ZpowersClosure c' i).map (be0.symm.trans bt).toMulEquiv.toMonoidHom
      ≤ MulAut.conj f • NrLE.ZpowersClosure c' i := by
    intro i
    obtain ⟨f, hf⟩ := carriesToConj_trans (carriesToConj_symm (hb0 i)) (hbt i)
    exact ⟨f, le_of_eq hf⟩
  have hy : ∃ g : π'.ker, (be0.symm.trans bt) (c' ⟨0, by omega⟩) = g * c' ⟨0, by omega⟩ ^ 1 * g⁻¹ := by
    obtain ⟨f0, hf0⟩ := h0
    obtain ⟨f1, hf1⟩ := h1
    refine ⟨bt (be0.symm f0⁻¹) * f1, ?_⟩
    have e1 : c' ⟨0, by omega⟩ = f0⁻¹ * be0 (c ⟨0, by omega⟩) * f0 := by rw [hf0]; group
    have e2 : be0.symm (c' ⟨0, by omega⟩) = be0.symm f0⁻¹ * c ⟨0, by omega⟩ * be0.symm f0 := by
      conv_lhs => rw [e1]
      simp
    show bt (be0.symm (c' ⟨0, by omega⟩)) = _
    rw [e2, map_mul, map_mul, hf1, map_inv, map_inv]
    group
  have := hCu l n hn π'.ker c' ch hdok hu (be0.symm.trans bt) 1 hZ hy
  choose g hg using this
  exact ⟨g, fun i => by simpa using hg i, fun i => mem_Ga_one _⟩

theorem exists_cjk_pow_eq_conj_pow (hCu : ConjugatePowerAutomorphismProperty) (hn : 3 ≤ n) [CompactSpace E'] [T2Space E'] {π' : E' →* G}
    [CompactSpace π'.ker] {c' : Fin n → π'.ker}
    {ch : Fin (n - 1) → π'.ker →* Multiplicative ℤ_[l]}
    (hdok : GenusZeroNumberField.IsMarkedProLGroup l π'.ker (fun i : Fin (n - 1) => c' (Fin.castLE (Nat.sub_le n 1) i)) ch)
    (hu : ∀ i, IsUnit (Multiplicative.toAdd (ch i (c' ⟨n - 1, by omega⟩))))
    (hk' : GenusZeroNumberField.Keeps π' c') (e' : E') (q : ℕ)
    (hq : ∃ f : π'.ker, e' * (c' ⟨0, by omega⟩ : E') * e'⁻¹ =
      (f : E') * ((c' ⟨0, by omega⟩ : E') ^ q) * (f : E')⁻¹) (k : ℕ) :
    ∀ i : Fin (n - 1), ∃ g : π'.ker, kernelConjEquiv π' (e' ^ k) (c' (Fin.castLE (Nat.sub_le n 1) i)) =
      g * c' (Fin.castLE (Nat.sub_le n 1) i) ^ (q ^ k) * g⁻¹ := by
  have hZ : ∀ i : Fin n, ∃ f : π'.ker, (NrLE.ZpowersClosure c' i).map (kernelConjEquiv π' (e' ^ k)).toMulEquiv.toMonoidHom
      ≤ MulAut.conj f • NrLE.ZpowersClosure c' i := by
    intro i
    obtain ⟨f, hf⟩ := carriesOntoConjugate_cjk_of_keeps hk' (e' ^ k) i
    exact ⟨f, le_of_eq hf⟩
  exact hCu l n hn π'.ker c' ch hdok hu (kernelConjEquiv π' (e' ^ k)) (q ^ k) hZ (conj_pow_iter hq k)

end Nf0SL2E
end G
end PadicSections
