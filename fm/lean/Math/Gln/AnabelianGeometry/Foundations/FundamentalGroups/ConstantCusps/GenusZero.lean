import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.GroupStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem lift_actsInnerOn_of_acts_trivially {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {π : E →* HE.GK K} {c : Fin n → π.ker}
    {PL : Set (ValuationSubring (HE.Cl K))} {D : HE.Datum K}
    {aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p)} {t : Fin n → Option D.Om}
    {i0 : ℕ} {al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker} (hLB : LinkB p l n π c PL D aU t i0 al) (e0 : E)
    (h1 : ∀ y : D.Om, π e0 • y = y) : actsInnerOn π.ker e0 := by
  obtain ⟨e1, he1, hRel⟩ := hLB.2.2.2.2.2.2 (π e0) (RingEquiv.refl _) rfl (fun y => ⟨y, rfl⟩)
    (fun x => by rw [h1 x]; rfl)
  have hc : ∀ x ∈ π.ker, e1 * x * e1⁻¹ = x := by
    intro x hx
    obtain ⟨σ, hσ⟩ := al.surjective ⟨x, hx⟩
    have h := hRel σ σ (fun _ => rfl)
    rw [hσ] at h
    exact h.symm
  refine ⟨e1⁻¹ * e0, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, he1, inv_mul_cancel]
  · intro x hx
    have hf : e1⁻¹ * e0 ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he1, inv_mul_cancel]
    have hy : (e1⁻¹ * e0) * x * (e1⁻¹ * e0)⁻¹ ∈ π.ker :=
      π.ker.mul_mem (π.ker.mul_mem hf hx) (π.ker.inv_mem hf)
    have := hc _ hy
    calc e0 * x * e0⁻¹ = e1 * ((e1⁻¹ * e0) * x * (e1⁻¹ * e0)⁻¹) * e1⁻¹ := by group
      _ = (e1⁻¹ * e0) * x * (e1⁻¹ * e0)⁻¹ := this

theorem ptNorm_aStar {n : ℕ} {K : Type} [Field K] {D : HE.Datum K} {t : Fin n → Option D.Om}
    (h : PtNorm t) :
    PtNorm (aStar n t) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    apply h.1
    exact Option.map_injective (algebraMap D.Om (AlgebraicClosure D.Om)).injective hij
  · intro i
    obtain ⟨h0, h1, h2⟩ := h.2 i
    refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
    · show Option.map _ (t i) = _; rw [h0 hi]; simp
    · show Option.map _ (t i) = _; rw [h1 hi]; simp
    · show Option.map _ (t i) = _; rw [h2 hi]; rfl

theorem da5_of (hG : FrobeniusPowersConjugateGenusFree) (hF : NormedTupleGroupFinGenProL) : FrobeniusPowersConjugateInOut := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy D aU t i0 al hDP hR hLB hK hDeg
  obtain ⟨hp, hl, hpl, hn, hFun, hcont, hsurj, -, hInn, hPLS, hDen, -⟩ := hy
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CharP D.Om p := HE.charP_of_evaluation (D := D) hp hR.1 hR.2.2.1
  have : CharP (AlgebraicClosure D.Om) p :=
    charP_of_injective_algebraMap (algebraMap D.Om (AlgebraicClosure D.Om)).injective p
  have hl0 : (l : AlgebraicClosure D.Om) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure D.Om) p]
    intro hd
    rcases (Nat.dvd_prime hl).1 hd with h | h
    · exact hp.one_lt.ne' h
    · exact hpl h
  have hker : IsClosed ((π.ker : Subgroup E) : Set E) := isClosed_singleton.preimage hcont
  have hFg : isFinGenProL l π.ker := hF l n (AlgebraicClosure D.Om) hl hl0 hn (aStar n t)
    (ptNorm_aStar hLB.2.1) E π.ker hker ⟨al⟩
  exact hG p l ka K E π S PL hp hl hpl hFun hcont hsurj hInn hPLS hDen hFg D hDP hR hDeg ⊤
    isOpen_univ (fun e _ h1 => lift_actsInnerOn_of_acts_trivially hLB e h1)

theorem cuspsAreConstants_of_genusFree_statements (hG : FrobeniusPowersConjugateGenusFree) (hF : NormedTupleGroupFinGenProL) (hI : ConjugationKeepsInertiaClasses) (h6 : NormedTuplesMatch) :
    CuspsAreConstants :=
  cuspsAreConstants_of_frobeniusPowersConjugate (da5_of hG hF) hI h6

end HR
end G
end PadicSections
