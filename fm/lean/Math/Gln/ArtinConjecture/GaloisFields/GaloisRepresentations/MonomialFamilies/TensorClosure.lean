import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MonomialFamilies.ProductsAndDuals
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.MonomialTensor
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialTensorDual₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (hB : Base) (hO : Ops)
  (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hA : ArtinGalois.EL.WDa) (hC : ArtinGalois.EL.WDc) (hMF : MackeyF) {F : Fld} [NumberField F]

theorem exists_list {x : Val F} (h : x ∈ MonomialValueSubmonoid r F) :
    ∃ (k : ℕ) (θ : Fin k → Fam F), (∀ i, Monomial r (θ i)) ∧ ∑ i, val (θ i) = x := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨θ, hθ, rfl⟩ := hx
    exact ⟨1, fun _ => θ, fun _ => hθ, Fin.sum_univ_one _⟩
  | zero => exact ⟨0, Fin.elim0, fun i => i.elim0, Finset.sum_empty⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, θ, h1, rfl⟩ := hx
    obtain ⟨l, θ', h2, rfl⟩ := hy
    refine ⟨k + l, Fin.append θ θ', fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact h1 i
      · rw [Fin.append_right]; exact h2 i
    · simp [Fin.sum_univ_add]

theorem mono_iff (V : Fam F) :
    Mono r V ↔ (∀ v, (V.fin v).N = 0) ∧ ∃ p ∈ MonomialValueSubmonoid r F, ∃ q ∈ MonomialValueSubmonoid r F, val V + q = p := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨k, l, θ, θ', h1, h2, h⟩
    rw [sumEq_iff, Fintype.sum_option] at h
    exact ⟨_, sum_mem fun i _ => AddSubmonoid.subset_closure ⟨θ i, h1 i, rfl⟩,
      _, sum_mem fun i _ => AddSubmonoid.subset_closure ⟨θ' i, h2 i, rfl⟩, h⟩
  · rintro ⟨p, hp, q, hq, h⟩
    obtain ⟨k, θ, h1, rfl⟩ := exists_list hp
    obtain ⟨l, θ', h2, rfl⟩ := exists_list hq
    exact ⟨k, l, θ, θ', h1, h2, by rw [sumEq_iff, Fintype.sum_option]; exact h⟩

include hL hM hB hO hR hA hC hMF

theorem mp_mul {p q : Val F} (hp : p ∈ MonomialValueSubmonoid r F) (hq : q ∈ MonomialValueSubmonoid r F) : valueMul p q ∈ MonomialValueSubmonoid r F := by
  obtain ⟨k, θ, h1, rfl⟩ := exists_list hp
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨Θ, hΘ, rfl⟩ := hx
    rw [show valueMul (∑ i, val (θ i)) (val Θ) = ∑ i, valueMul (val (θ i)) (val Θ) from
      map_sum (⟨⟨fun x => valueMul x (val Θ), zero_valueMul _⟩, fun x y => add_valueMul x y _⟩ : Val F →+ Val F) (fun i => val (θ i)) Finset.univ]
    refine sum_mem fun i _ => ?_
    obtain ⟨η, hη⟩ := ((hO.1 a ε r hL F F).1 (θ i) Θ).1
    rw [← val_tensor_eq_valueMul hR hη]
    exact val_mem_MP_of_monomial_tensor hL hM hB hO hR hA hC hMF (h1 i) hΘ hη
  | zero => rw [valueMul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [valueMul_add]; exact add_mem hx hy

theorem mp_dual {p : Val F} (hp : p ∈ MonomialValueSubmonoid r F) : valueDual p ∈ MonomialValueSubmonoid r F := by
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨θ, hθ, rfl⟩ := hx
    obtain ⟨η, hη⟩ := ((hO.1 a ε r hL F F).1 θ θ).2.1
    rw [← val_dual hR hη]
    exact AddSubmonoid.subset_closure ⟨η, monomial_dual hL hM hB hO hθ hη, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

theorem mono_tensor_family {V V' η : Fam F} (hV : Mono r V) (hV' : Mono r V') (h : IsTensorFamily₃ V V' η) : Mono r η := by
  rw [mono_iff] at hV hV' ⊢
  obtain ⟨N1, p, hp, q, hq, e⟩ := hV
  obtain ⟨N2, p', hp', q', hq', e'⟩ := hV'
  refine ⟨fun v => monodromy_eq_zero_of_isTensor (h.1 v) (N1 v) (N2 v), valueMul p p' + valueMul q q',
    add_mem (mp_mul hL hM hB hO hR hA hC hMF hp hp') (mp_mul hL hM hB hO hR hA hC hMF hq hq'),
    valueMul q p' + valueMul p q', add_mem (mp_mul hL hM hB hO hR hA hC hMF hq hp') (mp_mul hL hM hB hO hR hA hC hMF hp hq'), ?_⟩
  subst e e'
  simp only [val_tensor_eq_valueMul hR h, valueMul_add, add_valueMul]
  abel

theorem mono_dual {V η : Fam F} (hV : Mono r V) (h : Dual V η) : Mono r η := by
  rw [mono_iff] at hV ⊢
  obtain ⟨N1, p, hp, q, hq, e⟩ := hV
  refine ⟨fun v => ?_, valueDual p, mp_dual hL hM hB hO hR hA hC hMF hp, valueDual q, mp_dual hL hM hB hO hR hA hC hMF hq, ?_⟩
  · obtain ⟨n, fin, re, co, d1, d2, hu⟩ := V
    obtain ⟨h₀, h1, -⟩ := h
    dsimp only at h₀
    subst h₀
    exact dual_N (h1 v) (N1 v)
  · rw [val_dual hR h, ← map_add, e]

omit hL hM hB hO hR hA hC hMF in
theorem monomialTensorDual_of (hC : LocalCorrespondence.LLC → ArtinGalois.EL.WDa → ArtinGalois.EL.WDc) : Main → Base → Ops → MackeyF → MonomialTensorDual := by
  intro hM hB hO hMF a ε r hL F _ V V' η hV
  have hA := ArtinGalois.EL.weilRepFirstReduction_holds hM.llc
  have hR := ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc
  exact ⟨fun hV' h => mono_tensor_family hL hM hB hO hR hA (hC hM.llc hA) hMF hV hV' h,
    fun h => mono_dual hL hM hB hO hR hA (hC hM.llc hA) hMF hV h⟩

end ArtinGaloisProofs.MonomialTensorDual₂

theorem ArtinGalois.ConditionalReductions.monomialTensorReduction_holds : ArtinGalois.ConditionalReductions.MonomialTensorReduction := ArtinGaloisProofs.MonomialTensorDual₂.monomialTensorDual_of
