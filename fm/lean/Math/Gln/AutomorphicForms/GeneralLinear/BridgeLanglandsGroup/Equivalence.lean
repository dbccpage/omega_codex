import Gln.AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.CompletedLFunctions
import Gln.AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.LanglandsDatum

open NumberField Filter Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.CompletedLFunctionComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.QuarticTwistFamilies GeneralLinearForms.RamanujanBridge.Top
open LocalLanglandsTheory (Qb)

section
variable {C Ω : Type} [CommRing C] [CommRing Ω] [TopologicalSpace C] [Fn C] [Sp C] {Ψ : C ≃+* ℂ} {Θ : Ω ≃+* Qb} (c : Cusps) (k : Dic' Ψ)
  {D : LocalLanglandsTheory.Datum} {N : Datum C Ω D.Z} (M : Match Θ k.toDic D N)
include M
section
variable {E T : Type} [Field E] [CommRing T] [TopologicalSpace T] {ι : E → T} {ε : T} {κ : E → Ω}
section
variable [NumberField E] {Φ : T ≃+* RamanujanSelberg.Ad E} (F : Frame ι ε Φ) {η : E →+* Qb} (hκ : ∀ a, Θ (κ a) = η a)
include F hκ
theorem equation_iff : (∀ n (ρ : D.Z → Mat n C), N.IsRep κ ρ → ∃ (b : Place ε → FiniteList (C × ℕ)) (μ R : FiniteList C) (A u : C) (Λ : C → C),
    (∀ v, N.Factor ι κ ρ v (b v)) ∧ N.Signs κ ρ μ ∧ Completes (fun v => v.1.2) b μ R A u Λ ∧ ∀ s, Λ s = 0 → Fn.re s = half 1) ↔
    ∀ n (ρ : D.Z → LocalLanglandsTheory.Mat n), D.IsRep η ρ → ∃ (b : RamanujanSelberg.Pl E → Multiset (ℂ × ℕ)) (μ : Multiset ℂ) (R : Multiset ℝ) (A : ℝ) (u : ℂ) (Λ : ℂ → ℂ),
    (∀ v, D.Factor η ρ v (b v)) ∧ D.Signs η ρ μ ∧ LocalLanglandsTheory.Completes (fun v => LocalLanglandsTheory.euler (RamanujanSelberg.q v) (b v)) μ R A u Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2 := by
  have s : Function.Surjective fun (b : Place ε → FiniteList (C × ℕ)) v => lm (Prod.map Ψ id) (b (placeEquiv₃ F v)) :=
    (lm_surj (Ψ.surjective.prodMap Function.surjective_id)).comp_left.comp ((placeEquiv₃ F).symm.arrowCongr (.refl _)).surjective
  simp only [(rep_surj Ψ _ _).forall, s.exists, (lm_surj Ψ.surjective).exists, exists_and_left, isRep_iff M hκ, signs_iff M hκ _ k, (placeEquiv₃ F).surjective.forall,
    factor_iff F M hκ]
  refine forall₃_congr fun _ _ _ => exists_congr fun b => and_congr_right' (exists_congr fun μ => and_congr_right' ?_)
  exact completes_iff k (placeEquiv₃ F).symm ((placeEquiv₃ F).surjective.forall.2 fun v => by rw [Equiv.symm_apply_apply]; rfl) b _ (fun v => by rw [Equiv.apply_symm_apply]) μ
include c
theorem laws_iff : N.Laws ι ε κ ↔ D.Laws η :=
  ⟨fun h => ⟨(par_iff c F M hκ).1 h.1, (aut_iff c F M hκ).1 h.2, (unique_iff F M hκ).1 h.3, (good_iff c F M hκ).1 h.4, (arch_iff c F M hκ k.exp).1 h.5,
    (equation_iff k M F hκ).1 h.6, (artin_iff c F M hκ).1 h.7, (sep_iff c F k.toDic).1 h.8⟩,
  fun h => ⟨(par_iff c F M hκ).2 h.1, (aut_iff c F M hκ).2 h.2, (unique_iff F M hκ).2 h.3, (good_iff c F M hκ).2 h.4, (arch_iff c F M hκ k.exp).2 h.5,
    (equation_iff k M F hκ).2 h.6, (artin_iff c F M hκ).2 h.7, (sep_iff c F k.toDic).2 h.8⟩⟩
end
include c
theorem toLaws (h : D.IsLanglands) {d : ℕ} {b : Fin d → E} (hA : IsAdeles b ι ε) (t : IsHom κ) : N.Laws ι ε κ := by
  obtain ⟨_, Φ, p1, p2, p3⟩ := adU_holds₂ E T d b ι ε hA
  exact (laws_iff c k M ⟨p1, p2, p3⟩ (η := Θ.toRingHom.comp (RingHom.mk' ⟨⟨κ, t.1⟩, t.3⟩ t.2)) fun _ => rfl).2 (h E _)
end
include c
theorem Match.iff : N.IsLanglands ↔ D.IsLanglands := by
  constructor
  · intro h E _ _ η
    obtain ⟨d, b, hb⟩ := (ad_holds E).1
    exact (laws_iff c k M (Φ := .refl _) ⟨⟨continuous_id, continuous_id⟩, fun _ => rfl, rfl⟩ fun _ => Θ.apply_symm_apply _).1
      (h E (RamanujanSelberg.Ad E) d b _ _ (Θ.symm.toRingHom.comp η) ((ad_holds E).2 d b hb) ⟨map_one _, map_add _, map_mul _⟩)
  · intro h E T _ _ _ d b ι ε κ hA t
    let _ := hA.ring.toCommRing
    let F : Field E := IsField.toField ⟨⟨1, 0, hA.ne⟩, hA.ring.mul_comm, fun h => hA.inv _ h⟩
    exact @toLaws C Ω _ _ _ _ _ Ψ Θ c k D N M E T F hA.toIsRing.toCommRing _ ι ε κ h d b hA t
end

def words (D : LocalLanglandsTheory.Datum) : Datum ℂ Qb D.Z := toWords (.refl _) dictionary_refl.toDic D
theorem words_iff (c : Cusps) (D : LocalLanglandsTheory.Datum) : (words D).IsLanglands ↔ D.IsLanglands := Match.iff c dictionary_refl (toWords_match _ _ D)
theorem ofWords_iff (c : Cusps) {C Ω Z : Type} [CommRing C] [CommRing Ω] [TopologicalSpace C] [Fn C] [Sp C] [Group Z] [TopologicalSpace Z] {y : Fin 2 → C}
    (hC : IsComplexWithPiAndGamma y) (hΩ : IsQbar Ω) (N : Datum C Ω Z) : ∃ (Ψ : C ≃+* ℂ) (Θ : Ω ≃+* Qb) (k : Dic' Ψ),
      Match Θ k.toDic (ofWords Θ k.toDic N) N ∧ (N.IsLanglands ↔ (ofWords Θ k.toDic N).IsLanglands) :=
  let ⟨Ψ, k⟩ := hC.dic; let ⟨Θ⟩ := hΩ.equiv; ⟨Ψ, Θ, k, ofWords_match _ _ N, Match.iff c k (ofWords_match _ _ N)⟩

theorem toClaim (c : Cusps) (D : LocalLanglandsTheory.Datum) (h : D.IsLanglands) : Claim := ⟨ℂ, Qb, D.Z, _, _, _, _, _, _, _, _, isSp_one_I, isQbar, words D, (words_iff c D).2 h⟩
theorem ofClaim (c : Cusps) (h : Claim) : LocalLanglandsTheory.LanglandsGroup := by
  obtain ⟨C, Ω, Z, _, _, _, _, _, _, _, y, hC, hΩ, N, h⟩ := h
  obtain ⟨_, _, _, -, e⟩ := @ofWords_iff c C Ω Z hC.toIsRing.toCommRing hΩ.1.toIsRing.toCommRing _ _ _ N.group _ y hC hΩ N
  exact ⟨_, e.1 h⟩

end GeneralLinearForms.CompletedLFunctionComparison
