import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.JetAdmissibility
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

namespace PadicSections
namespace G

open PadicSections.B Matrix

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem OOpMvF_surj [IsAlgClosed k] (hF : IsFunField k F) {K₁ : Type} [Field K₁] [Algebra k K₁]
    {N : ℕ} {zP : Fin N → HPlace k K₁ → HPlace k F} {E : HDiv k F} {t : F} {P₀ : HPlace k K₁}
    (hadm : IsAdmissibleMovingPlace zP E t P₀) {n : ℕ} {J : Fin n → (F →ₗ[k] F)} (hJ : OOpMvC_Spec t n J)
    {g : ℤ} (hg : IsGenus k F g) (hd1 : ∀ V : HPlace k F, V.deg = 1)
    (hRR : ∀ D : HDiv k F, 2 * g - 1 ≤ D.deg → (Module.finrank k (LSp D) : ℤ) ≤ D.deg + 1 - g)
    (hdeg : 2 * g - 1 ≤ (E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀).deg)
    {r : ℕ} (b : Fin r → F) (hb : LinearIndependent k b) (hbE : ∀ q, b q ∈ LSp E)
    (hr : Module.finrank k (LSp E) = r) :
    Function.Surjective (fun s : Fin r → k =>
      (Matrix.of fun (x : Fin N × Fin n) q => PlaceValue (zP x.1 P₀) (J x.2 (b q))) *ᵥ s) := by
  classical
  set A : Matrix (Fin N × Fin n) (Fin r) k := Matrix.of fun x q => PlaceValue (zP x.1 P₀) (J x.2 (b q))
  set D₁ := E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀
  let B : (Fin r → k) →ₗ[k] F := Fintype.linearCombination k b
  have hB : ∀ s, B s = ∑ q, s q • b q := fun s => Fintype.linearCombination_apply k b s
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun s hs => ?_
    rw [hB] at hs
    ext q; exact Fintype.linearIndependent_iff.1 hb s hs q
  have hker : ∀ s, A *ᵥ s = 0 → B s ∈ LSp D₁ := by
    intro s hs
    have hfE : B s ∈ LSp E := by
      rw [hB]; exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hbE q)
    refine mem_riemannRochSpace_iff_inL₃.2 (inL_sub_movingPointsDivisor_of_jets_eq_zero hJ hadm (mem_riemannRochSpace_iff_inL₃.1 hfE) fun j i => ?_)
    obtain ⟨c, hc⟩ := hadm.2.2 j
    rw [hB, OOpMvE_ev_comb hF hJ hc b
      (fun q => OOpMvD_mem (mem_riemannRochSpace_iff_inL₃.1 (hbE q)) hc (hadm.2.1 j)) s i]
    have := congrFun hs (j, i)
    simpa [A, Matrix.mulVec, dotProduct] using this
  have hfin1 : FiniteDimensional k (LSp D₁) := (hg.1 D₁).1
  set K := LinearMap.ker A.mulVecLin
  have hle : K.map B ≤ LSp D₁ := by
    rintro _ ⟨s, hs, rfl⟩
    exact hker s hs
  have hK : Module.finrank k K ≤ Module.finrank k (LSp D₁) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective B hinj K)]
    exact Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hdim1 := (hg.1 E).2
  have hdim2 := hRR D₁ hdeg
  have hdd : D₁.deg = E.deg - n * N := OOpMvE_deg hd1 zP P₀ E n
  have hcod : Module.finrank k (Fin N × Fin n → k) = N * n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle2 := Submodule.finrank_le (LinearMap.range A.mulVecLin)
    rw [hcod] at hle2 ⊢
    rw [hr] at hdim1
    have : (N * n : ℤ) ≤ (Module.finrank k (LinearMap.range A.mulVecLin) : ℤ) := by
      have h3 : (Module.finrank k K : ℤ) ≤ (Module.finrank k (LSp D₁) : ℤ) := by exact_mod_cast hK
      have h4 : (Module.finrank k (LinearMap.range A.mulVecLin) : ℤ) + Module.finrank k K = r := by
        exact_mod_cast hrn
      rw [hdd] at hdim2
      nlinarith
    have : N * n ≤ Module.finrank k (LinearMap.range A.mulVecLin) := by exact_mod_cast this
    omega
  intro y
  obtain ⟨s, hs⟩ := LinearMap.range_eq_top.1 htop y
  exact ⟨s, hs⟩

end G
end PadicSections
