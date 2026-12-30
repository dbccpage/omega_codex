import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TranslateConvolution

section mat
variable {R : Type} [CommRing R] {n : ℕ}

theorem transposeInv_map_mul₂ (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := by
  apply Units.ext
  show ((g * h)⁻¹).valᵀ = (g⁻¹).valᵀ * (h⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem transposeInv_map_one : transposeInverse₃ (1 : GL (Fin n) R) = 1 := by
  apply Units.ext
  show ((1 : GL (Fin n) R)⁻¹).valᵀ = 1
  simp

theorem map_transposeInv {R' : Type} [CommRing R'] (f : R →+* R') (g : GL (Fin n) R) : GeneralLinearGroup.map f (transposeInverse₃ g) = transposeInverse₃ (GeneralLinearGroup.map f g) := by
  apply Units.ext
  show (f.mapMatrix (g⁻¹).valᵀ) = ((GeneralLinearGroup.map f g)⁻¹).valᵀ
  rw [← map_inv]
  ext a b
  rfl

theorem transposeInv_involutive₂ (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := by
  apply Units.ext
  show (g.valᵀ)ᵀ = g.val
  rw [Matrix.transpose_transpose]
end mat

section gen
variable {H : Type} [Group H]

noncomputable def cv (μ₁ μ₂ : H →₀ ℂ) : H →₀ ℂ := μ₁.sum fun y₁ c₁ => μ₂.sum fun y₂ c₂ => Finsupp.single (y₁ * y₂) (c₁ * c₂)

theorem act_act_eq_act_convolution (μ₁ μ₂ : H →₀ ℂ) (Φ : H → ℂ) : act μ₁ (act μ₂ Φ) = act (cv μ₁ μ₂) Φ := by
  funext g
  unfold act cv
  rw [Finsupp.sum_sum_index (by simp) (by intros; ring)]
  refine Finsupp.sum_congr fun y₁ _ => ?_
  rw [Finsupp.sum_sum_index (by simp) (by intros; ring), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun y₂ _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  rw [mul_assoc g]; ring

theorem forall_mem_support_convolution (μ₁ μ₂ : H →₀ ℂ) (p : H → Prop) (hp : ∀ a b, a ∈ μ₁.support → b ∈ μ₂.support → p (a * b)) : ∀ y ∈ (cv μ₁ μ₂).support, p y := by
  intro y hy
  unfold cv at hy
  obtain ⟨a, ha, hy⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hy)
  obtain ⟨b, hb, hy⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hy)
  have := Finsupp.support_single_subset hy
  rw [Finset.mem_singleton] at this
  rw [this]; exact hp a b ha hb

theorem act_one (Φ : H → ℂ) : act (Finsupp.single 1 1) Φ = Φ := by
  funext g; simp [act]
end gen

theorem act_cont {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (μ : H →₀ ℂ) {Φ : H → ℂ} (h : Continuous Φ) : Continuous (act μ Φ) := by
  unfold act Finsupp.sum
  exact continuous_finset_sum _ fun y _ => continuous_const.mul (h.comp (continuous_mul_const y))

theorem main : AdelicAnalysis.St_cmp → RecurrencesAndSeparation.CoefficientTranslationLinearity → AdelicAnalysis.St_bas → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → IteratedLocalOperatorsProperties := by
  intro hcmp hcoL _ _ _ _ _ k _ _ _ n P ν
  have hC := hcmp k n
  have hj : ∀ (u : Pl k) (x : GL (Fin n) (u.adicCompletion k)), transposeInverse₃ (finitePlaceEmbedding u x : G k n) = finitePlaceEmbedding u (transposeInverse₃ x) := by
    intro u x
    apply hC.ext
    · show GeneralLinearGroup.map pinf _ = _
      rw [map_transposeInv]
      show transposeInverse₃ (glInfiniteComponent (finitePlaceEmbedding u x)) = glInfiniteComponent _
      rw [(hC.jF u x).1, (hC.jF u _).1, transposeInv_map_one]
    · intro w
      show GeneralLinearGroup.map (pv w) _ = _
      rw [map_transposeInv]
      show transposeInverse₃ (gv w (finitePlaceEmbedding u x)) = gv w _
      by_cases hw : w = u
      · subst hw; rw [(hC.jF w x).2.1, (hC.jF w _).2.1]
      · rw [(hC.jF u x).2.2 w hw, (hC.jF u _).2.2 w hw, transposeInv_map_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold iteratedLocalOperators
    have : ∀ L : List (Pl k), (∀ u ∈ L, u ∈ P) → ∃ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces P y) ∧ ∀ Φ, L.foldr (fun u F => act ((ν u).mapDomain (finitePlaceEmbedding u)) F) Φ = act μ Φ := by
      intro L
      induction L with
      | nil =>
        intro _
        refine ⟨Finsupp.single 1 1, fun y hy => ?_, fun Φ => (act_one Φ).symm⟩
        have := Finsupp.support_single_subset hy
        rw [Finset.mem_singleton] at this
        rw [this]; exact ⟨map_one _, fun v _ => map_one _⟩
      | cons u L ih =>
        intro hL
        obtain ⟨μ, h1, h2⟩ := ih fun w hw => hL w (List.mem_cons_of_mem _ hw)
        refine ⟨cv ((ν u).mapDomain (finitePlaceEmbedding u)) μ, forall_mem_support_convolution _ _ _ fun a b ha hb => ?_, fun Φ => by rw [List.foldr_cons, h2, act_act_eq_act_convolution]⟩
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
        have hb' := h1 b hb
        refine ⟨by rw [map_mul, (hC.jF u x).1, hb'.1, mul_one], fun v hv => ?_⟩
        have hvu : v ≠ u := fun e => hv (by rw [e]; exact_mod_cast hL u List.mem_cons_self)
        rw [map_mul, (hC.jF u x).2.2 v hvu, hb'.2 v hv, mul_one]
    exact this P.toList fun u hu => Finset.mem_toList.mp hu
  · intro Φ
    unfold iteratedLocalOperators
    induction P.toList with
    | nil => rfl
    | cons u L ih =>
      rw [List.foldr_cons, List.foldr_cons, ← ih]
      funext g
      show act _ _ (transposeInverse₃ g) = act _ _ g
      unfold act
      rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring), Finsupp.sum_mapDomain_index (by simp) (by intros; ring), Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
      refine Finsupp.sum_congr fun x _ => ?_
      show _ = _ * (List.foldr _ Φ L) (transposeInverse₃ (g * finitePlaceEmbedding u (transposeInverse₃ x)))
      rw [transposeInv_map_mul₂, ← hj, transposeInv_involutive₂]
  · intro c Φ W κ hΦ hFP
    have key : ∀ L : List (Pl k), L.Nodup → (∀ u ∈ L, u ∈ P) → Continuous (L.foldr (fun u F => act ((ν u).mapDomain (finitePlaceEmbedding u)) F) Φ) ∧
        FactorsOverPlaces P (co c 0 (L.foldr (fun u F => act ((ν u).mapDomain (finitePlaceEmbedding u)) F) Φ)) (fun u => if u ∈ L then act (ν u) (W u) else W u) κ := by
      intro L
      induction L with
      | nil => intro _ _; exact ⟨hΦ, by simpa using hFP⟩
      | cons u L ih =>
        intro hnd hL
        obtain ⟨hc, hF⟩ := ih (List.nodup_cons.mp hnd).2 fun w hw => hL w (List.mem_cons_of_mem _ hw)
        have huL : u ∉ L := (List.nodup_cons.mp hnd).1
        have huP : u ∈ P := hL u List.mem_cons_self
        refine ⟨act_cont _ hc, fun h => ?_, hF.2⟩
        rw [List.foldr_cons, hcoL k n c 0 _ _ hc]
        have a1 : ∀ A : G k n → ℂ, act ((ν u).mapDomain (finitePlaceEmbedding u)) A h = (ν u).sum fun x cx => cx * A (h * finitePlaceEmbedding u x) := by
          intro A; unfold act; rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
        have a2 : act (ν u) (W u) (gv u h) = (ν u).sum fun x cx => cx * W u (gv u h * x) := rfl
        have e1 : ∀ x : GL (Fin n) (u.adicCompletion k), co c 0 (L.foldr (fun u F => act ((ν u).mapDomain (finitePlaceEmbedding u)) F) Φ) (h * finitePlaceEmbedding u x) =
            W u (gv u h * x) * (∏ w ∈ P.erase u, (if w ∈ u :: L then act (ν w) (W w) else W w) (gv w h)) * κ h := by
          intro x
          rw [hF.1, hF.2 u huP, ← Finset.mul_prod_erase P _ huP]
          beta_reduce
          rw [if_neg huL, map_mul, (hC.jF u x).2.1]
          congr 2
          refine Finset.prod_congr rfl fun w hw => ?_
          have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
          rw [map_mul, (hC.jF u x).2.2 w hwu, mul_one]
          have : (w ∈ u :: L) ↔ w ∈ L := by simp [hwu]
          simp only [this]
        rw [a1]
        simp only [e1]
        rw [← Finset.mul_prod_erase P _ huP]
        beta_reduce
        rw [if_pos List.mem_cons_self, a2]
        unfold Finsupp.sum
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
    obtain ⟨-, h1, h2⟩ := key P.toList P.nodup_toList fun u hu => Finset.mem_toList.mp hu
    refine ⟨fun h => ?_, h2⟩
    show co c 0 (P.toList.foldr _ Φ) h = _
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    beta_reduce
    rw [if_pos (Finset.mem_toList.mpr hu)]

end GeneralLinearForms.Proofs₂.TranslateConvolution
