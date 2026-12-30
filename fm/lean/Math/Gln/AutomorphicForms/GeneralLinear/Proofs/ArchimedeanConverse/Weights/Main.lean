import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Weights.LastRows

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseWeightClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (cS_spec)
open GeneralLinearForms.Proofs₂.FiniteWhittakerFunction (cS_mul cS_on)
open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates (near_of)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (uni_up)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → TranslatedWeightAdmissible := by
  intro hB hC hp k _ _ m S u u' a sh shT ω a₁ m₀ x₀ hUn hu hu' hne H hW hsup hx₀
  have hm : St_mat := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main
  have hd : AdelicAnalysis.St_dif := GeneralLinearForms.Proofs₂.AdelicFourierDifferent.main GeneralLinearForms.Proofs₂.PlaceNormsFirst.main hB (GeneralLinearForms.Proofs₂.AdelicStrongApproximation.main hB (GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hB)) hp
  have hST : ∀ v ∈ S, v ∈ insert u (insert u' S) := fun v hv => by simp [hv]
  have huT : u ∈ insert u (insert u' S) := by simp
  have hu'T : u' ∈ insert u (insert u' S) := by simp
  have hω := om (hC k (m + 1)) H
  have sS := fun g => cS_spec (hC k m) S g
  have sP := fun g => cS_spec (hC k (m + 1)) {u, u'} g
  have nP : ∀ v ∈ S, v ∉ ({u, u'} : Finset (Pl k)) := fun v hv h => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> subst h <;> contradiction
  refine ⟨fun g h e => ?_, fun y g hy hon => ?_, ?_, ?_⟩
  · unfold aT
    rw [hW.dep (g * x₀) (h * x₀) (fun v hv => by rw [map_mul, map_mul, e v (hST v hv)])]
    have E : ∀ y, ω (uh (g * x₀ * y)) = ω (uh (h * x₀ * y)) := fun y =>
      H.dep _ _ (by rw [localComponent_blockEmbed₂ hm, localComponent_blockEmbed₂ hm]; simp only [map_mul]; rw [e u huT]) (by rw [localComponent_blockEmbed₂ hm, localComponent_blockEmbed₂ hm]; simp only [map_mul]; rw [e u' hu'T])
    simp only [E]
  · unfold aT
    have A1 : a₁ (y * g * x₀) = psi (sup 0 (cS S y)) * a₁ (g * x₀) := by
      rw [hW.dep (y * g * x₀) (cS S y * (g * x₀)) (fun v hv => by simp only [map_mul]; rw [(sS y).2, if_pos hv, mul_assoc]),
        hW.eqv _ _ (uni_cS (hB k) (hC k m) S hy) ⟨(sS y).1, fun v hv => by rw [(sS y).2, if_neg (by simpa using hv)]⟩, map_one, one_mul]
    have A2 : ∀ y', ω (uh (y * g * x₀ * y')) = psi (sup 0 (cS {u, u'} (uh y))) * ω (uh (g * x₀ * y')) := fun y' => by
      rw [hω, hω, show y * g * x₀ * y' = y * (g * x₀ * y') by simp only [mul_assoc], map_mul, cS_mul (hC k (m + 1)),
        H.hs.typ _ _ (uni_cS (hB k) (hC k (m + 1)) _ (uni_up hm hy)) (sP _).1 (fun v hv => by rw [(sP _).2, if_neg (nP v hv)]), Int.cast_one, map_one, one_mul]
    have A3 : (m₀.sum fun y' c => c * ω (uh (y * g * x₀ * y'))) = psi (sup 0 (cS {u, u'} (uh y))) * m₀.sum fun y' c => c * ω (uh (g * x₀ * y')) := by
      rw [Finsupp.mul_sum]
      exact Finsupp.sum_congr fun y' _ => by rw [A2]; ring
    rw [A1, A3, ← sup_split (hB k) hC hm hu hu' hon, (hp k).1]
    ring
  · obtain ⟨Ma, hMa0, hMa⟩ := hW.lev
    obtain ⟨M₁, h1, h1'⟩ := cong_fam (hC k m) (insert u (insert u' S)) Ma (insert x₀ (m₀.support.image (x₀ * ·)))
    refine ⟨M₁, h1, fun z h hz => ?_⟩
    have cz : Cong (insert u (insert u' S)) M₁ z := fun v _ => hz.2.2 v
    unfold aT
    have B1 : a₁ (h * z * x₀) = a₁ (h * x₀) := by
      have cw := h1' x₀ (by simp) z cz
      rw [hW.dep (h * z * x₀) (h * x₀ * cS S (x₀⁻¹ * z * x₀)) (fun v hv => by
          simp only [map_mul]; rw [(sS _).2, if_pos hv]; simp only [map_mul, map_inv]; group),
        hMa _ _ (near_of S Ma _ (sS _).1 (fun v hv => by rw [(sS _).2, if_neg (by simpa using hv)]) (fun v hv => by rw [(sS _).2, if_pos hv]; exact cw v (hST v hv)))]
    have B2 : ∀ y ∈ m₀.support, ω (uh (h * z * x₀ * y)) = ω (uh (h * x₀ * y)) := fun y hy => by
      have cw := h1' (x₀ * y) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)) z cz
      rw [hω, hω, show h * z * x₀ * y = h * x₀ * y * ((x₀ * y)⁻¹ * z * (x₀ * y)) by group, map_mul, cS_mul (hC k (m + 1)),
        shK hC hm hu hu' hne H.hs _ _ (cw u huT).1 (cw u' hu'T).1]
    have B3 : (m₀.sum fun y c => c * ω (uh (h * z * x₀ * y))) = m₀.sum fun y c => c * ω (uh (h * x₀ * y)) :=
      Finsupp.sum_congr fun y hy => by rw [B2 y hy]
    rw [B1, B3]
  · obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_lastRow_on_support (hC k m) hm hW
    obtain ⟨D, hD0, hD⟩ := scale (hB k) (insert u (insert u' S)) (insert x₀ (m₀.support.image (x₀ * ·)))
    refine ⟨(C₁ + 1) * D, fun h hh v hv => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    unfold aT at hh
    have n1 : a₁ (h * x₀) ≠ 0 := left_ne_zero_of_mul hh
    obtain ⟨y, hy, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hh)
    by_cases hvS : v ∈ S
    · exact hD x₀ (by simp) h v hv (C₁ + 1) (by positivity) (fun j => (hC₁ _ n1 v hvS j).trans (by linarith)) i
    · have hvP : v ∈ ({u, u'} : Finset (Pl k)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
      refine hD (x₀ * y) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)) h v hv (C₁ + 1) (by positivity) (fun j => ?_) i
      refine (integ hB hC hm hd hvS hUn H.hs (cS {u, u'} (uh (h * x₀ * y))) (gv v (h * (x₀ * y))) (by rw [(sP _).2, if_pos hvP, localComponent_blockEmbed₂ hm, mul_assoc]) ?_ j).trans (by linarith)
      rw [← hω]
      exact right_ne_zero_of_mul hne'

end GeneralLinearForms.Proofs₂.ConverseWeightClass
