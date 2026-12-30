import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part01
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem div_unif_mem_of_valuation_lt_one {K Om : Type} [Field K] [Field Om] {O : ValuationSubring K} {t : Kˣ} {ψ : AddChar K Om}
    (h : Lo.Fr O t ψ) {x : K} (hx : O.valuation x < 1) : x / (t : K) ∈ O := by
  by_cases h0 : x = 0
  · rw [h0, zero_div]; exact O.zero_mem
  obtain ⟨n, hn⟩ := h.2.2.1 x h0
  have hp : 0 < O.valuation (t : K) := (Valuation.pos_iff _).2 t.ne_zero
  rw [hn, zpow_lt_one_iff_right_of_lt_one₀ hp h.2.1] at hx
  rw [← O.valuation_le_one_iff, map_div₀, hn, div_eq_mul_inv, ← zpow_sub_one₀ hp.ne']
  exact zpow_le_one₀ hp h.2.1.le (by omega)

theorem howe_intertwining_of_premises : B2.G1 → B2.ScL → B2.HoweMeanOnPartOfBadSet → ConstantExtensionBaseChange.HoweIwahoriTypeLine := by
  intro g1 sc hv ka K Om _ _ _ _ gen K0 om ψ k F pi T hpi hK sq A v hvT hs
  have hK' : ∀ z ∈ T.erase v, K0 z = 0 := fun z hz => hK z (Finset.mem_of_mem_erase hz)
  refine ⟨fun m hm φ φ' e e' w w' q q' => ?_, fun φ e =>
    hv ka K Om gen K0 om ψ k F sq pi (T.erase v) T A φ hpi hK' (Finset.erase_subset _ _) e⟩
  obtain ⟨-, ψ', fr, hψ⟩ := (g1 ka K Om gen K0 om ψ k F).1 v (pi v) (hpi v)
  simp only [hK v hvT, zpow_zero, div_one] at hψ
  have hχ : ∀ x, ψ'.mulShift (pi v : K)⁻¹ x = ψ' (x / (pi v : K)) := fun x => by
    rw [AddChar.mulShift_apply, mul_comm, div_eq_mul_inv]
  have key : ∀ f : Fam ka K (k + 1) → Om, IsMirabolicEquivariantAt om ψ (pi v) v f → B2.ScT True v (pi v : K) (ψ'.mulShift (pi v : K)⁻¹) f := by
    intro f hf
    refine ⟨hpi v, fun x hx => ?_, ?_, fun g hg h hh hl hM => ?_⟩
    · rw [hχ]; exact fr.2.2.2.2.1 _ (div_unif_mem_of_valuation_lt_one fr hx)
    · obtain ⟨x, hx, h⟩ := fr.2.2.2.2.2
      exact ⟨x, hx, by rwa [hχ]⟩
    · have h0 : (h.val - 1) (Fin.last k) 0 = 0 := by
        rw [Matrix.sub_apply, hM trivial 0, Matrix.one_apply]
        simp only [eq_comm (a := (0 : Fin (k + 1))), sub_self]
      rw [h0, zero_div, add_zero, hχ, hψ]
      exact hf g hg h hh (hM trivial) hl
  refine sc ka K Om gen K0 om ψ k F sq pi (T.erase v) v A m _ _ _ φ φ' hs hpi hK' (Finset.notMem_erase _ _) hm ?_ ?_ w w' (key φ q) (key φ' q')
  · rw [Finset.insert_erase hvT]; exact e
  · rw [Finset.insert_erase hvT]; exact e'

end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
