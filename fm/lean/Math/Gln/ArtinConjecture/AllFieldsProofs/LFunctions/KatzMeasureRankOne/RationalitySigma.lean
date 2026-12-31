import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.RationalityApproximation
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.KatzRationalityApproximation
open ArtinSoluble ArtinSoluble.Z Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {π π₀ : Form} {S T : Set QPlace} {χ : GQ → ℂ_[p]}

theorem mem_of_char {G : Subgroup GQ} (m : B.IsModulus star G S T) {v : QPlace} (hv : v.char = p) : v ∈ S := by
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace hv
  by_cases h : g ∈ B.type star
  · exact m.sub (m.P_sub ((B.placesOf_eq _).ge ⟨g, h, rfl⟩))
  · refine (m.ConjugatePlaces_subset ((B.placesOf_eq _).ge ⟨g, ?_, rfl⟩)).1
    change g ∈ B.E ↔ (!star) = false
    change ¬ (g ∈ B.E ↔ star = false) at h
    cases star <;> simp_all

theorem isChar_S (m : B.IsModulus star π.G S T) (a : π.IsPadicAvatar B.ι χ) (u : ∀ v ∉ S, π.Unr v) : IsChar π.G S χ :=
  ⟨a.char.cont, a.char.one, a.char.mul, fun v hv i hi hI =>
    (a.loc (fun e => hv (mem_of_char m e))).1.1 (u v hv) i hi hI⟩

theorem triv_H (t : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (v : QPlace) : π₀.H B.ι v = 1 - X := by simp [Form.H, t.2 v]

theorem isPadicAvatar_one_of_trivial₂ (t : ArtinAllFieldsProofs.Z.G.IsTriv π₀) : π₀.IsPadicAvatar B.ι 1 :=
  ⟨t.1, ⟨continuousOn_const, rfl, by simp, by simp⟩, .of_forall fun v φ _ => by simp [triv_H t v]⟩

theorem char_inv {G : Subgroup GQ} (c : IsChar G S χ) : IsChar G S χ⁻¹ := by
  simpa using PadicHeckeCharacter.char_zpow c (-1)

section
variable (hDv : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv) (hL : LocalCorrespondence.LLC) (e : π₀.G = π.G) (t : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (a : π.IsPadicAvatar B.ι χ)
include hDv hL e t a

theorem alg_mul {ψ : GQ → ℂ_[p]} (h : ∃ β : Form, β.G = π.G ∧ β.IsPadicAvatar B.ι ψ) :
    ∃ γ : Form, γ.G = π.G ∧ γ.IsPadicAvatar B.ι (χ * ψ) := by
  obtain ⟨β, eβ, aβ⟩ := h
  obtain ⟨γ, eγ, aγ⟩ := hDv hL B.ι π₀ β 1 ψ (e.trans eβ.symm) (isPadicAvatar_one_of_trivial₂ t) aβ
  obtain ⟨δ, eδ, aδ⟩ := hDv hL B.ι π γ χ (1 / ψ) (e.symm.trans eγ.symm) a aγ
  exact ⟨δ, eδ, by simpa [div_eq_mul_inv] using aδ⟩

theorem twist_up {ψ : GQ → ℂ_[p]} {π' : Form} (w : π.IsTwist B.ι ψ π') : π₀.IsTwist B.ι (χ * ψ) π' := by
  refine ⟨w.field.trans e.symm, ?_, ?_⟩
  · obtain ⟨γ, eγ, aγ⟩ := alg_mul hDv hL e t a w.alg
    exact ⟨γ, eγ.trans e.symm, aγ⟩
  · filter_upwards [w.frob, a.frob] with v x y φ f
    rw [x φ (e ▸ f), y φ (e ▸ f), triv_H t v]
    simp [sub_comp, mul_comp, mul_assoc]

theorem twist_down {ψ : GQ → ℂ_[p]} {π' : Form} (w : π₀.IsTwist B.ι ψ π') : π.IsTwist B.ι (χ⁻¹ * ψ) π' := by
  refine ⟨w.field.trans e, ?_, ?_⟩
  · obtain ⟨β, eβ, aβ⟩ := w.alg
    obtain ⟨γ, eγ, aγ⟩ := hDv hL B.ι β π ψ χ (eβ.trans e) aβ a
    exact ⟨γ, eγ.trans (eβ.trans e), by simpa [div_eq_mul_inv, mul_comm] using aγ⟩
  · filter_upwards [w.frob, a.frob] with v x y φ f
    have ne : χ φ ≠ 0 := PadicHeckeCharacter.char_ne a.char f.1
    rw [x φ (e.symm ▸ f), y φ f, triv_H t v]
    have h1 : C (χ φ) * C ((χ φ)⁻¹) = 1 := by rw [← C_mul, mul_inv_cancel₀ ne, map_one]
    simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, Pi.mul_apply, Pi.inv_apply, map_mul]
    linear_combination C (ψ φ) * X * h1

theorem katz_false (hz : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (le : π.G ≤ B.E) (m : B.IsModulus false π.G S (B.P false))
    (c : IsChar π.G S χ) :
    B.IsKatz false π S (B.P false) (B.katz false π S) ∧
      ∀ θ, B.IsKatz false π S (B.P false) θ → ∀ f, IsFn π.G S f → θ f = B.katz false π₀ S (fun g => χ g * f g) := by
  have le₀ : π₀.G ≤ B.E := e.symm ▸ le
  have m₀ : B.IsModulus false π₀.G S (B.P false) := e.symm ▸ m
  have k₀ := hz.isKatz π₀ S t le₀ m₀
  have n1 : ∀ g ∈ π.G, ‖χ g‖ = 1 := fun g hg => norm_char (K := π.K) c hg
  have ex : B.IsKatz false π S (B.P false) ((B.katz false π₀ S).comp (LinearMap.mulLeft ℂ_[p] χ)) := by
    refine ⟨fun u hu r hr => ?_, fun ψ π' hψ w cr => ?_⟩
    · exact k₀.bound _ (e.symm ▸ isFn_mul c hu) r fun g hg => by
        change ‖χ g * u g‖ ≤ r
        rw [norm_mul, n1 g (e ▸ hg), one_mul]; exact hr g (e ▸ hg)
    · exact k₀.val _ π' (e.symm ▸ PadicHeckeCharacter.char_mul c hψ) (twist_up hDv hL e t a w) cr
  have k : B.IsKatz false π S (B.P false) (B.katz false π S) :=
    Classical.epsilon_spec (p := B.IsKatz false π S (B.P false)) ⟨_, ex⟩
  refine ⟨k, fun θ k f hf => ?_⟩
  have back : B.IsKatz false π₀ S (B.P false) (θ.comp (LinearMap.mulLeft ℂ_[p] χ⁻¹)) := by
    refine ⟨fun u hu r hr => ?_, fun ψ π' hψ w cr => ?_⟩
    · exact k.bound _ (isFn_mul (char_inv c) (e ▸ hu)) r fun g hg => by
        change ‖χ⁻¹ g * u g‖ ≤ r
        rw [norm_mul, norm_char (K := π.K) (char_inv c) hg, one_mul]; exact hr g (e.symm ▸ hg)
    · exact k.val _ π' (PadicHeckeCharacter.char_mul (char_inv c) (e ▸ hψ)) (twist_down hDv hL e t a w) cr
  have u := hz.unique π₀ S t le₀ m₀ _ back (fun g => χ g * f g) (e.symm ▸ isFn_mul c hf)
  rw [← u]
  refine (eq_of_eqOn (G := π.G) (S := S) _ k.bound hf fun g hg => ?_).symm
  change χ⁻¹ g * (χ g * f g) = f g
  rw [Pi.inv_apply, inv_mul_cancel_left₀ (PadicHeckeCharacter.char_ne c hg)]

end

theorem rational_false (hz : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (hL : LocalCorrespondence.LLC) (hTr : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists) (hAv : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarExists)
    (hDv : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv) (hN : π.N = 1) (le : π.G ≤ B.E) (m : B.IsModulus false π.G S (B.P false))
    {F : Subfield ℂ_[p]} (hF : IsClosed (F : Set ℂ_[p])) (hW : WittSubring p ≤ F.toSubring)
    (hv : ∀ v ∉ S, π.Unr v ∧ ∀ i, (π.H B.ι v).coeff i ∈ F)
    {f : GQ → ℂ_[p]} (hf : IsFn π.G S f) (hfW : ∀ g ∈ π.G, f g ∈ WittSubring p) :
    B.IsKatz false π S (B.P false) (B.katz false π S) ∧ ∀ θ, B.IsKatz false π S (B.P false) θ → θ f ∈ F := by
  obtain ⟨π₀, e, t⟩ := hTr hL π hN
  obtain ⟨χ, a⟩ := hAv B.ι π hN
  have c := isChar_S m a fun v h => (hv v h).1
  have hχ : ∀ g ∈ π.G, χ g ∈ F := by
    refine char_mem (K := π.K) hF c.cont ?_
    obtain ⟨N, hN'⟩ := m.finS.finite.bddAbove
    filter_upwards [a.frob, (eventually_gt_atTop N).comap QPlace.char] with v x n φ f
    have hv' : v ∉ S := fun h => n.not_ge (hN' ⟨v, h, rfl⟩)
    have := (hv v hv').2 1
    rw [x φ f] at this
    simpa [coeff_one] using this
  refine ⟨(katz_false hDv hL e t a hz le m c).1, fun θ k => ?_⟩
  rw [(katz_false hDv hL e t a hz le m c).2 θ k f hf]
  have le₀ : π₀.G ≤ B.E := e.symm ▸ le
  have m₀ : B.IsModulus false π₀.G S (B.P false) := e.symm ▸ m
  refine value_mem (G := π₀.G) (S := S) _ (hz.isKatz π₀ S t le₀ m₀).bound hF
    (fun u hu w => hW (hz.integral π₀ S t le₀ m₀ u hu w)) (IntermediateField.fixingSubgroup_isClosed π₀.K).isCompact
    (e.symm ▸ isFn_mul c hf) fun g hg => mul_mem (hχ g (e ▸ hg)) (hW (hfW g (e ▸ hg)))

end ArtinAllFieldsLemmas.KatzRationalityApproximation
