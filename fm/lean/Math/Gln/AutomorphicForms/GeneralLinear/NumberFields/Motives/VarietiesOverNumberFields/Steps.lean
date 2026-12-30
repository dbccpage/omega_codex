import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.Statement

open NumberField Filter MvPolynomial

namespace GeneralLinearForms.Link.W

def St_res : Prop := ∀ (K : Type) [Field K] [NumberField K] (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  GaussianCohomology.Weil.SmoothEquations (map (algebraMap (𝓞 K) K) '' S) c → ∃ (c' : ℕ) (S' : Set (MvPolynomial (Fin (d + c' + 1)) ℤ)),
    GaussianCohomology.Weil.SmoothEquations (map (Int.castRingHom ℚ) '' S') c' ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (E : Type) [Field E] [CharP E p],
      {x : Projectivization E (Fin (d + c' + 1) → E) | ∀ f ∈ S', aeval x.rep f = 0}.ncard = (pointsOver K S E).ncard

theorem all (r : St_res) {P} (h : AllVarieties P) (K : Type) [Field K] [NumberField K] : AllVarietiesOver K P := by
  intro d c S s
  obtain ⟨c', S', s', e⟩ := r K d c S s
  obtain ⟨n, e⟩ := eventually_atTop.1 e
  have e' (p) (l : n ≤ p) (hp : p.Prime) (E : Type) [Field E] [Finite E] (m) (hm : Nat.card E = p ^ m) := by
    have := Fintype.ofFinite E
    have : Fact p.Prime := ⟨hp⟩
    have : CharP E p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hm)
    exact e p l hp E
  obtain ⟨⟨N, α, x⟩, y⟩ := h d c' S' s'
  exact ⟨⟨max N n, α, fun p l hp => (x p (le_of_max_le_left l) hp).imp_right fun z E _ _ m hm => e' p (le_of_max_le_right l) hp E m hm ▸ z E m hm⟩,
    fun N α x => y (max N n) α fun p l hp => (x p (le_of_max_le_left l) hp).imp_right fun z E _ _ m hm => (e' p (le_of_max_le_right l) hp E m hm).symm ▸ z E m hm⟩

theorem join (r : St_res) (h : JoinVarieties) (K : Type) [Field K] [NumberField K] : JoinVarietiesOver K :=
  ⟨all r h.1 K, fun hI Q F hK hC hB => all r (h.2 hI Q F hK hC hB).1 K⟩

end GeneralLinearForms.Link.W
