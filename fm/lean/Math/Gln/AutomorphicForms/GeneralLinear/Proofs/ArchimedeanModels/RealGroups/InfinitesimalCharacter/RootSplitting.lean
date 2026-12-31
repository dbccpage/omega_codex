import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.TorusDerivative

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l n : ℕ}

structure Hy (𝒬 : Submodule ℂ ((GL (Fin (1 + l)) 𝕜 → ℂ) × (GL (Fin l) 𝕜 → ℂ))) (y : CharacterEntry) : Prop where
  sm1 : ∀ P ∈ 𝒬, SmoothAt (MonoidHom.id _) P.1
  sm2 : ∀ P ∈ 𝒬, SmoothAt (MonoidHom.id _) P.2
  fl : ∀ P ∈ 𝒬, ∀ p, ∃ Q ∈ 𝒬, Q.1 = fld p P.1
  de : ∀ P ∈ 𝒬, ∀ a b, ∃ Q ∈ 𝒬, (Q.1 = fun g => elementaryLieDerivative (MonoidHom.id _) (ArchimedeanModels.lw a) (ArchimedeanModels.lw b) P.1 g + if b = a then P.1 g / 2 else 0) ∧ Q.2 = elementaryLieDerivative (MonoidHom.id _) a b P.2
  rs : ∀ P ∈ 𝒬, ∀ h, P.2 h = P.1 (bl 1 h) * mp h.val.det (1 / 2)
  hi : ∀ P ∈ 𝒬, ∀ (u : Fin 1 → Fin l → 𝕜) g, P.1 (hi u * g) = P.1 g
  tor : ∀ P ∈ 𝒬, ∀ (t : GL (Fin 1) 𝕜) g, P.1 (bl t 1 * g) = ArchimedeanWhittaker.ch y (dt t) * P.1 g

variable {𝒬 : Submodule ℂ ((GL (Fin (1 + l)) 𝕜 → ℂ) × (GL (Fin l) 𝕜 → ℂ))} {y : CharacterEntry}

theorem wd (H : Hy 𝒬 y) {P} (hP : P ∈ 𝒬) (w : List (Fin (1 + l) × Fin (1 + l) × Bool)) : ∃ Q ∈ 𝒬, Q.1 = wordDerivative w P.1 := by
  induction w with
  | nil => exact ⟨P, hP, rfl⟩
  | cons p w ih =>
    obtain ⟨Q, hQ, e⟩ := ih
    obtain ⟨Q', hQ', e'⟩ := H.fl Q hQ p
    exact ⟨Q', hQ', by rw [e', e]; rfl⟩

theorem exists_mem_word_combination (H : Hy 𝒬 y) {P} (hP : P ∈ 𝒬) (S : Finset (List (Fin (1 + l) × Fin (1 + l) × Bool))) (κ : List (Fin (1 + l) × Fin (1 + l) × Bool) → ℂ) :
    ∃ Q ∈ 𝒬, Q.1 = fun x => ∑ w ∈ S, κ w * wordDerivative w P.1 x := by
  choose Q hQ e using fun w => wd H hP w
  refine ⟨∑ w ∈ S, κ w • Q w, Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hQ w), ?_⟩
  funext x
  rw [Prod.fst_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun w _ => by rw [Prod.smul_fst, Pi.smul_apply, e, smul_eq_mul]

theorem fo (H : Hy 𝒬 y) (σ : Equiv.Perm (Fin l)) (u : ℂ) {P} (hP : P ∈ 𝒬) (L : List (Fin l)) : ∃ Q ∈ 𝒬,
    Q.1 = L.foldr (fun a h x => elementaryLieDerivative (MonoidHom.id _) (ArchimedeanModels.lw a) (ArchimedeanModels.lw (σ a)) h x + if σ a = a then (u - (l : ℂ) / 2 + 1 + a.val) * h x else 0) P.1 ∧
    Q.2 = L.foldr (fun a h x => elementaryLieDerivative (MonoidHom.id _) a (σ a) h x + if σ a = a then (u - ((l : ℂ) - 1) / 2 + a.val) * h x else 0) P.2 := by
  induction L with
  | nil => exact ⟨P, hP, rfl, rfl⟩
  | cons a L ih =>
    obtain ⟨Q, hQ, e1, e2⟩ := ih
    obtain ⟨Q', hQ', e1', e2'⟩ := H.de Q hQ a (σ a)
    refine ⟨Q' + (if σ a = a then (u - ((l : ℂ) - 1) / 2 + a.val) else 0) • Q, Submodule.add_mem _ hQ' (Submodule.smul_mem _ _ hQ), ?_, ?_⟩
    · rw [List.foldr_cons, ← e1]
      funext x
      rw [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, e1', smul_eq_mul]
      by_cases h : σ a = a
      · simp only [if_pos h]; ring
      · simp only [if_neg h]; ring
    · rw [List.foldr_cons, ← e2]
      funext x
      rw [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, e2', smul_eq_mul]
      by_cases h : σ a = a
      · simp only [if_pos h]
      · simp only [if_neg h]; ring

theorem lcm (hcapR : CapelliOperatorRowDeterminant) (H : Hy 𝒬 y) (u : ℂ) {P} (hP : P ∈ 𝒬) : ∃ Q ∈ 𝒬, Q.1 = Lc u P.1 ∧ Q.2 = capelli (MonoidHom.id _) u P.2 := by
  choose Q hQ e1 e2 using fun σ => fo H σ u hP (List.finRange l)
  refine ⟨∑ σ : Equiv.Perm (Fin l), (((σ.sign : ℤ) : ℂ)) • Q σ, Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hQ w), ?_, ?_⟩
  · funext x
    rw [Prod.fst_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun w _ => by rw [Prod.smul_fst, Pi.smul_apply, e1, smul_eq_mul]
  · funext x
    rw [Prod.snd_sum, Finset.sum_apply, hcapR 𝕜 l P.2 u x (H.sm2 P hP)]
    exact Finset.sum_congr rfl fun w _ => by rw [Prod.smul_snd, Pi.smul_apply, e2, smul_eq_mul]

theorem core (hrow : CapelliFirstRowExpansion) (hcapR : CapelliOperatorRowDeterminant) (hchd : DetCharacterShiftsDiagonalOperators) (H : Hy 𝒬 y) (p : Multiset ℂ) (hcard : p.card = 1 + l)
    (heig : ∀ P ∈ 𝒬, ∀ u g, capelli (MonoidHom.id _) u P.1 g = (p.map (u + ·)).prod * P.1 g) (hne : ∃ P ∈ 𝒬, P.2 1 ≠ 0) :
    ∃ p₁, p = (rA 𝕜 y - (l : ℂ) / 2) ::ₘ p₁ ∧ ∀ P ∈ 𝒬, InfAt (MonoidHom.id _) P.2 p₁ := by
  obtain ⟨S, q, q₀, hr⟩ := hrow 𝕜 l
  have k1 : ∀ P ∈ 𝒬, ∀ u h, (u + (rA 𝕜 y - (l : ℂ) / 2)) * capelli (MonoidHom.id _) u P.2 h = (p.map (u + ·)).prod * P.2 h := by
    intro P hP u h
    obtain ⟨Q, hQ, e1, e2⟩ := lcm hcapR H u hP
    have h2 := (hr P.1 (H.sm1 P hP) u (bl 1 h)).2
    rw [← e1, derivative_torus hchd y (H.tor Q hQ), heig P hP, Finset.sum_eq_zero, add_zero] at h2
    · rw [← e2, H.rs Q hQ, H.rs P hP]; linear_combination (-mp h.val.det (1 / 2)) * h2
    · intro b _
      refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨Q', hQ', e'⟩ := exists_mem_word_combination H hP S (q j b)
      rw [← e', torusDerivative_aux (H.hi Q' hQ'), mul_zero]
  have k2 : ∀ P ∈ 𝒬, ∀ u h, capelli (MonoidHom.id _) u P.2 h =
      ∑ j ∈ Finset.range (l + 1), u ^ j * ((∑ w ∈ S, q₀ j w * wordDerivative w P.1 (bl 1 h)) * mp h.val.det (1 / 2)) := by
    intro P hP u h
    obtain ⟨Q, hQ, e1, e2⟩ := lcm hcapR H u hP
    rw [← e2, H.rs Q hQ, e1, (hr P.1 (H.sm1 P hP) u (bl 1 h)).1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨P0, hP0, hn0⟩ := hne
  have hmem : (rA 𝕜 y - (l : ℂ) / 2) ∈ p := by
    refine root_mem _ _ ?_
    have := k1 P0 hP0 (-(rA 𝕜 y - (l : ℂ) / 2)) 1
    rw [neg_add_cancel, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hn0
  obtain ⟨p₁, rfl⟩ := Multiset.exists_cons_of_mem hmem
  refine ⟨p₁, rfl, fun P hP => ⟨?_, H.sm2 P hP, fun u h => ?_⟩⟩
  · rw [Multiset.card_cons] at hcard; omega
  · rw [k2 P hP]
    refine poly_div p₁ (rA 𝕜 y - (l : ℂ) / 2) _ _ _ (fun u' => ?_) u
    rw [← k2 P hP, k1 P hP]

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
