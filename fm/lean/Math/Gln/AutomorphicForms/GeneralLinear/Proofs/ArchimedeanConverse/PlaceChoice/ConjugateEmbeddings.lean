import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WeakProductsAndTheta

open NumberField RamanujanSelberg Filter Complex

namespace GeneralLinearForms.Proofs₂.ConjugateEmbeddingsPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem conj_eq [IsTotallyReal k] (τ : k →+* ℂ) : ComplexEmbedding.conjugate τ = τ :=
  ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _))

theorem pair_iff {α : Type} {a b c d : α} (h : ({a, b} : Multiset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [Multiset.insert_eq_cons] at h
  rcases Multiset.cons_eq_cons.1 h with ⟨h1, h2⟩ | ⟨_, cs, h1, h2⟩
  · exact Or.inl ⟨h1, Multiset.singleton_inj.1 h2⟩
  · have hc : cs = 0 := by
      have := congrArg Multiset.card h1
      simp at this
      exact this
    subst hc
    exact Or.inr ⟨(Multiset.singleton_inj.1 h2).symm, Multiset.singleton_inj.1 h1⟩

theorem key (a : Multiset (ℤ × ℂ)) (L : ℕ) (hL : 0 < L) (hp : pR a = {(L : ℂ) / 2, -(L : ℂ) / 2}) (hs : a.map (fun x => (-x.1, x.2)) = a)
    (hh : ∀ x ∈ a, |x.2.re| < 1 / 2) : a = {((L : ℤ), 0), (-(L : ℤ), 0)} := by
  have hc : a.card = 2 := by
    have := congrArg Multiset.card hp
    simpa [pR] using this
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hc
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  simp only [pR, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hp hs
  have hx := hh x (by simp)
  have hy := hh y (by simp)
  rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons] at hp hs
  replace hp := pair_iff hp
  rcases pair_iff hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    have x0 : x.1 = 0 := by have := congrArg Prod.fst h1; simp at this; omega
    have y0 : y.1 = 0 := by have := congrArg Prod.fst h2; simp at this; omega
    rcases hp with ⟨p1, _⟩ | ⟨p1, _⟩
    · rw [x0] at p1
      have := congrArg Complex.re p1
      simp at this
      rw [this, abs_of_nonneg (by positivity)] at hx
      linarith
    · rw [x0] at p1
      have := congrArg Complex.re p1
      simp at this
      rw [this, neg_div, abs_neg, abs_of_nonneg (by positivity)] at hx
      linarith
  · subst h1
    simp only at hp
    rcases hp with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · have z0 : x.2 = 0 := by push_cast at p2; linear_combination (p1 + p2) / 2
      have i0 : (x.1 : ℂ) = (L : ℂ) := by push_cast at p2; linear_combination p1 - p2
      have i1 : x.1 = (L : ℤ) := by exact_mod_cast i0
      have : x = ((L : ℤ), 0) := Prod.ext i1 z0
      rw [this]
    · have z0 : x.2 = 0 := by push_cast at p2; linear_combination (p1 + p2) / 2
      have i0 : (x.1 : ℂ) = -(L : ℂ) := by push_cast at p2; linear_combination p1 - p2
      have i1 : x.1 = -(L : ℤ) := by exact_mod_cast i0
      have : x = (-(L : ℤ), 0) := Prod.ext i1 z0
      rw [this, Multiset.pair_comm]
      simp

theorem main : ThetaForRealParameters := by
  intro F _ _ _ P hP hT l hl
  obtain ⟨θ, hθ, hI⟩ := hT l hl
  have he : Eigen θ := hθ.mono fun v ⟨a, h, _⟩ => ⟨a, h⟩
  have hk : ∀ τ, P θ τ = {((l τ : ℤ), 0), (-(l τ : ℤ), 0)} := fun τ => by
    have hre := hP.re θ τ he
    refine key _ (l τ) (hl τ) (hre.2.2.2.2 _ (hI τ)).symm ?_ hre.2.1
    have := hre.2.2.1
    rwa [conj_eq] at this
  refine ⟨θ, hθ, ?_, hk⟩
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := inferInstance
  rw [← (hP.re θ τ he).1, hk τ]
  simp

end GeneralLinearForms.Proofs₂.ConjugateEmbeddingsPlaces
