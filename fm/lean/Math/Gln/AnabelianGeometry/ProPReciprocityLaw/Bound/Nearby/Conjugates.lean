import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Presentation

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Nearby

variable {p : ℕ} [Fact p.Prime] {K σ ι X : Type} [Field K] {io : K →+* ℂ_[p]} {t : σ → ℂ_[p]}
  {τ : ℂ_[p] ≃+* ℂ_[p]}

def conjugates (io : K →+* ℂ_[p]) (t : σ → ℂ_[p]) (ψ : X → ℂ_[p]) : Set (X → ℂ_[p]) :=
  (fun τ : ℂ_[p] ≃+* ℂ_[p] => ⇑τ ∘ ψ) '' fixing io t

theorem map_aeval_of_mem_fixing (hτ : τ ∈ fixing io t) (P : MvPolynomial σ ℤ) :
    τ (aeval t P) = aeval t P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X, hτ.2]

theorem encard_conjugates_le_mul (w : ι → ℂ_[p]) (ψ : X → ℂ_[p]) :
    (conjugates io t ψ).encard ≤ (conjugates io t w).encard * (conjugates io w ψ).encard := by
  choose! s hs hsw using fun v (hv : v ∈ conjugates io t w) => hv
  rw [← Set.encard_prod]
  refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le (fun v => s v.1 ∘ v.2) _)
  rintro _ ⟨τ, hτ, rfl⟩
  have hv : τ ∘ w ∈ conjugates io t w := ⟨τ, hτ, rfl⟩
  refine ⟨(τ ∘ w, τ.trans (s (τ ∘ w)).symm ∘ ψ), ⟨hv, _, ⟨fun y => ?_, fun i => ?_⟩, rfl⟩,
    funext fun x => by simp⟩
  · exact (RingEquiv.symm_apply_eq _).2 ((hτ.1 y).trans ((hs _ hv).1 y).symm)
  · exact (RingEquiv.symm_apply_eq _).2 (congrFun (hsw _ hv) i).symm

theorem encard_conjugates_aeval_mul_le (P : MvPolynomial σ ℤ) (ψ : X → ℂ_[p]) :
    (conjugates io t fun x => aeval t P * ψ x).encard ≤ (conjugates io t ψ).encard := by
  refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le (fun v x => aeval t P * v x) _)
  rintro _ ⟨τ, hτ, rfl⟩
  exact ⟨_, ⟨τ, hτ, rfl⟩, funext fun x => by
    simp only [Function.comp_apply, map_mul, map_aeval_of_mem_fixing hτ]⟩

theorem encard_conjugates_le_prod [Fintype X] {ψ : X → ℂ_[p]} {d : X → ℕ}
    (Q : X → Polynomial (MvPolynomial σ ℤ)) (h0 : ∀ x, (Q x).map (aeval t).toRingHom ≠ 0)
    (hd : ∀ x, ((Q x).map (aeval t).toRingHom).natDegree ≤ d x)
    (hQ : ∀ x, ((Q x).map (aeval t).toRingHom).eval (ψ x) = 0) :
    (conjugates io t ψ).encard ≤ (∏ x, d x : ℕ) := by
  classical
  refine (Set.encard_le_encard (t := Fintype.piFinset fun x =>
    ((Q x).map (aeval t).toRingHom).roots.toFinset) ?_).trans ?_
  · rintro _ ⟨τ, hτ, rfl⟩
    refine Fintype.mem_piFinset.2 fun x =>
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (h0 x)).2 ?_)
    have := Polynomial.IsRoot.map (f := τ.toRingHom) (hQ x)
    rwa [Polynomial.map_map, show τ.toRingHom.comp (aeval t).toRingHom = (aeval t).toRingHom from
      RingHom.ext (map_aeval_of_mem_fixing hτ)] at this
  · rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun x _ =>
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hd x))

theorem exists_encard_conjugates_le [Fintype X] {S : Type} [CommRing S] {y : σ → S} {g : X → S}
    (io : K →+* ℂ_[p]) (hg : ∀ x, (eval₂Hom (Int.castRingHom S) y).IsIntegralElem (g x)) :
    ∃ D : ℕ, ∀ φ : S →+* ℂ_[p], (conjugates io (φ ∘ y) (φ ∘ g)).encard ≤ D := by
  choose Q hQ hg using hg
  refine ⟨∏ x, (Q x).natDegree, fun φ => encard_conjugates_le_prod Q
    (fun x => ((hQ x).map _).ne_zero) (fun x => Polynomial.natDegree_map_le) fun x => ?_⟩
  have : (aeval (φ ∘ y)).toRingHom = φ.comp (eval₂Hom (Int.castRingHom S) y) := by ext <;> simp
  rw [this, Polynomial.eval_map, Function.comp_apply, ← Polynomial.hom_eval₂, hg, map_zero]

end MainClauses.AnabelianReciprocity.ProP.Bound.Nearby
