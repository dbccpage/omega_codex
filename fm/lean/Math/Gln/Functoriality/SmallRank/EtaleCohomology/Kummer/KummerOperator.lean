import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.DeckTransformations
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ConnectingMaps
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
section aux
variable {n : ℕ} [Tor Λ n] {π : Y' ⟶ Y} {z : Γ(Y', ⊤)} {ζ u : Γ(Y, ⊤)} {σ : Y' ⟶ Y'}
def kap_mod (h : IsKum n π z u) (hζ : Prim n ζ) (hu : IsUnit u) (hσ : kap_Deck π z ζ σ) (K : D Λ Y) : DerivedArrowOver (𝟙 Y) 1 K K :=
  haveI := kap_finite h (Tor.ne Λ)
  kap_op hσ.w (kap_fib h hζ hu hσ) K
theorem kap_mod_nat (h : IsKum n π z u) (hζ : Prim n ζ) (hu : IsUnit u) (hσ : kap_Deck π z ζ σ) {Y₁ Y₁' : SmallScheme₂}
    {π₁ : Y₁' ⟶ Y₁} {z₁ ζ₁ u₁ σ₁} (h₁ : IsKum n π₁ z₁ u₁) (hζ₁ : Prim n ζ₁) (hu₁ : IsUnit u₁) (hσ₁ : kap_Deck π₁ z₁ ζ₁ σ₁)
    {g : Y₁ ⟶ Y} (s : Γ(Y₁', ⊤)) (hs : s ^ n = fn (π₁ ≫ g) u) (hs' : fn σ₁ s = fn (π₁ ≫ g) ζ * s) {m k : ℤ}
    (hk : m + 1 = k) {K' : D Λ Y₁} {K : D Λ Y} (φ : DerivedArrowOver g m K' K) :
    (kap_mod h₁ hζ₁ hu₁ hσ₁ K').comp φ g k = m.negOnePow • φ.comp (kap_mod h hζ hu hσ K) g k := by
  subst hk
  obtain ⟨g', ⟨a, b⟩, -⟩ := h.2 _ _ s hs
  have := kap_finite h (Tor.ne Λ)
  have := kap_finite h₁ (Tor.ne Λ)
  refine kap_op_nat _ _ _ _ a (kap_ext h ?_ ?_) φ
  · rw [Category.assoc, hσ.w, Category.assoc, a, reassoc_of% hσ₁.w]
  · rw [kap_fn_comp, hσ.z, kap_fn_mul, ← kap_fn_comp, a, b, kap_fn_comp σ₁, b, hs']
theorem kap_mod_eq (h : IsKum n π z u) (hζ : Prim n ζ) (hu : IsUnit u) (hσ : kap_Deck π z ζ σ) {Y₁' : SmallScheme₂}
    {π₁ : Y₁' ⟶ Y} {z₁ u₁ σ₁} (h₁ : IsKum n π₁ z₁ u₁) (hu₁ : IsUnit u₁) (hσ₁ : kap_Deck π₁ z₁ ζ σ₁)
    (v : Γ(Y, ⊤)) (e : u = u₁ * v ^ n) (K : D Λ Y) : kap_mod h hζ hu hσ K = kap_mod h₁ hζ hu₁ hσ₁ K := by
  have := kap_mod_nat h hζ hu hσ h₁ hζ hu₁ hσ₁ (g := 𝟙 Y) (z₁ * fn π₁ v)
    (by rw [Category.comp_id, e, kap_fn_mul, kap_fn_pow, mul_pow, h₁.1])
    (by rw [Category.comp_id, kap_fn_mul, hσ₁.z, ← kap_fn_comp, hσ₁.w, mul_assoc]) (zero_add 1) (DerivedArrowOver.id K)
  rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp, Int.negOnePow_zero, one_smul] at this
  exact this.symm
omit [Tor Λ n] in
theorem kap_deck_pow [IsFinite π] (h : IsKum n π z u) (hζ : ζ ^ n = 1) (hσ : kap_Deck π z ζ σ) (F : Sh Λ Y) (k : ℕ) :
    ∀ {σ'} (hσ' : kap_Deck π z (ζ ^ k) σ'), ∃ v, kap_u hσ'.w F = kap_u hσ.w F ≫ v ∧ kap_a π F ≫ v = k • kap_a π F := by
  induction k with
  | zero =>
    intro σ' hσ'
    obtain rfl : σ' = 𝟙 _ := kap_ext h (by simp [hσ'.w]) (by rw [hσ'.z, kap_fn_pow, pow_zero, one_mul, kap_fn_id])
    exact ⟨0, by rw [kap_u, kap_s_id, sub_self, comp_zero], by rw [comp_zero, zero_nsmul]⟩
  | succ k ih =>
    intro σ' hσ'
    obtain ⟨τ, hτ⟩ := kap_exists_deck (ζ := ζ ^ k) h (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow])
    obtain ⟨v, a, b⟩ := ih hτ
    have e : τ ≫ σ = σ' := kap_ext h (by simp [hσ'.w, hσ.w, hτ.w]) (by
      rw [kap_fn_comp, hσ.z, kap_fn_mul, ← kap_fn_comp, hτ.w, hτ.z, hσ'.z, pow_succ', kap_fn_mul, mul_assoc])
    refine ⟨kap_s τ hτ.w F + v, ?_, by rw [Preadditive.comp_add, b, kap_as, succ_nsmul']⟩
    rw [Preadditive.comp_add, ← a, kap_u, kap_u, kap_u, kap_s_comp τ σ σ' hτ.w hσ.w hσ'.w e, Preadditive.sub_comp,
      Category.id_comp, sub_add_sub_cancel]
end aux
section kap
variable (n : ℕ) [Tor Λ n]
theorem exists_isKum (u : Γ(Y, ⊤)) : ∃ (Y' : SmallScheme₂) (π : Y' ⟶ Y) (z : Γ(Y', ⊤)), IsKum n π z u := by
  obtain ⟨Y', π, z, h, -⟩ := kap_model n u
  exact ⟨Y', π, z, h⟩
def kap {ζ u : Γ(Y, ⊤)} (hζ : Prim n ζ) (hu : IsUnit u) (K : D Λ Y) : DerivedArrowOver (𝟙 Y) 1 K K :=
  @dite _ (Tor Λ n) (Classical.propDecidable _)
    (fun t => @kap_mod Λ _ _ _ n t _ _ _ _ _ (exists_isKum n u).choose_spec.choose_spec.choose_spec hζ hu
      (kap_exists_deck (exists_isKum n u).choose_spec.choose_spec.choose_spec hζ.1).choose_spec K) fun _ => 0
variable {n} {ζ u : Γ(Y, ⊤)} (hζ : Prim n ζ) (hu : IsUnit u)
theorem kap_eq_mod {π : Y' ⟶ Y} {z : Γ(Y', ⊤)} (h : IsKum n π z u) {σ} (hσ : kap_Deck π z ζ σ) (K : D Λ Y) :
    kap n hζ hu K = kap_mod h hζ hu hσ K :=
  (dif_pos ‹Tor Λ n›).trans (kap_mod_eq _ hζ hu _ h hu hσ 1 (by simp) K)
theorem kap_nat {g : Y' ⟶ Y} {m : ℤ} {K' : D Λ Y'} {K : D Λ Y} (φ : DerivedArrowOver g m K' K) {ζ' u' : Γ(Y', ⊤)}
    (hζ' : Prim n ζ') (hu' : IsUnit u') (e₁ : ζ' = fn g ζ) (e₂ : u' = fn g u) :
    (kap n hζ' hu' K').comp φ g (m + 1) = m.negOnePow • φ.comp (kap n hζ hu K) g (m + 1) := by
  obtain ⟨Y₁, π, z, h⟩ := exists_isKum n u'
  obtain ⟨σ, hσ⟩ := kap_exists_deck h hζ'.1
  obtain ⟨Y₀, π₀, z₀, h₀⟩ := exists_isKum n u
  obtain ⟨σ₀, hσ₀⟩ := kap_exists_deck h₀ hζ.1
  rw [kap_eq_mod hζ' hu' h hσ, kap_eq_mod hζ hu h₀ hσ₀]
  exact kap_mod_nat h₀ hζ hu hσ₀ h hζ' hu' hσ z (by rw [h.1, e₂, kap_fn_comp]) (by rw [hσ.z, e₁, kap_fn_comp]) rfl φ
theorem kap_pow (a : ℕ) (ha : Prim n (ζ ^ a)) (K : D Λ Y) : (a : Λ) • kap n ha hu K = kap n hζ hu K := by
  obtain ⟨Y₁, π, z, h⟩ := exists_isKum n u
  obtain ⟨σ, hσ⟩ := kap_exists_deck h hζ.1
  obtain ⟨σ', hσ'⟩ := kap_exists_deck h ha.1
  have := kap_finite h (Tor.ne Λ)
  rw [kap_eq_mod hζ hu h hσ, kap_eq_mod ha hu h hσ']
  exact kap_op_smul _ _ _ _ a (fun F => kap_deck_pow h hζ.1 hσ F a hσ') K
theorem kap_mul_pow {v u' : Γ(Y, ⊤)} (h : u' = u * v ^ n) (hu' : IsUnit u') (K : D Λ Y) :
    kap n hζ hu' K = kap n hζ hu K := by
  obtain ⟨Y₁, π, z, h₁⟩ := exists_isKum n u'
  obtain ⟨σ, hσ⟩ := kap_exists_deck h₁ hζ.1
  obtain ⟨Y₀, π₀, z₀, h₀⟩ := exists_isKum n u
  obtain ⟨σ₀, hσ₀⟩ := kap_exists_deck h₀ hζ.1
  rw [kap_eq_mod hζ hu' h₁ hσ, kap_eq_mod hζ hu h₀ hσ₀]
  exact kap_mod_eq h₁ hζ hu' hσ h₀ hu hσ₀ v h K
theorem kap_zero (v : Γ(Y, ⊤)) (h : v ^ n = u) (K : D Λ Y) : kap n hζ hu K = 0 := by
  obtain ⟨Y₁, π, z, h₁⟩ := exists_isKum n u
  obtain ⟨σ, hσ⟩ := kap_exists_deck h₁ hζ.1
  have := kap_finite h₁ (Tor.ne Λ)
  obtain ⟨r, ⟨hr, -⟩, -⟩ := h₁.2 _ (𝟙 Y) v (by rw [h, kap_fn_id])
  rw [kap_eq_mod hζ hu h₁ hσ]
  exact kap_op_zero _ _ r hr K
theorem kap_inj {π : Y' ⟶ Y} {z : Γ(Y', ⊤)} (h : IsKum n π z u) [ConnectedSpace Y'] (M : ModuleCat.{0} Λ) :
    Function.Injective fun c : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) 0 => (kap n hζ hu _).act c 1 := by
  obtain ⟨σ, hσ⟩ := kap_exists_deck h hζ.1
  have := kap_finite h (Tor.ne Λ)
  rw [kap_eq_mod hζ hu h hσ]
  exact kap_op_inj _ M _
theorem kap_ker {π : Y' ⟶ Y} {z : Γ(Y', ⊤)} (h : IsKum n π z u) [ConnectedSpace Y'] (M : ModuleCat.{0} Λ)
    (c : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) 1) (hc : (DerivedArrowOver.cst π M).act c 1 = 0) :
    ∃ b : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) 0, (kap n hζ hu _).act b 1 = c := by
  obtain ⟨σ, hσ⟩ := kap_exists_deck h hζ.1
  have := kap_finite h (Tor.ne Λ)
  rw [kap_eq_mod hζ hu h hσ]
  exact kap_op_ker _ M _ c hc
end kap
end EtaleCohomologyTheory
