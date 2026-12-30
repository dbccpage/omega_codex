import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.PotentiallyUnramifiedFinite
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.SplitPrimes.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.GaloisQuotient

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

def fixesSubfieldPointwise (N : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ) : Prop := ∀ z ∈ N, σ z = z
def glSt (N : IntermediateField ℚ ℂ) : Prop := ∀ (σ : ℂ ≃+* ℂ), ∀ z ∈ N, σ z ∈ N

theorem gl_stable (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) :
    ∃ N : IntermediateField ℚ ℂ, FiniteDimensional ℚ N ∧ F ≤ N ∧ glSt N := by
  refine ⟨IntermediateField.normalClosure ℚ F ℂ, inferInstance,
    IntermediateField.le_normalClosure F, fun σ z hz => ?_⟩
  have : IntermediateField.normalClosure ℚ F ℂ ≤
      (IntermediateField.normalClosure ℚ F ℂ).comap σ.toRingHom.toRatAlgHom := by
    refine normalClosure_le_iff.2 fun f => ?_
    rintro x ⟨y, rfl⟩
    exact AlgHom.fieldRange_le_normalClosure (σ.toRingHom.toRatAlgHom.comp f) ⟨y, rfl⟩
  exact this hz

theorem fixesSubfieldPointwise.conj {N} (hN : glSt N) {σ} (h : fixesSubfieldPointwise N σ) (a : ℂ ≃+* ℂ) : fixesSubfieldPointwise N (a⁻¹ * σ * a) := by
  intro z hz
  show a.symm (σ (a z)) = z
  rw [h _ (hN a z hz), a.symm_apply_apply]

theorem fixesSubfieldPointwise.mul {N σ τ} (h : fixesSubfieldPointwise N σ) (k : fixesSubfieldPointwise N τ) : fixesSubfieldPointwise N (σ * τ) := fun z hz => by
  show σ (τ z) = z
  rw [k z hz, h z hz]

theorem fixesSubfieldPointwise.inv {N σ} (h : fixesSubfieldPointwise N σ) : fixesSubfieldPointwise N σ⁻¹ := fun z hz => by
  show σ.symm z = z
  rw [RingEquiv.symm_apply_eq, h z hz]

variable {l : ℕ} [Fact l.Prime]

structure lineCharacterData (N : IntermediateField ℚ ℂ) (ψ : (ℂ ≃+* ℂ) → ℤ_[l]) : Prop where
  one : ψ 1 = 1
  mul : ∀ σ τ, fixesSubfieldPointwise N σ → fixesSubfieldPointwise N τ → ψ (σ * τ) = ψ σ * ψ τ
  cont : ∀ ν, ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧
    ∀ σ, fixesSubfieldPointwise N σ → fixesSubfieldPointwise F σ → PadicInt.toZModPow ν (ψ σ) = 1

theorem gl_char {N : IntermediateField ℚ ℂ} [FiniteDimensional ℚ N] (hN : glSt N) {Ψ}
    (h : lineCharacterData (l := l) N Ψ) (inv : ∀ a σ, fixesSubfieldPointwise N σ → Ψ (a⁻¹ * σ * a) = Ψ σ)
    (ι : Qb →+* PadicAlgCl l) (j : ℕ) (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F)
    (k : ∀ σ, fixesSubfieldPointwise N σ → fixesSubfieldPointwise F σ → Inert ι σ → Ψ σ = (cyclotomicCharacter ℂ l σ : ℤ_[l]) ^ j) :
    ∃ F' : IntermediateField ℚ ℂ, FiniteDimensional ℚ F' ∧
      ∀ σ, fixesSubfieldPointwise N σ → fixesSubfieldPointwise F' σ → Ψ σ = (cyclotomicCharacter ℂ l σ : ℤ_[l]) ^ j := by
  have fx : ∀ γ : ℂ ≃ₐ[N] ℂ, fixesSubfieldPointwise N γ.toRingEquiv := fun γ z hz => γ.commutes ⟨z, hz⟩
  let c₀ : (ℂ ≃ₐ[N] ℂ) →* ℤ_[l] :=
    { toFun := fun γ => Ψ γ.toRingEquiv *
        (((cyclotomicCharacter ℂ l γ.toRingEquiv)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) ^ j
      map_one' := by
        show Ψ 1 * (((cyclotomicCharacter ℂ l 1)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) ^ j = 1
        simp [h.one]
      map_mul' := fun a b => by
        show Ψ (a.toRingEquiv * b.toRingEquiv) *
          (((cyclotomicCharacter ℂ l (a.toRingEquiv * b.toRingEquiv))⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) ^ j = _
        rw [h.mul _ _ (fx a) (fx b), map_mul, mul_inv, Units.val_mul, mul_pow]
        ring }
  have key : ∀ γ, c₀.toHomUnits γ = 1 ↔
      Ψ γ.toRingEquiv = (cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]) ^ j := fun γ => by
    rw [← Units.val_eq_one]
    show Ψ γ.toRingEquiv *
        (((cyclotomicCharacter ℂ l γ.toRingEquiv)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) ^ j = 1 ↔ _
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_eq_one]
  obtain ⟨M, hM, le, st⟩ := gl_stable F hF
  obtain ⟨F', hF', k'⟩ := char_finite' c₀.toHomUnits (fun ν => by
    obtain ⟨A, hA, a⟩ := h.cont ν
    obtain ⟨B, hB, b⟩ := cont_cyclotomic l ν
    refine ⟨A ⊔ B, inferInstance, fun γ hγ => ?_⟩
    have a' := a _ (fx γ) fun z hz => hγ z (le_sup_left (a := A) (b := B) hz)
    have b' := b γ.toRingEquiv fun z hz => hγ z (le_sup_right (a := A) (b := B) hz)
    have b'' : PadicInt.toZModPow ν
        (((cyclotomicCharacter ℂ l γ.toRingEquiv)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) = 1 := by
      have := congrArg (PadicInt.toZModPow ν) (cyclotomicCharacter ℂ l γ.toRingEquiv).mul_inv
      rwa [map_mul, b', one_mul, map_one] at this
    show PadicInt.toZModPow ν (Ψ γ.toRingEquiv *
        (((cyclotomicCharacter ℂ l γ.toRingEquiv)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) ^ j) = 1
    rw [map_mul, map_pow, a', b'', one_pow, one_mul]) (fun ι' => by
    obtain ⟨τ, hτ⟩ := exists_comp_eq ι' ι
    obtain ⟨a, ha⟩ := lmC5_ext τ
    refine ⟨M, hM, fun γ hγ hi => (key γ).2 ?_⟩
    have h1 : fixesSubfieldPointwise M γ.toRingEquiv := hγ
    have := k _ ((fx γ).conj hN a) (fun z hz => h1.conj st a z (le hz)) (fun x y hy hx => by
      rw [hτ] at hx
      rw [hτ, hτ]
      refine hi (τ x) (τ y) ?_ hx
      rw [← ha, ← ha, hy]
      exact a.apply_symm_apply _)
    rw [inv a _ (fx γ), map_mul, map_mul, map_inv, inv_mul_cancel_comm] at this
    exact this)
  exact ⟨F', hF', fun σ h1 h2 => (key (algEquivOfFixingRingEquiv σ h1)).1 (k' _ h2)⟩

theorem gl_prod {N : IntermediateField ℚ ℂ} (hN : glSt N) [Fintype (N →+* ℂ)] {ψ}
    (h : lineCharacterData (l := l) N ψ) (s : (N →+* ℂ) → ℂ ≃+* ℂ) (hs : ∀ q (x : N), s q x = q x) :
    lineCharacterData N (fun σ => ∏ q, ψ ((s q)⁻¹ * σ * s q)) ∧ ∀ a σ, fixesSubfieldPointwise N σ →
      ∏ q, ψ ((s q)⁻¹ * (a⁻¹ * σ * a) * s q) = ∏ q, ψ ((s q)⁻¹ * σ * s q) := by
  refine ⟨⟨by simp [h.one], fun σ τ h1 h2 => ?_, fun ν => ?_⟩, fun a σ hσ => ?_⟩
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← h.mul _ _ (h1.conj hN _) (h2.conj hN _)]
    congr 1
    group
  · obtain ⟨A, hA, a⟩ := h.cont ν
    obtain ⟨M, hM, le, st⟩ := gl_stable A hA
    refine ⟨M, hM, fun σ h1 h2 => ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_one fun q _ => a _ (h1.conj hN _) fun z hz => h2.conj st _ z (le hz)
  · let φ : (N →+* ℂ) ≃ (N →+* ℂ) :=
      ⟨fun q => a.toRingHom.comp q, fun q => a.symm.toRingHom.comp q,
        fun q => RingHom.ext fun x => a.symm_apply_apply _,
        fun q => RingHom.ext fun x => a.apply_symm_apply _⟩
    refine Fintype.prod_equiv φ _ _ fun q => ?_
    have hu : fixesSubfieldPointwise N ((s (φ q))⁻¹ * (a * s q)) := fun z hz => by
      show (s (φ q)).symm (a (s q z)) = z
      rw [RingEquiv.symm_apply_eq, hs q ⟨z, hz⟩, hs (φ q) ⟨z, hz⟩]
      rfl
    generalize hb : s (φ q) = b at hu
    have e : (s q)⁻¹ * (a⁻¹ * σ * a) * s q
        = (b⁻¹ * (a * s q))⁻¹ * (b⁻¹ * σ * b) * (b⁻¹ * (a * s q)) := by group
    have hc := hσ.conj hN b
    rw [e, h.mul _ _ (hu.inv.mul hc) hu, h.mul _ _ hu.inv hc, mul_right_comm,
      ← h.mul _ _ hu.inv hu, inv_mul_cancel, h.one, one_mul]

variable {K : IntermediateField ℚ ℂ}

theorem gl_lim_unique {X : GalRep K n} {γ} {R R' : Mat ℚ_[l] n} (h : Lim X l γ R)
    (h' : Lim X l γ R') : R = R' := by
  obtain ⟨A, rfl, a⟩ := h
  obtain ⟨B, rfl, b⟩ := h'
  congr 1
  ext i j : 1
  exact PadicInt.ext_of_toZModPow.1 fun ν => congrFun (congrFun ((a ν).trans (b ν).symm) i) j

theorem gl_lim_exists (X : GalRep K n) (γ) : ∃ R : Mat ℚ_[l] n, Lim X l γ R := by
  obtain ⟨R, hR⟩ := X.exists_padic l
  exact ⟨_, R γ, rfl, hR γ⟩

theorem gl_ev_smul {S J : Type} [CommRing S] [Fintype J] [DecidableEq J] (c : S) (w : Ten S J n)
    (R : Mat S n) : ev (c • w) R = c • ev w R := by
  obtain ⟨L, hL⟩ := exists_evLin (J := J) R
  rw [← hL, ← hL, map_smul]

theorem gl_psi {X : GalRep K n} (hX : OpenKer X) {N : IntermediateField ℚ ℂ} (hK : K ≤ N)
    {J : Type} [Fintype J] [DecidableEq J] {e : Ten ℚ_[l] J n} (he : e ≠ 0)
    (H : ∀ γ R, Opn N γ → Lim X l γ R → ∃ c : ℚ_[l], ev e R = c • e) :
    ∃ ψ, lineCharacterData (l := l) N ψ ∧ ∀ γ R, Opn N γ → Lim X l γ R →
      ev e R = (ψ γ.toRingEquiv : ℚ_[l]) • e := by
  classical
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 he
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖e i‖) ⟨i₁, Finset.mem_univ _⟩
  have p0 : 0 < ‖e i‖ := (norm_pos_iff.2 h₁).trans_le (hi _ (Finset.mem_univ _))
  have n0 : e i ≠ 0 := norm_pos_iff.1 p0
  let u : Ten ℤ_[l] J n := fun a => ⟨e a / e i, by
    rw [norm_div, div_le_one p0]; exact hi _ (Finset.mem_univ _)⟩
  have u1 : u i = 1 := Subtype.ext (div_self n0)
  obtain ⟨R, hR⟩ := X.exists_padic l
  have main : ∀ γ, Opn N γ → ev e ((R γ).map (↑)) = ((ev u (R γ) i : ℤ_[l]) : ℚ_[l]) • e := by
    intro γ hγ
    obtain ⟨c, hc⟩ := H γ _ hγ ⟨R γ, rfl, hR γ⟩
    have h2 := congrFun (ev_map (PadicInt.Coe.ringHom (p := l)) u (R γ)) i
    have h3 : (fun a => PadicInt.Coe.ringHom (u a)) = (e i)⁻¹ • e := by
      funext a
      show e a / e i = (e i)⁻¹ * e a
      rw [div_eq_inv_mul]
    rw [h3, gl_ev_smul] at h2
    have h4 : ((ev u (R γ) i : ℤ_[l]) : ℚ_[l]) = (e i)⁻¹ * ev e ((R γ).map (↑)) i := h2
    rw [h4, hc, Pi.smul_apply, smul_eq_mul, mul_comm c, inv_mul_cancel_left₀ n0]
  let ψ : (ℂ ≃+* ℂ) → ℤ_[l] := fun σ =>
    if h : ∀ z ∈ K, σ z = z then ev u (R (algEquivOfFixingRingEquiv σ h)) i else 1
  have hψ : ∀ γ : ℂ ≃ₐ[K] ℂ, ψ γ.toRingEquiv = ev u (R γ) i := fun γ => by
    have : ∀ z ∈ K, γ.toRingEquiv z = z := fun z hz => γ.commutes ⟨z, hz⟩
    simp only [ψ, dif_pos this]
    rfl
  refine ⟨ψ, ⟨?_, fun σ τ h1 h2 => ?_, fun ν => ?_⟩, fun γ R' hγ hl => ?_⟩
  · refine (hψ 1).trans ?_
    rw [map_one, ev_one, u1]
  · let a : ℂ ≃ₐ[K] ℂ := algEquivOfFixingRingEquiv σ fun z hz => h1 z (hK hz)
    let b : ℂ ≃ₐ[K] ℂ := algEquivOfFixingRingEquiv τ fun z hz => h2 z (hK hz)
    have e1 := main (a * b) (h1.mul h2)
    have e2 : (R (a * b)).map ((↑) : ℤ_[l] → ℚ_[l]) = (R a).map (↑) * (R b).map (↑) := by
      rw [map_mul]
      exact Matrix.map_mul (f := PadicInt.Coe.ringHom (p := l))
    rw [e2, ← ev_mul, main a h1, gl_ev_smul, main b h2, smul_smul] at e1
    have e3 := smul_left_injective ℚ_[l] he e1
    refine (hψ (a * b)).trans (Eq.trans ?_ (congrArg₂ (· * ·) (hψ a) (hψ b)).symm)
    exact Subtype.ext e3.symm
  · obtain ⟨A, hA, a⟩ := hX (l ^ ν) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
    refine ⟨A, hA, fun σ h1 h2 => ?_⟩
    let γ : ℂ ≃ₐ[K] ℂ := algEquivOfFixingRingEquiv σ fun z hz => h1 z (hK hz)
    have := congrFun (ev_map (PadicInt.toZModPow (p := l) ν) u (R γ)) i
    rw [hR, a γ h2, ev_one, u1, map_one] at this
    exact (congrArg _ (hψ γ)).trans this
  · rw [gl_lim_unique hl ⟨R γ, rfl, hR γ⟩, hψ, main γ hγ]

end MumfordTateTateForms
