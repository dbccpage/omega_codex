import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.PadicSpan.ShortVectorInBox

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem isPrimitiveRoot_expTwoPiI_one_div {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (ee (1 / N)) N := by
  have := Complex.isPrimitiveRoot_exp N hN
  convert this using 1
  unfold ee
  congr 1
  push_cast
  ring

theorem character_eq_of_apply_rootOfUnity (X : GalRep K n) {N : ℕ} (hN : N ≠ 0) (γ : ℂ ≃ₐ[K] ℂ) {m : ℕ}
    (h : γ (ee (1 / N)) = ee (1 / N) ^ m) : (m : ZMod N) = X.χ N γ := by
  haveI : NeZero N := ⟨hN⟩
  rw [X.χ_spec N hN] at h
  have hp := isPrimitiveRoot_expTwoPiI_one_div hN
  have h2 : (X.χ N γ).val ≡ m [MOD N] := by
    have := (hp.isOfFinOrder hN).pow_eq_pow_iff_modEq.1 h
    rwa [← hp.eq_orderOf] at this
  rw [← (ZMod.natCast_eq_natCast_iff _ _ _).2 h2, ZMod.natCast_zmod_val]

theorem castHom_character_of_dvd (X : GalRep K n) {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) (γ : ℂ ≃ₐ[K] ℂ) :
    ZMod.castHom h (ZMod M) (X.χ N γ) = X.χ M γ := by
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨d, hd⟩ := id h
  have hM : M ≠ 0 := by rintro rfl; simp at hd; exact hN hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hN hd
  have e : ee (1 / M) = ee (1 / N) ^ d := by
    unfold ee
    rw [← Complex.exp_nat_mul, hd]
    congr 1
    have : (M : ℂ) ≠ 0 := by exact_mod_cast hM
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    push_cast
    field_simp
  rw [← character_eq_of_apply_rootOfUnity X hM γ (m := (X.χ N γ).val)]
  · simp
  · rw [e, map_pow, X.χ_spec N hN, ← pow_mul, ← pow_mul, mul_comm]

theorem formFixed_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) {k : ℕ}
    {R : Matrix (Fin n) (Fin n) S} {u : S} {e : (Fin (2 * k) → Fin n) → S} (h : FormFixed R u e) :
    FormFixed (R.map f) (f u) (fun i => f (e i)) := by
  intro j
  have := congrArg f (h j)
  simpa [map_sum, map_prod] using this

theorem fixedMod_of_dvd {k M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) {e : (Fin (2 * k) → Fin n) → ℤ}
    (he : FixedMod X N e) : FixedMod X M e := by
  intro γ
  have := formFixed_map (ZMod.castHom h (ZMod M)) (he γ)
  rw [X.rep_castHom_compatible h hN, castHom_character_of_dvd X h hN] at this
  simpa only [map_intCast] using this

theorem toZModPow_cyclotomicCharacter₂ (X : GalRep K n) (l : ℕ) [hl : Fact l.Prime] (γ : ℂ ≃ₐ[K] ℂ) (ν : ℕ) :
    PadicInt.toZModPow ν ((cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])
      = X.χ (l ^ ν) γ := by
  have hN : l ^ ν ≠ 0 := pow_ne_zero _ hl.out.ne_zero
  haveI : NeZero (l ^ ν) := ⟨hN⟩
  have := cyclotomicCharacter.spec l (n := ν) γ.toRingEquiv _ (isPrimitiveRoot_expTwoPiI_one_div hN).pow_eq_one
  rw [← character_eq_of_apply_rootOfUnity X hN γ this, ZMod.natCast_zmod_val]

theorem formFixed_padicInt_coe_iff {l : ℕ} [Fact l.Prime] {k : ℕ} (R : Matrix (Fin n) (Fin n) ℤ_[l]) (u : ℤ_[l])
    (s : (Fin (2 * k) → Fin n) → ℤ_[l]) :
    FormFixed (R.map (↑)) (u : ℚ_[l]) (fun i => (s i : ℚ_[l])) ↔ FormFixed R u s := by
  refine ⟨fun h j => ?_, fun h => formFixed_map PadicInt.Coe.ringHom h⟩
  have inj : Function.Injective (PadicInt.Coe.ringHom (p := l)) := fun a b e => Subtype.ext e
  apply inj
  have := h j
  simp only [map_sum, map_prod, map_mul, map_pow]
  exact this

theorem formFixed_of_forall_toZModPow {l : ℕ} [Fact l.Prime] {k : ℕ} {R : Matrix (Fin n) (Fin n) ℤ_[l]} {u : ℤ_[l]}
    {s : (Fin (2 * k) → Fin n) → ℤ_[l]}
    (h : ∀ ν, FormFixed (R.map (PadicInt.toZModPow ν)) (PadicInt.toZModPow ν u)
      (fun i => PadicInt.toZModPow ν (s i))) : FormFixed R u s := by
  intro j
  refine PadicInt.ext_of_toZModPow.1 fun ν => ?_
  simp only [map_sum, map_prod, map_mul, map_pow]
  exact h ν j

def formsFixedByFamily {F G : Type*} [Field F] (k : ℕ) (R : G → Matrix (Fin n) (Fin n) F) (u : G → F) :
    Submodule F ((Fin (2 * k) → Fin n) → F) where
  carrier := {e | ∀ γ, FormFixed (R γ) (u γ) e}
  zero_mem' := fun γ j => by simp
  add_mem' := fun {a b} ha hb γ j => by
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    rw [ha γ j, hb γ j]
  smul_mem' := fun c a ha γ j => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ha γ j]; ring

theorem fixedMod_primePow_of_shortFixed (h : ∀ l l' : ℕ, l.Prime → l'.Prime → ShortFixed X l l') (k : ℕ) {l : ℕ}
    (hl : l.Prime) {δ : ℝ} (hδ : 0 < δ) : ∃ ν₁ : ℕ, ∀ ν ≥ ν₁, ∀ x : (Fin (2 * k) → Fin n) → ℤ,
      FixedMod X (l ^ ν) x → (∀ i, |(x i : ℝ)| ≤ ((l ^ ν : ℕ) : ℝ) ^ (1 - δ)) →
      ∀ p b : ℕ, p.Prime → FixedMod X (p ^ b) x := by
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨a₀, h0⟩ := h l l hl hl k 0 _ hδ'
  refine ⟨a₀, fun ν hν x hx hs p b hp => ?_⟩
  have short : ∀ (a c : ℕ), ν ≤ a → c ≠ 0 → ∀ i,
      |(x i : ℝ)| ≤ ((l ^ a * c : ℕ) : ℝ) ^ (1 - min δ 1) := by
    intro a c ha hc i
    have h1 : (1 : ℝ) ≤ ((l ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hl.pos
    refine (hs i).trans ((Real.rpow_le_rpow_of_exponent_le h1
      (sub_le_sub_left (min_le_left δ 1) 1)).trans (Real.rpow_le_rpow (by linarith) ?_ ?_))
    · exact_mod_cast (Nat.pow_le_pow_right hl.pos ha).trans
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc))
    · linarith [min_le_right δ 1]
  have up : ∀ a, ν ≤ a → FixedMod X (l ^ a) x := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact hx
    | succ a ha ih =>
      have := h0 a (le_trans hν ha) x (by rwa [pow_zero, mul_one]) (short a _ ha (by simp))
      rwa [pow_zero, mul_one, ← pow_succ] at this
  have all : ∀ b, ∃ a₁, ∀ a, a₁ ≤ a → FixedMod X (l ^ a * p ^ b) x := by
    intro b
    induction b with
    | zero => exact ⟨ν, fun a ha => by rw [pow_zero, mul_one]; exact up a ha⟩
    | succ b ih =>
      obtain ⟨a₁, h1⟩ := ih
      obtain ⟨a₂, h2⟩ := h l p hl hp k b _ hδ'
      refine ⟨max ν (max a₁ a₂), fun a ha => ?_⟩
      simp only [max_le_iff] at ha
      have := h2 a ha.2.2 x (h1 a ha.2.1) (short a _ ha.1 (pow_ne_zero _ hp.ne_zero))
      rwa [mul_assoc, ← pow_succ] at this
  obtain ⟨a, ha⟩ := all b
  exact fixedMod_of_dvd (Dvd.intro_left _ rfl)
    (mul_ne_zero (pow_ne_zero _ hl.ne_zero) (pow_ne_zero _ hp.ne_zero)) (ha a le_rfl)

theorem span_fixed (X : GalRep K n) (h : ∀ l l' : ℕ, l.Prime → l'.Prime → ShortFixed X l l')
    (k : ℕ) : ∃ W : Submodule ℚ ((Fin (2 * k) → Fin n) → ℚ), ∀ (l : ℕ) [Fact l.Prime]
      (R : (ℂ ≃ₐ[K] ℂ) → Matrix (Fin n) (Fin n) ℤ_[l]),
      (∀ γ ν, (R γ).map (PadicInt.toZModPow ν) = X.r (l ^ ν) γ) →
      (padicSpan W l : Set ((Fin (2 * k) → Fin n) → ℚ_[l])) = {e | ∀ γ : ℂ ≃ₐ[K] ℂ, FormFixed ((R γ).map (↑))
        (((cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) e} := by
  let W : Submodule ℚ ((Fin (2 * k) → Fin n) → ℚ) := Submodule.span ℚ
    {w | ∃ x : (Fin (2 * k) → Fin n) → ℤ, (∀ p b : ℕ, p.Prime → FixedMod X (p ^ b) x) ∧
      w = fun i => (x i : ℚ)}
  refine ⟨W, fun l hl R hR => ?_⟩
  let S : Submodule ℚ_[l] ((Fin (2 * k) → Fin n) → ℚ_[l]) :=
    formsFixedByFamily k (fun γ : ℂ ≃ₐ[K] ℂ => (R γ).map (↑))
      fun γ => (((cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l])
  suffices H : padicSpan W l = S by rw [H]; rfl
  have le : padicSpan W l ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    change (fun i => ((w i : ℚ) : ℚ_[l])) ∈ S
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      intro γ
      have : FormFixed (R γ) ((cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])
          (fun i => (x i : ℤ_[l])) := by
        refine formFixed_of_forall_toZModPow fun ν => ?_
        rw [hR, toZModPow_cyclotomicCharacter₂ X]
        simpa only [map_intCast] using hx l ν hl.out γ
      simpa only [PadicInt.coe_intCast, Rat.cast_intCast] using (formFixed_padicInt_coe_iff _ _ _).2 this
    | zero => convert S.zero_mem using 1; ext; simp
    | add a b _ _ ha hb => convert S.add_mem ha hb using 1; ext; simp
    | smul c a _ ha => convert S.smul_mem (c : ℚ_[l]) ha using 1; ext; simp
  refine Submodule.eq_of_le_of_finrank_le le ?_
  rw [finrank_padicSpan]
  by_contra hlt
  obtain ⟨δ, hδ, ν₀, h0⟩ := exists_short l S W (not_le.1 hlt)
  obtain ⟨ν₁, h1⟩ := fixedMod_primePow_of_shortFixed h k hl.out hδ
  obtain ⟨x, hxW, hs, s, hsS, hsx⟩ := h0 (max ν₀ ν₁) (le_max_left _ _)
  refine hxW (Submodule.subset_span ⟨x, h1 _ (le_max_right ν₀ ν₁) x (fun γ => ?_) hs, rfl⟩)
  have := formFixed_map (PadicInt.toZModPow (max ν₀ ν₁)) ((formFixed_padicInt_coe_iff _ _ _).1 (hsS γ))
  rw [hR, toZModPow_cyclotomicCharacter₂ X] at this
  simpa only [hsx] using this

theorem exists_padicInt_of_compatible_sequence (l : ℕ) [hl : Fact l.Prime] (x : ∀ ν, ZMod (l ^ ν))
    (h : ∀ ν, ZMod.castHom (pow_dvd_pow l (Nat.le_succ ν)) (ZMod (l ^ ν)) (x (ν + 1)) = x ν) :
    ∃ z : ℤ_[l], ∀ ν, PadicInt.toZModPow ν z = x ν := by
  haveI : ∀ ν, NeZero (l ^ ν) := fun ν => ⟨pow_ne_zero _ hl.out.ne_zero⟩
  have hi : ∀ i, (l : ℤ) ^ i ∣ ((x (i + 1)).val : ℤ) - (x i).val := by
    intro i
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ← h i]
    simp
  refine ⟨_, fun ν => (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
    (fun i => ((x i).val : ℤ)) l hi ν).trans ?_⟩
  simp

theorem exists_limit (X : GalRep K n) (l : ℕ) [Fact l.Prime] (γ) :
    ∃ R : Matrix (Fin n) (Fin n) ℤ_[l], ∀ ν, R.map (PadicInt.toZModPow ν) = X.r (l ^ ν) γ := by
  have hl : l.Prime := Fact.out
  have : ∀ i j, ∃ z : ℤ_[l], ∀ ν, PadicInt.toZModPow ν z = X.r (l ^ ν) γ i j := fun i j =>
    exists_padicInt_of_compatible_sequence l _ fun ν => congrFun (congrFun (X.rep_castHom_compatible (pow_dvd_pow l (Nat.le_succ ν))
      (pow_ne_zero _ hl.ne_zero) γ) i) j
  choose R hR using this
  exact ⟨Matrix.of R, fun ν => by ext i j; exact hR i j ν⟩

end MumfordTateTateForms
