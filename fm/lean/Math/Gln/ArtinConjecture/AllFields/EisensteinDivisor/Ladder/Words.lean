import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.IndependentLetters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.NormalizedTraceComputation
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InvariantForms
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.LowOrderComputation
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.SecondDerivatives
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.TraceNormalization
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.FourthDerivatives
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open IsLocalRing
variable {n : ℕ} {R Γ Λ ι : Type} [CommRing R] [Monoid Γ] [Fintype ι] [DecidableEq ι]

section
variable {L : Type} [Field L]

abbrev frameOf (n : ℕ) (Λ : Type) (c : Full n) : FreeMonoid (Full n ⊕ Λ) := .of (.inl c)
abbrev letterOf (n : ℕ) (a : Λ) : FreeMonoid (Full n ⊕ Λ) := .of (.inr a)

theorem exists_normalised (𝒟 : Fields L) (x : ConeRepresentation n (FreeMonoid (Full n ⊕ Λ)) L)
    (hf : frameDet (full x) (frameOf n Λ) ≠ 0) {e : FreeMonoid (Full n ⊕ Λ) → L} (he : IsTrace e)
    (hloc : ∀ g h, Local 𝒟 x (Set.range g ∪ Set.range h) (pairing (full x) e g h)) :
    ∃ e' : FreeMonoid (Full n ⊕ Λ) → L, IsTrace e' ∧ pairing (full x) e' = pairing (full x) e ∧
      ∀ w, Local 𝒟 x (Set.range (frameOf n Λ) ∪ FreeMonoid.of '' {a | a ∈ w.toList}) (e' w) :=
  Four.normalised 𝒟 x hf he hloc

theorem fourth_deriv_eq_zero [DecidableEq Λ] (𝒟 : Fields L) (x : ConeRepresentation n (FreeMonoid (Full n ⊕ Λ)) L)
    (hf : frameDet (full x) (frameOf n Λ) ≠ 0) (hu : ∀ w, IsUnit (x w))
    {e : FreeMonoid (Full n ⊕ Λ) → L} (he : IsTrace e)
    (hloc : ∀ g h, Local 𝒟 x (Set.range g ∪ Set.range h) (pairing (full x) e g h))
    (hN : ∀ w, Local 𝒟 x (Set.range (frameOf n Λ) ∪ FreeMonoid.of '' {a | a ∈ w.toList}) (e w))
    {D : Λ → Full n → Derivation ℤ L L} (hD : IsDual 𝒟 x (Set.range (frameOf n Λ)) (letterOf n) D)
    {l : ℕ} (hl : Even l) (w : Fin l ↪ Λ) (hw : (x (List.ofFn fun i => letterOf n (w i)).prod).reg ≠ 0)
    (q : Fin 4 ↪ Fin l) (hq : ∀ j, Odd (q j).1) (c : Fin 4 → Full n) (hc : ∀ j, ¬ Same (c j).1 (c j).2) :
    D (w (q 0)) (c 0) (D (w (q 1)) (c 1) (D (w (q 2)) (c 2) (D (w (q 3)) (c 3)
      (e (List.ofFn fun i => letterOf n (w i)).prod)))) = 0 :=
  Four.fourth hD hf hu he hloc hN hl w hw q hq c hc

abbrev HighLetters (n : ℕ) := Full n ⊕ Bool × Option (Full n) × Fin 8
def highTuple (ℓ : HighLetters n → Γ) (side : Bool) (i : Option (Full n)) : Γ :=
  (List.ofFn fun k => ℓ (.inr (side, i, k))).prod

theorem words_high [CharZero L] (𝒟 : Fields L) (x : ConeRepresentation n Γ L) (hu : ∀ g, IsUnit (x g)) {e : Γ → L}
    (he : IsTrace e) {m : ℕ} (hm : 2 ≤ m)
    (hloc : ∀ g h, Effaced 𝒟 x (Set.range g ∪ Set.range h) (m + 2 * n) (pairing (full x) e g h))
    {ℓ : HighLetters n → Γ} (hℓ : Indep 𝒟 x ℓ 1) :
    pairing (full x) e (highTuple ℓ false) (highTuple ℓ true) = 0 := by
  let φ := FreeMonoid.lift ℓ
  have hp : ∀ g h, pairing (full (x.comp φ)) (e ∘ φ) g h = pairing (full x) e (φ ∘ g) (φ ∘ h) := fun g h => by
    simp only [pairing, onRel, Function.comp_apply, map_mul]; rfl
  have hE : ∀ g h, Effaced 𝒟 (x.comp φ) (Set.range g ∪ Set.range h) (m + 2 * n)
      (pairing (full (x.comp φ)) (e ∘ φ) g h) := fun g h ξ hξ β γ hS => by
    rw [hp]
    refine hloc _ _ ξ hξ β γ ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hS _ (.inl ⟨i, rfl⟩), hS _ (.inr ⟨i, rfl⟩)]
  have h1 : Indep 𝒟 (x.comp φ) (frameOf n _) 1 := fun Y => (hℓ (Sum.elim Y 0)).imp fun _ h => ⟨h.1, fun a => h.2 (.inl a)⟩
  have h2 : Indep 𝒟 (x.comp φ) (letterOf n) 1 := fun Y => (hℓ (Sum.elim 0 Y)).imp fun _ h => ⟨h.1, fun a => h.2 (.inr a)⟩
  have hf := h1.frameDet_ne_zero one_ne_zero
  obtain ⟨e', he', hpe, hN⟩ := exists_normalised 𝒟 (x.comp φ) hf (e := e ∘ φ)
    (fun g h => by simpa using he _ _) fun g h => (hE g h).local
  rw [← hpe] at hE hp
  choose D hS hD using fun a c => hℓ (Sum.elim 0 fun a' c' => if a' = a ∧ c' = c then 1 else 0)
  simp only [one_mul] at hD
  have hD : IsDual 𝒟 (x.comp φ) (Set.range (frameOf n _)) (letterOf n) D :=
    ⟨hS, by rintro a c _ ⟨b, rfl⟩; exact hD a c (.inl b), fun a c b => hD a c (.inr b)⟩
  have hw : ∀ s, φ ∘ High.mem (letterOf n) s = highTuple ℓ s := fun s => funext fun i => by
    simp [highTuple, High.mem, φ]
  rw [← hw, ← hw, ← hp]
  refine High.core hD (fun w ξ hξ H => hN _ ξ hξ ?_) (fun w => fourth_deriv_eq_zero 𝒟 _ hf (fun _ => hu _) he'
    (fun g h => (hE g h).local) hN hD ⟨8, rfl⟩ w ?_) (fun _ => hu _) hm (hE _ _)
  · have : ∀ w : List (High.TupleLetter n), (w.map (letterOf n)).prod.toList = w.map .inr := fun w => by
      induction w with
      | nil => rfl
      | cons a w ih => exact congrArg (Sum.inr a :: ·) ih
    rw [this]
    rintro g (hg | ⟨a, ha, rfl⟩)
    · exact H g (.inl hg)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact H _ (.inr ⟨b, hb, rfl⟩)
  · have := h2.reg_ne_zero one_ne_zero (List.nodup_ofFn.2 w.injective) (by simp)
    rwa [List.map_ofFn] at this
end

theorem second_deriv [IsLocalRing R] [DecidableEq Λ] (𝒟 : Fields R) (x : ConeRepresentation n Γ R) (hu : ∀ g, IsUnit (x g))
    {X : Set Γ} {f : Levi n → Γ} (hfX : ∀ a, f a ∈ X) (hf : IsUnit (frameDet (levi x) f))
    {b : Γ → Γ → R} (hb : IsInvForm x b) (hloc : ∀ g h, Local 𝒟 x (X ∪ {g, h}) (b g h))
    {ℓ : Λ → Γ} {D : Λ → Full n → Derivation ℤ R R} (hD : IsDual 𝒟 x X ℓ D)
    (u : Fin 4 ↪ Λ) (h1 : ∀ k, x.push (residue R) (ℓ (u k)) = 1) :
    ∃ lam : ResidueField R, ∀ (i j : Λ) (v v' rest : List Λ), (List.ofFn u ++ rest).Nodup →
      IsUnit (x ((List.ofFn u ++ rest).map ℓ).prod).reg → (i :: v ++ j :: v') ~r (List.ofFn u ++ rest) →
      ∀ r s : Fin n,
        residue R (D i (r.castSucc, Fin.last n) (D j (Fin.last n, s.castSucc)
          (b ((i :: v).map ℓ).prod ((j :: v').map ℓ).prod))) =
        lam * residue R ((x (v.map ℓ).prod).m (Fin.last n) (Fin.last n) *
          (x (v'.map ℓ).prod).m s.castSucc r.castSucc) := by
  have e : List.ofFn u = [u 0, u 1, u 2, u 3] := by simp [List.ofFn_succ]
  obtain ⟨lam, h⟩ := Second.Ctx.main ⟨𝒟, x, X, f, hfX, hf, b, hb.symm, hb.inv, hloc, ℓ, D, hD⟩ (residue R) hu
    (e ▸ List.nodup_ofFn.2 u.injective) (by simp [h1])
  rw [e]
  exact ⟨lam, fun i j v v' rest => h i j v v' (u 3 :: rest)⟩

theorem words_low [IsLocalRing R] (𝒟 : Fields R) (x : ConeRepresentation n Γ R) (hu : ∀ g, IsUnit (x g))
    {ℓ : LowLetters n → Γ} (hℓ : Indep 𝒟 x ℓ 1) (hr : LowReady (x.push (residue R)) ℓ)
    {b : Γ → Γ → R} (hb : IsInvForm x b) (hloc : ∀ g h, Local 𝒟 x (Set.range (ℓ ∘ .inl) ∪ {g, h}) (b g h))
    (hΦ : Effaced 𝒟 x (lowQuad ℓ).members 2 (phi x (onRel (levi x) b) (lowQuad ℓ))) :
    residue R (phi x (onRel (levi x) b) (lowQuad ℓ)) = 0 :=
  Low.words_low_of 𝒟 x hu hℓ hr hb hloc hΦ fun _ _ hfX hf hD => second_deriv 𝒟 x hu hfX hf hb hloc hD .inl hr.triv

end ArtinAllFields.EisensteinLadder
