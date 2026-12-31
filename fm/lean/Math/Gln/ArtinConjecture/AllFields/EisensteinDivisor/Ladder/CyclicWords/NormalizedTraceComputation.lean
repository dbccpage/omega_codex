import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.IndependentLetters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.DeterminantDerivatives
noncomputable section
namespace ArtinAllFields.EisensteinLadder.High
open DeterminantDerivatives
variable {n : ℕ} {R Γ Λ : Type} [CommRing R] [Monoid Γ]

def HasVanishingDiagonalBlocks (a : Cone n (0 : R)) : Prop := ∀ i k, Same i k → a.m i k = 0

def pp (a : Cone n (0 : R)) : Cone n (0 : R) := ⟨Matrix.of fun i k => if Same i k then 0 else a.m i k⟩

section
variable {a b : Cone n (0 : R)}
theorem hasVanishingDiagonalBlocks_pp (a : Cone n (0 : R)) : HasVanishingDiagonalBlocks (pp a) := fun _ _ h => if_pos h
theorem hasVanishingDiagonalBlocks_zero : HasVanishingDiagonalBlocks (0 : Cone n (0 : R)) := fun _ _ _ => rfl
theorem HasVanishingDiagonalBlocks.add (h : HasVanishingDiagonalBlocks a) (h' : HasVanishingDiagonalBlocks b) : HasVanishingDiagonalBlocks (a + b) := fun i k s => by simp [h i k s, h' i k s]
theorem HasVanishingDiagonalBlocks.mul_right (h : HasVanishingDiagonalBlocks a) (b) : HasVanishingDiagonalBlocks (a * b) := fun i k s => by
  rw [Cone.mul_m]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases t : Same i j
  · simp [h i j t]
  · simp [coneStructureConst, s, t]
theorem HasVanishingDiagonalBlocks.mul_left (h : HasVanishingDiagonalBlocks b) (a) : HasVanishingDiagonalBlocks (a * b) := fun i k s => by
  rw [Cone.mul_m]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases t : Same i j
  · simp [h j k (Iff.trans (Iff.symm t) s)]
  · simp [coneStructureConst, s, t]
theorem HasVanishingDiagonalBlocks.mul_eq_zero (h : HasVanishingDiagonalBlocks a) (h' : HasVanishingDiagonalBlocks b) : a * b = 0 := by
  ext i k
  rw [Cone.mul_m, Cone.zero_m, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases s : Same i j
  · simp [h i j s]
  by_cases t : Same j k
  · simp [h' j k t]
  have : Same i k := by unfold Same at *; tauto
  simp [coneStructureConst, this, s]
end

theorem der_coneProjection (ξ : Derivation ℤ R R) (a : Cone n (0 : R)) : der ξ (pp a) = pp (der ξ a) := by
  ext i k; by_cases h : Same i k <;> simp [pp, h]
theorem coneProjection_idem (a : Cone n (0 : R)) : pp (pp a) = pp a := by
  ext i k; by_cases h : Same i k <;> simp [pp, h]

theorem hasVanishingDiagonalBlocks_der_prod {ξ : Derivation ℤ R R} {y : Λ → Cone n (0 : R)} (h : ∀ a, HasVanishingDiagonalBlocks (der ξ (y a))) (w : List Λ) :
    HasVanishingDiagonalBlocks (der ξ (w.map y).prod) := by
  induction w with
  | nil => simpa using hasVanishingDiagonalBlocks_zero
  | cons a w ih => simpa [der_mul] using ((h a).mul_right _).add (ih.mul_left _)

theorem exists_move [DecidableEq Λ] (y : Λ → Cone n (0 : R)) (hu : ∀ a, IsUnit (y a)) {w : List Λ} (hw : w.Nodup)
    {a : Λ} (ha : a ∈ w) : ∃ X : Cone n (0 : R), HasVanishingDiagonalBlocks X ∧
      (∀ ξ, (∀ b, der ξ (y b) = if b = a then X else 0) → der ξ (w.map y).prod = pp (w.map y).prod) ∧
      ∀ ξ, (∀ b, HasVanishingDiagonalBlocks (der ξ (y b))) → der ξ (w.map y).prod = pp (w.map y).prod → der ξ X = X := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
  have hn : a ∉ u ∧ a ∉ v := by simpa using (List.nodup_cons.1 (List.nodup_middle.1 hw)).1
  have hU : ∀ u : List Λ, IsUnit (u.map y).prod := fun u => List.prod_isUnit (by simp [hu])
  rw [show ((u ++ a :: v).map y).prod = (u.map y).prod * y a * (v.map y).prod by simp [mul_assoc]]
  obtain ⟨X, hP, hX⟩ : ∃ X, HasVanishingDiagonalBlocks X ∧
      (u.map y).prod * X * (v.map y).prod = pp ((u.map y).prod * y a * (v.map y).prod) := by
    obtain ⟨A, hA⟩ := hU u
    obtain ⟨B, hB⟩ := hU v
    rw [← hA, ← hB]
    exact ⟨A⁻¹.1 * pp (A.1 * y a * B.1) * B⁻¹.1, ((hasVanishingDiagonalBlocks_pp _).mul_left _).mul_right _, by simp [mul_assoc]⟩
  refine ⟨X, hP, fun ξ h => ?_, fun ξ h h' => ?_⟩
  · have h0 : ∀ u : List Λ, a ∉ u → der ξ (u.map y).prod = 0 := fun u hu =>
      der_prod_eq_zero ξ y u fun b hb => by rw [h, if_neg (by rintro rfl; exact hu hb)]
    rw [← hX]
    simp [der_mul, h0 u hn.1, h0 v hn.2, h]
  · have := congrArg (der ξ) hX
    rw [der_coneProjection, h', coneProjection_idem, ← hX, der_mul, der_mul, (hasVanishingDiagonalBlocks_der_prod h u).mul_eq_zero hP,
      (hP.mul_left _).mul_eq_zero (hasVanishingDiagonalBlocks_der_prod h v), zero_add, add_zero] at this
    exact (hU u).mul_left_cancel ((hU v).mul_right_cancel this)

theorem sum_apply {J : Type} (s : Finset J) (ξ : J → Derivation ℤ R R) (f : R) : (∑ a ∈ s, ξ a) f = ∑ a ∈ s, ξ a f := by
  classical
  induction s using Finset.induction_on <;> simp [*]

def Kill {I J : Type} (D : I → J → Derivation ℤ R R) : List I → R → Prop
  | [], G => G = 0
  | j :: l, G => ∀ a, Kill D l (D j a G)

theorem eq_zero_of_kill [IsDomain R] [CharZero R] {I J : Type} [Fintype J] (D : I → J → Derivation ℤ R R)
    (X : I → J → R) (E : I → Derivation ℤ R R) (hE : ∀ j f, E j f = ∑ a, X j a * D j a f)
    (hX : ∀ j' j a, E j' (X j a) = X j a) (ν : ℕ) (l : List I) (w : ℕ) (f : R) (hf : ∀ j, E j f = ν * f)
    (hw : w + l.length ≤ ν)
    (h : f ∈ AddSubmonoid.closure {f | ∃ u G, (∀ j, E j u = w * u) ∧ Kill D l G ∧ u * G = f}) : f = 0 := by
  induction l generalizing w f with
  | nil =>
    refine AddSubmonoid.mem_bot.1 (AddSubmonoid.closure_le.2 ?_ h)
    rintro _ ⟨u, G, -, (rfl : G = 0), rfl⟩
    simp
  | cons j l ih =>
    rw [List.length_cons] at hw
    have := ih (w + 1) (E j f - w * f) (fun j' => by simp [hf]; ring) (by omega) (by
      clear hf ih
      induction h using AddSubmonoid.closure_induction with
      | zero => simp
      | add a b _ _ ha hb => convert add_mem ha hb using 1; rw [map_add]; ring
      | mem f h =>
        obtain ⟨u, G, hu, hG, rfl⟩ := h
        have : E j (u * G) - w * (u * G) = u * E j G := by simp [hu]; ring
        rw [this, hE, Finset.mul_sum]
        exact sum_mem fun a _ => AddSubmonoid.subset_closure
          ⟨u * X j a, _, fun j' => by simp [hu, hX]; ring, hG a, mul_assoc _ _ _⟩)
    rw [hf, ← sub_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Nat.cast_injective.ne (by omega)))

theorem card_p (n : ℕ) : (∑ c : Full n, if Same c.1 c.2 then (0 : R) else 1) = 2 * n := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp [Same]; ring

theorem exists_fields {I M : Type} [Fintype M] [DecidableEq M] {l : ℕ} (pos : I → Fin l)
    (y : M → Fin l → Cone n (0 : R)) (hu : ∀ μ k, IsUnit (y μ k)) (D : M → Fin l → Full n → Derivation ℤ R R)
    (hD : ∀ μ k c μ' k' i j, D μ k c ((y μ' k').m i j) = if μ' = μ ∧ k' = k ∧ (i, j) = c then 1 else 0) :
    ∃ (X : I → M × {c : Full n // ¬ Same c.1 c.2} → R) (E : I → Derivation ℤ R R),
      (∀ j, E j = ∑ a, X j a • D a.1 (pos j) a.2) ∧ (∀ j' j a, E j' (X j a) = X j a) ∧
      ∀ j μ, Scales (E j) 1 1 (List.ofFn (y μ)).prod := by
  choose X hP h1 h2 using fun j μ => exists_move (y μ) (hu μ) (List.nodup_finRange l) (List.mem_finRange (pos j))
  obtain ⟨E, hE⟩ : ∃ E : I → Derivation ℤ R R, ∀ j, E j =
    ∑ a : M × {c : Full n // ¬ Same c.1 c.2}, (X j a.1).m a.2.1.1 a.2.1.2 • D a.1 (pos j) a.2 := ⟨_, fun _ => rfl⟩
  have h3 : ∀ j μ k, der (E j) (y μ k) = if k = pos j then X j μ else 0 := fun j μ k => by
    ext r s
    simp only [der_m, hE, sum_apply, Derivation.smul_apply, hD, smul_eq_mul]
    by_cases hk : k = pos j
    · by_cases hs : Same r s
      · rw [if_pos hk, hP j μ r s hs]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg fun h => a.2.2 (by rw [← h.2.2]; exact hs), mul_zero]
      · rw [Fintype.sum_eq_single (μ, ⟨(r, s), hs⟩)]
        · simp [hk]
        · intro a ha
          rw [if_neg fun h => ha (Prod.ext h.1.symm (Subtype.ext h.2.2.symm)), mul_zero]
    · simp [hk]
  refine ⟨_, E, hE, fun j' j a => ?_, fun j μ r s => ?_⟩
  · rw [← der_m, h2 j a.1 (E j') (fun b => ?_) (h1 j' a.1 _ (h3 j' a.1))]
    rw [h3]; split_ifs
    exacts [hP _ _, hasVanishingDiagonalBlocks_zero]
  · rw [List.ofFn_eq_map, ← der_m, h1 j μ _ (h3 j μ)]
    simp [pp]

abbrev TupleLetter (n : ℕ) := Bool × Option (Full n) × Fin 8
def mem (ℓ : TupleLetter n → Γ) (s : Bool) (i : Option (Full n)) : Γ := (List.ofFn fun k => ℓ (s, i, k)).prod
def pos (j : Fin 4) : Fin 8 := ⟨2 * j + 1, by omega⟩

variable {𝒟 : Fields R} {x : ConeRepresentation n Γ R} {X : Set Γ} {ℓ : TupleLetter n → Γ} {D : TupleLetter n → Full n → Derivation ℤ R R} {e : Γ → R}
  (hD : IsDual 𝒟 x X ℓ D) (hN : ∀ w : List (TupleLetter n), Local 𝒟 x (X ∪ ℓ '' {a | a ∈ w}) (e (w.map ℓ).prod))
  (h4 : ∀ (w : Fin (8 + 8) ↪ TupleLetter n) (q : Fin 4 ↪ Fin (8 + 8)), (∀ j, Odd (q j).1) →
    ∀ c : Fin 4 → Full n, (∀ j, ¬ Same (c j).1 (c j).2) →
    D (w (q 0)) (c 0) (D (w (q 1)) (c 1) (D (w (q 2)) (c 2) (D (w (q 3)) (c 3)
      (e (List.ofFn fun i => ℓ (w i)).prod)))) = 0)
include hD hN h4

theorem fourth (w : Fin (8 + 8) ↪ TupleLetter n) (a : Fin 4 → TupleLetter n) (ha : Function.Injective a)
    (ho : ∀ j k, w k = a j → Odd k.1) (c : Fin 4 → Full n) (hc : ∀ j, ¬ Same (c j).1 (c j).2) :
    D (a 0) (c 0) (D (a 1) (c 1) (D (a 2) (c 2) (D (a 3) (c 3) (e ((List.ofFn w).map ℓ).prod)))) = 0 := by
  by_cases h : ∀ j, ∃ k, w k = a j
  · choose q hq using h
    simp only [← hq, List.map_ofFn]
    exact h4 w ⟨q, fun i j h => ha (by rw [← hq, h, hq])⟩ (fun j => ho j _ (hq j)) c hc
  obtain ⟨j, hj⟩ := not_forall.1 h
  rw [← List.mem_ofFn] at hj
  generalize List.ofFn w = w at hj
  have h1 : ∀ {s} a c, Local 𝒟 x (X ∪ ℓ '' {a | a ∈ w}) s → Local 𝒟 x (X ∪ ℓ '' {a | a ∈ w}) (D a c s) := by
    refine fun a c hs => hs.deriv (hD.mem a c) ?_
    rintro g (hg | ⟨b, -, rfl⟩) i k ξ - -
    · exact (congrArg ξ (hD.frame a c g hg (i, k))).trans ξ.map_zero
    · refine (congrArg ξ (hD.dual a c b (i, k))).trans ?_
      split_ifs <;> simp
  have h2 : ∀ {s} c, Local 𝒟 x (X ∪ ℓ '' {a | a ∈ w}) s → D (a j) c s = 0 := by
    refine fun c hs => hs _ (hD.mem _ c) ?_
    rintro g (hg | ⟨b, hb, rfl⟩) i k
    · exact hD.frame _ c g hg (i, k)
    · exact (hD.dual _ c b (i, k)).trans (if_neg fun h : b = a j ∧ _ => hj (h.1 ▸ hb))
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact h2 _ (h1 _ _ (h1 _ _ (h1 _ _ (hN w))))
  · rw [h2 _ (h1 _ _ (h1 _ _ (hN w)))]; simp
  · rw [h2 _ (h1 _ _ (hN w))]; simp
  · rw [h2 _ (hN w)]; simp

theorem kill (i j : Option (Full n)) :
    Kill (fun j (a : (Bool × Option (Full n)) × {c : Full n // ¬ Same c.1 c.2}) => D (a.1.1, a.1.2, pos j) a.2)
      [3, 2, 1, 0] (e (mem ℓ false i * mem ℓ true j)) := by
  intro a3 a2 a1 a0
  let w : Fin (8 + 8) → TupleLetter n := Fin.append (fun k => (false, i, k)) fun k => (true, j, k)
  have hw : Function.Injective w := Fin.append_injective_iff.2 (by simp [Function.Injective])
  have : mem ℓ false i * mem ℓ true j = ((List.ofFn w).map ℓ).prod := by
    rw [List.ofFn_fin_append, List.map_append, List.prod_append, List.map_ofFn, List.map_ofFn]; rfl
  rw [this]
  let a := ![a0, a1, a2, a3]
  refine fourth hD hN h4 ⟨w, hw⟩ (fun j => ((a j).1.1, (a j).1.2, pos j)) (fun r s h => ?_) (fun r k h => ?_)
    (fun j => (a j).2.1) fun j => (a j).2.2
  · have : 2 * r.1 + 1 = 2 * s.1 + 1 := congrArg (fun a : TupleLetter n => a.2.2.1) h
    omega
  · have : (w k).2.2.1 = 2 * r.1 + 1 := congrArg (fun a : TupleLetter n => a.2.2.1) h
    clear h
    rw [Nat.odd_iff]
    induction k using Fin.addCases with
    | left k => simp only [w, Fin.append_left] at this; rw [Fin.val_castAdd]; omega
    | right k => simp only [w, Fin.append_right] at this; rw [Fin.val_natAdd]; omega

theorem core [IsDomain R] [CharZero R] (hu : ∀ g, IsUnit (x g)) {m : ℕ} (hm : 2 ≤ m)
    (hloc : Effaced 𝒟 x (Set.range (mem ℓ false) ∪ Set.range (mem ℓ true)) (m + 2 * n)
      (pairing (full x) e (mem ℓ false) (mem ℓ true))) :
    pairing (full x) e (mem ℓ false) (mem ℓ true) = 0 := by
  obtain ⟨Y, E, hE, hY, hS⟩ := exists_fields pos (fun (μ : Bool × Option (Full n)) k => x (ℓ (μ.1, μ.2, k)))
    (fun _ _ => hu _) (fun μ k => D (μ.1, μ.2, k)) fun μ k c μ' k' i j =>
      (hD.dual _ c _ (i, j)).trans (if_congr (by simp [Prod.ext_iff, and_assoc]) rfl rfl)
  have hS' : ∀ j s i, Scales (E j) 1 1 (x (mem ℓ s i)) := fun j s i => by
    rw [mem, map_list_prod, List.map_ofFn]; exact hS j (s, i)
  have hr : ∀ j s i, E j (rel (full x) (mem ℓ s) i) = 2 * n * rel (full x) (mem ℓ s) i := fun j s i => by
    rw [← card_p]
    exact deriv_rel _ _ _ _ (fun i c => by simpa [full] using hS' j s i c.1 c.2) i
  refine eq_zero_of_kill (fun j a => D (a.1.1, a.1.2, pos j) a.2.1) Y E (fun j f => by rw [hE, sum_apply]; rfl) hY
    (2 * (m + 2 * n)) [3, 2, 1, 0] (4 * n) _ (fun j => ?_) (by simp; omega) ?_
  · rw [hloc (E j) (hE j ▸ sum_mem fun a _ => 𝒟.S.smul_mem _ (hD.mem _ _)) 1 1
      (by rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact hS' _ _ _)]
    push_cast; ring
  · exact sum_mem fun i _ => sum_mem fun j _ => AddSubmonoid.subset_closure
      ⟨_, _, fun k => by simp [hr]; ring, kill hD hN h4 i j, rfl⟩

end ArtinAllFields.EisensteinLadder.High
