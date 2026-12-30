import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.FaithfulAction

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {N : ℕ}

abbrev TowerPointValue (X : Tow Φ K N) (m : Fin (g + g) → ℤ) (i : Φ.ι) : X.S := ⟨_, X.fibreDerivative_mem m i 0⟩
abbrev FixesPointValues (X : Tow Φ K N) (m : Fin (g + g) → ℤ) (σ : X.G) : Prop :=
  ∀ j, σ.1 (TowerPointValue X m j) = TowerPointValue X m j

theorem tower_rootOfUnity_pow_apply_const (X : Tow Φ K N) (e : ℕ) (τ τ' : Φ.T) :
    ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e).1 τ = ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e).1 τ' := by
  simp only [SubmonoidClass.coe_pow, Pi.pow_apply]

theorem ncard_rootOfUnity_pow_roots_le (X : Tow Φ K N) (hT : Φ.T.Nonempty) {k : ℕ} (hk : k ≠ 0) (c : X.S) (s : Set X.S)
    (hs : ∀ w ∈ s, (∃ e : ℕ, w = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e) ∧ w ^ k = c) : s.ncard ≤ k := by
  obtain ⟨τ, hτ⟩ := hT
  let φ : X.S →+* ℂ := (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨τ, hτ⟩).comp X.S.subtype
  calc s.ncard ≤ ((Polynomial.nthRoots k (φ c)).toFinset : Set ℂ).ncard := by
        refine Set.ncard_le_ncard_of_injOn φ ?_ ?_ (Finset.finite_toSet _)
        · intro w hw
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hk)]
          rw [← map_pow, (hs w hw).2]
        · intro w hw w' hw' h
          obtain ⟨e, rfl⟩ := (hs w hw).1
          obtain ⟨e', rfl⟩ := (hs w' hw').1
          apply Subtype.ext; funext τ'
          rw [tower_rootOfUnity_pow_apply_const X e τ' ⟨τ, hτ⟩, tower_rootOfUnity_pow_apply_const X e' τ' ⟨τ, hτ⟩]
          exact h
    _ ≤ k := by
        rw [Set.ncard_coe_finset]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

theorem rootOfUnity_pow_eq_one_of_towerPointValue (X : Tow Φ K N) (hT : Φ.T.Nonempty) (m : Fin (g + g) → ℤ) (e : ℕ)
    (h : ∀ j, TowerPointValue X m j = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e * TowerPointValue X m j) : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e = 1 := by
  obtain ⟨τ, hτ⟩ := hT
  let φ : X.S →+* ℂ := (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨τ, hτ⟩).comp X.S.subtype
  obtain ⟨j, hj⟩ := ((X.sep ℂ φ).2.2 m).1
  have h1 : φ ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e) = 1 := by
    have h2 := congrArg φ (h j)
    rw [map_mul] at h2
    exact mul_right_cancel₀ hj (h2.symm.trans (one_mul _).symm)
  apply Subtype.ext; funext τ'
  rw [tower_rootOfUnity_pow_apply_const X e τ' ⟨τ, hτ⟩]
  simp only [OneMemClass.coe_one, Pi.one_apply]
  exact h1

theorem exists_aut_towerPointValue_eq_rootOfUnity_mul (X : Tow Φ K N) (hT : Φ.T.Nonempty) (hR : RelAll Φ K) (hN : N ≠ 0) (u : Fin (g + g) → ℤ)
    (ρ : X.G) (hρ : FixesPointValues X (fun s => (l : ℤ) * u s) ρ)
    (hr : X.r ρ *ᵥ (fun s => (u s : ZMod N)) = fun s => (u s : ZMod N)) (i : Φ.ι) :
    ∃ c : X.S, ((∃ e : ℕ, c = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e) ∧ c ^ (l ^ 2) = 1) ∧
      ρ.1 (TowerPointValue X u i) = c * TowerPointValue X u i := by
  let ku : ℕ → Fin (g + g) → ℤ := fun k s => (k : ℤ) * u s
  have hk : ∀ k : ℕ, (fun s => (ku k s : ZMod N)) = X.r ρ *ᵥ (fun s => (ku k s : ZMod N)) := by
    intro k
    have h3 : (fun s => (ku k s : ZMod N)) = (k : ZMod N) • (fun s => (u s : ZMod N)) := by
      funext s; simp [ku]
    rw [h3, Matrix.mulVec_smul, hr]
  have hfix0 : ∀ j, ρ.1 (TowerPointValue X (ku 0) j) = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ 0 * TowerPointValue X (ku 0) j := by
    intro j
    rw [pow_zero, one_mul]
    obtain ⟨c, hc, hrel⟩ := hR
    have h0 : ku 0 = 0 := by funext s; simp [ku]
    have hmem : (TowerPointValue X (ku 0) j).1 ∈ RegK Φ K := by
      rw [h0]
      show dz Φ N 0 j 0 ∈ RegK Φ K
      rw [(hrel N hN).zero.1 j]
      exact hc.1 j
    exact (X.fixed _).2 hmem ρ.1 ρ.2
  have hex : ∀ k : ℕ, ∃ e : ℕ, (k = 0 → e = 0) ∧
      ∀ j, ρ.1 (TowerPointValue X (ku k) j) = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e * TowerPointValue X (ku k) j := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨0, fun _ => rfl, hfix0⟩
    · obtain ⟨e, he⟩ := X.law ρ (ku k) (ku k) (hk k)
      exact ⟨e, fun h => absurd h hk0.ne', fun j => he j 0⟩
  choose e he0 he using hex
  have tr : ∀ v w : Fin (g + g) → ℤ, v = w → ∀ c : X.S, (∀ j, ρ.1 (TowerPointValue X w j) = c * TowerPointValue X w j) →
      ∀ j, ρ.1 (TowerPointValue X v j) = c * TowerPointValue X v j := by
    rintro v w rfl c h; exact h
  have hadd : ∀ k : ℕ, ku (k + 1) + ku 1 = ku (k + 1 + 1) := by
    intro k; funext s; simp only [ku, Pi.add_apply]; push_cast; ring
  have hsub : ∀ k : ℕ, ku (k + 1) - ku 1 = ku k := by
    intro k; funext s; simp only [ku, Pi.sub_apply]; push_cast; ring
  let U : X.Sˣ := Units.ofPowEqOne _ N (X.zeta_pow₂ hN) hN
  have hU : (U : X.S) = ⟨_, X.rootOfUnity_mem₃⟩ := by simp [U]
  have hz : ∀ a b : ℕ, (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ a = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ b ↔
      (a : ZMod (orderOf U)) = b := by
    intro a b
    rw [ZMod.natCast_eq_natCast_iff, ← pow_eq_pow_iff_modEq, Units.ext_iff, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, hU]
  have hrec : ∀ k : ℕ, ((e (k + 1 + 1) : ℕ) : ZMod (orderOf U)) + e k = 2 * e (k + 1) + 2 * e 1 := by
    intro k
    have h4 := X.phase hT hR hN ρ (ku (k + 1)) (ku 1) (e (k + 1 + 1)) (e k) (e (k + 1)) (e 1)
      (tr _ _ (hadd k) _ (he (k + 1 + 1))) (tr _ _ (hsub k) _ (he k)) (he (k + 1)) (he 1)
    have h5 := (hz _ _).1 h4
    push_cast at h5
    exact h5
  have hsq : ∀ k : ℕ, ((e k : ℕ) : ZMod (orderOf U)) = (k : ZMod (orderOf U)) ^ 2 * e 1 ∧
      ((e (k + 1) : ℕ) : ZMod (orderOf U)) = ((k : ZMod (orderOf U)) + 1) ^ 2 * e 1 := by
    intro k
    induction k with
    | zero => simp [he0 0 rfl]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      push_cast
      constructor
      · linear_combination h2
      · linear_combination hrec k + 2 * h2 - h1
  have hl1 : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e l = 1 :=
    rootOfUnity_pow_eq_one_of_towerPointValue X hT (ku l) (e l) fun j => (hρ j).symm.trans (he l j)
  refine ⟨(⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e 1, ⟨⟨e 1, rfl⟩, ?_⟩, ?_⟩
  · rw [← pow_mul, ← hl1, hz]
    rw [(hsq l).1]
    push_cast
    ring
  · exact tr u (ku 1) (by funext s; simp [ku]) _ (he 1) i

theorem ncard_towerPointValue_orbit_le (X : Tow Φ K N) (hT : Φ.T.Nonempty) (hR : RelAll Φ K) (hN : N ≠ 0) (hl : l ≠ 0)
    (u : Fin (g + g) → ℤ) (i : Φ.ι) (t : Set X.S)
    (ht : ∀ w ∈ t, ∃ σ : X.G, FixesPointValues X (fun s => (l : ℤ) * u s) σ ∧ w = σ.1 (TowerPointValue X u i)) :
    t.ncard ≤ l ^ (g + g) * l ^ 2 := by
  haveI : NeZero N := ⟨hN⟩
  set ub : Fin (g + g) → ZMod N := fun s => (u s : ZMod N) with hub
  set V : Set (Fin (g + g) → ZMod N) :=
    {v | ∃ σ : X.G, FixesPointValues X (fun s => (l : ℤ) * u s) σ ∧ v = X.r σ *ᵥ ub} with hV
  set C : Set X.S := {c | (∃ e : ℕ, c = (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ e) ∧ c ^ (l ^ 2) = 1} with hC
  have hs0 : ∀ v ∈ V, ∃ σ : X.G, FixesPointValues X (fun s => (l : ℤ) * u s) σ ∧ v = X.r σ *ᵥ ub := fun v hv => hv
  choose! s0 hs0P hs0r using hs0
  have hPr : ∀ σ : X.G, FixesPointValues X (fun s => (l : ℤ) * u s) σ → (l : ZMod N) • (X.r σ *ᵥ ub - ub) = 0 := by
    intro σ hσ
    have h1 : X.r σ *ᵥ ((l : ZMod N) • ub) = (l : ZMod N) • ub := by
      rw [show (l : ZMod N) • ub = fun s => (((l : ℤ) * u s : ℤ) : ZMod N) by funext s; simp [hub]]
      exact X.fix_r hT σ _ hσ
    rw [Matrix.mulVec_smul] at h1
    rw [smul_sub, h1, sub_self]
  have hVf : V.Finite := Set.toFinite _
  have hCf : C.Finite := (Set.finite_range fun e : Fin N => (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ (e : ℕ)).subset (by
    rintro c ⟨⟨e, rfl⟩, -⟩
    refine ⟨⟨e % N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩, ?_⟩
    show (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ (e % N) = _
    conv_rhs => rw [← Nat.mod_add_div e N, pow_add, pow_mul, X.zeta_pow₂ hN, one_pow, mul_one])
  have hcard : (Finset.univ.filter (fun x : ZMod N => l • x = 0)).card ≤ l :=
    (Finset.card_le_card fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact hx).trans
      (IsAddCyclic.card_nsmul_eq_zero_le (Nat.pos_of_ne_zero hl))
  have hVc : V.ncard ≤ l ^ (g + g) := by
    calc V.ncard ≤ (↑(Fintype.piFinset fun _ : Fin (g + g) => Finset.univ.filter (fun x : ZMod N => l • x = 0)) :
          Set (Fin (g + g) → ZMod N)).ncard := by
          refine Set.ncard_le_ncard_of_injOn (fun v => v - ub) ?_ ?_ (Finset.finite_toSet _)
          · rintro v ⟨σ, hσ, rfl⟩
            simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            intro s
            have h2 := congrFun (hPr σ hσ) s
            simpa [nsmul_eq_mul] using h2
          · intro v _ v' _ h; exact sub_left_injective h
      _ = ∏ _s : Fin (g + g), (Finset.univ.filter (fun x : ZMod N => l • x = 0)).card := by
          rw [Set.ncard_coe_finset, Fintype.card_piFinset]
      _ ≤ l ^ (g + g) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact Nat.pow_le_pow_left hcard _
  have hCc : C.ncard ≤ l ^ 2 := ncard_rootOfUnity_pow_roots_le X hT (pow_ne_zero 2 hl) 1 C fun w hw => hw
  have hinc : t ⊆ (fun p : (Fin (g + g) → ZMod N) × X.S => (s0 p.1).1 (p.2 * TowerPointValue X u i)) '' (V ×ˢ C) := by
    intro w hw
    obtain ⟨σ, hσ, rfl⟩ := ht w hw
    have hv : X.r σ *ᵥ ub ∈ V := ⟨σ, hσ, rfl⟩
    obtain ⟨σ₀, h0P, h0r, hσ0⟩ : ∃ σ₀, FixesPointValues X (fun s => (l : ℤ) * u s) σ₀ ∧ X.r σ *ᵥ ub = X.r σ₀ *ᵥ ub ∧
        s0 (X.r σ *ᵥ ub) = σ₀ := ⟨_, hs0P _ hv, hs0r _ hv, rfl⟩
    have hρP : FixesPointValues X (fun s => (l : ℤ) * u s) (σ₀⁻¹ * σ) := by
      intro j
      show σ₀.1.symm (σ.1 (TowerPointValue X _ j)) = _
      rw [hσ j]
      exact (RingEquiv.symm_apply_eq _).2 (h0P j).symm
    have hρr : X.r (σ₀⁻¹ * σ) *ᵥ ub = ub := by
      rw [map_mul, ← Matrix.mulVec_mulVec, h0r, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one,
        Matrix.one_mulVec]
    obtain ⟨c, hc, hρc⟩ := exists_aut_towerPointValue_eq_rootOfUnity_mul X hT hR hN u (σ₀⁻¹ * σ) hρP hρr i
    refine ⟨(X.r σ *ᵥ ub, c), ⟨hv, hc⟩, ?_⟩
    show (s0 (X.r σ *ᵥ ub)).1 (c * TowerPointValue X u i) = σ.1 (TowerPointValue X u i)
    rw [hσ0, ← hρc]
    show (σ₀ * (σ₀⁻¹ * σ)).1 (TowerPointValue X u i) = _
    rw [mul_inv_cancel_left]
  calc t.ncard ≤ _ := Set.ncard_le_ncard hinc ((hVf.prod hCf).image _)
    _ ≤ (V ×ˢ C).ncard := Set.ncard_image_le (hVf.prod hCf)
    _ = V.ncard * C.ncard := Set.ncard_prod
    _ ≤ _ := Nat.mul_le_mul hVc hCc

theorem orbBound (hT : Φ.T.Nonempty) (hR : RelAll Φ K) (hl : l ≠ 0) : ∃ κ : ℕ, ∀ N ≠ 0, ∀ (X : Tow Φ K N) (a : ℕ),
    Set.ncard {w : TowerFrameIndex Φ → X.S | ∃ σ : X.G, X.Fix (l * a) σ ∧ w = fun x => σ.1 (X.W a x)} ≤ κ := by
  refine ⟨(l ^ (g + g) * l ^ 2) ^ Fintype.card (TowerFrameIndex Φ), fun N hN X a => ?_⟩
  classical
  let A : TowerFrameIndex Φ → Set X.S := fun x => {w | ∃ σ : X.G, X.Fix (l * a) σ ∧ w = σ.1 (X.W a x)}
  have hAf : ∀ x, (A x).Finite := fun x =>
    (Set.finite_range fun σ : X.G => σ.1 (X.W a x)).subset (by rintro w ⟨σ, -, rfl⟩; exact ⟨σ, rfl⟩)
  have hlB : l ≤ l ^ (g + g) * l ^ 2 :=
    calc l ≤ l ^ 2 := by rw [sq]; exact Nat.le_mul_self l
      _ ≤ l ^ (g + g) * l ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (Nat.pos_of_ne_zero hl) _)
  have hA : ∀ x, (A x).ncard ≤ l ^ (g + g) * l ^ 2 := by
    rintro (_ | ⟨m, i⟩)
    · refine le_trans (ncard_rootOfUnity_pow_roots_le X hT hl ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ (l * a)) (A none) ?_) hlB
      rintro w ⟨σ, hσ, rfl⟩
      refine ⟨⟨(X.χ σ).val * a, ?_⟩, ?_⟩
      · show σ.1 ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ a) = _
        rw [map_pow, X.character_rootOfUnity, ← pow_mul]
      · show σ.1 ((⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ a) ^ l = _
        rw [← map_pow, ← pow_mul, mul_comm]
        exact hσ none
    · refine ncard_towerPointValue_orbit_le X hT hR hN hl (fun s => (a : ℤ) * ((m s : ℕ) : ℤ)) i (A (some (m, i))) ?_
      rintro w ⟨σ, hσ, rfl⟩
      refine ⟨σ, ?_, rfl⟩
      intro j
      show σ.1 (TowerPointValue X (fun s => (l : ℤ) * ((a : ℤ) * ((m s : ℕ) : ℤ))) j) =
        TowerPointValue X (fun s => (l : ℤ) * ((a : ℤ) * ((m s : ℕ) : ℤ))) j
      have hv : (fun s => (l : ℤ) * ((a : ℤ) * ((m s : ℕ) : ℤ))) = fun s => ((l * a : ℕ) : ℤ) * ((m s : ℕ) : ℤ) := by
        funext s; push_cast; ring
      rw [hv]
      exact hσ (some (m, j))
  calc _ ≤ (↑(Fintype.piFinset fun x => (hAf x).toFinset) : Set (TowerFrameIndex Φ → X.S)).ncard := by
        refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
        rintro w ⟨σ, hσ, rfl⟩
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Set.Finite.mem_toFinset]
        intro x
        exact ⟨σ, hσ, rfl⟩
    _ = ∏ x, (A x).ncard := by
        rw [Set.ncard_coe_finset, Fintype.card_piFinset]
        exact Finset.prod_congr rfl fun x _ => (Set.ncard_eq_toFinset_card _ (hAf x)).symm
    _ ≤ (l ^ (g + g) * l ^ 2) ^ (Finset.univ : Finset (TowerFrameIndex Φ)).card :=
        Finset.prod_le_pow_card _ _ _ fun x _ => hA x
    _ = _ := by rw [Finset.card_univ]

end MumfordTateTateForms.LG
