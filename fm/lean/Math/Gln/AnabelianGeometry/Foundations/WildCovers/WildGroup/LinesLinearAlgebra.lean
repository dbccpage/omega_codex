import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Eigenspaces

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

theorem le_of_sum_eq_mul_of_le_card {s : Finset ℕ} {f : ℕ → ℕ} {d N a0 : ℕ}
    (hge : ∀ x ∈ s, d ≤ f x) (hsum : ∑ x ∈ s, f x = d * N) (hN : N ≤ s.card)
    (ha : a0 ∈ s) : f a0 ≤ d := by
  have h1 : f a0 + ∑ x ∈ s.erase a0, f x = ∑ x ∈ s, f x := Finset.add_sum_erase s f ha
  have h2 : (s.erase a0).card • d ≤ ∑ x ∈ s.erase a0, f x :=
    Finset.card_nsmul_le_sum (s.erase a0) f d (fun x hx => hge x (Finset.mem_of_mem_erase hx))
  rw [smul_eq_mul, Nat.mul_comm] at h2
  have h3 : (s.erase a0).card + 1 = s.card := Finset.card_erase_add_one ha
  have h4 : d * N ≤ d * s.card := Nat.mul_le_mul_left d hN
  rw [← h3, mul_add, mul_one] at h4
  omega

theorem totient_pow_le_card_filter_exact_dvd {q k n : ℕ} (hq : q.Prime) (hn : 1 ≤ n) :
    Nat.totient (q ^ n) ≤ ((Finset.range (q ^ (k + n))).filter
      (fun a => q ^ k ∣ a ∧ ¬ q ^ (k + 1) ∣ a)).card := by
  rw [Nat.totient_eq_card_coprime]
  have hinj : Function.Injective (fun b : ℕ => q ^ k * b) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos k) h
  rw [← Finset.card_image_of_injective _ hinj]
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at ha ⊢
  obtain ⟨b, ⟨hb, hcop⟩, rfl⟩ := ha
  have hqb : ¬ q ∣ b := by
    intro h
    have h5 : q ∣ Nat.gcd (q ^ n) b := Nat.dvd_gcd (dvd_pow_self q (by omega)) h
    rw [Nat.Coprime.gcd_eq_one hcop] at h5
    exact hq.one_lt.ne' (Nat.dvd_one.mp h5)
  refine ⟨?_, dvd_mul_right _ _, ?_⟩
  · rw [pow_add]
    exact mul_lt_mul_of_pos_left hb (pow_pos hq.pos k)
  · intro h
    rw [pow_succ] at h
    exact hqb ((mul_dvd_mul_iff_left (pow_pos hq.pos k).ne').1 h)

theorem mem_deckEigenspace_iff {p : ℕ} [Fact p.Prime] {g : ℕ}
    {Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {ζ : PadicAlgCl p} {a : ℕ}
    {v : Fin g × Bool → PadicAlgCl p} :
    v ∈ DeckEigenspace Dt ζ a ↔ PadicAlgClMatrix Dt *ᵥ v = ζ ^ a • v := by
  unfold DeckEigenspace
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]

theorem matrixScalarExt_mul {p : ℕ} [Fact p.Prime] {g : ℕ}
    (A B : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) :
    PadicAlgClMatrix (A * B) = PadicAlgClMatrix A * PadicAlgClMatrix B := by
  unfold PadicAlgClMatrix
  exact Matrix.map_mul

theorem mulVec_mem_deckEigenspace_of_commute {p : ℕ} [Fact p.Prime] {g : ℕ}
    {Dt M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {ζ : PadicAlgCl p} {a : ℕ}
    (hc : Dt * M = M * Dt) {v : Fin g × Bool → PadicAlgCl p} (hv : v ∈ DeckEigenspace Dt ζ a) :
    PadicAlgClMatrix M *ᵥ v ∈ DeckEigenspace Dt ζ a := by
  rw [mem_deckEigenspace_iff] at hv ⊢
  rw [Matrix.mulVec_mulVec, ← matrixScalarExt_mul, hc, matrixScalarExt_mul, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_smul]

theorem le_finrank_deckEigenspace {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    {ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {q m m0 : ℕ}
    {Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {ζ : PadicAlgCl p}
    {P : Subgroup (AbsGaloisGroup k)} {d : ℕ} {κ : Fin d → (P →* (PadicAlgCl p)ˣ)}
    (hred : DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ) {a : ℕ} (ha : a < q ^ m)
    (hh : ¬ q ^ (m - m0 + 1) ∣ a) :
    d ≤ Module.finrank (PadicAlgCl p) (DeckEigenspace Dt ζ a) := by
  obtain ⟨r, hs, -⟩ := hred a ha hh
  have hsurj : Function.Surjective (r.domRestrict (DeckEigenspace Dt ζ a)) := by
    intro y
    obtain ⟨v, hv, hrv⟩ := hs y
    exact ⟨⟨v, hv⟩, hrv⟩
  have h := LinearMap.finrank_range_add_finrank_ker (r.domRestrict (DeckEigenspace Dt ζ a))
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h
  omega

theorem finrank_deckEigenspace_eq {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    {ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {q m m0 : ℕ}
    {Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {ζ : PadicAlgCl p}
    {P : Subgroup (AbsGaloisGroup k)} {d : ℕ} {κ : Fin d → (P →* (PadicAlgCl p)ˣ)}
    (hq : q.Prime) (hm0 : 1 ≤ m0) (hm : m0 ≤ m) (hdim : DeckEigenspaceLevelDimension q m m0 d Dt ζ)
    (hred : DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ) {a : ℕ} (ha : a < q ^ m)
    (hh : ¬ q ^ (m - m0 + 1) ∣ a) :
    Module.finrank (PadicAlgCl p) (DeckEigenspace Dt ζ a) = d := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hh (dvd_zero _)
  have hv1 : q ^ padicValNat q a ∣ a := pow_padicValNat_dvd
  have hv2 : ¬ q ^ (padicValNat q a + 1) ∣ a := pow_succ_padicValNat_not_dvd ha0
  generalize padicValNat q a = v at hv1 hv2
  have hvle : v ≤ m - m0 := by
    by_contra hc
    exact hh ((pow_dvd_pow q (by omega)).trans hv1)
  have hsum := hdim (m - v) (by omega) (by omega)
  rw [show m - (m - v) = v by omega] at hsum
  have hN := totient_pow_le_card_filter_exact_dvd (k := v) (n := m - v) hq (by omega)
  rw [show v + (m - v) = m by omega] at hN
  refine le_antisymm ?_ (le_finrank_deckEigenspace hred ha hh)
  refine le_of_sum_eq_mul_of_le_card (f := fun a => Module.finrank (PadicAlgCl p) (DeckEigenspace Dt ζ a))
    ?_ hsum hN ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    refine le_finrank_deckEigenspace hred hx.1 ?_
    intro hd
    exact hx.2.2 ((pow_dvd_pow q (by omega)).trans hd)
  · simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨ha, hv1, hv2⟩

theorem exists_deckEigenspace_coordinates {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    {ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {q m m0 : ℕ}
    {Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {ζ : PadicAlgCl p}
    {P : Subgroup (AbsGaloisGroup k)} {d : ℕ} {κ : Fin d → (P →* (PadicAlgCl p)ˣ)}
    (hq : q.Prime) (hm0 : 1 ≤ m0) (hm : m0 ≤ m) (hcomm : ∀ γ, Dt * ρ γ = ρ γ * Dt)
    (hdim : DeckEigenspaceLevelDimension q m m0 d Dt ζ) (hred : DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ) {a : ℕ}
    (ha : a < q ^ m) (hh : ¬ q ^ (m - m0 + 1) ∣ a) :
    ∃ (r : (Fin g × Bool → PadicAlgCl p) →ₗ[PadicAlgCl p] (Fin d → PadicAlgCl p))
      (u : Fin d → (Fin g × Bool → PadicAlgCl p)),
      (∀ i, u i ∈ DeckEigenspace Dt ζ a) ∧ (∀ i, r (u i) = Pi.single i 1) ∧
      (∀ v ∈ DeckEigenspace Dt ζ a, r v = 0 → v = 0) ∧
      (∀ i (σ : P), PadicAlgClMatrix (ρ σ) *ᵥ u i =
        ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ a • u i) := by
  obtain ⟨r, hs, hr⟩ := hred a ha hh
  have hfr := finrank_deckEigenspace_eq hq hm0 hm hdim hred ha hh
  have hsurj : Function.Surjective (r.domRestrict (DeckEigenspace Dt ζ a)) := by
    intro y
    obtain ⟨v, hv, hrv⟩ := hs y
    exact ⟨⟨v, hv⟩, hrv⟩
  have hinj : Function.Injective (r.domRestrict (DeckEigenspace Dt ζ a)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfr, Module.finrank_fin_fun])).2 hsurj
  have hz : ∀ v ∈ DeckEigenspace Dt ζ a, r v = 0 → v = 0 := by
    intro v hv h0
    have h6 : (⟨v, hv⟩ : DeckEigenspace Dt ζ a) = 0 := by
      apply hinj
      rw [map_zero]
      exact h0
    exact congrArg Subtype.val h6
  choose u hu1 hu2 using fun i : Fin d => hs (Pi.single i 1)
  refine ⟨r, u, hu1, hu2, hz, ?_⟩
  intro i σ
  have hmem : PadicAlgClMatrix (ρ σ) *ᵥ u i - ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ a • u i ∈
      DeckEigenspace Dt ζ a :=
    Submodule.sub_mem _ (mulVec_mem_deckEigenspace_of_commute (hcomm σ) (hu1 i)) (Submodule.smul_mem _ _ (hu1 i))
  have h0 := hz _ hmem (by
    rw [map_sub, map_smul, hr σ (u i) (hu1 i), hu2 i]
    ext i'
    by_cases h : i' = i
    · subst h
      simp
    · simp [Pi.single_apply, h])
  exact sub_eq_zero.1 h0

theorem deck_eigenspace_lines : DeckEigenspaceLines := by
  intro p _ g k _ ρ q m m0 Dt ζ P d κ hq hm0 hm hDt hcomm hζ hdim hred
  classical
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have key : ∀ j : ZMod (q ^ m), W_high q m m0 j →
      ∃ (r : (Fin g × Bool → PadicAlgCl p) →ₗ[PadicAlgCl p] (Fin d → PadicAlgCl p))
        (u : Fin d → (Fin g × Bool → PadicAlgCl p)),
        (∀ i, u i ∈ DeckEigenspace Dt ζ j.val) ∧ (∀ i, r (u i) = Pi.single i 1) ∧
        (∀ v ∈ DeckEigenspace Dt ζ j.val, r v = 0 → v = 0) ∧
        (∀ i (σ : P), PadicAlgClMatrix (ρ σ) *ᵥ u i =
          ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val • u i) :=
    fun j hj => exists_deckEigenspace_coordinates hq hm0 hm hcomm hdim hred (ZMod.val_lt j) hj
  choose! R U hU1 hU2 hUz hUσ using key
  have hinjμ : Function.Injective
      (fun j : {j : ZMod (q ^ m) // W_high q m m0 j} => ζ ^ j.1.val) := by
    intro j1 j2 h
    exact Subtype.ext (ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
  have hind : iSupIndep (fun j : {j : ZMod (q ^ m) // W_high q m m0 j} => DeckEigenspace Dt ζ j.1.val) :=
    (Module.End.eigenspaces_iSupIndep (Matrix.toLin' (PadicAlgClMatrix Dt))).comp hinjμ
  have hli : LinearIndependent (PadicAlgCl p)
      (fun x : {j : ZMod (q ^ m) // W_high q m m0 j} × Fin d => U x.1.1 x.2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    obtain ⟨j, i⟩ := x
    have hX : ∀ j' : {j : ZMod (q ^ m) // W_high q m m0 j},
        (∑ i', c (j', i') • U j'.1 i') ∈ DeckEigenspace Dt ζ j'.1.val := fun j' =>
      Submodule.sum_mem _ (fun i' _ => Submodule.smul_mem _ _ (hU1 j'.1 j'.2 i'))
    have hsumX : ∑ j' : {j : ZMod (q ^ m) // W_high q m m0 j},
        ∑ i', c (j', i') • U j'.1 i' = 0 := by
      rw [← hc, Fintype.sum_prod_type]
    have hX0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hind Finset.univ
      (fun j' => ∑ i', c (j', i') • U j'.1 i') (fun j' _ => hX j') hsumX j (Finset.mem_univ _)
    have hr := congrArg (R j.1) hX0
    simp only [map_zero, map_sum, map_smul, hU2 j.1 j.2] at hr
    have h7 := congrFun hr i
    simpa [Finset.sum_apply, Pi.single_apply] using h7
  have hunit : LinearIndependent (PadicAlgCl p)
      (fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => U x.1.1 x.2) := by
    have h8 := hli.comp (fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d =>
      ((⟨x.1.1, W_high_of_unit hq (by omega) hm x.1.2⟩ : {j // W_high q m m0 j}), x.2))
      (by
        rintro ⟨⟨a1, _⟩, i1⟩ ⟨⟨a2, _⟩, i2⟩ h
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    exact h8
  refine ⟨U, fun j i hj => mem_deckEigenspace_iff.1 (hU1 j hj i), fun j i hj σ => hUσ j hj i σ, hli, hunit, ?_⟩
  intro j hj v hv
  have hvm : v ∈ DeckEigenspace Dt ζ j.val := mem_deckEigenspace_iff.2 hv
  have hdiff : v - ∑ i, R j v i • U j i ∈ DeckEigenspace Dt ζ j.val :=
    Submodule.sub_mem _ hvm (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hU1 j hj i))
  have h0 := hUz j hj _ hdiff (by
    rw [map_sub, map_sum]
    simp only [map_smul, hU2 j hj]
    ext i'
    simp [Finset.sum_apply, Pi.single_apply])
  rw [sub_eq_zero.1 h0]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Y
end PadicSections
