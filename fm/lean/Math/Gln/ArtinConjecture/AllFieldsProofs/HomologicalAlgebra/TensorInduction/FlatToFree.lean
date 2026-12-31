import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.BarResolutionPurity
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.EilenbergSwindle

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.HomologyBoundFreeResolution

open Finsupp

variable {Δ : Type} [Group Δ]

section Glue

variable (b : ℕ) (W : Type)

abbrev Base (Δ : Type) (b : ℕ) (W : Type) (i : ℕ) : Type :=
  {_y : Fin i → Δ // i ≤ b} ⊕ {_w : W // i = b ∨ i = b + 1}

noncomputable def inL (i : ℕ) :
    (((Fin i → Δ) × Δ) →₀ ℤ) →ₗ[ℤ] ((Base Δ b W i × Δ) →₀ ℤ) :=
  lift fun y => if h : i ≤ b then single (Sum.inl ⟨y, h⟩, 1) 1 else 0

noncomputable def inR (i : ℕ) : ((W × Δ) →₀ ℤ) →ₗ[ℤ] ((Base Δ b W i × Δ) →₀ ℤ) :=
  lift fun w => if h : i = b ∨ i = b + 1 then single (Sum.inr ⟨w, h⟩, 1) 1 else 0

noncomputable def prL (i : ℕ) :
    ((Base Δ b W i × Δ) →₀ ℤ) →ₗ[ℤ] (((Fin i → Δ) × Δ) →₀ ℤ) :=
  lift (Sum.elim (fun y => single (y.1, 1) 1) 0)

noncomputable def prR (i : ℕ) : ((Base Δ b W i × Δ) →₀ ℤ) →ₗ[ℤ] ((W × Δ) →₀ ℤ) :=
  lift (Sum.elim 0 (fun w => single (w.1, 1) 1))

theorem inL_add_inR (i : ℕ) (m : (Base Δ b W i × Δ) →₀ ℤ) :
    inL b W i (prL b W i m) + inR b W i (prR b W i m) = m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy]
    simp only [map_add]
    abel
  | single p c =>
    obtain ⟨y | w, h⟩ := p
    · simp [inL, inR, prL, prR, dif_pos y.2]
    · simp [inL, inR, prL, prR, dif_pos w.2]

theorem prL_inL (i : ℕ) (hi : i ≤ b) (c : ((Fin i → Δ) × Δ) →₀ ℤ) :
    prL b W i (inL b W i c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c => obtain ⟨y, h⟩ := p; simp [inL, prL, hi]

theorem prR_inR (i : ℕ) (hi : i = b ∨ i = b + 1) (c : (W × Δ) →₀ ℤ) :
    prR b W i (inR b W i c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c => obtain ⟨y, h⟩ := p; simp [inR, prR, hi]

theorem prL_inR (i : ℕ) (c : (W × Δ) →₀ ℤ) : prL (Δ := Δ) b W i (inR b W i c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c => obtain ⟨y, h⟩ := p; simp only [inR, lift_single]; split_ifs <;> simp [prL]

theorem prR_inL (i : ℕ) (c : ((Fin i → Δ) × Δ) →₀ ℤ) : prR b W i (inL b W i c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c => obtain ⟨y, h⟩ := p; simp only [inL, lift_single]; split_ifs <;> simp [prR]

theorem prL_eq_zero (i : ℕ) (hi : b < i) (m : (Base Δ b W i × Δ) →₀ ℤ) : prL b W i m = 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c =>
    obtain ⟨y | w, h⟩ := p
    · exact absurd y.2 (by omega)
    · simp [prL]

theorem prR_eq_zero (i : ℕ) (hi : i < b) (m : (Base Δ b W i × Δ) →₀ ℤ) : prR b W i m = 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c =>
    obtain ⟨y | w, h⟩ := p
    · simp [prR]
    · exact absurd w.2 (by omega)

theorem isEmpty_base (i : ℕ) (hi : b + 1 < i) : IsEmpty (Base Δ b W i × Δ) :=
  ⟨fun p => match p.1 with
    | .inl y => absurd y.2 (by omega)
    | .inr w => absurd w.2 (by omega)⟩

end Glue

theorem hasStabResolution_of {b : ℕ} {W : Type}
    (A : ((W × Δ) →₀ ℤ) →ₗ[ℤ] (((Fin b → Δ) × Δ) →₀ ℤ))
    (B : ((W × Δ) →₀ ℤ) →ₗ[ℤ] ((W × Δ) →₀ ℤ)) (hA : Eqv A) (hB : Eqv B)
    (hAK : ∀ w, A w ∈ LinearMap.range (dC b))
    (hsurj : ∀ k ∈ LinearMap.range (dC b), ∀ v, ∃ w, A w = k ∧ B w = v)
    (hinj : ∀ w, A w = 0 → B w = 0 → w = 0) :
    ArtinAllFieldsProofs.Dim.HasStabResolution Δ (b + 1) (fun H => H = ⊥) := by
  let d : ∀ i, ((Base Δ b W (i + 1) × Δ) →₀ ℤ) →ₗ[ℤ] ((Base Δ b W i × Δ) →₀ ℤ) := fun i =>
    inL b W i ∘ₗ dC i ∘ₗ prL b W (i + 1) +
      if h : b = i then (inL b W i ∘ₗ (h ▸ A) + inR b W i ∘ₗ B) ∘ₗ prR b W (i + 1) else 0
  have d_top : ∀ m, d b m = inL b W b (A (prR b W (b + 1) m)) +
      inR b W b (B (prR b W (b + 1) m)) := by
    intro m
    simp [d, prL_eq_zero b W (b + 1) (Nat.lt_succ_self b) m]
  have d_low : ∀ i, i ≠ b → ∀ m, d i m = inL b W i (dC i (prL b W (i + 1) m)) := by
    intro i hi m
    simp [d, Ne.symm hi]
  have hr : ∀ i, i ≤ b →
      LinearMap.range (d i) = (LinearMap.range (dC i)).comap (prL b W i) := by
    intro i hi
    ext m
    rw [Submodule.mem_comap]
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · constructor
      · rintro ⟨u, rfl⟩
        rw [d_low i hlt.ne, prL_inL b W i hi]
        exact ⟨_, rfl⟩
      · rintro ⟨u, hu⟩
        refine ⟨inL b W (i + 1) u, ?_⟩
        rw [d_low i hlt.ne, prL_inL b W (i + 1) hlt, hu]
        simpa [prR_eq_zero b W i hlt m] using inL_add_inR b W i m
    · constructor
      · rintro ⟨u, rfl⟩
        rw [d_top, map_add, prL_inL i W i le_rfl, prL_inR, add_zero]
        exact hAK _
      · intro hm
        obtain ⟨w, ha, hb⟩ := hsurj _ hm (prR i W i m)
        refine ⟨inR i W (i + 1) w, ?_⟩
        rw [d_top, prR_inR i W (i + 1) (Or.inr rfl), ha, hb, inL_add_inR]
  have hkl : ∀ i, i < b →
      LinearMap.ker (d i) = (LinearMap.ker (dC i)).comap (prL b W (i + 1)) := by
    intro i hi
    ext m
    simp only [LinearMap.mem_ker, Submodule.mem_comap, d_low i hi.ne]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    have := congrArg (prL b W i) h
    rwa [prL_inL b W i hi.le, map_zero] at this
  refine ⟨fun i => Base Δ b W i × Δ, fun i => perm _, fun i x => stabOf_perm x,
    fun i hi => isEmpty_base b W i hi, d, eps ∘ₗ prL b W 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i g c
    have : Eqv (d i) := by
      refine (((eqv_lift _).comp (equivariant_barDifferential i)).comp (eqv_lift _)).add ?_
      split_ifs with h
      · subst h
        exact (eqv_lift _).comp ((hA.comp (eqv_lift _)).add (hB.comp (eqv_lift _)))
      · exact eqv_zero
    exact this g c
  · intro g c
    simp only [LinearMap.comp_apply]
    rw [← eps_act g (prL b W 0 c)]
    exact congrArg eps (eqv_lift _ g c)
  · intro n
    obtain ⟨c, hc⟩ := eps_surjective (Δ := Δ) n
    exact ⟨inL b W 0 c, by simp [prL_inL b W 0 (Nat.zero_le b), hc]⟩
  · rw [hr 0 (Nat.zero_le b), range_barDifferential_zero, LinearMap.ker_comp]
  · intro i
    rcases lt_trichotomy i b with hi | rfl | hi
    · rw [hr (i + 1) hi, hkl i hi, range_barDifferential_succ]
    · have := isEmpty_base (Δ := Δ) i W (i + 2) (by omega)
      have h0 : LinearMap.range (d (i + 1)) = ⊥ := by
        rw [LinearMap.range_eq_bot]
        exact LinearMap.ext fun u => by rw [Subsingleton.elim u 0]; simp
      rw [h0, eq_comm, LinearMap.ker_eq_bot']
      intro m hm
      rw [d_top] at hm
      have ha := congrArg (prL i W i) hm
      have hb := congrArg (prR i W i) hm
      rw [map_add, map_zero, prL_inL i W i le_rfl, prL_inR, add_zero] at ha
      rw [map_add, map_zero, prR_inL, prR_inR i W i (Or.inl rfl), zero_add] at hb
      have h1 := inL_add_inR i W (i + 1) m
      rw [prL_eq_zero i W (i + 1) (Nat.lt_succ_self i) m, hinj _ ha hb] at h1
      simpa using h1.symm
    · have := isEmpty_base (Δ := Δ) b W (i + 1) (by omega)
      ext m
      simp [Subsingleton.elim m 0]

end ArtinAllFieldsLemmas.HomologyBoundFreeResolution

theorem ArtinAllFieldsProofs.Dim.flatToFree_holds : ArtinAllFieldsProofs.Dim.FlatToFree := by
  unfold ArtinAllFieldsProofs.Dim.FlatToFree
  intro Δ _ _ b hb
  open ArtinAllFieldsLemmas.HomologyBoundFreeResolution in
    have hinv : ∀ g : Δ, ∀ m ∈ LinearMap.range (dC (Δ := Δ) b),
        act g m ∈ LinearMap.range (dC b) := by
      rintro g _ ⟨u, rfl⟩
      exact ⟨act g u, equivariant_barDifferential b g u⟩
    obtain ⟨p, s, hp, hpK, hps, hs⟩ :=
      exists_split (LinearMap.range (dC b)) hinv fun k hk => exists_fix hb k hk
    obtain ⟨A, B, hA, hB, hAK, hsurj, hinj⟩ := exists_swindle _ hinv p s hp hpK hps hs
    exact hasStabResolution_of A B hA hB hAK hsurj hinj
