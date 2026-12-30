import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Vanishing
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


open Polynomial

theorem poly_step {𝔒 : Type} [CommRing 𝔒] (Q R : 𝔒[X]) (hR : IsUnit (R.coeff 0)) :
    ∃ t : 𝔒[X], ∀ m : ℕ, ∃ g : 𝔒[X], Q = Polynomial.X ^ m * (t ^ m * Q) + Q * R * g := by
  obtain ⟨u, hu⟩ := hR
  refine ⟨-(C (u⁻¹ : 𝔒ˣ).1 * R.divX), ?_⟩
  set t : 𝔒[X] := -(C (u⁻¹ : 𝔒ˣ).1 * R.divX) with htdef
  have base : Q = Polynomial.X * (t * Q) + Q * R * C (u⁻¹ : 𝔒ˣ).1 := by
    have hRd : R = Polynomial.X * R.divX + C (R.coeff 0) := (X_mul_divX_add R).symm
    have hu' : (u⁻¹ : 𝔒ˣ).1 * R.coeff 0 = 1 := by rw [← hu]; simp
    have : Q * R * C (u⁻¹ : 𝔒ˣ).1 = Q * (Polynomial.X * R.divX) * C (u⁻¹ : 𝔒ˣ).1 + Q := by
      conv_lhs => rw [hRd]
      rw [mul_add, add_mul, mul_assoc Q (C _), ← C_mul, mul_comm (R.coeff 0), hu', C_1, mul_one]
    rw [this, htdef]; ring
  intro m
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨g, e⟩ := ih
    refine ⟨g + Polynomial.X ^ m * t ^ m * C (u⁻¹ : 𝔒ˣ).1, ?_⟩
    linear_combination e + (Polynomial.X ^ m * t ^ m) * base

theorem homologyMap_pow_hom {A : Type} [CommRing A] {Y : ArtinAllFields.OperatorCalculus.Cx A} (f : End Y) (k : ℤ) (N : ℕ) :
    (homologyMap (f ^ N : End Y) k).hom = (homologyMap f k).hom ^ N := by
  induction N with
  | zero => simp only [pow_zero, End.one_def, homologyMap_id, ModuleCat.hom_id]; rfl
  | succ N ih =>
    rw [pow_succ, End.mul_def, homologyMap_comp, ModuleCat.hom_comp, ih, pow_succ, Module.End.mul_eq_comp]

theorem functor_map_pow {A A' : Type} [CommRing A] [CommRing A'] (G : ArtinAllFields.OperatorCalculus.Cx A ⥤ ArtinAllFields.OperatorCalculus.Cx A') {Y : ArtinAllFields.OperatorCalculus.Cx A} (f : End Y) (N : ℕ) :
    G.map (f ^ N : End Y) = ((show End (G.obj Y) from G.map f) ^ N : End (G.obj Y)) := by
  induction N with
  | zero => simp only [pow_zero, End.one_def, G.map_id]
  | succ N ih => rw [pow_succ, End.mul_def, G.map_comp, ih, pow_succ, End.mul_def]

theorem finish {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {L : Type} [Field L] [Algebra 𝔒 L] [IsFractionRing 𝔒 L] {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] {c ϖ : 𝔒} (hc : c ≠ 0) (irr : Irreducible ϖ) {C : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} (flat : ∀ i, Module.Flat (DiscRing₂ 𝔒) (C.X i))
    (perf : Perf c ((ArtinAllFields.OperatorCalculus.tens MvPowerSeries.constantCoeff).cx.obj C)) (op : 𝔄 →ₐ[DiscRing₂ 𝔒] End C) (z w : 𝔄) (Q R : Polynomial 𝔒) (hR : IsUnit (R.coeff 0)) (k : ℤ)
    (ε : 𝔒) (hε : ε ≠ 0)
    (rel : ∀ j, ∀ v ∈ cyc C (J ϖ j) k,
      (MvPowerSeries.C ε : DiscRing₂ 𝔒) • ((Polynomial.aeval (op z) ((Q * R).map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) : End C).f k).hom v ∈ boundary₂ C (J ϖ j) k)
    (PU : Polynomial (DiscRing₂ 𝔒)) (n : ℕ) (c₁ : 𝔒) (hc₁ : c₁ ≠ 0) (hPU : PU.map MvPowerSeries.constantCoeff = Polynomial.C c₁ * Polynomial.X ^ n)
    (chase : ∀ j, ∀ a : ℕ → 𝔄, ∀ v ∈ cyc C (J ϖ j) k, ∃ n₁ n₂ n₃ n₄ : ℕ,
      let u := Polynomial.aeval (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) * w) PU
      let T : ℕ → 𝔄 := fun m => z ^ m * w * (u * u)
      ((op (T n₄ * a n₃ * T n₃ * a n₂ * T n₂ * a n₁ * T n₁)).f k).hom v ∈ boundary₂ C (J ϖ j) k) :
    IsNilpotent (homologyMap ((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.map
      (op (Polynomial.aeval z (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) * w))) k).hom := by
  classical
  obtain ⟨t, ht⟩ := poly_step Q R hR
  set Cm : 𝔒 →+* DiscRing₂ 𝔒 := MvPowerSeries.C with hCm
  set v : 𝔄 := Polynomial.aeval z (Q.map Cm) with hv
  set y : 𝔄 := v * w with hy
  set u : 𝔄 := Polynomial.aeval y PU with hu
  set Ψ : ℕ → 𝔄 := fun m => Polynomial.aeval z ((t ^ m * Q).map Cm) with hΨ
  set T : ℕ → 𝔄 := fun m => z ^ m * w * (u * u) with hT
  let F : 𝔄 → C.X k → C.X k := fun g x => ((op g).f k).hom x
  have Fmul (g g' : 𝔄) (x) : F (g * g') x = F g (F g' x) := by
    simp only [F, map_mul, End.mul_def, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  have Fadd (g g' : 𝔄) (x) : F (g + g') x = F g x + F g' x := by
    simp only [F, map_add]; rfl
  have Fsmul (a : DiscRing₂ 𝔒) (g : 𝔄) (x) : F (a • g) x = a • F g x := by
    simp only [F, map_smul]; rfl
  have Fsub (g : 𝔄) (x x') : F g (x - x') = F g x - F g x' := map_sub _ _ _
  have Fsm (g : 𝔄) (a : DiscRing₂ 𝔒) (x) : F g (a • x) = a • F g x := map_smul _ _ _
  have Fcyc (g : 𝔄) (j) {x} (h : x ∈ cyc C (J ϖ j) k) : F g x ∈ cyc C (J ϖ j) k := cyc_map (op g) h
  have Fbdy (g : 𝔄) (j) {x} (h : x ∈ boundary₂ C (J ϖ j) k) : F g x ∈ boundary₂ C (J ϖ j) k := map_mem_boundaries (op g) h
  let Fl (x : C.X k) : 𝔄 →ₗ[DiscRing₂ 𝔒] C.X k := ⟨⟨fun g => F g x, fun g g' => Fadd g g' x⟩, fun a g => Fsmul a g x⟩
  have zcomm (m : ℕ) (p : Polynomial (DiscRing₂ 𝔒)) : z ^ m * Polynomial.aeval z p = Polynomial.aeval z p * z ^ m := by
    have : z ^ m = Polynomial.aeval z ((Polynomial.X : Polynomial (DiscRing₂ 𝔒)) ^ m) := by simp
    rw [this, ← map_mul, ← map_mul, mul_comm]
  have Jb (j : ℕ) : DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X k)) ≤ boundary₂ C (J ϖ j) k :=
    (Submodule.smul_mono_left (I_le_J ϖ j)).trans le_sup_right
  have stepA : ∀ j m, ∀ x ∈ cyc C (J ϖ j) k, Cm ε • F v x - Cm ε • F (Ψ m * z ^ m) x ∈ boundary₂ C (J ϖ j) k := by
    intro j m x hx
    obtain ⟨g, hg⟩ := ht m
    have hv' : v = Ψ m * z ^ m + Polynomial.aeval z ((Q * R).map Cm) * Polynomial.aeval z (g.map Cm) := by
      have hzm : z ^ m = Polynomial.aeval z ((Polynomial.X : Polynomial (DiscRing₂ 𝔒)) ^ m) := by simp
      simp only [hΨ]
      rw [hzm, ← map_mul, ← map_mul, ← map_add, hv]
      congr 1
      conv_lhs => rw [hg]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      ring
    have e1 : F v x = F (Ψ m * z ^ m) x + F (Polynomial.aeval z ((Q * R).map Cm)) (F (Polynomial.aeval z (g.map Cm)) x) := by
      rw [hv', Fadd, Fmul (Polynomial.aeval z ((Q * R).map Cm))]
    have e2 (x' : C.X k) : F (Polynomial.aeval z ((Q * R).map Cm)) x' = ((Polynomial.aeval (op z) ((Q * R).map Cm)).f k).hom x' := by
      simp only [F, Polynomial.aeval_algHom_apply]
    rw [e1, smul_add, add_sub_cancel_left, e2]
    exact rel j _ (Fcyc _ j hx)
  have stepB : ∀ j (g : 𝔄), ∀ x ∈ cyc C (J ϖ j) k, F (Polynomial.aeval g PU) x - Cm c₁ • F (g ^ n) x ∈ boundary₂ C (J ϖ j) k := by
    intro j g x hx
    set D := PU - Polynomial.C (Cm c₁) * Polynomial.X ^ n with hD
    have hDc : ∀ i, D.coeff i ∈ DiscRing₂.I 𝔒 := by
      intro i
      have h0 : D.map MvPowerSeries.constantCoeff = 0 := by
        rw [hD, Polynomial.map_sub, hPU, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        simp [hCm]
      have := congrArg (fun p => p.coeff i) h0
      simpa [DiscRing₂.I, RingHom.mem_ker, Polynomial.coeff_map] using this
    have eP : Polynomial.aeval g PU = Polynomial.aeval g D + Cm c₁ • g ^ n := by
      rw [hD, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.smul_def]; abel
    rw [eP, Fadd, Fsmul, add_sub_cancel_right]
    apply Jb j
    have : F (Polynomial.aeval g D) x = Fl x (Polynomial.aeval g D) := rfl
    rw [this, Polynomial.aeval_eq_sum_range, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem_smul (hDc i) trivial
  have stepC : ∀ j m, ∀ x ∈ cyc C (J ϖ j) k,
      Cm (ε * c₁ ^ 2) • F (y ^ (2 * n + 1)) x - Cm ε • F (Ψ m * T m) x ∈ boundary₂ C (J ϖ j) k := by
    intro j m x hx
    set x0 := F (y ^ n) x
    have hx0 : x0 ∈ cyc C (J ϖ j) k := Fcyc _ j hx
    have b1 := stepB j y x hx
    have b2 := stepB j y x0 hx0
    have b3 : F u (F u x) - Cm c₁ ^ 2 • F (y ^ n) x0 ∈ boundary₂ C (J ϖ j) k := by
      have : F u (F u x) - Cm c₁ ^ 2 • F (y ^ n) x0 =
          F u (F u x - Cm c₁ • x0) + Cm c₁ • (F u x0 - Cm c₁ • F (y ^ n) x0) := by
        rw [Fsub, Fsm, smul_sub, smul_smul, ← pow_two]; abel
      rw [this]
      exact add_mem (Fbdy _ j b1) (Submodule.smul_mem _ _ b2)
    set Z := F (w * (u * u)) x
    have hZ : Z ∈ cyc C (J ϖ j) k := Fcyc _ j hx
    have a1 := stepA j m Z hZ
    have eW : F (y ^ (2 * n + 1)) x = F v (F w (F (y ^ n) x0)) := by
      rw [show y ^ (2 * n + 1) = v * w * (y ^ n * y ^ n) by rw [pow_succ', two_mul, pow_add, hy]]
      simp only [Fmul, x0]
    have eT : F (Ψ m * T m) x = F (Ψ m * z ^ m) Z := by
      simp only [hT, Z, Fmul, mul_assoc]
    have eZ : Z = F w (F u (F u x)) := by simp only [Z, Fmul]
    have key : Cm (ε * c₁ ^ 2) • F (y ^ (2 * n + 1)) x - Cm ε • F (Ψ m * T m) x =
        -(Cm ε • F v (F w (F u (F u x) - Cm c₁ ^ 2 • F (y ^ n) x0))) + (Cm ε • F v Z - Cm ε • F (Ψ m * z ^ m) Z) := by
      rw [eW, eT, eZ, Fsub, Fsub, Fsm, Fsm, smul_sub, smul_smul, map_mul, map_pow]; abel
    rw [key]
    exact add_mem (neg_mem (Submodule.smul_mem _ _ (Fbdy _ j (Fbdy _ j b3)))) a1
  set E : DiscRing₂ 𝔒 := Cm (ε * c₁ ^ 2) with hE
  set W : 𝔄 := y ^ (2 * n + 1) with hW
  have stepD : ∀ j, ∀ x ∈ cyc C (J ϖ j) k, Cm ((ε * c₁ ^ 2) ^ 4) • F (W ^ 4) x ∈ boundary₂ C (J ϖ j) k := by
    intro j x hx
    obtain ⟨n₁, n₂, n₃, n₄, hch⟩ := chase j Ψ x hx
    set x1 := F (Ψ n₁ * T n₁) x with hx1
    set x2 := F (Ψ n₂ * T n₂) x1 with hx2
    set x3 := F (Ψ n₃ * T n₃) x2 with hx3
    set x4 := F (Ψ n₄ * T n₄) x3 with hx4
    have c1 : x1 ∈ cyc C (J ϖ j) k := Fcyc _ j hx
    have c2 : x2 ∈ cyc C (J ϖ j) k := Fcyc _ j c1
    have c3 : x3 ∈ cyc C (J ϖ j) k := Fcyc _ j c2
    have h4 : x4 ∈ boundary₂ C (J ϖ j) k := by
      have : x4 = F (Ψ n₄) (F (T n₄ * Ψ n₃ * T n₃ * Ψ n₂ * T n₂ * Ψ n₁ * T n₁) x) := by
        simp only [hx4, hx3, hx2, hx1, Fmul]
      rw [this]; exact Fbdy _ j hch
    have s1 := stepC j n₁ x hx
    have s2 := stepC j n₂ x1 c1
    have s3 := stepC j n₃ x2 c2
    have s4 := stepC j n₄ x3 c3
    have eW4 : F (W ^ 4) x = F W (F W (F W (F W x))) := by
      simp only [pow_succ, pow_zero, one_mul, Fmul]
    have key : Cm ((ε * c₁ ^ 2) ^ 4) • F (W ^ 4) x =
        E ^ 3 • F W (F W (F W (E • F W x - Cm ε • x1))) + (Cm ε * E ^ 2) • F W (F W (E • F W x1 - Cm ε • x2)) +
          (Cm ε ^ 2 * E) • F W (E • F W x2 - Cm ε • x3) + Cm ε ^ 3 • (E • F W x3 - Cm ε • x4) + Cm ε ^ 4 • x4 := by
      rw [eW4, map_pow, ← hE]
      simp only [Fsub, Fsm, smul_sub, smul_smul]
      ring_nf
      abel
    rw [key]
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) (Submodule.smul_mem _ _ h4)
    · exact Submodule.smul_mem _ _ (Fbdy _ j (Fbdy _ j (Fbdy _ j s1)))
    · exact Submodule.smul_mem _ _ (Fbdy _ j (Fbdy _ j s2))
    · exact Submodule.smul_mem _ _ (Fbdy _ j s3)
    · exact Submodule.smul_mem _ _ s4
  have hM : (ε * c₁ ^ 2) ^ 4 ≠ 0 := pow_ne_zero _ (mul_ne_zero hε (pow_ne_zero _ hc₁))
  have hvan := vanish (L := L) hc irr flat perf (op (W ^ 4)) k hM stepD
  refine ⟨4 * (2 * n + 1), ?_⟩
  have eN : op (W ^ 4) = op y ^ (4 * (2 * n + 1)) := by
    rw [hW, ← pow_mul, mul_comm, map_pow]
  rw [eN, functor_map_pow, homologyMap_pow_hom] at hvan
  exact hvan


end ArtinAllFieldsProofs.FiniteSlopeHomology
