import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsDictionary
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Polarisations
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.ConjugateTorus.Torsion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Jacobians
open Forms.Prym Forms.Siegel ConjugateTorus Polarisations Adelic Matrix
open Family (periods)

variable {g : ℕ} {τ M : Matrix (Fin g) (Fin g) ℂ} {φ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ}

theorem toForms_bijective {R : Type} [CommRing R] : Function.Bijective (toForms (g := g) (R := R)) :=
  Function.bijective_iff_has_inverse.2 ⟨fun y => Fin.append (fun i => -y (.inr i)) fun i => y (.inl i),
    fun x => by simp only [toForms, Sum.elim_inl, Sum.elim_inr, neg_neg, Fin.append_castAdd_natAdd],
    fun y => by ext (i | i) <;> simp [toForms, -Fin.natAdd_eq_addNat]⟩

theorem realPeriod_toForms (x : Fin (g + g) → ℝ) :
    realPeriod τ (toForms x) = periods τ *ᵥ fun i => (x i : ℂ) := by
  ext i
  simp [realPeriod, toForms, periods, mulVec, dotProduct, Fin.sum_univ_add, Pi.single_apply, add_comm,
    -Fin.natAdd_eq_addNat]

theorem periodVector_toForms (m : Fin (g + g) → ℤ) :
    periodVector τ (toForms m) = periods τ *ᵥ fun i => (m i : ℂ) := by
  rw [← realPeriod_intCast, ← toForms_intCast, realPeriod_toForms]
  rfl

theorem periods_bijective (hτ : τ ∈ upperHalfSpace _) :
    Function.Bijective fun x : Fin (g + g) → ℝ => periods τ *ᵥ fun i => (x i : ℂ) := by
  simpa only [Function.comp_def, realPeriod_toForms] using (realPeriod_bijective hτ).comp toForms_bijective

theorem mk_eq_zero_iff {z : Fin g → ℂ} :
    (z : Torus τ) = 0 ↔ ∃ m : Fin (g + g) → ℤ, (periods τ *ᵥ fun i => (m i : ℂ)) = z := by
  simp only [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range, toForms_bijective.2.exists,
    periodVector_toForms]

theorem exists_intMatrix {Ψ : Torus τ →+ Torus τ} (hM : ∀ z : Fin g → ℂ, Ψ z = M *ᵥ z) :
    ∃ φ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ, periods τ * φ.map (Int.cast : ℤ → ℂ) = M * periods τ := by
  have column (j) : ((M *ᵥ (periods τ · j) : Fin g → ℂ) : Torus τ) = 0 := by
    rw [← hM, mk_eq_zero_iff.2 ⟨Pi.single j 1, by ext; simp [mulVec, dotProduct, Pi.single_apply]⟩, map_zero]
  choose m hm using fun j => mk_eq_zero_iff.1 (column j)
  exact ⟨(of m)ᵀ, Matrix.ext fun i j => congrFun (hm j) i⟩

open Complex in
theorem isLieEigenvalue (hτ : τ ∈ upperHalfSpace _) (hφ : periods τ * φ.map (Int.cast : ℤ → ℂ) = M * periods τ)
    {z : Fin g → ℂ} (ne : z ≠ 0) {ζ : ℂ} (hz : M *ᵥ z = ζ • z) : IsLieEigenvalue τ φ ζ := by
  obtain ⟨a, ha⟩ := (periods_bijective hτ).2 z
  obtain ⟨b, hb⟩ := (periods_bijective hτ).2 (I • z)
  dsimp only at ha hb
  have key {x : Fin (g + g) → ℝ} {c : ℂ} (hx : M *ᵥ periods τ *ᵥ (fun i => (x i : ℂ)) = c • z) :
      φ.map Int.cast *ᵥ (fun i => (x i : ℂ)) =
        (c.re : ℂ) • (fun i => (a i : ℂ)) + (c.im : ℂ) • fun i => (b i : ℂ) := by
    have left : (fun i => ((φ.map Int.cast *ᵥ x) i : ℂ)) = φ.map Int.cast *ᵥ fun i => (x i : ℂ) := by
      ext; simp [mulVec, dotProduct]
    have right : (fun i => ((c.re • a + c.im • b) i : ℂ)) =
        (c.re : ℂ) • (fun i => (a i : ℂ)) + (c.im : ℂ) • fun i => (b i : ℂ) := by ext; simp
    rw [← left, ← right, (periods_bijective hτ).1 (a₁ := φ.map Int.cast *ᵥ x) (a₂ := c.re • a + c.im • b)]
    beta_reduce
    rw [left, right, mulVec_mulVec, hφ, ← mulVec_mulVec, hx, mulVec_add, mulVec_smul, mulVec_smul, ha, hb,
      smul_smul, ← add_smul, re_add_im]
  refine ⟨(fun i => (a i : ℂ)) - I • fun i => (b i : ℂ), ?_, ?_⟩
  · rw [mulVec_sub, mulVec_smul, key (x := a) (c := ζ) (by rw [ha, hz]),
      key (x := b) (c := I * ζ) (by rw [hb, mulVec_smul, hz, mul_smul])]
    ext i
    apply Complex.ext <;> simp [add_comm, sub_eq_add_neg]
  · rw [mulVec_sub, mulVec_smul, ha, hb, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ]
    exact smul_ne_zero two_ne_zero ne

variable (τ) in
def ratPoint : (Fin (g + g) → ℚ) →+ Torus τ :=
  (QuotientAddGroup.mk' _).comp
    ((periods τ).mulVecLin.toAddMonoidHom.comp ((Rat.castHom ℂ).toAddMonoidHom.compLeft _))

theorem ratPoint_apply (r : Fin (g + g) → ℚ) : ratPoint τ r = periods τ *ᵥ fun i => (r i : ℂ) := rfl

variable {p : ℕ} [hp : Fact p.Prime]

theorem ratPoint_fract {v : Fin (g + g) → ℚ_[p]} (r : Fin (g + g) → ℚ) (hr : ∀ i, r i ∈ awayInt p)
    (h : ∀ i, ‖v i - r i‖ ≤ 1) : ratPoint τ (fract ∘ v) = ratPoint τ r := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ratPoint_apply, mk_eq_zero_iff]
  exact ⟨fun i => ⌊r i⌋, by simp [fract_eq (hr _) (h _)]⟩

variable (τ) in
def tatePoint : (Fin (g + g) → ℚ_[p]) →+ Torus τ := .mk' (fun v => ratPoint τ (fract ∘ v)) fun v w => by
  rw [← map_add]
  refine ratPoint_fract _ (fun i => add_mem (fract_mem _) (fract_mem _)) fun i => ?_
  rw [Pi.add_apply, Pi.add_apply, Rat.cast_add, add_sub_add_comm]
  exact (Padic.nonarchimedean _ _).trans (max_le (norm_sub_fract _) (norm_sub_fract _))

theorem tatePoint_eq_zero_iff (hτ : τ ∈ upperHalfSpace _) {v : Fin (g + g) → ℚ_[p]} :
    tatePoint τ v = 0 ↔ ∀ i, ‖v i‖ ≤ 1 := by
  refine ⟨fun h i => ?_, fun h => (ratPoint_fract 0 (fun _ => zero_mem _) (by simpa)).trans (map_zero _)⟩
  obtain ⟨m, hm⟩ := mk_eq_zero_iff.1 h
  have : (m i : ℝ) = fract (v i) :=
    congrFun ((periods_bijective hτ).1 (a₁ := fun i => m i) (a₂ := fun i => fract (v i)) hm) i
  have : fract (v i) = m i := mod_cast this.symm
  simpa [this] using (Padic.nonarchimedean _ _).trans (max_le (norm_sub_fract (v i)) (Padic.norm_int_le_one (m i)))

theorem tatePoint_eq {a : ℕ} {x : Fin (g + g) → ℤ_[p]} {m : Fin (g + g) → ℤ}
    (h : ∀ i, PadicInt.toZModPow a (x i) = m i) :
    tatePoint τ (((p : ℚ_[p]) ^ a)⁻¹ • PadicInt.Coe.ringHom ∘ x) = torsion τ (p ^ a) (toForms m) := by
  have ne := hp.out.ne_zero
  refine (ratPoint_fract (fun i => ((p : ℚ) ^ a)⁻¹ * m i) (fun i => ⟨a, m i, by simp [ne]⟩) fun i => ?_).trans ?_
  · obtain ⟨y, hy⟩ : (p : ℤ_[p]) ^ a ∣ x i - m i := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
      simp [h]
    refine le_of_eq_of_le (congrArg norm (?_ : _ = PadicInt.Coe.ringHom y)) y.2
    simp [eq_add_of_sub_eq hy, mul_add, ne]
  · rw [ratPoint_apply, torsion_apply, periodVector_toForms, ← mulVec_smul]
    push_cast
    rfl

theorem exists_eq_inv_smul {ι : Type} [Finite ι] (v : ι → ℚ_[p]) :
    ∃ (a : ℕ) (x : ι → ℤ_[p]), v = ((p : ℚ_[p]) ^ a)⁻¹ • PadicInt.Coe.ringHom ∘ x := by
  obtain ⟨a, ha⟩ := (Filter.eventually_all.2 fun i =>
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const (v i)).norm.eventually_le_const
      (u := 1) (by simp)).exists
  exact ⟨a, fun i => ⟨_, ha i⟩, funext fun i => (inv_mul_cancel_left₀ (NeZero.ne _) _).symm⟩

theorem isOfFinAddOrder_tatePoint (hτ : τ ∈ upperHalfSpace _) (v : Fin (g + g) → ℚ_[p]) :
    IsOfFinAddOrder (tatePoint τ v) := by
  obtain ⟨a, x, rfl⟩ := exists_eq_inv_smul v
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ a, NeZero.pos _, ?_⟩
  rw [← map_nsmul, tatePoint_eq_zero_iff hτ, ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow,
    smul_inv_smul₀ (NeZero.ne _)]
  exact fun i => (x i).2

theorem exists_tatePoint_eq {z : Torus τ} {a : ℕ} (h : p ^ a • z = 0) : ∃ v, tatePoint (p := p) τ v = z := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨m, hm⟩ := (mk_eq_zero_iff (z := p ^ a • z)).1 h
  refine ⟨_, (tatePoint_eq (a := a) (x := fun i => m i) (m := m) (by simp)).trans ?_⟩
  rw [torsion_apply, periodVector_toForms, hm, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (NeZero.ne _)]

theorem map_tatePoint {Φ : Torus τ → Torus τ} {γ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[p]}
    (h : ∀ a, ∃ U : Matrix _ _ ℤ, γ.map (PadicInt.toZModPow a) = U.map Int.cast ∧
      ∀ m, Φ (torsion τ (p ^ a) (toForms m)) = torsion τ (p ^ a) (toForms (U *ᵥ m)))
    (v : Fin (g + g) → ℚ_[p]) : Φ (tatePoint τ v) = tatePoint τ (γ.map PadicInt.Coe.ringHom *ᵥ v) := by
  obtain ⟨a, x, rfl⟩ := exists_eq_inv_smul v
  obtain ⟨U, hU, hΦ⟩ := h a
  choose m hm using fun i => ZMod.intCast_surjective (PadicInt.toZModPow a (x i))
  rw [tatePoint_eq fun i => (hm i).symm, hΦ, mulVec_smul, ← funext (RingHom.map_mulVec _ γ x)]
  refine (tatePoint_eq fun i => ?_).symm
  rw [RingHom.map_mulVec, hU]
  simp [mulVec, dotProduct, hm]

theorem map_tatePoint_of_linear {Ψ : Torus τ → Torus τ} (hM : ∀ z : Fin g → ℂ, Ψ z = M *ᵥ z)
    (hφ : periods τ * φ.map (Int.cast : ℤ → ℂ) = M * periods τ) (v : Fin (g + g) → ℚ_[p]) :
    Ψ (tatePoint τ v) = tatePoint τ (φ.map Int.cast *ᵥ v) := by
  refine map_tatePoint (γ := φ.map Int.cast) (fun a => ⟨φ, by ext; simp, fun m => ?_⟩) v
  simp only [hM, torsion_apply, periodVector_toForms, mulVec_smul]
  rw [mulVec_mulVec, ← hφ, ← mulVec_mulVec]
  congr 3 with i
  simp [mulVec, dotProduct]

theorem map_tatePoint_of_takes {Φ : Torus τ → Torus τ} {u}
    (h : ∀ N y y', 0 < N → Takes u N y y' → Φ (torsion τ N y) = torsion τ N y') (v : Fin (g + g) → ℚ_[p]) :
    Φ (tatePoint τ v) = tatePoint τ ((ofForms (u.map (Galois.toPadic p))).map PadicInt.Coe.ringHom *ᵥ v) := by
  obtain ⟨U, hU⟩ := Galois.exists_represents u
  refine map_tatePoint (fun a => ⟨ofForms (U (p ^ a)), ?_, fun m => ?_⟩) v
  · rw [ofForms_map, ← ofForms_ofInt,
      ← map_eq_of_congr (hU _ (NeZero.pos _)) ((PadicInt.toZModPow a).comp (Galois.toPadic p))]
    rfl
  · rw [toForms_mulVec]
    exact h _ _ _ (NeZero.pos _) (takes_of_congr (hU _ (NeZero.pos _)) _)

theorem exists_null_eq (β : Family.Quarter g) : ∃ y, Family.null τ β = Galois.ratTheta τ y := by
  refine ⟨toForms fun i => ((β i : ℕ) : ℚ) / 4, ?_⟩
  simp only [Family.null, Family.coord, mulVec_zero, dotProduct_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, zero_add, Adelic.theta_eq_realTheta]
  exact congrArg (realTheta τ) (by ext (i | i) <;> simp [toForms])

end MainClauses.AnabelianReciprocity.ProP.Motives.Jacobians
