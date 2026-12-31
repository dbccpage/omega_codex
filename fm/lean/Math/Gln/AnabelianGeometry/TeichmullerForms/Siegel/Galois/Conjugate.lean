import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Profinite
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Transformation
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Reindex

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
open Matrix Filter Topology

open AbelianUniformBounds (ProfiniteIntegerRing)

variable {n n' : Type} [Fintype n] [Fintype n']

def ratTheta (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ) : ℂ := realTheta τ fun i => y i

theorem ratTheta_reindex (f : n ≃ n') (τ : Matrix n n ℂ) (y : n' ⊕ n' → ℚ) :
    ratTheta (reindex f f τ) y = ratTheta τ (y ∘ f.sumCongr f) := by
  rw [ratTheta, realTheta, ← (f.arrowCongr (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  simp [dotProduct, mulVec, ← f.sum_comp]

theorem exists_common_denominator (y : n → ℚ) : ∃ (N : ℕ) (m : n → ℤ), 0 < N ∧ y = fun i => (m i : ℚ) / N :=
  let A : Matrix Unit n ℚ := of fun _ => y
  ⟨A.den, A.num (), A.den_ne_zero.bot_lt, funext fun i => (A.num_div_den () i).symm⟩

theorem ofInt_mulVec_div (U : Matrix n n ℤ) (m : n → ℤ) (N : ℕ) :
    (ofInt ℚ U *ᵥ fun i => (m i : ℚ) / N) = fun i => ((U *ᵥ m) i : ℚ) / N := by
  ext
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem Congr.mulVec {U V : Matrix n n ℤ} {N : ℕ} (h : Congr N U V) (m : n → ℤ) :
    ∃ k : n → ℤ, ∀ i, (U *ᵥ m) i = (V *ᵥ m) i + N * k i := by
  choose k hk using fun i => h.mul (.refl (of fun j (_ : Unit) => m j)) i ()
  exact ⟨k, fun i => sub_eq_iff_eq_add'.1 (hk i)⟩

section scales
variable {R S : Type*} [CommRing R] [CommRing S] {ν ν' : R} {u u' : Matrix (n ⊕ n) (n ⊕ n) R}

def Scales (ν : R) (u : Matrix (n ⊕ n) (n ⊕ n) R) : Prop := ∀ y z, pairing (u *ᵥ y) (u *ᵥ z) = ν * pairing y z

theorem Scales.mul (h : Scales ν u) (h' : Scales ν' u') : Scales (ν * ν') (u * u') := fun y z => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, h', mul_assoc]

theorem Scales.reindex (h : Scales ν u) (f : n ≃ n') : Scales ν (reindex (f.sumCongr f) (f.sumCongr f) u) :=
  fun y z => by simp only [← pairing_comp_equiv f, reindex_mulVec_comp, h _ _]

variable [DecidableEq n]

theorem scales_iff : Scales ν u ↔ uᵀ * J n R * u = ν • J n R := by
  have hJ : IsUnit (-J n R) := ((isUnit_iff_isUnit_det _).2 (isUnit_det_J n R)).neg
  rw [Scales, ← Theta.adjoint_mul_self_iff, ← hJ.mul_right_inj (b := uᵀ * J n R * u)]
  simp [Theta.adjoint, mul_assoc, J_squared]

theorem Scales.map (h : Scales ν u) (f : R →+* S) : Scales (f ν) (u.map f) := by
  rw [scales_iff, ← ofInt_J, ← ofInt_map f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ofInt_J,
    scales_iff.1 h]
  exact Matrix.ext fun _ _ => map_mul f _ _

theorem Scales.exists_inverse (h : Scales ν u) (hν : ν' * ν = 1) : ∃ v, v * u = 1 ∧ u * v = 1 ∧ Scales ν' v := by
  have h₁ : ν' • Theta.adjoint u * u = 1 := by
    rw [smul_mul_assoc, Theta.adjoint_mul_self_iff.2 h, smul_smul, hν, one_smul]
  refine ⟨_, h₁, mul_eq_one_comm.1 h₁, fun y z => ?_⟩
  rw [← one_mul (pairing _ _), ← hν, mul_assoc, ← h]
  simp only [mulVec_mulVec, mul_eq_one_comm.1 h₁, one_mulVec]

end scales

theorem ratTheta_congr (τ : Matrix n n ℂ) {N : ℕ} (hN : 0 < N) (m : n ⊕ n → ℤ) {U V : Matrix (n ⊕ n) (n ⊕ n) ℤ}
    (h : Congr (2 * N ^ 2) U V) :
    ratTheta τ (ofInt ℚ U *ᵥ fun i => (m i : ℚ) / N) = ratTheta τ (ofInt ℚ V *ᵥ fun i => (m i : ℚ) / N) := by
  obtain ⟨k, hk⟩ := h.mulVec m
  have h0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [ofInt_mulVec_div, hk, ratTheta]
  generalize V *ᵥ m = a
  have := realTheta_add_int τ (fun i => ((a i / N : ℚ) : ℝ)) fun i => 2 * N * k i
  rw [Theta.e_eq_one_iff.2 ⟨pairing a k + 2 * N ^ 2 * splitForm k, ?_⟩, one_mul] at this
  · rw [← this]
    congr 1
    ext i
    simp only [Pi.add_apply]
    push_cast
    field_simp
  · simp only [pairing, splitForm, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by field_simp

theorem exists_adelicTheta (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ) : ∃ f : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing → ℂ,
    IsLocallyConstant f ∧ ∀ U, f (ofInt ProfiniteIntegerRing U) = ratTheta τ (ofInt ℚ U *ᵥ y) := by
  obtain ⟨N, m, hN, rfl⟩ := exists_common_denominator y
  have h2 : 0 < 2 * N ^ 2 := by positivity
  choose U hU using exists_represents (ι := n ⊕ n) (κ := n ⊕ n)
  refine ⟨fun u => ratTheta τ (ofInt ℚ (U u (2 * N ^ 2)) *ᵥ fun i => (m i : ℚ) / N),
    (IsLocallyConstant.iff_eventually_eq _).2 fun u => (eventually_congr u h2).mono fun v h => ?_, fun V => ?_⟩
  · exact ratTheta_congr τ hN m (congr_ofInt.1 ((hU v _ h2).symm.trans (h.trans (hU u _ h2))))
  · exact ratTheta_congr τ hN m (congr_ofInt.1 (hU _ _ h2).symm)

def adelicTheta (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ) : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing → ℂ :=
  (exists_adelicTheta τ y).choose

section adelic
variable (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ)

theorem isLocallyConstant_adelicTheta : IsLocallyConstant (adelicTheta τ y) :=
  (exists_adelicTheta τ y).choose_spec.1

@[fun_prop] theorem continuous_adelicTheta : Continuous (adelicTheta τ y) :=
  (isLocallyConstant_adelicTheta τ y).continuous

theorem adelicTheta_ofInt (U) : adelicTheta τ y (ofInt ProfiniteIntegerRing U) = ratTheta τ (ofInt ℚ U *ᵥ y) :=
  (exists_adelicTheta τ y).choose_spec.2 U

theorem adelicTheta_one [DecidableEq n] : adelicTheta τ y 1 = ratTheta τ y := by simpa using adelicTheta_ofInt τ y 1

theorem adelicTheta_eq {N : ℕ} (hN : 0 < N) (m : n ⊕ n → ℤ) {u U} (h : Congr (2 * N ^ 2) u (ofInt ProfiniteIntegerRing U)) :
    adelicTheta τ (fun i => (m i : ℚ) / N) u = ratTheta τ fun i => ((U *ᵥ m) i : ℚ) / N := by
  obtain ⟨V, h₁, h₂⟩ := denseRange_ofInt.mem_nhds
    (((isLocallyConstant_adelicTheta τ fun i => (m i : ℚ) / N).eventually_eq u).and
      (eventually_congr u (by positivity : 0 < 2 * N ^ 2)))
  rw [← h₁, adelicTheta_ofInt, ratTheta_congr τ hN m (congr_ofInt.1 (h₂.trans h)), ofInt_mulVec_div]

theorem adelicTheta_mem_range (u) : adelicTheta τ y u ∈ Set.range (ratTheta τ) :=
  let ⟨V, h⟩ := denseRange_ofInt.mem_nhds ((isLocallyConstant_adelicTheta τ y).eventually_eq u)
  ⟨_, (adelicTheta_ofInt τ y V).symm.trans h⟩

theorem adelicTheta_mul (u V) : adelicTheta τ y (u * ofInt ProfiniteIntegerRing V) = adelicTheta τ (ofInt ℚ V *ᵥ y) u :=
  eq_of_ofInt u (f := fun u => adelicTheta τ y (u * ofInt ProfiniteIntegerRing V)) (by fun_prop) (by fun_prop) fun U => by
    simp only [← ofInt_mul, adelicTheta_ofInt, mulVec_mulVec]

theorem adelicTheta_reindex (f : n ≃ n') (y u) :
    adelicTheta (reindex f f τ) y (reindex (f.sumCongr f) (f.sumCongr f) u) =
      adelicTheta τ (y ∘ f.sumCongr f) u :=
  eq_of_ofInt u ((continuous_adelicTheta _ y).comp (continuous_id.matrix_reindex _ _)) (by fun_prop) fun U => by
    rw [adelicTheta_ofInt, ← reindex_mulVec_comp, ← ratTheta_reindex]
    exact adelicTheta_ofInt _ y (reindex (f.sumCongr f) (f.sumCongr f) U)

end adelic

structure IsConjugate (σ : ℂ ≃+* ℂ) (τ τ' : Matrix n n ℂ) (u : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing) : Prop where
  source : τ ∈ upperHalfSpace n
  target : τ' ∈ upperHalfSpace n
  scales : Scales (cyclotomic σ) u
  eq : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, σ (ratTheta τ y) = κ * adelicTheta τ' y u

namespace IsConjugate
variable [DecidableEq n] {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : Matrix n n ℂ} {u u' : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing}

omit [DecidableEq n] in
theorem adelic (h : IsConjugate σ τ τ' u) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y v, σ (adelicTheta τ y v) = κ * adelicTheta τ' y (u * v) :=
  h.eq.imp fun κ k => ⟨k.1, fun y v => eq_of_ofInt v (g := fun v => κ * adelicTheta τ' y (u * v))
    ((isLocallyConstant_adelicTheta τ y).comp σ).continuous (by fun_prop) fun V => by
      simp only [Function.comp_apply, adelicTheta_ofInt, k.2, adelicTheta_mul]⟩

theorem one (h : τ ∈ upperHalfSpace n) : IsConjugate 1 τ τ 1 :=
  ⟨h, h, fun _ _ => by simp, 1, one_ne_zero, fun y => by simp [adelicTheta_one]⟩

omit [DecidableEq n] in
theorem mul (h' : IsConjugate σ' τ' τ'' u') (h : IsConjugate σ τ τ' u) :
    IsConjugate (σ' * σ) τ τ'' (u' * u) := by
  obtain ⟨κ, h0, k⟩ := h.eq
  obtain ⟨κ', h0', k'⟩ := h'.adelic
  exact ⟨h.source, h'.target, map_mul cyclotomic σ' σ ▸ h'.scales.mul h.scales, σ' κ * κ', by simp [h0, h0'],
    fun y => by simp [k, k', mul_assoc]⟩

theorem exists_inverse (h : IsConjugate σ τ τ' u) : ∃ v, v * u = 1 ∧ u * v = 1 ∧ IsConjugate σ.symm τ' τ v := by
  obtain ⟨v, h₁, h₂, hv⟩ := h.scales.exists_inverse (ν' := cyclotomic σ⁻¹)
    (by rw [← map_mul, inv_mul_cancel, map_one])
  obtain ⟨κ, h0, k⟩ := h.adelic
  exact ⟨v, h₁, h₂, h.target, h.source, hv, σ.symm κ⁻¹, by simpa, fun y =>
    σ.injective (by simp [k, h₂, adelicTheta_one, h0])⟩

omit [DecidableEq n] in
theorem reindex (h : IsConjugate σ τ τ' u) (f : n ≃ n') :
    IsConjugate σ (reindex f f τ) (reindex f f τ') (reindex (f.sumCongr f) (f.sumCongr f) u) :=
  ⟨reindex_mem_upperHalfSpace f h.source, reindex_mem_upperHalfSpace f h.target, h.scales.reindex f,
    h.eq.imp fun κ k => ⟨k.1, fun y => by rw [ratTheta_reindex, adelicTheta_reindex, k.2]⟩⟩

end IsConjugate

variable {p : ℕ} [hp : Fact p.Prime]

theorem dense_twice_awayInt : DenseRange fun r : {r : ℚ // r / 2 ∈ awayInt p} => (r.1 : ℚ_[p]) := fun x => by
  obtain ⟨r, hr, h⟩ := exists_awayInt_near (x / 2)
  have (z : ℤ_[p]) : 2 * (r + z : ℚ_[p]) ∈
      closure (Set.range fun r : {r : ℚ // r / 2 ∈ awayInt p} => (r.1 : ℚ_[p])) :=
    PadicInt.denseRange_intCast.induction_on z
      (isClosed_closure.preimage (f := fun z : ℤ_[p] => 2 * (r + z : ℚ_[p]))
        ((PadicInt.isOpenEmbedding_coe.continuous.const_add _).const_mul _))
      fun k => subset_closure ⟨⟨2 * (r + k), by simpa using add_mem hr (intCast_mem _ k)⟩, by simp⟩
  convert this ⟨_, h⟩
  change x = 2 * (r + (x / 2 - r))
  ring

theorem continuous_act_left (y : n ⊕ n → ℚ_[p]) : Continuous fun u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p] => act u y :=
  (continuous_id.matrix_map continuous_subtype_val).matrix_mulVec continuous_const

theorem adelicTheta_eq_theta (τ : Matrix n n ℂ) {y : n ⊕ n → ℚ} (hy : ∀ i, y i / 2 ∈ awayInt p) (u) :
    adelicTheta τ y u = theta τ (act (u.map (toPadic p)) fun i => y i) := by
  refine eq_of_ofInt u (by fun_prop) ((isLocallyConstant_theta τ).continuous.comp
    ((continuous_act_left _).comp (continuous_id.matrix_map (continuous_toPadic p)))) fun U => ?_
  rw [adelicTheta_ofInt, ratTheta, ← theta_eq_realTheta (p := p)]
  · change _ = theta τ (((ofInt ProfiniteIntegerRing U).map (toPadic p)).map PadicInt.Coe.ringHom *ᵥ _)
    rw [ofInt_map, ofInt_map]
    exact congrArg (theta τ) (by ext; simp [mulVec, dotProduct])
  · intro i
    simp only [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
    exact sum_mem fun j _ => mul_mem (intCast_mem _ _) (hy j)

namespace IsConjugate
variable (p) {σ : ℂ ≃+* ℂ} {τ τ' : Matrix n n ℂ} {u : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing}

theorem padic (h : IsConjugate σ τ τ' u) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, σ (theta τ y) = κ * theta τ' (act (u.map (toPadic p)) y) := by
  refine h.eq.imp fun κ k => ⟨k.1, fun y => ?_⟩
  refine (DenseRange.piMap fun _ : n ⊕ n => dense_twice_awayInt (p := p)).induction_on y
    (isClosed_eq ((isLocallyConstant_theta τ).comp σ).continuous (continuous_const.mul
      ((isLocallyConstant_theta τ').continuous.comp (continuous_const.matrix_mulVec continuous_id)))) fun r => ?_
  have := k.2 fun i => (r i).1
  rwa [adelicTheta_eq_theta τ' fun i => (r i).2, ratTheta, ← theta_eq_realTheta τ fun i => (r i).2] at this

variable [DecidableEq n]

theorem isSimilitude (h : IsConjugate σ τ τ' u) : IsSimilitude (padicCyclotomic p σ) (u.map (toPadic p)) := by
  have hs : Scales (padicCyclotomic p σ : ℤ_[p]) _ := h.scales.map (toPadic p)
  obtain ⟨κ, -, k⟩ := h.padic p
  generalize u.map (toPadic p) = w at hs k
  refine ⟨hs, fun m => ?_⟩
  obtain ⟨y, hy⟩ := Function.ne_iff.1 (theta_ne_zero (p := p) h.source)
  set x : n ⊕ n → ℚ_[p] := PadicInt.Coe.ringHom ∘ m
  have hx : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (m i).2
  have h₁ := k (y + x)
  rw [show act w (y + x) = act w y + act w x from mulVec_add .., theta_add_integral _ _ hx,
    theta_add_integral _ _ ((Theta.norm_act_le w x).trans hx), map_mul, mul_left_comm κ, ← k,
    mul_left_inj' ((map_ne_zero σ).2 hy), map_stdChar, eq_comm, ← div_eq_one_iff_eq (Theta.stdChar_ne_zero _),
    ← AddChar.map_sub_eq_div, stdChar_eq_one_iff] at h₁
  have integral {z : ℚ_[p]} (hz : ‖z‖ ≤ 1) : ∃ c : ℤ_[p], (c : ℚ_[p]) = z := ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨c, hc⟩ := integral h₁
  have h₂ : pairing (act w y) (act w x) = (padicCyclotomic p σ : ℤ_[p]) * pairing y x :=
    hs.map PadicInt.Coe.ringHom y x
  have inj : Function.Injective (PadicInt.Coe.ringHom (p := p)) := Subtype.val_injective
  refine ⟨c, inj ?_⟩
  rw [map_sub, map_mul, map_mul, map_ofNat, Theta.map_splitForm, Theta.map_splitForm, Theta.comp_mulVec]
  change splitForm (act w x) - (padicCyclotomic p σ : ℤ_[p]) * splitForm x = 2 * c
  linear_combination -2 * hc - h₂

variable {p} in
theorem hasPeriod (h : IsConjugate σ τ τ' u) {ψ : ℚ_[p] → ℂ} {ϑ w} (H : HasPeriod ψ ϑ τ w) :
    HasPeriod (σ ∘ ψ) (σ ∘ ϑ) τ' (u.map (toPadic p) * w) := by
  obtain ⟨-, ⟨ν, hw, hψ⟩, c, hc⟩ := H
  obtain ⟨κ, -, k⟩ := h.padic p
  exact ⟨h.target, ⟨_, (h.isSimilitude p).mul hw, fun t => by simp [hψ, map_stdChar, mul_assoc]⟩, σ c * κ,
    fun y => by simp [hc, k, Theta.act_mul, mul_assoc]⟩

end IsConjugate

end MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
