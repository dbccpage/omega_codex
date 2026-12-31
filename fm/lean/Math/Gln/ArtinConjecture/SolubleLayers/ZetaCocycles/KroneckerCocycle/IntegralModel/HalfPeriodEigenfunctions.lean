import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.FiniteDimension
noncomputable section
open Matrix
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Model.HalfPeriodEigenfunction
open Th (heisenbergCommutator heisenbergCommutator_add_left heisenbergCommutator_add_right heisenbergCommutator_ne_zero shift_comm shift_mem herm_pos hermitianFormLeftLinear)
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H : Matrix J J ℂ} {θ G : (J → ℂ) → ℂ} {a t : J → ℂ}
  {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

def half (L : Submodule ℤ (J → ℂ)) : Submodule ℤ (J → ℂ) := L.comap (.id + .id)
theorem mem_half : t ∈ half L ↔ t + t ∈ L := .rfl
theorem le_half : L ≤ half L := fun _ h => L.add_mem h h
theorem tors_half : tors (half L) = tors L :=
  subset_antisymm (fun _ ⟨m, h, e⟩ => ⟨m + m, by omega, by rwa [add_smul]⟩) (tors_mono le_half)

theorem pol_half (h : IsPol L H) : IsPol (half L) (4 • H) :=
  ⟨h.lat.of_nsmul two_ne_zero (fun a ha => by rwa [two_smul]) fun _ h => mem_tors (le_half h), (h.nsmul (by simp)).pos,
    fun a ha b hb => (h.even (a + a) ha (b + b) hb).imp fun m e => by rw [← e, herm_nsmul]; simp; ring⟩

theorem exists_dual (h : IsPol L H) : ∃ (r : ℕ) (e d : Fin r → J → ℂ), L = .span ℤ (.range e) ∧ (∀ i, d i ∈ tors L) ∧
    ∀ i j, heisenbergCommutator H (e i) (d j) = if i = j then -1 else 1 := by
  have := h.lat.discrete
  obtain ⟨r, b⟩ : Σ r, Module.Basis (Fin r) ℤ L := ⟨_, Module.finBasis ℤ L⟩
  have sp : L = .span ℤ (.range (L.subtype ∘ b)) := by rw [Set.range_comp, Submodule.span_image, b.span_eq]; simp
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin r) (Fin r) ℤ, ∀ v i, (herm H (b i) (b.equivFun.symm v)).im = 2 * (E *ᵥ v) i := by
    choose E hE using fun i j => h.even _ (b i).2 _ (b j).2
    refine ⟨E, fun v i => ?_⟩
    let f : L →+ ℝ := .mk' (fun w => (herm H (b i) w).im) (by simp)
    change f _ = _
    simp only [b.equivFun_symm_apply, map_sum, map_zsmul, mulVec, dotProduct, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [f, hE]; ring
  have d0 : E.det ≠ 0 := fun e => by
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 e
    specialize hE v
    have w0 := b.equivFun.symm.map_ne_zero_iff.2 v0
    generalize b.equivFun.symm v = w at hE w0
    let K := (Complex.imLm ∘ₗ (hermitianFormLeftLinear H w).toLinearMap.restrictScalars ℝ).ker
    have h1 : L ≤ K.restrictScalars ℤ := sp.le.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by simp [K, hE, hv]))
    have h2 : ⊤ ≤ K := h.lat.span ▸ Submodule.span_le.2 h1
    exact (herm_pos h.pos (z := w) (by simpa)).ne' (by simpa [K] using @h2 (Complex.I • w.1) trivial)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 4 * E.det ^ 2 by positivity)
  have m0 : m ≠ 0 := by rintro rfl; simp [d0] at hm
  refine ⟨r, _, fun j => ((m : ℝ)⁻¹ : ℝ) • (b.equivFun.symm (E.det • E.adjugate *ᵥ Pi.single j 1)).1, sp,
    fun j => ⟨m, m0, ?_⟩, fun i j => ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by simpa)]; exact Subtype.prop _
  dsimp only [Function.comp_apply, Submodule.subtype_apply]
  rw [heisenbergCommutator, ← Complex.coe_smul, herm_smul_right, Complex.star_def, Complex.conj_ofReal, Complex.im_ofReal_mul, hE,
    mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  split_ifs with e
  · rw [← Complex.exp_neg_pi_mul_I, ← Int.cast_natCast m, ← hm]; congr 1
    generalize E.det = D at d0
    simp [e]; field_simp; ring
  · simp [e]

theorem heisenbergCommutator_neg_mul_eq_one : heisenbergCommutator H (-t) a * heisenbergCommutator H t a = 1 := by rw [← heisenbergCommutator_add_left, neg_add_cancel]; simp [heisenbergCommutator]

theorem int_shift (h : IsPol L H) (ha : a ∈ tors L) (h1 : ∀ t ∈ L, heisenbergCommutator H t a = 1) (hθ : IsInt ι L H θ) : IsInt ι L H (shift H a θ) :=
  ⟨⟨Th.analytic_shift hθ.1.1, fun t ht => by rw [shift_comm h.pos.1, h1 t ht, one_smul, hθ.1.2 t ht]⟩, fun x hx => by
    rw [normalizedValue_shift h.pos.1, map_mul, norm_mul, h.norm_phase hx ha, one_mul]; exact hθ.le _ (add_mem_tors hx ha)⟩

theorem eigen_induction (h : IsPol L H) (h' : IsPol (half L) H) (h2 : ‖ι 2⁻¹‖ ≤ 1) {S : AddSubmonoid ((J → ℂ) → ℂ)}
    (hθ : IsInt ι L H θ) (hS : ∀ a ∈ tors L, (∀ t ∈ L, heisenbergCommutator H t a = 1) → ∀ θ, IsInt ι L H θ →
      (∀ t ∈ half L, shift H t θ = heisenbergCommutator H t a • θ) → θ ∈ S) : θ ∈ S := by
  obtain ⟨r, e, d, sp, hd, du⟩ := exists_dual h'
  have cl {t} : t ∈ half L ↔ t ∈ AddSubgroup.closure (.range e) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, ← sp]; rfl
  have ss {s t} (hs : s ∈ half L) (ht : t ∈ half L) (θ) : shift H s (shift H t θ) = shift H (s + t) θ := by
    rw [shift_shift h.pos.1, h'.phase_eq_one hs ht, one_smul]
  suffices ∀ s : Finset (Fin r), ∀ a ∈ tors L, (∀ i, heisenbergCommutator H (e i) a ^ 2 = 1) → ∀ θ, IsInt ι L H θ →
    (∀ i ∉ s, shift H (e i) θ = heisenbergCommutator H (e i) a • θ) → θ ∈ S from
    this .univ 0 (mem_tors (zero_mem _)) (by simp [heisenbergCommutator]) θ hθ (by simp)
  refine Finset.induction (fun a ha sq θ hθ eg => ?_) fun i s _ ih a ha sq θ hθ eg => ?_
  · have s0 : shift H 0 θ = θ := by ext; simp [shift_apply]
    have key (t) (ht : t ∈ half L) : heisenbergCommutator H t a ^ 2 = 1 ∧ shift H t θ = heisenbergCommutator H t a • θ := by
      refine AddSubgroup.closure_induction ?_ (by simp [s0, heisenbergCommutator]) (fun x y hx hy u v => ?_) (fun x hx u => ⟨?_, ?_⟩) (cl.1 ht)
      · rintro _ ⟨i, rfl⟩; exact ⟨sq i, eg i (by simp)⟩
      · rw [← ss (cl.2 hx) (cl.2 hy), v.2, map_smul, u.2, heisenbergCommutator_add_left, mul_pow, u.1, v.1]; exact ⟨one_mul _, by module⟩
      · rw [← mul_one (_ ^ 2), ← u.1, ← mul_pow, heisenbergCommutator_neg_mul_eq_one, u.1, one_pow]
      · conv_rhs => rw [← s0, ← neg_add_cancel x, ← ss (neg_mem (cl.2 hx)) (cl.2 hx), u.2, map_smul, smul_smul, heisenbergCommutator_neg_mul_eq_one, one_smul]
    refine hS a ha (fun t ht => ?_) θ hθ fun t ht => (key t ht).2
    obtain ⟨t, rfl⟩ : ∃ s, t = s + s := ⟨(2⁻¹ : ℂ) • t, by module⟩
    rw [heisenbergCommutator_add_left, ← pow_two, (key t ht).1]
  have hi : e i ∈ half L := cl.2 (AddSubgroup.subset_closure ⟨i, rfl⟩)
  have hU := int_shift h (tors_half.le (mem_tors hi)) (fun t ht =>
    let ⟨m, e⟩ := h'.even t (le_half ht) _ hi; Th.heisenbergCommutator_eq_one_iff.2 ⟨2 * m, by simpa⟩) hθ
  have key (b) (hb : b ∈ tors L) (sq : ∀ i, heisenbergCommutator H (e i) b ^ 2 = 1) (eq : ∀ j ≠ i, heisenbergCommutator H (e j) b = heisenbergCommutator H (e j) a) :
      (2⁻¹ : ℂ) • (θ + heisenbergCommutator H (e i) b • shift H (e i) θ) ∈ S := by
    refine ih b hb sq _ ((hθ.add (hU.smul (by obtain e | e := sq_eq_one_iff.1 (sq i) <;> simp [e]))).smul h2) fun j hj => ?_
    rw [map_smul, map_add, map_smul]
    obtain rfl | ne := eq_or_ne j i
    · rw [ss hi hi, hθ.1.2 (e j + e j) hi]
      obtain e | e := sq_eq_one_iff.1 (sq j) <;> rw [e] <;> module
    have hj' : e j ∈ half L := cl.2 (AddSubgroup.subset_closure ⟨j, rfl⟩)
    rw [ss hj' hi, add_comm (e j), ← ss hi hj', eg j (by simp [ne, hj]), map_smul, eq j ne]; module
  convert add_mem (key a ha sq fun _ _ => rfl) (key (a + d i) (add_mem_tors ha (tors_half.le (hd i)))
    (fun j => by rw [heisenbergCommutator_add_right, mul_pow, sq, du]; split_ifs <;> simp) fun j hj => by simp [heisenbergCommutator_add_right, du, hj]) using 1
  rw [heisenbergCommutator_add_right, du, if_pos rfl]; module

def riemannTheta₂ (θ G : (J → ℂ) → ℂ) (u v : J → ℂ) : ℂ := θ ((2⁻¹ : ℂ) • (u + v)) * G ((2⁻¹ : ℂ) • (u + -v))

theorem normalizedValue_rie_eq (u v : J → ℂ) : normalisedValue H (fun v => normalisedValue H (riemannTheta₂ θ G · v) u) v = riemannTheta₂ (normalisedValue (2 • H) θ) (normalisedValue (2 • H) G) u v := by
  simp only [riemannTheta₂, normalisedValue, herm_nsmul]
  rw [mul_mul_mul_comm, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; simp [map_ofNat]; ring

theorem shift_riemann (u v : J → ℂ) : shift H (t + t) (riemannTheta₂ θ G · v) u = riemannTheta₂ (shift (2 • H) t θ) (shift (2 • H) t G) u v ∧
    shift H (t + t) (riemannTheta₂ θ G u) v = riemannTheta₂ (shift (2 • H) t θ) (shift (2 • H) (-t) G) u v := by
  simp only [riemannTheta₂, shift_apply, herm_nsmul]
  constructor <;> rw [mul_mul_mul_comm, ← Complex.exp_add] <;>
    exact congrArg₂ (· * ·) (congrArg _ (by simp; ring)) (congrArg₂ (θ · * G ·) (by module) (by module))

theorem riemann_mem_theta (h1 : ∀ t ∈ L, heisenbergCommutator (2 • H) t a = 1) (aθ : ∀ z, AnalyticAt ℂ θ z) (aG : ∀ z, AnalyticAt ℂ G z)
    (eθ : ∀ t ∈ half L, shift (2 • H) t θ = heisenbergCommutator (2 • H) t a • θ) (eG : ∀ t ∈ half L, shift (2 • H) t G = heisenbergCommutator (2 • H) t a • G)
    (w : J → ℂ) : (riemannTheta₂ θ G · w) ∈ theta L H ∧ riemannTheta₂ θ G w ∈ theta L H := by
  have sm (b c : ℂ) (u v) : riemannTheta₂ (b • θ) (c • G) u v = c * b * riemannTheta₂ θ G u v := by simp only [riemannTheta₂, Pi.smul_apply, smul_eq_mul]; ring
  constructor <;> refine ⟨fun z => ((aθ _).comp (by fun_prop)).mul ((aG _).comp (by fun_prop)), fun t ht => funext fun z => ?_⟩ <;>
    obtain ⟨t, rfl⟩ : ∃ s, t = s + s := ⟨(2⁻¹ : ℂ) • t, by module⟩
  · rw [(shift_riemann _ _).1, eθ t ht, eG t ht, sm, ← heisenbergCommutator_add_left, h1 _ ht, one_mul]
  · rw [(shift_riemann _ _).2, eθ t ht, eG _ (neg_mem (mem_half.2 ht)), sm, heisenbergCommutator_neg_mul_eq_one, one_mul]

theorem half_mem_tors : a ∈ tors L → (2⁻¹ : ℂ) • a ∈ tors L := fun ⟨m, h, e⟩ => ⟨2 * m, by omega, by convert e using 1; module⟩

end ArtinSoluble.Z.K.Model.HalfPeriodEigenfunction
