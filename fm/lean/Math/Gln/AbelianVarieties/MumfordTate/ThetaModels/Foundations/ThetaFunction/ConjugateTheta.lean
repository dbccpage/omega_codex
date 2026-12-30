import Mathlib.Data.Rat.Star
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.ConjugateForm
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.FrobeniusBasis

section
open Abc.ComplexTorus
namespace Abc.ThetaFunction.Conjugate

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × RealVector (Fin g))} {ϑ : (Fin g → ℂ) → LevelIndex (Fin g) 4 → ℂ}

noncomputable def imaginaryForm (H : Matrix (Fin g) (Fin g) ℂ) :
    LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (hermitianForm H a b).im) (fun _ _ _ => by
    simp [hermitianForm, mulVec_add])
    (fun _ _ _ => by simp [hermitianForm, mulVec_smul]) (fun _ _ _ => by
      simp [hermitianForm]) fun _ _ _ => by simp [hermitianForm]

theorem posDef_and_integral_of_conjugate (h : IsConjugateGraph Ω σ Λ (realLattice g) G)
    (t : IsNormalisedTheta Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (thetaCoordinate 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, imaginaryForm H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (additionLaw_thetaVector_four h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.posSemidef h.lat fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v hv => ?_)), a2⟩
  obtain ⟨L, l1, l2⟩ := exists_embeddedTorus_thetaVector_four h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from hv, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : thetaCoordinate 4 Ω a = σ.symm (c * c₀⁻¹) • thetaCoordinate 4 Ω 0 :=
      funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.thetaCoordinate_eq_smul_holomorphicCoordinate,
      h.sg.thetaCoordinate_eq_smul_holomorphicCoordinate, smul_smul,
      ← eq_inv_smul_iff₀ (expPiI_ne_zero _), smul_smul] at e
    have := (l2.inj _ _).1 ⟨_, e⟩
    rw [show periodPoint Ω 0 = 0 by
      ext; simp [periodPoint, complexOfReal, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.lat.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem nsmul_inv_cast_smul_cancel {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0)
    (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem map_lattice_mem_and_surjective_mod (h : IsConjugateGraph Ω σ Λ (realLattice g) G) {n : ℕ}
    (hn : n ≠ 0) {U : RealVector (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ realLattice g → (U a, a) ∈ G) : (∀ l ∈ realLattice g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ realLattice g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ realLattice g := by
    simpa [nsmul_inv_cast_smul_cancel hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, nsmul_inv_cast_smul_cancel hn, map_nsmul, add_sub_cancel]

theorem exists_int_symplectic_realLattice {l l' : RealVector (Fin g)} (h : l ∈ realLattice g)
    (h' : l' ∈ realLattice g) : ∃ k : ℤ, realSymplectic l l' = k := by
  obtain ⟨l, rfl⟩ := mem_integralLattice_iff.1 h
  obtain ⟨l', rfl⟩ := mem_integralLattice_iff.1 h'
  exact ⟨_, realSymplectic_latticeVector_eq_intCast _ _⟩

theorem exp_two_mul_eq_one_iff_int {t : ℝ} : expPiI (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [expPiI, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem symplectic_dvd_iff_form_dvd {p : ℕ} (hp : p ≠ 0) {U : RealVector (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ realLattice g → ∀ b, (16 * p) • b ∈ realLattice g →
      σ (expPiI (16 * realSymplectic a b)) = expPiI (imaginaryForm H (U a) (U b))) {l l'}
        (h : l ∈ realLattice g) (h' : l' ∈ realLattice g) :
    (∃ k : ℤ, realSymplectic l l' = p * k) ↔ ∃ k : ℤ,
      imaginaryForm H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, nsmul_inv_cast_smul_cancel (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, nsmul_inv_cast_smul_cancel (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, realSymplectic_smul_fst, realSymplectic_smul_snd,
    smul_eq_mul] at this
  replace this :
    σ (expPiI (2 * (realSymplectic l l' / p : ℝ))) = expPiI
    (2 * (imaginaryForm H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := exp_two_mul_eq_one_iff_int.symm.trans
    (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans exp_two_mul_eq_one_iff_int)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem exists_eq_nsmul_of_symplectic_dvd {p : ℕ} {l : RealVector (Fin g)} (h : l ∈ realLattice g)
    (k : ∀ l' ∈ realLattice g, ∃ k : ℤ, realSymplectic l l' = p * k) :
      ∃ l' ∈ realLattice g, l = p • l' := by
  obtain ⟨x, rfl⟩ := mem_integralLattice_iff.1 h
  choose a ha using fun i => k _ (mem_integralLattice_iff.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (mem_integralLattice_iff.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [realSymplectic_latticeVector_eq_intCast] at ha hb
  refine ⟨_, mem_integralLattice_iff.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i =>
    ?_)⟩
  · simpa [latticeVector] using ha i
  · simpa [latticeVector] using hb i

theorem holomorphic_gaussian_mul_comp (s : IsPeriodMatrix Ω) (h : H.IsHermitian)
    (k : ∀ a b, imaginaryForm H (N *ᵥ periodPoint Ω a) (N *ᵥ periodPoint Ω b) = 16 * realSymplectic
      a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : IsHolomorphicSection Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      hermitianForm H (N *ᵥ periodPoint Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ periodPoint Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ periodPoint Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, hermitianForm (Nᴴ * H * N) z y = hermitianForm H (N *ᵥ z) (N *ᵥ y) :=
    fun z y => by
    simp only [hermitianForm, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, q1, q2⟩ :=
    exists_differentiable_hermitianForm_period s (isHermitian_conjTranspose_mul_mul N h) fun a b =>
    e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.exists_continuousLinearEquiv_periodMap
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : periodPoint Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • periodPoint Ω a := hP ▸ map_smul P _ _
  have e2 : complexOfReal ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • complexOfReal a.1 := by
    ext; simp [complexOfReal]
  simp only [← e1, q2, e, expPiI, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem gaussian_add_mul_factor_eq (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * hermitianForm H (z + l) (z + l)) *
      Complex.exp (Real.pi * (hermitianForm H z l + hermitianForm H l l / 2)) =
    expPiI (imaginaryForm H z l) * Complex.exp (-(Real.pi / 2) * hermitianForm H z z) := by
  rw [expPiI, ← Complex.exp_add, ← Complex.exp_add, hermitianForm_add_add, hermitianForm_conj h z l]
  congr 1
  have := Complex.sub_conj (hermitianForm H z l)
  push_cast at this
  change _ = _ * ((hermitianForm H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def LevelLaw (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : RealVector (Fin g) → ℂ) (n : ℕ)
    (U : RealVector (Fin g) →ₗ[ℝ] RealVector (Fin g)) : Prop :=
  (∀ l ∈ realLattice g, U l ∈ realLattice g) ∧ (∀ x ∈ realLattice g, ∃ l ∈ realLattice g,
    ∃ y ∈ realLattice g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ realLattice g → σ (realTheta Ω a) = F (U a) ∧
      ∀ b, n • b ∈ realLattice g →
        σ (expPiI (realSymplectic a b)) = expPiI (realSymplectic (U a) (U b))

theorem exists_conjugate_section_graph (s : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : RealVector (Fin g) → ℂ)
    (Γ : AddSubgroup (RealVector (Fin g) × RealVector (Fin g))), IsPeriodMatrix Ω' ∧
      IsHolomorphicSection Ω' 1 F ∧
    (∀ l ∈ realLattice g, ∀ x, F (x + 4 • l) = expPiI (4 * realSymplectic x l) * F x) ∧
      (∀ x, (x, 0) ∈ Γ → x ∈ realLattice g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), LevelLaw Ω σ (d • F) n U ∧ ∀ a, n • a ∈ realLattice g →
      (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := exists_conjugate_torus_graph s σ
  obtain ⟨H, ϑ, t, q1, q2, q3⟩ := h.exists_normalised_theta
  obtain ⟨pd, it⟩ := posDef_and_integral_of_conjugate h t q2
  have sc : ∀ z y, (hermitianForm ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * imaginaryForm H z y :=
    fun z y => by
    simp [hermitianForm, imaginaryForm, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, b1, b2, b3, b4⟩ := exists_periodMatrix_of_riemann_form h.lat
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := q3 (16 * 1) (by omega)
      obtain ⟨u1, u2⟩ := map_lattice_mem_and_surjective_mod h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := u2 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', a4, e⟩ := u2 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' a4
      obtain ⟨k, hk⟩ :=
        (symplectic_dvd_iff_form_dvd one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using exists_int_symplectic_realLattice a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := b4 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := q3 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, u2⟩ := map_lattice_mem_and_surjective_mod h (by have := hp.pos; omega) fun a ha =>
      (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := u2 l hl
    obtain ⟨a', a3, rfl⟩ := exists_eq_nsmul_of_symplectic_dvd (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (symplectic_dvd_iff_form_dvd hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j,
        ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.exists_continuousLinearEquiv_periodMap
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : RealVector (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ periodPoint Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b,
    imaginaryForm H (N *ᵥ periodPoint Ω' a) (N *ᵥ periodPoint Ω' b) = 16 * realSymplectic a b :=
    fun a b => by
    rw [b3, sc]
    ring
  have ho := holomorphic_gaussian_mul_comp s' t.herm c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 b1 b2
  have four : ∀ x : RealVector (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact nsmul_inv_cast_smul_cancel four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => b1 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, q1 _ (b2 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      gaussian_add_mul_factor_eq t.herm, c1, realSymplectic_smul_fst, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := q3 (4 * n) (by omega)
  obtain ⟨u1, u2⟩ := map_lattice_mem_and_surjective_mod h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ realLattice g → (4 * n) • (4⁻¹ : ℝ) • a ∈ realLattice g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => b1 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, y1, e⟩ := u2 _ (b2 x hx)
    exact ⟨l, l1, Ψ.symm y, b1 _ (by simpa using y1), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [thetaCoordinate, levelTranslate, show realCharacteristic (0 : LevelIndex (Fin g) 4) = 0 by
      ext <;> simp [realCharacteristic], smul_smul] at this
    simpa [realSymplectic, expPiI_zero, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = expPiI (imaginaryForm H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, realSymplectic_smul_fst, realSymplectic_smul_snd] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end Abc.ThetaFunction.Conjugate

end

section
open Abc.ComplexTorus Abc.Galois
namespace Abc.ThetaFunction.Conjugate

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgNumberField}
  {e : AlgNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealVector (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealVector (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : RealVector (Fin g) → ℂ}

theorem exists_nsmul_mem_realLattice_of_isRat {a : RealVector (Fin g)} (h : IsRationalVector a) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ realLattice g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, mem_integralLattice_iff.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem exists_conjugate_section_ne_zero (s : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : RealVector (Fin g) → ℂ), IsPeriodMatrix Ω' ∧
    IsHolomorphicSection Ω' 1 F ∧ (∀ l ∈ realLattice g, ∀ x,
      F (x + 4 • l) = expPiI (4 * realSymplectic x l) * F x) ∧
    (∃ x, IsRationalVector x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, LevelLaw Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := exists_conjugate_section_graph s σ
  obtain ⟨a, a1, a2⟩ :=
    dense_isRationalVector.exists_mem_open
    (isOpen_ne_fun s.isHolomorphicSection_realTheta.continuous
    (continuous_const (y := 0))) (Function.ne_iff.1 s.realTheta_ne_zero)
  obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_realLattice_of_isRat a1
  have mo : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ realLattice g → (k * n) • a ∈ realLattice g :=
    fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, u2⟩, u3⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (u2 a (by rw [mul_comm]; exact mo _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by
    simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (mem_integralLattice_iff.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, v4⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (nsmul_inv_cast_smul_cancel (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (v4 c (mo n hm)) (u3 c hm))
  have e1 := (v3 ((4 * m) • c) (mo n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := exists_int_symplectic_realLattice (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), expPiI_congr (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, realSymplectic_smul_fst] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, realSymplectic_smul_snd, hi]
      push_cast
      ring), expPiI_zero, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have mo' : ∀ {a}, n • a ∈ realLattice g → (n * (m * (4 * m))) • a ∈ realLattice g := fun e => by
    rw [mul_comm]
    exact mo _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (mo' ha)).1, fun b hb =>
    (v3 a (mo' ha)).2 b (mo' hb)⟩⟩
  obtain ⟨l, b1, y, b2, e⟩ := v2 x hx
  exact ⟨l, b1, _, nsmul_mem b2 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem exists_sign_translate_conjugate_section (s : IsPeriodMatrix Ω) (p : ∀ l ∈ realLattice g,
    ∀ x, F (x + 4 • l) = expPiI (4 * realSymplectic x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : LevelLaw Ω σ F n U) {b} (hb : b ∈ realLattice g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ realLattice g → levelTranslate 1 b F x = ε * F x := by
  obtain ⟨u1, u2, u3⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := u2 b hb
  obtain ⟨k, rfl⟩ := mem_integralLattice_iff.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, a4, e⟩ := u2 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (nsmul_inv_cast_smul_cancel hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.levelTranslate_latticeVector_realTheta k) a)
  rw [levelTranslate, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul,
    (u3 a a3).1,
    (u3 _ (nsmul_mem a1 n)).2 a a3, (u3 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have m2 := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (latticeVector k) = β, U a = y, n • l₂ = l₃ at c1 m m2 ⊢
  obtain ⟨i, hi⟩ := exists_int_symplectic_realLattice m a4
  obtain ⟨j, hj⟩ := exists_int_symplectic_realLattice m m2
  obtain ⟨o, ho⟩ := exists_int_symplectic_realLattice m2 a4
  rw [levelTranslate, add_add_add_comm, ← smul_add, p _ (add_mem a4 m2), p _ a4,
    mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← expPiI_add, ← expPiI_add]
  congr 1
  refine expPiI_congr (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, realSymplectic_add_fst, realSymplectic_add_snd,
    realSymplectic_smul_fst,
    realSymplectic_smul_snd, hi, hj, ho, realSymplectic_eq_neg_swap (a := l₃) (b := y)]
  push_cast
  ring

theorem exists_section_conjugate_theta (h : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, IsPeriodMatrix Ω' ∧ IsSignSection Ω' (integralLattice _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : RatVector (Fin g) →ₗ[ℚ] RatVector (Fin g), (∀ l ∈ integralLattice _,
      U l ∈ integralLattice _) ∧ ∀ a, N • a ∈ integralLattice _ →
      σ (realTheta Ω (toRealVector a)) = F (toRealVector (U a)) ∧
        ∀ b, N • b ∈ integralLattice _ →
          σ (expPiI (ratSymplectic a b : ℚ)) = expPiI (ratSymplectic (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, x2⟩, k⟩ := exists_conjugate_section_ne_zero h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_realLattice_of_isRat x1
    refine ⟨levelTranslate 1 (toRealVector b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ :=
        exists_sign_translate_conjugate_section h p m0 hU (ratCast_mem_realLattice_iff.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ x2]
    · refine Continuous.ext_on dense_isRationalVector (h1.levelTranslate s _).continuous
        (h1.smul _).continuous
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := exists_nsmul_mem_realLattice_of_isRat hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := exists_sign_translate_conjugate_section h p (by
        positivity) hU (ratCast_mem_realLattice_iff.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ x2]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, u2⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := exists_rational_restriction_of_maps_realLattice u1
    have e : ∀ a b : RatVector (Fin g),
      ((ratSymplectic a b : ℚ) : ℂ) = (realSymplectic (toRealVector a) (toRealVector b) : ℝ) :=
      fun a b => by
      simp [realSymplectic, ratSymplectic, toRealVector, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (u2 _ (nsmul_mem_realLattice_iff.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1,
        (u2 _ (nsmul_mem_realLattice_iff.2 ha)).2 _ (nsmul_mem_realLattice_iff.2 hb)]⟩⟩

theorem isAlgebraicTheta_of_continuous_law {c E θ} {Φ : AbsGalois M →* AddMonoid.End
    (RatVector (Fin g) ⧸ integralLattice (Fin g))} (h : IsComplexModel e Ω c E θ)
    (hc : c ≠ 0) (k : HasContinuousLaw E θ Φ)
    (u : ∃ m, ∀ g : AbsGalois M, IsInertiaAbove m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    IsAlgebraicTheta E θ Φ := by
  refine ⟨fun r hr => IsThetaValues.of_map e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.th] using riemann_relations_theta h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable AlgNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_complex_comp_eq e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, f3⟩ := exists_section_conjugate_theta h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [levelTranslate, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (f3 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.th, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end Abc.ThetaFunction.Conjugate

end
