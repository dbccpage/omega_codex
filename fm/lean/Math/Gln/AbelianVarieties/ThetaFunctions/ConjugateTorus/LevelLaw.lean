import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Basis
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.QuadraticFactor
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.Uniformization

namespace ConjugateThetaModels.J

open Matrix Five TorusPolarisation TorusPolarisation.T ThetaAlgebraization AnalyticThetaSeries.K Filter Topology ThetaTorsionValues
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))} {ϑ : (Fin g → ℂ) → ThetaIndex (Fin g) 4 → ℂ}

noncomputable def hermitianImForm (H : Matrix (Fin g) (Fin g) ℂ) : LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (hf H a b).im) (fun _ _ _ => by simp [hf, mulVec_add])
    (fun _ _ _ => by simp [hf, mulVec_smul]) (fun _ _ _ => by simp [hf]) fun _ _ _ => by simp [hf]

theorem posDef_and_hermitianImForm_int_of_theta (h : IsConjugateTorusGraph Ω σ Λ (StandardLattice₂ g) G) (t : ThetaFunctionalEquation Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (vec 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, hermitianImForm H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (adn_two_vec_four_of_sg h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.pos h.lat fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v hv => ?_)), a2⟩
  obtain ⟨L, l1, l2⟩ := exists_period_lattice_hvec_four h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from hv, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : vec 4 Ω a = σ.symm (c * c₀⁻¹) • vec 4 Ω 0 := funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.vec_eq, h.sg.vec_eq, smul_smul, ← eq_inv_smul_iff₀ (ex_ne _), smul_smul] at e
    have := (l2.inj _ _).1 ⟨_, e⟩
    rw [show per Ω 0 = 0 by ext; simp [per, cx, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.lat.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem nsmul_inv_natCast_smul₂ {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0) (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem mapsTo_lattice_and_surjective_mod_level (h : IsConjugateTorusGraph Ω σ Λ (StandardLattice₂ g) G) {n : ℕ} (hn : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ StandardLattice₂ g → (U a, a) ∈ G) : (∀ l ∈ StandardLattice₂ g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ StandardLattice₂ g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ StandardLattice₂ g := by
    simpa [nsmul_inv_natCast_smul₂ hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, nsmul_inv_natCast_smul₂ hn, map_nsmul, add_sub_cancel]

theorem exists_int_sym_of_mem_lattice {l l' : V (Fin g)} (h : l ∈ StandardLattice₂ g) (h' : l' ∈ StandardLattice₂ g) : ∃ k : ℤ, sym l l' = k := by
  obtain ⟨l, rfl⟩ := PeriodLatticeBasis.mem_standardLattice_iff_exists_lat.1 h
  obtain ⟨l', rfl⟩ := PeriodLatticeBasis.mem_standardLattice_iff_exists_lat.1 h'
  exact ⟨_, sym_lat _ _⟩

theorem ex_two_mul_eq_one_iff_real {t : ℝ} : ex (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem symplectic_dvd_iff_hermitianImForm_key {p : ℕ} (hp : p ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ StandardLattice₂ g → ∀ b, (16 * p) • b ∈ StandardLattice₂ g →
      σ (ex (16 * sym a b)) = ex (hermitianImForm H (U a) (U b))) {l l'} (h : l ∈ StandardLattice₂ g) (h' : l' ∈ StandardLattice₂ g) :
    (∃ k : ℤ, sym l l' = p * k) ↔ ∃ k : ℤ, hermitianImForm H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, nsmul_inv_natCast_smul₂ (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, nsmul_inv_natCast_smul₂ (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, sym_smul_left, sym_smul_right, smul_eq_mul] at this
  replace this : σ (ex (2 * (sym l l' / p : ℝ))) = ex (2 * (hermitianImForm H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := ex_two_mul_eq_one_iff_real.symm.trans (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans ex_two_mul_eq_one_iff_real)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem exists_eq_nsmul_of_sym_dvd {p : ℕ} {l : V (Fin g)} (h : l ∈ StandardLattice₂ g)
    (k : ∀ l' ∈ StandardLattice₂ g, ∃ k : ℤ, sym l l' = p * k) : ∃ l' ∈ StandardLattice₂ g, l = p • l' := by
  obtain ⟨x, rfl⟩ := PeriodLatticeBasis.mem_standardLattice_iff_exists_lat.1 h
  choose a ha using fun i => k _ (PeriodLatticeBasis.mem_standardLattice_iff_exists_lat.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (PeriodLatticeBasis.mem_standardLattice_iff_exists_lat.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [sym_lat] at ha hb
  refine ⟨_, PeriodLatticeBasis.mem_standardLattice_iff_exists_lat.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · simpa [lat] using ha i
  · simpa [lat] using hb i

theorem hol_exp_hermitian_mul (s : InSiegelHalfSpace₂ Ω) (h : H.IsHermitian)
    (k : ∀ a b, hermitianImForm H (N *ᵥ per Ω a) (N *ᵥ per Ω b) = 16 * sym a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : Hol Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      hf H (N *ᵥ per Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ per Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ per Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, hf (Nᴴ * H * N) z y = hf H (N *ᵥ z) (N *ᵥ y) := fun z y => by
    simp only [hf, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, q1, q2⟩ := HermitianQuadraticFactor.hol s (isHermitian_conjTranspose_mul_mul N h) fun a b => e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.exists_equiv
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : per Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • per Ω a := hP ▸ map_smul P _ _
  have e2 : cx ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • cx a.1 := by ext; simp [cx]
  simp only [← e1, q2, e, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem exp_hermitian_add_eq_ex_hermitianImForm (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * hf H (z + l) (z + l)) *
      Complex.exp (Real.pi * (hf H z l + hf H l l / 2)) =
    ex (hermitianImForm H z l) * Complex.exp (-(Real.pi / 2) * hf H z z) := by
  rw [ex, ← Complex.exp_add, ← Complex.exp_add, HermitianQuadraticFactor.hf_add, HermitianQuadraticFactor.hf_conj h z l]
  congr 1
  have := Complex.sub_conj (hf H z l)
  push_cast at this
  change _ = _ * ((hf H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def IsLevelTransformationLaw (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : V (Fin g) → ℂ) (n : ℕ)
    (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop :=
  (∀ l ∈ StandardLattice₂ g, U l ∈ StandardLattice₂ g) ∧ (∀ x ∈ StandardLattice₂ g, ∃ l ∈ StandardLattice₂ g, ∃ y ∈ StandardLattice₂ g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ StandardLattice₂ g → σ (ThetaSeriesValue Ω a) = F (U a) ∧
      ∀ b, n • b ∈ StandardLattice₂ g → σ (ex (sym a b)) = ex (sym (U a) (U b))

theorem exists_isLevelTransformationLaw_graph (s : InSiegelHalfSpace₂ Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ)
    (Γ : AddSubgroup (V (Fin g) × V (Fin g))), InSiegelHalfSpace₂ Ω' ∧ Hol Ω' 1 F ∧
    (∀ l ∈ StandardLattice₂ g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧ (∀ x, (x, 0) ∈ Γ → x ∈ StandardLattice₂ g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), IsLevelTransformationLaw Ω σ (d • F) n U ∧ ∀ a, n • a ∈ StandardLattice₂ g → (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := exists_cg s σ
  obtain ⟨H, ϑ, t, q1, q2, q3⟩ := h.quad
  obtain ⟨pd, it⟩ := posDef_and_hermitianImForm_int_of_theta h t q2
  have sc : ∀ z y, (hf ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * hermitianImForm H z y := fun z y => by
    simp [hf, hermitianImForm, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, b1, b2, b3, b4⟩ := exists_symplectic_period_matrix h.lat
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := q3 (16 * 1) (by omega)
      obtain ⟨u1, u2⟩ := mapsTo_lattice_and_surjective_mod_level h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := u2 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', a4, e⟩ := u2 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' a4
      obtain ⟨k, hk⟩ := (symplectic_dvd_iff_hermitianImForm_key one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using exists_int_sym_of_mem_lattice a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := b4 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := q3 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, u2⟩ := mapsTo_lattice_and_surjective_mod_level h (by have := hp.pos; omega) fun a ha => (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := u2 l hl
    obtain ⟨a', a3, rfl⟩ := exists_eq_nsmul_of_sym_dvd (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (symplectic_dvd_iff_hermitianImForm_key hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.exists_equiv
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : V (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ per Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b, hermitianImForm H (N *ᵥ per Ω' a) (N *ᵥ per Ω' b) = 16 * sym a b := fun a b => by
    rw [b3, sc]
    ring
  have ho := hol_exp_hermitian_mul s' t.herm c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 b1 b2
  have four : ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact nsmul_inv_natCast_smul₂ four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => b1 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, q1 _ (b2 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      exp_hermitian_add_eq_ex_hermitianImForm t.herm, c1, sym_smul_left, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := q3 (4 * n) (by omega)
  obtain ⟨u1, u2⟩ := mapsTo_lattice_and_surjective_mod_level h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ StandardLattice₂ g → (4 * n) • (4⁻¹ : ℝ) • a ∈ StandardLattice₂ g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => b1 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, y1, e⟩ := u2 _ (b2 x hx)
    exact ⟨l, l1, Ψ.symm y, b1 _ (by simpa using y1), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [AnalyticThetaSeries.K.vec, tr, show pt (0 : ThetaIndex (Fin g) 4) = 0 by ext <;> simp [pt], smul_smul] at this
    simpa [sym, ex_zero, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = ex (hermitianImForm H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, sym_smul_left, sym_smul_right] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end ConjugateThetaModels.J
