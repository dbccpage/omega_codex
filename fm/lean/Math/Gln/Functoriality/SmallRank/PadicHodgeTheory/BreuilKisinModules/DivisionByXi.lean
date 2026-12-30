import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

namespace BreuilKisin.BoundedProjections
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev i0 : Ainf p →+* B0 p := iB ℤ_[p]
abbrev f0 : B0 p →+* B0 p := fB ℤ_[p]
abbrev Sm (m : ℕ) (y : B0 p) : Prop := IsPowMultipleOfAmax p ℤ_[p] m y

theorem iR_padicInt_bijective₂ (hF : T.Fn p) : Function.Bijective (iR p ℤ_[p]) := by
  have h := ((hF ℤ_[p] ⟨inferInstance, inferInstance⟩).2 1 (Module.Basis.singleton (Fin 1) ℤ_[p])).R
  have e : (fun b : Fin 1 → Ainf p => ∑ i, aR p ℤ_[p] (Module.Basis.singleton (Fin 1) ℤ_[p] i) *
      iR p ℤ_[p] (b i)) = iR p ℤ_[p] ∘ (Equiv.funUnique (Fin 1) (Ainf p)) := by
    funext b; simp
  rw [e] at h
  exact (Equiv.bijective_comp _ _).1 h
theorem i0_inj (hF : T.Fn p) : Function.Injective (i0 (p := p)) :=
  (completedAinf_to_bmaxPlus_injective coef_padicInt₂).comp (iR_padicInt_bijective₂ hF).1
theorem f_i (a : Ainf p) : f0 (i0 a) = i0 (φA a) :=
  (Mor.morphism_map_toBmax _ _).trans (congrArg _ (Mor.morphism_map_ainf _ _))
theorem g_i (g : Γ p) (a : Ainf p) : gB ℤ_[p] g (i0 a) = i0 (σA g a) :=
  (Mor.morphism_map_toBmax _ _).trans (congrArg _ (Mor.morphism_map_ainf _ _))
theorem iterate_frobenius_i0 (m : ℕ) (a : Ainf p) : f0^[m] (i0 a) = i0 (Φ m a) := by
  rw [← Φ_eq]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f_i]
theorem φΨ (a : Ainf p) : φA (Ψ 1 a) = a := (Φ_eq 1 _).trans (ΦΨ 1 a)
theorem Ψφ (a : Ainf p) : Ψ 1 (φA a) = a := (congrArg _ (Φ_eq 1 _)).trans (ΨΦ 1 a)
theorem φΨs (m : ℕ) (a : Ainf p) : φA (Ψ (m + 1) a) = Ψ m a :=
  WittVector.ext fun _ => tiltRoot_succ_pow m _
theorem p_ne : (p : B0 p) ≠ 0 := isUnit_p_bmaxPlusWithCoefficients.ne_zero

theorem small_zero₂ (m : ℕ) : Sm m (0 : B0 p) := ⟨0, by simp⟩
theorem small_add₂ {m : ℕ} {x y : B0 p} (h : Sm m x) (h' : Sm m y) : Sm m (x + y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨a + b, by rw [map_add, mul_add]⟩
theorem small_mul₃ {m n : ℕ} {x y : B0 p} (h : Sm m x) (h' : Sm n y) : Sm (m + n) (x * y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨a * b, by rw [map_mul]; ring⟩
theorem small_mul_of_small_zero {n : ℕ} {x y : B0 p} (h : Sm 0 x) (h' : Sm n y) : Sm n (x * y) := by
  simpa using small_mul₃ h h'
theorem small_zero_i0 (a : Ainf p) : Sm 0 (i0 a) := ⟨aM p _ (iR p _ a), by rw [pow_zero, one_mul]; rfl⟩
theorem small_prime_pow (k : ℕ) : Sm k ((p : B0 p) ^ k) := ⟨1, by simp⟩
theorem small_mono₃ {m n : ℕ} (h : m ≤ n) {x : B0 p} (h' : Sm n x) : Sm m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a, rfl⟩ := h'
  exact ⟨p ^ k * a, by simp [pow_add, mul_assoc]⟩
theorem small_sum₂ {m : ℕ} {ι : Type} (s : Finset ι) {x : ι → B0 p} (h : ∀ i ∈ s, Sm m (x i)) :
    Sm m (∑ i ∈ s, x i) := Finset.sum_induction _ _ (fun _ _ => small_add₂) (small_zero₂ m) h
theorem small_of_small_prime_pow_mul {m k : ℕ} {x : B0 p} (h : Sm (k + m) ((p : B0 p) ^ k * x)) : Sm m x := by
  obtain ⟨a, e⟩ := h
  exact ⟨a, mul_left_cancel₀ (pow_ne_zero k p_ne) (by rw [e]; ring)⟩
theorem exists_small_prime_pow_mul (x : B0 p) : ∃ c : ℕ, Sm 0 ((p : B0 p) ^ c * x) := by
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB x
  exact ⟨n, z, by rw [e, pow_zero, one_mul]⟩
theorem exists_forall_small_prime_pow_mul {ι : Type} [Finite ι] (x : ι → B0 p) : ∃ c : ℕ, ∀ i, Sm 0 ((p : B0 p) ^ c * x i) := by
  choose c hc using fun i => exists_small_prime_pow_mul (x i)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, fun i => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hC ⟨i, rfl⟩)
  rw [pow_add, mul_assoc]
  exact small_mul_of_small_zero (small_mono₃ (Nat.zero_le _) (small_prime_pow k)) (hc i)
theorem eq_zero_of_small_all {x : B0 p} (h : ∀ k, Sm k x) : x = 0 := by
  obtain ⟨z, rfl⟩ := h 0
  rw [M_haus (z := z) fun n => ?_, map_zero, mul_zero]
  obtain ⟨w, e⟩ := h n
  exact ⟨w, amax_to_bmaxPlus_injective (by simpa using e)⟩
theorem mem_ideal_pow_of_small (hF : T.Fn p) {k : ℕ} {a : Ainf p} (h : Sm k (i0 a)) : a ∈ J0 p ^ k := by
  obtain ⟨z, e⟩ := h
  have h1 : iR p ℤ_[p] a ∈ CompletedAinfIdeal p ℤ_[p] ^ k := aM_dvd coef_padicInt₂ ⟨z, amax_to_bmaxPlus_injective (by
    rw [map_mul, map_pow, map_natCast, ← e]; rfl)⟩
  rwa [CompletedAinfIdeal, ← Ideal.map_pow, ← mem_comap, comap_map_of_bijective _ (iR_padicInt_bijective₂ hF)] at h1
theorem xi_div {k : ℕ} {y : B0 p} (h : xiBdRPlus p ^ k ∣ ιp y) : i0 (xi p) ^ k ∣ y := by
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB y
  have h1 : xiD p ℤ_[p] ^ k ∣ io coef_padicInt₂ (mB p _ z) := by
    rw [← e, map_mul]; exact ((dvd_ι k y).1 h).mul_left _
  obtain ⟨w, hw⟩ := (xiD_pow_dvd_io_mB_iff coef_padicInt₂ k z).1 h1
  have h2 : (p : B0 p) * mB p _ (TM p ℤ_[p]) = i0 (xi p) := by
    have := congrArg (mB p ℤ_[p]) (p_mul_TM_eq_aM_xR (p := p) (A := ℤ_[p]))
    rw [map_mul, map_natCast] at this; exact this
  refine ((isUnit_p_bmaxPlusWithCoefficients.pow (k + n)).dvd_mul_left).1 ⟨mB p _ w, ?_⟩
  rw [pow_add, mul_assoc, e, hw, ← h2, map_mul, map_pow]; ring

theorem i_mem {K : PadicCoeffField p} {v : Fl p} {s : Ainf p} (h : s ∈ Sfr K v) : i0 s ∈ RigidDiscClosure K v :=
  fun k => ⟨0, i0 s, s, h, by simp, by rw [sub_self]; exact small_zero₂ k⟩

theorem exists_mulVec_eq_smul_iff₂ {D : Type} [CommRing D] {n : ℕ} (P G g W : Matrix (Fin n) (Fin n) D) (M : GL (Fin n) D)
    (Δ : Matrix (Fin n) (Fin n) D) {π x : D} (hπ : IsUnit π) (h : P = M.val * Δ * G)
    (hg : π • G = g + x • W) (y : Fin n → D) :
    (∃ w, P *ᵥ y = x • w) ↔ ∃ w, Δ *ᵥ (g *ᵥ y) = x • w := by
  have e : π • P *ᵥ y = M.val *ᵥ (Δ *ᵥ (g *ᵥ y)) + x • (M.val * Δ * W) *ᵥ y := by
    rw [← Matrix.smul_mulVec, h, ← Matrix.mul_smul, hg, Matrix.mul_add, Matrix.add_mulVec,
      Matrix.mul_smul, Matrix.smul_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  obtain ⟨u, rfl⟩ := hπ
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨M⁻¹.val *ᵥ (u.val • w - (M.val * Δ * W) *ᵥ y), ?_⟩
    rw [← Matrix.mulVec_smul, smul_sub, smul_comm, ← hw, e, add_sub_cancel_right,
      Matrix.mulVec_mulVec _ M⁻¹.val, Units.inv_mul, Matrix.one_mulVec]
  · rintro ⟨w, hw⟩
    refine ⟨u⁻¹.val • (M.val *ᵥ w + (M.val * Δ * W) *ᵥ y), ?_⟩
    rw [smul_comm, smul_add, ← Matrix.mulVec_smul, ← hw, ← e, smul_smul, Units.inv_mul, one_smul]

theorem hodge1 {K : PadicCoeffField p} (hU : FiniteDimensional ℚ_[p] K) {N h : ℕ} {ρ} (π : Per K N h ρ) :
    ∃ (γ : GL (Fin N) (Qp p)) (M : GL (Fin N) (BdRPlus p)) (lam : Fin N → ℕ), (∀ i j, γ⁻¹.val i j ∈ K) ∧
    π.P.map ιp * γ.val.map (fD p) = M.val * Matrix.diagonal fun l => aD p (xi p) ^ lam l := by
  obtain ⟨w, hw⟩ := associated_tBdRPlus_xi (p := p)
  obtain ⟨γ, M, lam, -, hγ, hM⟩ := core (bdRPlusProperties_holds p) N h K.fixingSubgroup (π.P.map ιp)
    (w.val ^ h • π.Q.map ιp) K.fixingSubgroup_isOpen (by
      rw [Matrix.mul_smul, ← Matrix.map_mul, π.PQ, map_smul_one, smul_smul, map_pow, ← mul_pow, mul_comm,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact congrArg (fun x => x ^ h • _) hw)
    fun g hg => ⟨Matrix.GeneralLinearGroup.map (ιp.comp (aB _)) (ρ g), by
      have := congrArg (·.map ιp) (π.inv g hg)
      simp only [Matrix.map_mul] at this
      refine Eq.trans ?_ this
      congr 1
      ext i j
      exact (ιp_σ _ _).symm⟩
  rw [← coe_algClosureToBdRPlus] at hM
  refine ⟨γ, M, lam, fun i j => ?_, hM⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  rintro ⟨g, hg⟩
  have h1 := congrArg (·.map (g : Qp p →+* Qp p)) γ.mul_inv
  simp only [Matrix.map_mul, RingHom.coe_coe, hγ g hg] at h1
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h1
  exact congrFun (congrFun (Units.inv_eq_of_mul_eq_one_right h1).symm i) j
theorem hodge2 {K : PadicCoeffField p} {u : Fl p} (hU : Un K u) (hS : T.BreuilKisinRing p K u) {N h : ℕ} {ρ}
    (π : Per K N h ρ) : ∃ (g : Fin N → Fin N → Ainf p) (lam : Fin N → ℕ), (∀ i j, g i j ∈ Sfr K u) ∧
    ∀ y, (∃ w, π.P.map ιp *ᵥ y = xiBdRPlus p ^ h • w) ↔ ∃ w, (Matrix.diagonal fun l => aD p (xi p) ^ lam l) *ᵥ
      ((Matrix.of fun i j => aD p (g i j)) *ᵥ y) = xiBdRPlus p ^ h • w := by
  obtain ⟨S, hSe⟩ := hS.ring 1 one_pos
  rw [pow_one] at hSe
  have mS : ∀ {a}, a ∈ S → a ∈ Sfr K u := fun h => hSe ▸ h
  have Sm' : ∀ {a}, a ∈ Sfr K u → a ∈ S := fun h => by rwa [← hSe] at h
  obtain ⟨γ, M, lam, hK, hM⟩ := hodge1 hU.1 π
  choose k s hs hd using fun ij : Fin N × Fin N => hS.rat _ (hK ij.1 ij.2) h
  obtain ⟨C, hC⟩ := (Set.finite_range k).bddAbove
  have : ∀ i j, ∃ s ∈ S, ∃ W, (p : BdRPlus p) ^ C * fD p (γ⁻¹.val i j) = aD p s + xiBdRPlus p ^ h * W := fun i j => by
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (hC ⟨(i, j), rfl⟩)
    obtain ⟨W, hW⟩ := hd (i, j)
    refine ⟨p ^ d * s (i, j), mul_mem (pow_mem (natCast_mem _ _) _) (Sm' (hs _)), p ^ d * W, ?_⟩
    rw [← coe_algClosureToBdRPlus] at hW
    rw [e, map_mul, map_pow, map_natCast]
    linear_combination (p : BdRPlus p) ^ d * hW
  choose g hg W hW using this
  exact ⟨g, lam, fun i j => mS (hg i j), exists_mulVec_eq_smul_iff₂ (π.P.map ιp) (γ⁻¹.val.map (fD p)) (Matrix.of fun i j => aD p (g i j)) (Matrix.of W) M
    _ (G.isUnit_p_bdRPlus.pow C) (x := xiBdRPlus p ^ h) (by
      rw [← hM, Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.mul_one]) (Matrix.ext fun i j => hW i j)⟩
theorem hodge {K : PadicCoeffField p} {u : Fl p} (hU : Un K u) (hS : T.BreuilKisinRing p K u) {N h : ℕ} {ρ}
    (π : Per K N h ρ) (l : B0 p →+ B0 p) (hl : ∀ s ∈ Sfr K u, ∀ b, l (i0 s * b) = i0 s * l b)
    (c : Fin N → B0 p) (hc : ∀ i, i0 (xi p) ^ h ∣ (π.P *ᵥ c) i) (i : Fin N) :
    xiBdRPlus p ^ h ∣ ιp ((π.P *ᵥ fun j => l (c j)) i) := by
  obtain ⟨S, hSe⟩ := hS.ring 1 one_pos
  rw [pow_one] at hSe
  have mS : ∀ {a}, a ∈ S → a ∈ Sfr K u := fun h => hSe ▸ h
  have Sm' : ∀ {a}, a ∈ Sfr K u → a ∈ S := fun h => by rwa [← hSe] at h
  obtain ⟨g, lam, hg, key⟩ := hodge2 hU hS π
  obtain ⟨E, hE, hEx⟩ := hS.eis
  have hEi := hEx.map (i0 (p := p))
  have e1 : ∀ (y : Fin N → B0 p) i, (π.P.map ιp *ᵥ (ιp ∘ y)) i = ιp ((π.P *ᵥ y) i) :=
    fun y i => (RingHom.map_mulVec _ _ _ _).symm
  have e2 : ∀ (y : Fin N → B0 p) i, ((Matrix.diagonal fun l => aD p (xi p) ^ lam l) *ᵥ
      ((Matrix.of fun i j => aD p (g i j)) *ᵥ (ιp ∘ y))) i =
      ιp (i0 (xi p) ^ lam i * ∑ j, i0 (g i j) * y j) := fun y i => by
    have : ∀ a, ιp (i0 a) = aD p a := ιp_i
    rw [Matrix.mulVec_diagonal, map_mul, map_pow, this, map_sum]
    simp only [map_mul, this]; rfl
  obtain ⟨w1, h1⟩ := (key (ιp ∘ c)).1 (by
    choose w hw using hc
    refine ⟨ιp ∘ w, funext fun i => ?_⟩
    rw [e1, hw, map_mul, map_pow]; exact congrArg (fun x => x ^ h * _) (ιp_i _))
  have h2 : ∀ i, i0 (xi p) ^ h ∣ i0 (xi p) ^ lam i * ∑ j, i0 (g i j) * l (c j) := fun i => by
    have h3 : i0 (xi p) ^ h ∣ i0 (xi p) ^ lam i * ∑ j, i0 (g i j) * c j :=
      xi_div (by rw [← e2, h1]; exact dvd_mul_right _ _)
    rw [← (hEi.pow_pow (n := h)).dvd_iff_dvd_left,
      ← ((hEi.pow_pow (n := lam i)).mul_right _).dvd_iff_dvd_right] at h3 ⊢
    obtain ⟨d, hd⟩ := h3
    have h4 := congrArg l hd
    rw [← map_pow, ← map_pow, hl _ (mS (pow_mem (Sm' hE) _)), hl _ (mS (pow_mem (Sm' hE) _)), map_sum,
      Finset.sum_congr rfl fun j _ => hl _ (hg i j) _, map_pow, map_pow] at h4
    exact ⟨_, h4⟩
  obtain ⟨w2, h3⟩ := (key (ιp ∘ fun j => l (c j))).2 (by
    choose w hw using h2
    refine ⟨ιp ∘ w, funext fun i => ?_⟩
    rw [e2, hw, map_mul, map_pow]; exact congrArg (fun x => x ^ h * _) (ιp_i _))
  rw [← e1, h3]; exact dvd_mul_right _ _
end
end BreuilKisin.BoundedProjections
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

namespace BreuilKisin.BoundedProjections
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {u : Fl p} {N h : ℕ}

theorem l_mat {v : Fl p} {l : B0 p →+ B0 p} (hl : IsBoundedPowerSeriesFunctional K v l) {d : ℕ} (A : Matrix (Fin N) (Fin d) (B0 p))
    (hA : ∀ i j, A i j ∈ RigidDiscClosure K v) (y : Fin d → B0 p) : l ∘ (A *ᵥ y) = A *ᵥ (l ∘ y) := by
  funext i
  simp only [Function.comp, Matrix.mulVec, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => hl.lin _ (hA i j) _
theorem mv {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ} (A : Matrix (Fin N) (Fin d) R)
    (y : Fin d → R) : f ∘ (A *ᵥ y) = A.map f *ᵥ (f ∘ y) := funext fun _ => RingHom.map_mulVec _ _ _ _
theorem mu_ne : mu p ≠ 0 := fun h => mu_c0 (p := p) (by rw [h, map_zero])
theorem i0_mu_ne_zero : i0 (mu p) ≠ 0 := fun h => tBmax_ne_zero (t_mu.eq_zero_iff.2 h)

section
variable {P : Matrix (Fin N) (Fin N) (B0 p)} (b : Bs h P)
theorem basis_mul_eq_mu_pow_smul_one : b.Y * b.Z = mu p ^ h • (1 : Matrix (Fin N) (Fin N) _) :=
  mul_comm_of_smul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ mu_ne)) b.ZY
theorem Z_inj {x y : Fin N → B0 p} (e : b.Z.map i0 *ᵥ x = b.Z.map i0 *ᵥ y) : x = y := by
  have := congrArg (b.Y.map i0 *ᵥ ·) e
  simp only [Matrix.mulVec_mulVec, ← Matrix.map_mul, basis_mul_eq_mu_pow_smul_one, map_smul_one, Matrix.smul_mulVec,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, map_pow] at this
  exact smul_right_injective _ (pow_ne_zero h i0_mu_ne_zero) this
theorem Z_map_mul_left_cancel {x y : Matrix (Fin N) (Fin N) (B0 p)} (e : b.Z.map i0 * x = b.Z.map i0 * y) : x = y := by
  ext i j
  exact congrFun (Z_inj b (x := fun i => x i j) (y := fun i => y i j)
    (funext fun k => congrFun (congrFun e k) j)) i
theorem mul_inv_eq_basis_map_inclusion : P * b.X⁻¹.val = b.Z.map i0 := by 
  rw [Units.mul_inv_eq_iff_eq_mul, b.ZX]
end
theorem matrix_map_i0_map_frobenius {d : ℕ} (A : Matrix (Fin N) (Fin d) (Ainf p)) : (A.map i0).map f0 = (A.map φA).map i0 :=
  Matrix.ext fun _ _ => f_i _
variable {ρ : Γ p → GL (Fin N) ℤ_[p]} (π : Per K N h ρ) (b : Bs h π.P)
theorem basis_frobenius_intertwine : b.X.val * π.A0.val = b.𝒜.map i0 * b.X.val.map f0 := by
  refine Z_map_mul_left_cancel b ?_
  rw [← Matrix.mul_assoc, b.ZX, ← π.phi, ← Matrix.mul_assoc, ← Matrix.map_mul, ← b.phi, ← matrix_map_i0_map_frobenius,
    ← Matrix.map_mul, b.ZX]
theorem frobenius_matrix_mul_inv_eq : π.A0.val * b.X⁻¹.val.map f0 = b.X⁻¹.val * b.𝒜.map i0 := by
  rw [← Units.inv_mul_cancel_left b.X (π.A0.val * _), ← Matrix.mul_assoc b.X.val, basis_frobenius_intertwine,
    Matrix.mul_assoc (b.𝒜.map _), ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

def ConjugatedFunctional (l : B0 p →+ B0 p) (a : Fin N → Ainf p) : Fin N → B0 p :=
  b.X.val *ᵥ (l ∘ (b.X⁻¹.val *ᵥ (i0 ∘ a)))
def IsFrobeniusIterateBounded (m : ℕ) (β w : B0 p) : Prop := ∃ z, w = f0^[m] z ∧ Sm 0 (β * z)
theorem iterate_frobenius_eq (m : ℕ) : f0^[m] = ⇑((f0 (p := p)) ^ m) := (RingHom.coe_pow _ _).symm
theorem IsFrobeniusIterateBounded.add {m : ℕ} {β x y : B0 p} (h : IsFrobeniusIterateBounded m β x) (h' : IsFrobeniusIterateBounded m β y) : IsFrobeniusIterateBounded m β (x + y) := by
  obtain ⟨a, rfl, ha⟩ := h; obtain ⟨c, rfl, hc⟩ := h'
  exact ⟨a + c, by rw [iterate_frobenius_eq, map_add], mul_add β a c ▸ small_add₂ ha hc⟩
theorem IsFrobeniusIterateBounded.sum {m : ℕ} {β : B0 p} {ι : Type} (s : Finset ι) {x : ι → B0 p} (h : ∀ i, IsFrobeniusIterateBounded m β (x i)) :
    IsFrobeniusIterateBounded m β (∑ i ∈ s, x i) := Finset.sum_induction _ _ (fun _ _ => IsFrobeniusIterateBounded.add)
  ⟨0, by rw [iterate_frobenius_eq, map_zero], by rw [mul_zero]; exact small_zero₂ 0⟩ fun i _ => h i
theorem IsFrobeniusIterateBounded.mul {m : ℕ} {β x : B0 p} (a : Ainf p) (h : IsFrobeniusIterateBounded m β x) : IsFrobeniusIterateBounded m β (i0 a * x) := by
  obtain ⟨z, rfl, hz⟩ := h
  refine ⟨i0 (Ψ m a) * z, ?_, mul_left_comm β _ z ▸ small_mul_of_small_zero (small_zero_i0 _) hz⟩
  rw [iterate_frobenius_eq, map_mul, ← iterate_frobenius_eq, iterate_frobenius_i0, ΦΨ]
theorem loss_pow {a c : B0 p} (H : ∀ w, Sm 0 (a * w) → Sm 0 (c * w)) (k : ℕ) (w : B0 p)
    (e : Sm 0 (a ^ k * w)) : Sm 0 (c ^ k * w) := by
  induction k generalizing w with
  | zero => simpa using e
  | succ k ih =>
    rw [pow_succ, mul_assoc] at e
    have := ih _ e
    rw [mul_left_comm] at this
    rw [pow_succ', mul_assoc]; exact H _ this
theorem iterate_succ_frobenius_i0_eq_frobenius (m : ℕ) (a : Ainf p) : f0^[m + 1] (i0 (Ψ m a)) = i0 (φA a) := by
  rw [Function.iterate_succ_apply', iterate_frobenius_i0, ΦΨ, f_i]

theorem step_id (hS : T.BreuilKisinRing p K u) {l l0 : B0 p →+ B0 p} (hl : IsBoundedPowerSeriesFunctional K (u ^ p) l)
    (h0 : ∀ y, f0 (l0 y) = l (f0 y)) {E : Ainf p} (hE : E ∈ Sfr K u) (Bp : Matrix (Fin N) (Fin N) (Ainf p))
    (hB : b.𝒜.map (Ψ 1) * Bp = E ^ h • (1 : Matrix (Fin N) (Fin N) _)) (a : Fin N → Ainf p) :
    f0 ∘ ((b.𝒜.map (Ψ 1)).map i0 *ᵥ ConjugatedFunctional π b l0 (Bp *ᵥ (Ψ 1 ∘ a))) = i0 (φA E) ^ h • ConjugatedFunctional π b l a := by
  obtain ⟨O, hO, hK⟩ := hS.closure_subring p (Fact.out : p.Prime).pos
  have eA : (b.𝒜.map (Ψ 1)).map φA = b.𝒜 := Matrix.ext fun _ _ => φΨ _
  have hB' : b.𝒜 * Bp.map φA = φA E ^ h • (1 : Matrix (Fin N) (Fin N) _) := by
    have := congrArg (·.map (φA (p := p)).toRingHom) hB
    simp only [Matrix.map_mul, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), map_pow] at this
    rw [← eA]; exact this
  have e0 : ∀ y : Fin N → B0 p, f0 ∘ (l0 ∘ y) = l ∘ (f0 ∘ y) := fun y => funext fun _ => h0 _
  have e1 : f0 ∘ (i0 ∘ (Bp *ᵥ (Ψ 1 ∘ a))) = (Bp.map φA).map i0 *ᵥ (i0 ∘ a) := by
    rw [mv, mv, matrix_map_i0_map_frobenius]; congr 1; funext i; exact (f_i _).trans (congrArg _ (φΨ _))
  rw [ConjugatedFunctional, ConjugatedFunctional, mv, mv, matrix_map_i0_map_frobenius, eA, Matrix.mulVec_mulVec, ← basis_frobenius_intertwine, ← Matrix.mulVec_mulVec, e0,
    ← l_mat hl _ (fun i j => hO ▸ hK (π.k0 i j).1), mv, e1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, frobenius_matrix_mul_inv_eq,
    Matrix.mul_assoc, ← Matrix.map_mul, hB', map_smul_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, ← Matrix.mulVec_smul b.X.val]
  congr 1
  funext i
  have : i0 (φA E) ∈ (O : Set (B0 p)) := hO ▸ i_mem (hS.phi.1.1 hE)
  rw [map_pow]
  exact hl.lin _ (by rw [← hO]; exact pow_mem this h) _

theorem div0 (hU : Un K u) (hS : T.BreuilKisinRing p K u) (l0 : B0 p →+ B0 p)
    (hl : ∀ s ∈ Sfr K u, ∀ b, l0 (i0 s * b) = i0 s * l0 b) {E : Ainf p} (hE : xi p ∣ E)
    (Bp : Matrix (Fin N) (Fin N) (Ainf p))
    (hB : b.𝒜.map (Ψ 1) * Bp = E ^ h • (1 : Matrix (Fin N) (Fin N) _)) (a : Fin N → Ainf p) (i) :
    i0 (xi p) ^ h ∣ ((b.𝒜.map (Ψ 1)).map i0 *ᵥ ConjugatedFunctional π b l0 (Bp *ᵥ a)) i := by
  have eZ : b.Z = b.Z.map (Ψ 1) * b.𝒜.map (Ψ 1) := by
    rw [← Matrix.map_mul, ← b.phi]; exact Matrix.ext fun _ _ => (Ψφ _).symm
  have eY : b.Y.map (Ψ 1) * b.Z.map (Ψ 1) = mu1 p ^ h • (1 : Matrix (Fin N) (Fin N) _) := by
    rw [← Matrix.map_mul, basis_mul_eq_mu_pow_smul_one, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), map_pow, mu, map_sub,
      iterFrobeniusInv_teichmuller, map_one, mu1,
      show rt 1 (ep p ^ p) = ep p by simpa using tiltRoot_apply_pow 1 (ep p)]
  have H := hodge hU hS π l0 hl (b.X⁻¹.val *ᵥ (i0 ∘ (Bp *ᵥ a))) fun i => by
    rw [Matrix.mulVec_mulVec, mul_inv_eq_basis_map_inclusion, ← mv, Matrix.mulVec_mulVec, eZ, Matrix.mul_assoc, hB, Matrix.mul_smul,
      Matrix.smul_mulVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
    exact (pow_dvd_pow_of_dvd (map_dvd _ hE) _).mul_right _
  set w := (b.𝒜.map (Ψ 1)).map i0 *ᵥ ConjugatedFunctional π b l0 (Bp *ᵥ a) with hw
  have e : (π.P *ᵥ fun j => l0 ((b.X⁻¹.val *ᵥ (i0 ∘ (Bp *ᵥ a))) j)) = (b.Z.map (Ψ 1)).map i0 *ᵥ w := by
    rw [hw, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← eZ, ConjugatedFunctional, Matrix.mulVec_mulVec, b.ZX]; rfl
  rw [e] at H
  have e2 : i0 (mu1 p) ^ h * w i = ∑ j, i0 (Ψ 1 (b.Y i j)) * ((b.Z.map (Ψ 1)).map i0 *ᵥ w) j := by
    have : (b.Y.map (Ψ 1)).map i0 *ᵥ ((b.Z.map (Ψ 1)).map i0 *ᵥ w) = i0 (mu1 p) ^ h • w := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, eY, map_smul_one,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mulVec, Matrix.one_mulVec, map_pow]
    exact (congrFun this i).symm
  have hu : IsUnit (ιp (i0 (mu1 p))) := by
    have h1 := (isUnit_mu_bdRPlusWithCoefficients (p := p) (A := ℤ_[p])).map eD.symm.toRingHom
    rw [← io_rB_eq_rD coef_padicInt₂] at h1; exact h1
  refine xi_div ((hu.pow h).dvd_mul_left.1 ?_)
  rw [← map_pow ιp, ← map_mul, e2, map_sum]
  exact Finset.dvd_sum fun j _ => by rw [map_mul]; exact (H j).mul_left _

theorem claim (hR : T.CoefficientPeriodRingProperties p ℤ_[p]) (hU : Un K u) (hS : T.BreuilKisinRing p K u)
    (hP : ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∃ l' : Fin p → B0 p →+ B0 p, (∀ i, IsBoundedPowerSeriesFunctional K (u ^ p) (l' i)) ∧
      ∀ b, l (fB _ b) = ∑ i, iB _ (tm (u ^ p)) ^ i.val * fB _ (l' i b)) :
    ∃ C : ℕ, ∀ m, ∃ y, y * rt m (pb p) ^ (2 * h) ∣ pb p ^ (2 * h) ∧
      ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∀ a i, IsFrobeniusIterateBounded m (i0 (tm y) * (p : B0 p) ^ C) (ConjugatedFunctional π b l a i) := by
  obtain ⟨c1, h1⟩ := exists_forall_small_prime_pow_mul fun ij : Fin N × Fin N => b.X.val ij.1 ij.2
  obtain ⟨c2, h2⟩ := exists_forall_small_prime_pow_mul fun ij : Fin N × Fin N => b.X⁻¹.val ij.1 ij.2
  refine ⟨c1 + (p + c2), fun m => ?_⟩
  induction m with
  | zero =>
    refine ⟨1, by simp [tiltRoot_zero], fun l hl a i => ⟨ConjugatedFunctional π b l a i, rfl, ?_⟩⟩
    rw [tiltTeichmuller_one, map_one, one_mul, ConjugatedFunctional, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine small_sum₂ _ fun j _ => ?_
    rw [pow_add, mul_mul_mul_comm]
    refine small_mul_of_small_zero (h1 (i, j)) ?_
    rw [Function.comp_apply, ← Nat.cast_pow, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine hl.bdd 0 _ (small_sum₂ _ fun k _ => ?_)
    rw [pow_add, mul_assoc, ← mul_assoc (_ ^ c2), zero_add]
    exact small_mul₃ (small_prime_pow p) (small_mul_of_small_zero (h2 (j, k)) (small_zero_i0 _))
  | succ m ih =>
    obtain ⟨y, hy, ih⟩ := ih
    refine ⟨y * rt m (pb p) ^ h, Dvd.dvd.trans ?_ hy, fun l hl a i => ?_⟩
    · rw [mul_assoc, two_mul h, pow_add (rt m _), ← two_mul, pow_mul]
      refine mul_dvd_mul_left _ (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd ?_ _))
      rw [← tiltRoot_succ_pow m]; exact pow_dvd_pow _ (Fact.out : p.Prime).two_le
    obtain ⟨l', hl', e'⟩ := hP l hl
    let l0 : B0 p →+ B0 p := ∑ k : Fin p, (AddMonoidHom.mulLeft (i0 (tm u ^ k.val))).comp (l' k)
    have e0 : ∀ x, l0 x = ∑ k : Fin p, i0 (tm u ^ k.val) * l' k x := fun x => by
      simp [l0, AddMonoidHom.finsetSum_apply]
    have h0 : ∀ x, f0 (l0 x) = l (f0 x) := fun x => by
      rw [e0, e', map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, f_i, map_pow φA, frobenius_teichmuller_ainf₂, map_pow]
    have hl0 : ∀ s ∈ Sfr K u, ∀ x, l0 (i0 s * x) = i0 s * l0 x := fun s hs x => hR.phi_inj (by
      rw [h0, map_mul f0, map_mul f0, h0, f_i]; exact hl.lin _ (i_mem (hS.phi.1.1 hs)) _)
    obtain ⟨E, hE, hEx⟩ := hS.eis
    obtain ⟨w, hw⟩ := hEx.symm
    let Bp := w.val ^ h • b.ℬ.map (Ψ 1)
    have hB : b.𝒜.map (Ψ 1) * Bp = E ^ h • (1 : Matrix (Fin N) (Fin N) _) := by
      rw [Matrix.mul_smul, ← Matrix.map_mul, b.ht, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _),
        smul_smul, map_pow, Ψφ, ← mul_pow, mul_comm, hw]
    have hid := congrFun (step_id π b hS hl h0 hE Bp hB a) i
    have hd := div0 π b hU hS l0 hl0 hEx.symm.dvd Bp hB (Ψ 1 ∘ a) i
    have hG : IsFrobeniusIterateBounded m (i0 (tm y) * (p : B0 p) ^ (c1 + (p + c2)))
        (((b.𝒜.map (Ψ 1)).map i0 *ᵥ ConjugatedFunctional π b l0 (Bp *ᵥ (Ψ 1 ∘ a))) i) := by
      rw [Matrix.mulVec, dotProduct]
      refine IsFrobeniusIterateBounded.sum _ fun j => IsFrobeniusIterateBounded.mul (Ψ 1 (b.𝒜 i j)) ?_
      have : ∀ a, ConjugatedFunctional π b l0 a j = ∑ k : Fin p, i0 (tm u ^ k.val) * ConjugatedFunctional π b (l' k) a j := fun a => by
        simp only [ConjugatedFunctional, Matrix.mulVec, dotProduct, Function.comp_apply, e0, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      rw [this]
      exact IsFrobeniusIterateBounded.sum _ fun k => IsFrobeniusIterateBounded.mul _ (ih _ (hl' k) _ _)
    obtain ⟨z, hz, hz'⟩ := hG
    rw [Function.comp_apply, hz, Pi.smul_apply, smul_eq_mul, ← Function.iterate_succ_apply' f0] at hid
    rw [hz] at hd
    have hA : ∀ k, Associated (i0 (Ψ k E) ^ h) (i0 (Ψ k (xi p)) ^ h) :=
      fun k => ((hEx.map (Ψ k)).map i0).pow_pow
    have hdiv : i0 (Ψ m (xi p)) ^ h ∣ z := by
      cases m with
      | zero => exact hd
      | succ k =>
        obtain ⟨z0, e, -⟩ := ih l hl a i
        refine hR.xi_div k h z ((hA k).symm.dvd.trans ⟨z0, hR.phi_inj.iterate (k + 1) ?_⟩)
        rw [← Function.iterate_succ_apply f0, hid, e, iterate_frobenius_eq, map_mul, map_pow, ← iterate_frobenius_eq, iterate_succ_frobenius_i0_eq_frobenius]
    obtain ⟨z1, rfl⟩ := (hA m).dvd.trans hdiv
    have hne : i0 (φA E) ≠ 0 := fun e => xB_ne_zero (p := p) (by
      have e1 : i0 E = 0 := hR.phi_inj (by rw [f_i, e, map_zero])
      have e2 := (hEx.map (i0 (p := p))).eq_zero_iff.1 e1
      rw [xiBdRPlus, ← ιp_i]; exact (congrArg ιp e2).trans (map_zero _))
    refine ⟨z1, mul_left_cancel₀ (pow_ne_zero h hne) ?_, ?_⟩
    · rw [← hid, iterate_frobenius_eq, map_mul, map_pow, ← iterate_frobenius_eq, iterate_succ_frobenius_i0_eq_frobenius]
    · obtain ⟨w', hw'⟩ := hEx
      have h3 := small_mul_of_small_zero (small_zero_i0 (Ψ m w'.val ^ h)) hz'
      have h4 := loss_pow (hR.loss m) h (i0 (tm y) * (p : B0 p) ^ (c1 + (p + c2)) * z1) (by
        convert h3 using 1; rw [← hw', map_mul, map_mul, map_pow]; ring)
      convert h4 using 1
      rw [tiltTeichmuller_mul, tiltTeichmuller_pow, map_mul, map_pow]; ring

theorem exists_pow_smul_conjugatedFunctional_integral (hF : T.Fn p) (hR : T.CoefficientPeriodRingProperties p ℤ_[p]) (hU : Un K u) (hS : T.BreuilKisinRing p K u)
    (hP : ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∃ l' : Fin p → B0 p →+ B0 p, (∀ i, IsBoundedPowerSeriesFunctional K (u ^ p) (l' i)) ∧
      ∀ b, l (fB _ b) = ∑ i, iB _ (tm (u ^ p)) ^ i.val * fB _ (l' i b)) :
    ∃ C : ℕ, ∀ l, IsBoundedPowerSeriesFunctional K (u ^ p) l → ∀ a, ∃ a' : Fin N → Ainf p,
      i0 ∘ a' = (p : B0 p) ^ C • ConjugatedFunctional π b l a := by
  obtain ⟨C, H⟩ := claim π b hR hU hS hP
  refine ⟨2 * h + C, fun l hl a => ?_⟩
  have : ∀ i, ∃ r, i0 r = (p : B0 p) ^ (2 * h + C) * ConjugatedFunctional π b l a i := fun i => by
    obtain ⟨r, hr⟩ := hR.bdd (2 * h + C) (ConjugatedFunctional π b l a i) fun m => by
      obtain ⟨y, hy, H⟩ := H m
      obtain ⟨z, e, hz⟩ := H l hl a i
      obtain ⟨d, hd⟩ := (dvd_mul_right _ _).trans hy
      refine ⟨z, ?_, e⟩
      rw [pow_add, mul_assoc]
      refine loss_pow hR.loss' _ _ ?_
      convert small_mul_of_small_zero (small_zero_i0 (tm d)) hz using 1
      rw [← map_pow, ← tiltTeichmuller_pow, hd, tiltTeichmuller_mul, map_mul]; ring
    obtain ⟨r, rfl⟩ := (iR_padicInt_bijective₂ hF).2 r
    exact ⟨r, hr.symm⟩
  choose r hr using this
  exact ⟨r, funext hr⟩
end
end BreuilKisin.BoundedProjections

namespace BreuilKisin
open BoundedProjections
variable {p : ℕ} [Fact p.Prime]
theorem bound_of_hypotheses (hR : T.PeriodRingPropertiesAll p) (hF : T.Fn p) (hS : T.BreuilKisinRingAll p) (hP : T.Proj p) : T.ProjectionsBounded p := by
  intro K u N h ρ π hU b
  obtain ⟨C, H⟩ := exists_pow_smul_conjugatedFunctional_integral π b hF (hR _ coef_padicInt₂) hU (hS K u hU) (hP K u hU).2.2
  refine ⟨C, fun l hl x y e => ?_⟩
  obtain ⟨a, rfl⟩ := b.gen x ⟨y, e⟩
  obtain ⟨a', h'⟩ := H l hl a
  have e1 : b.X⁻¹.val *ᵥ (i0 ∘ a) = y := by
    rw [mv] at e
    rw [Z_inj b (x := i0 ∘ a) (y := b.X.val *ᵥ y) (by rw [e, Matrix.mulVec_mulVec, b.ZX]), Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  refine ⟨b.Z *ᵥ a', ?_⟩
  rw [mv, h', ConjugatedFunctional, e1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, b.ZX, ← Matrix.mulVec_smul]
  rfl
end BreuilKisin
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

namespace BreuilKisin.BoundedProjections
noncomputable section
section
variable {S V : Type} [CommRing S] [AddCommGroup V] [Module S V] (I : Ideal S) (M : Submodule S V)
def Ind {d : ℕ} (m : Fin d → V) : Prop :=
  (∀ i, m i ∈ M) ∧ ∀ s : Fin d → S, ∑ i, s i • m i ∈ I • M → ∀ i, s i ∈ I
theorem ex_max (hI : ∀ s, s ∉ I → IsUnit s) (N : ℕ) (hN : ∀ d (m : Fin d → V), Ind I M m → d ≤ N) :
    ∃ (d : ℕ) (m : Fin d → V), Ind I M m ∧
      M ≤ LinearMap.range (Fintype.linearCombination S m) ⊔ I • M := by
  classical
  let Q := fun d => ∃ m : Fin d → V, Ind I M m
  have h0 : Q 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  obtain ⟨m, hm⟩ : Q (Nat.findGreatest Q N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨_, m, hm, fun x hx => ?_⟩
  have h1 : ¬ Ind I M (Fin.cons x m : Fin (_ + 1) → V) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hN _ _ h) (⟨_, h⟩ : Q _)
  by_contra hn
  refine h1 ⟨Fin.cases hx hm.1, fun s hs => ?_⟩
  rw [Fin.sum_univ_succ] at hs
  simp only [Fin.cons_zero, Fin.cons_succ] at hs
  have h2 : s 0 ∈ I := by
    by_contra h
    obtain ⟨w, hw⟩ := hI _ h
    refine hn ?_
    have : x = -(w⁻¹.val • ∑ i, s (Fin.succ i) • m i) + w⁻¹.val • (s 0 • x + ∑ i, s (Fin.succ i) • m i) := by
      rw [smul_add, smul_smul, ← hw, Units.inv_mul, one_smul]; abel
    rw [this]
    exact add_mem (Submodule.mem_sup_left (neg_mem (Submodule.smul_mem _ _ ⟨fun i => s i.succ, rfl⟩)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hs))
  exact Fin.cases h2 (hm.2 _ ((Submodule.add_mem_iff_right _ (Submodule.smul_mem_smul h2 hx)).1 hs))
theorem le_pow {N' : Submodule S V} (h : M ≤ N' ⊔ I • M) (k : ℕ) : M ≤ N' ⊔ I ^ k • M := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans (sup_le le_sup_left ((Submodule.smul_mono le_rfl h).trans ?_))
    rw [Submodule.smul_sup, pow_succ, mul_smul]
    exact sup_le_sup_right Submodule.smul_le_right _
theorem gen_step {d : ℕ} (F : (Fin d → S) →ₗ[S] V) (h : M ≤ LinearMap.range F ⊔ I • M) (n : ℕ) (x : V)
    (hx : x ∈ I ^ n • M) : ∃ s, (∀ i, s i ∈ I ^ n) ∧ x - F s ∈ I ^ (n + 1) • M := by
  refine Submodule.smul_induction_on hx (fun r hr y hy => ?_) ?_
  · obtain ⟨_, ⟨s, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (h hy)
    refine ⟨r • s, fun i => mul_mem_right _ _ hr, ?_⟩
    rw [map_smul, smul_add, add_sub_cancel_left, pow_succ, mul_smul]
    exact Submodule.smul_mem_smul hr hz
  · rintro x y ⟨s, a, b⟩ ⟨t, c, e⟩
    exact ⟨s + t, fun i => add_mem (a i) (c i), by rw [map_add, add_sub_add_comm]; exact add_mem b e⟩
end

theorem gen {A : Type} [CommRing A] (J : Ideal A) [IsAdicComplete J A] (S : Subring A)
    (hS : ∀ a, (∀ k, ∃ s ∈ S, a - s ∈ J ^ k) → a ∈ S) (I : Ideal S) (hI : ∀ s ∈ I, s.1 ∈ J) {N d : ℕ}
    (M : Submodule S (Fin N → A)) (m : Fin d → Fin N → A)
    (h : M ≤ LinearMap.range (Fintype.linearCombination S m) ⊔ I • M) (x) (hx : x ∈ M) :
    ∃ s : Fin d → S, x = ∑ i, s i • m i := by
  choose! f h1 h2 using gen_step I M _ h
  let t : ℕ → Fin d → S := fun n => Nat.rec 0 (fun n t => t + f n (x - Fintype.linearCombination S m t)) n
  have h3 : ∀ n, x - Fintype.linearCombination S m (t n) ∈ I ^ n • M := fun n => by
    induction n with
    | zero => simpa [t] using hx
    | succ n ih =>
      have := h2 n _ ih
      rwa [sub_sub, ← map_add] at this
  have hJ : ∀ {n} {s : S}, s ∈ I ^ n → s.1 ∈ J ^ n := fun h => map_mem_pow S.subtype hI h
  choose L hL using fun i => prec_seq J (fun n => (t n i).1) fun n => by
    have := hJ (h1 n _ (h3 n) i)
    simpa [t] using this
  refine ⟨fun i => ⟨L i, hS _ fun k => ⟨_, (t k i).2, hL i k⟩⟩, funext fun j =>
    sub_eq_zero.1 (haus_eq J fun n => ?_)⟩
  have h4 : (x - Fintype.linearCombination S m (t n)) j ∈ J ^ n :=
    Submodule.smul_induction_on (p := fun y : Fin N → A => y j ∈ J ^ n) (h3 n)
      (fun r hr y _ => mul_mem_right _ _ (hJ hr)) fun _ _ => add_mem
  have := sub_mem h4 (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem_right (m i j) _ (hL i n))
  convert this using 1
  simp [Fintype.linearCombination_apply, Subring.smul_def, sub_mul]

theorem inv_mem_GL {B : Type} [CommRing B] (O : Subring B) (hO : ∀ o ∈ O, ∀ t, o * t = 1 → t ∈ O) {N : ℕ}
    (G : GL (Fin N) B) (h : ∀ i j, G.val i j ∈ O) (i j) : G⁻¹.val i j ∈ O := by
  let R : Matrix (Fin N) (Fin N) O := Matrix.of fun i j => ⟨_, h i j⟩
  have e : R.map O.subtype = G.val := rfl
  have e1 : R.det.1 * G⁻¹.val.det = 1 := by
    have : R.det.1 = G.val.det := O.subtype.map_det R
    rw [this, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hu : IsUnit R.det := IsUnit.of_mul_eq_one ⟨_, hO _ R.det.2 _ e1⟩ (Subtype.ext e1)
  have e2 : G.val * R⁻¹.map O.subtype = 1 := by
    rw [← e, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Units.inv_eq_of_mul_eq_one_right e2]
  exact (R⁻¹ i j).2

variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {u : Fl p}
theorem p_prime : Prime (p : Ainf p) := ⟨p_ne_A, fun h => by simpa [c0_p] using (A_unit _).1 h,
  fun a b => by simp only [p_dvd_iff, map_mul, mul_eq_zero]; exact id⟩
theorem eq_zero_of_forall_pFlat_pow_dvd {x : Fl p} (h : ∀ k, pb p ^ k ∣ x) : x = 0 :=
  have := tilt_isAdicComplete_span_pb (p := p); haus_dvd _ h
theorem closed' {δ : Ainf p} (h0 : δ ≠ 0) (y : Ainf p) (h : ∀ k, ∃ s, y - δ * s ∈ J0 p ^ k) : δ ∣ y := by
  obtain ⟨a, d, hd, rfl⟩ := WittVector.exists_eq_pow_p_mul δ h0
  clear h0
  induction a generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at h ⊢
    refine A_closed _ _ hd fun k => ?_
    obtain ⟨s, hs⟩ := h k
    rw [← add_sub_cancel (d * s) y]
    exact add_mem (mem_sup_left (mem_span_singleton.2 (dvd_mul_right _ _))) (mem_sup_right hs)
  | succ a ih =>
    obtain ⟨y, rfl⟩ := (p_dvd_iff y).2 (eq_zero_of_forall_pFlat_pow_dvd fun k => by
      obtain ⟨s, hs⟩ := h k
      have := mem_span_singleton_pow_iff_pow_dvd.1 (map_mem_pow c0 (K := span {pb p})
        (fun x hx => mem_span_singleton.2 ((mem_J x).1 hx)) hs)
      rwa [map_sub, map_mul, map_mul, map_pow, c0_p, zero_pow a.succ_ne_zero, zero_mul, zero_mul,
        sub_zero] at this)
    have hR : Reg (p : Ainf p) (tm (pb p)) := ⟨fun x e => (mul_eq_zero.1 e).resolve_left p_ne_A,
      fun x e => (p_prime.dvd_or_dvd e).resolve_left (by rw [p_dvd_iff, coeffZero_teichmuller]; exact pFlat_ne_zero₇)⟩
    rw [pow_succ', mul_assoc]
    refine mul_dvd_mul_left _ (ih y fun k => (h (k + 1)).imp fun s hs => ?_)
    rw [ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat] at hs ⊢
    exact hR.mem k _ (by convert hs using 1; ring)

theorem u_ne (hU : Un K u) : u ≠ 0 := by
  obtain ⟨-, π, hπ, e⟩ := hU
  rintro rfl
  rw [untilt_zero] at e
  exact hπ.2.1 (by simpa using congrArg norm e.symm)
theorem u_lt (hU : Un K u) : nF (u ^ p) < 1 := by
  obtain ⟨-, π, hπ, e⟩ := hU
  rw [tiltNorm_pow₃]
  refine pow_lt_one₀ (tiltNorm_nonneg₄ _) ?_ (Fact.out : p.Prime).ne_zero
  rw [nF, e, PadicComplex.norm_extends]; exact hπ.2.2.1
theorem teichmuller_ne_zero_of_ne_zero {v : Fl p} (h : v ≠ 0) : tm v ≠ 0 := fun e => h (by rw [← coeffZero_teichmuller v, e, map_zero])
theorem s_cons {v : Fl p} {a s : Ainf p} (ha : a ∈ WittResidueFieldSet K) (hs : s ∈ Sfr K v) : a + tm v * s ∈ Sfr K v := by
  obtain ⟨c, hc, h⟩ := hs
  refine ⟨fun i => Nat.rec a (fun i _ => c i) i, fun i => by cases i <;> simp [*], fun N => ?_⟩
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', pow_succ']
    convert mul_dvd_mul_left (tm v) (h N) using 1
    simp only [mul_sub, Finset.mul_sum, pow_succ', mul_left_comm (tm v), Nat.rec_zero]; ring
theorem s_dec {v : Fl p} (hv : v ≠ 0) {s : Ainf p} (hs : s ∈ Sfr K v) :
    ∃ a ∈ WittResidueFieldSet K, ∃ s' ∈ Sfr K v, s = a + tm v * s' := by
  obtain ⟨c, hc, h⟩ := hs
  obtain ⟨s', e⟩ := h 1
  simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one] at e
  refine ⟨c 0, hc 0, s', ⟨fun i => c (i + 1), fun i => hc _, fun N => ?_⟩, by rw [← e]; ring⟩
  rw [← mul_dvd_mul_iff_left (teichmuller_ne_zero_of_ne_zero hv), ← pow_succ']
  convert h (N + 1) using 1
  rw [Finset.sum_range_succ', mul_sub, ← e]
  simp only [Finset.mul_sum, pow_succ', mul_left_comm (tm v)]; ring
theorem zero_mem_wittResidue : (0 : Ainf p) ∈ WittResidueFieldSet K := fun i =>
  ⟨⟨1, one_pos, by simp [(Fact.out : p.Prime).ne_zero]⟩, fun _ _ => by simp⟩
theorem s_nonunit (hU : Un K u) (hS : T.BreuilKisinRing p K u) {s : Ainf p} (hs : s ∈ Sfr K (u ^ p))
    (hn : ¬ IsUnit s) : ∃ a ∈ Sfr K (u ^ p), ∃ b ∈ Sfr K (u ^ p), s = a * p + b * tm (u ^ p) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨a, ha, b, hb, rfl⟩ := s_dec (pow_ne_zero p (u_ne hU)) hs
  have h0 : c0 a = 0 := by
    by_contra h
    obtain ⟨f, hf, e⟩ := (ha 0).1
    have h1 : IsUnit (c0 a) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt)
      refine IsUnit.of_mul_eq_one (c0 a ^ k) (mul_left_cancel₀ h ?_)
      change c0 a ^ p ^ f = c0 a at e
      rw [hk] at e; rw [mul_one]; linear_combination e
    refine hn ((A_unit _).2 ((integerTilt_isUnit_iff_tiltNorm_eq_one _).2 ((tiltNorm_le_one₃ _).antisymm ?_)))
    have h2 := tiltNorm_sub_le_max₂ (c0 (a + tm (u ^ p) * b)) (u ^ p * c0 b)
    rw [map_add, map_mul, coeffZero_teichmuller, add_sub_cancel_right, (integerTilt_isUnit_iff_tiltNorm_eq_one _).1 h1, tiltNorm_mul₂] at h2
    rw [map_add, map_mul, coeffZero_teichmuller]
    exact (le_max_iff.1 h2).resolve_right
      ((mul_le_of_le_one_right (tiltNorm_nonneg₄ _) (tiltNorm_le_one₃ _)).trans_lt (u_lt hU)).not_ge
  obtain ⟨a', rfl⟩ := (p_dvd_iff a).2 h0
  obtain ⟨S, hSe⟩ := hS.ring p hp
  have := s_cons ha (hSe ▸ S.zero_mem : 0 ∈ Sfr K (u ^ p))
  rw [mul_zero, add_zero] at this
  exact ⟨a', hS.sat p hp _ this, b, hb, by ring⟩
theorem o_inv {v : Fl p} {l : B0 p →+ B0 p} (hl : IsBoundedPowerSeriesFunctional K v l) (h1 : l 1 = 1) {o t : B0 p}
    (ho : o ∈ RigidDiscClosure K v) (e : o * t = 1) : t ∈ RigidDiscClosure K v := by
  have h2 : o * l t = 1 := by rw [← hl.lin o ho, e, h1]
  have : t = l t := by linear_combination l t * e - t * h2
  exact this ▸ hl.mem t
end
end BreuilKisin.BoundedProjections
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

namespace BreuilKisin.BoundedProjections
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {u : Fl p} {N : ℕ}

def Mod (S : Subring (Ainf p)) (O : Subring (B0 p)) (h : ∀ s ∈ S, i0 s ∈ O)
    (G : Matrix (Fin N) (Fin N) (B0 p)) : Submodule S (Fin N → Ainf p) where
  carrier := {a | ∀ i, (G *ᵥ (i0 ∘ a)) i ∈ O}
  zero_mem' i := by
    rw [show i0 ∘ (0 : Fin N → Ainf p) = 0 from funext fun _ => map_zero _, Matrix.mulVec_zero]
    exact zero_mem _
  add_mem' {a b} ha hb i := by
    rw [show i0 ∘ (a + b) = i0 ∘ a + i0 ∘ b from funext fun _ => map_add _ _ _, Matrix.mulVec_add]
    exact add_mem (ha i) (hb i)
  smul_mem' s a ha i := by
    rw [show i0 ∘ (s • a) = i0 s.1 • i0 ∘ a from funext fun _ => map_mul _ _ _, Matrix.mulVec_smul]
    exact mul_mem (h _ s.2) (ha i)

theorem sum_eq {A : Type} [CommRing A] (S : Subring A) {d : ℕ} (m : Fin d → Fin N → A) (s : Fin d → S) :
    ∑ i, s i • m i = (Matrix.of m)ᵀ *ᵥ fun i => (s i).1 := by
  funext j
  simp [Matrix.mulVec, dotProduct, Subring.smul_def, mul_comm]

theorem ind_p (S : Subring (Ainf p)) (M : Submodule S (Fin N → Ainf p))
    (sat : ∀ x, (p : S) • x ∈ M → x ∈ M) {v : Fl p} (h0 : v ≠ 0) (h1 : nF v < 1) (hv : tm v ∈ S) {d : ℕ}
    {m : Fin d → Fin N → Ainf p} (hm : Ind (span {(p : S), ⟨tm v, hv⟩}) M m) (s : Fin d → S)
    (hs : ∀ j, c0 ((∑ i, s i • m i) j) = 0) (i) : c0 (s i).1 = 0 := by
  have H : ∀ (n : ℕ) (s : Fin d → S), (∀ j, c0 ((∑ i, s i • m i) j) = 0) → ∀ i, v ^ n ∣ c0 (s i).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro s hs
      choose y hy using fun j => (p_dvd_iff _).2 (hs j)
      have e : ∑ i, s i • m i = (p : S) • y := funext hy
      have hy : y ∈ M := sat _ (e ▸ sum_mem fun i _ => M.smul_mem _ (hm.1 i))
      choose a b hab using fun i => mem_span_pair.1
        (hm.2 s (e ▸ Submodule.smul_mem_smul (subset_span (by simp)) hy) i)
      have e1 : ∀ i, c0 (s i).1 = v * c0 (b i).1 := fun i => by
        rw [← hab]
        change c0 ((a i).1 * (p : Ainf p) + (b i).1 * tm v) = _
        rw [map_add, map_mul, map_mul, c0_p, coeffZero_teichmuller]; ring
      intro i
      rw [e1, pow_succ']
      refine mul_dvd_mul_left _ (ih b (fun j => mul_left_cancel₀ h0 ?_) i)
      rw [mul_zero, ← hs j, Finset.sum_apply, Finset.sum_apply, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change v * c0 ((b i).1 * m i j) = c0 ((s i).1 * m i j)
      rw [map_mul, map_mul, e1, mul_assoc]
  obtain ⟨e, he⟩ := exists_pb_dvd_pow_of_nF_lt_one h1
  exact eq_zero_of_forall_pFlat_pow_dvd fun k => (pow_dvd_pow_of_dvd he k).trans (pow_mul v e k ▸ H _ s hs i)

theorem ind_S (S : Subring (Ainf p)) (sat : ∀ a : Ainf p, p * a ∈ S → a ∈ S) {d : ℕ}
    {m : Fin d → Fin N → Ainf p}
    (h : ∀ s : Fin d → S, (∀ j, c0 ((∑ i, s i • m i) j) = 0) → ∀ i, c0 (s i).1 = 0)
    (s : Fin d → S) (hs : ∑ i, s i • m i = 0) (i) : (s i).1 = 0 := by
  have H : ∀ (n : ℕ) (s : Fin d → S), ∑ i, s i • m i = 0 → ∀ i, (p : Ainf p) ^ n ∣ (s i).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro s hs
      choose b hb using fun i => (p_dvd_iff _).2 (h s (fun j => by rw [hs]; exact map_zero _) i)
      intro i
      rw [hb, pow_succ']
      refine mul_dvd_mul_left _ (ih (fun i => ⟨b i, sat _ (hb i ▸ (s i).2)⟩)
        (funext fun j => mul_left_cancel₀ p_ne_A ?_) i)
      rw [Pi.zero_apply, mul_zero, ← Pi.zero_apply (M := fun _ => Ainf p) j, ← hs, Finset.sum_apply,
        Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change p * (b i * m i j) = (s i).1 * m i j
      rw [hb, mul_assoc]
  have := A_complete (p := p)
  have := complete_span (J0 p) p_mem_J
  exact haus_dvd (p : Ainf p) fun n => H n s hs i

section
variable {J : Type} {e : J → Ainf p} {l : J → B0 p →+ B0 p} {v : Fl p} (hl : ∀ j, IsBoundedPowerSeriesFunctional K v (l j))
  (hJ : ∀ b k, ∃ F₀ : Finset J, ∀ F ⊇ F₀, Sm k (b - ∑ j ∈ F, i0 (e j) * l j b))
include hl hJ
theorem ind_A (hF : T.Fn p) (G : GL (Fin N) (B0 p)) {d : ℕ} (c : Matrix (Fin N) (Fin d) (Ainf p))
    (hc : ∀ i j, (G⁻¹.val * c.map i0) i j ∈ RigidDiscClosure K v)
    (h : ∀ s : Fin d → Ainf p, (∀ i, s i ∈ Sfr K v) → c *ᵥ s = 0 → s = 0) (a) (ha : c *ᵥ a = 0) : a = 0 := by
  have z : ∀ {n : ℕ} (f : Ainf p →+* B0 p), f ∘ (0 : Fin n → Ainf p) = 0 :=
    fun _ => funext fun _ => map_zero _
  have h1 : ∀ j i, l j (i0 (a i)) = 0 := fun j => by
    choose s hs e using fun i => (hl j).int (a i)
    have h2 := l_mat (hl j) _ hc (i0 ∘ a)
    rw [← Matrix.mulVec_mulVec, ← mv, ha, z, Matrix.mulVec_zero,
      show l j ∘ (0 : Fin N → B0 p) = 0 from funext fun _ => map_zero _,
      show l j ∘ i0 ∘ a = i0 ∘ s from funext e] at h2
    have h3 := congrArg (G.val *ᵥ ·) h2
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h3
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, ← mv] at h3
    have h4 := h s hs (funext fun i => i0_inj hF ((congrFun h3 i).symm.trans (map_zero _).symm))
    intro i
    rw [show l j (i0 (a i)) = i0 (s i) from e i, h4]; exact map_zero _
  funext i
  refine i0_inj hF ((eq_zero_of_small_all fun k => ?_).trans (map_zero _).symm)
  obtain ⟨F, hF⟩ := hJ (i0 (a i)) k
  have := hF F subset_rfl
  simp only [h1, mul_zero, Finset.sum_const_zero, sub_zero] at this
  exact this

omit hl in
theorem dense (hF : T.Fn p) (X : GL (Fin N) (B0 p)) {d : ℕ} (c : Matrix (Fin N) (Fin d) (Ainf p)) (C : ℕ)
    (h : ∀ j a, ∃ s, i0 ∘ (c *ᵥ s) = (p : B0 p) ^ C • X.val *ᵥ (l j ∘ (X⁻¹.val *ᵥ (i0 ∘ a))))
    (a : Fin N → Ainf p) (k : ℕ) : ∃ t, ∀ i, p ^ C * a i - (c *ᵥ t) i ∈ J0 p ^ k := by
  classical
  obtain ⟨c1, h1⟩ := exists_forall_small_prime_pow_mul fun ij : Fin N × Fin N => X.val ij.1 ij.2
  set y := X⁻¹.val *ᵥ (i0 ∘ a) with hy
  choose F hF' using fun i => hJ (y i) (c1 + k)
  choose s hs using fun j => h j a
  let F' := Finset.univ.biUnion F
  refine ⟨∑ j ∈ F', e j • s j, fun i => mem_ideal_pow_of_small hF ?_⟩
  have e1 : i0 ((p : Ainf p) ^ C * a i - (c *ᵥ ∑ j ∈ F', e j • s j) i) =
      (p : B0 p) ^ C * ∑ r, X.val i r * (y r - ∑ j ∈ F', i0 (e j) * l j (y r)) := by
    have e2 : i0 (a i) = ∑ r, X.val i r * y r := by
      have : X.val *ᵥ y = i0 ∘ a := by rw [hy, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact (congrFun this i).symm
    have e3 : ∀ j, i0 ((c *ᵥ (e j • s j)) i) = i0 (e j) * ((p : B0 p) ^ C * ∑ r, X.val i r * l j (y r)) :=
      fun j => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
        exact congrArg _ (congrFun (hs j) i)
    rw [map_sub, map_mul, map_pow, map_natCast, e2, Matrix.mulVec_sum, Finset.sum_apply, map_sum,
      Finset.sum_congr rfl fun j _ => e3 j]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1]
  refine small_mul_of_small_zero (small_mono₃ (Nat.zero_le _) (small_prime_pow C)) (small_sum₂ _ fun r _ => small_of_small_prime_pow_mul (k := c1) ?_)
  rw [← mul_assoc]
  exact small_mul_of_small_zero (h1 (i, r)) (hF' r F' (Finset.subset_biUnion_of_mem F (Finset.mem_univ r)))
end

theorem le_of_inj {A : Type} [CommRing A] [IsDomain A] {d : ℕ} (c : Matrix (Fin N) (Fin d) A)
    (h : ∀ a, c *ᵥ a = 0 → a = 0) : d ≤ N := by
  have := LinearMap.finrank_le_finrank_of_injective (f := c.mulVecLin) ((injective_iff_map_eq_zero _).2 h)
  simpa using this
theorem ge_of_dense {d : ℕ} (c : Matrix (Fin N) (Fin d) (Ainf p)) (C : ℕ)
    (h : ∀ (a : Fin N → Ainf p) k, ∃ t, ∀ i, p ^ C * a i - (c *ᵥ t) i ∈ J0 p ^ k) : N ≤ d := by
  refine le_of_inj cᵀ fun x hx => funext fun i => ?_
  have := A_complete (p := p)
  refine mul_left_cancel₀ (pow_ne_zero C p_ne_A) ((haus_eq (J0 p) fun k => ?_).trans (mul_zero _).symm)
  obtain ⟨t, ht⟩ := h (Pi.single i 1) k
  have h1 := sum_mem fun j (_ : j ∈ Finset.univ) => mul_mem_left _ (x j) (ht j)
  have h2 : x ⬝ᵥ (c *ᵥ t) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hx, zero_dotProduct]
  convert h1 using 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [show ∑ j, x j * (c *ᵥ t) j = 0 from h2, sub_zero, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp [mul_comm]
theorem det_of_dense (c : Matrix (Fin N) (Fin N) (Ainf p)) (C : ℕ) (h0 : ∀ a, c *ᵥ a = 0 → a = 0)
    (h : ∀ (a : Fin N → Ainf p) k, ∃ t, ∀ i, p ^ C * a i - (c *ᵥ t) i ∈ J0 p ^ k) :
    ∃ n, Associated c.det ((p : Ainf p) ^ n) := by
  have hd : c.det ≠ 0 := fun e => by
    obtain ⟨a, h1, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
    exact h1 (h0 a h2)
  have : ∀ i j, c.det ∣ p ^ C * c.adjugate i j := fun i j => closed' hd _ fun k => by
    obtain ⟨t, ht⟩ := h (Pi.single j 1) k
    refine ⟨t i, ?_⟩
    have h1 := sum_mem fun r (_ : r ∈ Finset.univ) => mul_mem_left _ (c.adjugate i r) (ht r)
    have h2 : c.adjugate *ᵥ (c *ᵥ t) = c.det • t := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    convert h1 using 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ r, c.adjugate i r * (c *ᵥ t) r = c.det * t i from congrFun h2 i,
      Finset.sum_eq_single j (fun r _ hj => by simp [hj]) (by simp)]
    simp [mul_comm]
  choose c' hc' using this
  have e : c * Matrix.of c' = (p : Ainf p) ^ C • (1 : Matrix (Fin N) (Fin N) _) := by
    refine smul_cancel (mem_nonZeroDivisors_of_ne_zero hd) ?_
    rw [← Matrix.mul_smul, show c.det • Matrix.of c' = (p : Ainf p) ^ C • c.adjugate from
      Matrix.ext fun i j => (hc' i j).symm, Matrix.mul_smul, Matrix.mul_adjugate, smul_comm]
  have e2 := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul] at e2
  obtain ⟨n, -, hn⟩ := (dvd_prime_pow p_prime _).1 ⟨_, e2.symm⟩
  exact ⟨n, hn⟩

theorem ex_gen (hF : T.Fn p) (hR : T.CoefficientPeriodRingProperties p ℤ_[p]) (hU : Un K u) (hS : T.BreuilKisinRing p K u) (hP : T.Proj p) {h : ℕ}
    {ρ : Γ p → GL (Fin N) ℤ_[p]} (π : Per K N h ρ) (b : Bs h π.P) :
    ∃ c : Matrix (Fin N) (Fin N) (Ainf p), (∀ i j, (b.X⁻¹.val * c.map i0) i j ∈ RigidDiscClosure K (u ^ p)) ∧
      (∀ x, (∀ i, (b.X⁻¹.val *ᵥ (i0 ∘ x)) i ∈ RigidDiscClosure K (u ^ p)) →
        ∃ s, (∀ i, s i ∈ Sfr K (u ^ p)) ∧ x = c *ᵥ s) ∧
      (∀ s, (∀ i, s i ∈ Sfr K (u ^ p)) → (∀ j, c0 ((c *ᵥ s) j) = 0) → ∀ i, c0 (s i) = 0) ∧
      ∃ n, Associated c.det ((p : Ainf p) ^ n) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨⟨J, e, l, hl, hJ⟩, ⟨l1, hl1, h11⟩, hP'⟩ := hP K u hU
  replace hJ := fun b k => (hJ b k).2
  obtain ⟨C, hC⟩ := exists_pow_smul_conjugatedFunctional_integral π b hF hR hU hS hP'
  obtain ⟨S, hSe⟩ := hS.ring p hp
  obtain ⟨O, hOe, -⟩ := hS.closure_subring p hp
  have mS : ∀ {a}, a ∈ S ↔ a ∈ Sfr K (u ^ p) := by rw [← hSe]; rfl
  have mO : ∀ {a}, a ∈ O ↔ a ∈ RigidDiscClosure K (u ^ p) := by rw [← hOe]; rfl
  have hv : tm (u ^ p) ∈ S := by
    have := s_cons zero_mem_wittResidue (mS.1 S.one_mem)
    rw [mul_one, zero_add] at this; exact mS.2 this
  let M := Mod S O (fun s hs => mO.2 (i_mem (mS.1 hs))) b.X⁻¹.val
  have sat : ∀ x, (p : S) • x ∈ M → x ∈ M := fun x hx i => by
    obtain ⟨w, hw⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).exists_right_inv
    have h1 := mul_mem (mO.2 (o_inv hl1 h11 (mO.1 (natCast_mem O p)) hw)) (hx i)
    rw [show i0 ∘ ((p : S) • x) = (p : B0 p) • i0 ∘ x from funext fun j =>
      (map_mul i0 (p : Ainf p) (x j)).trans (by rw [map_natCast]; rfl), Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, ← mul_assoc, mul_comm w, hw, one_mul] at h1
    exact h1
  let I : Ideal S := span {(p : S), ⟨_, hv⟩}
  have hI : ∀ s, s ∉ I → IsUnit s := fun s hs => by
    by_cases h1 : IsUnit s.1
    · obtain ⟨t, ht⟩ := h1.exists_right_inv
      exact IsUnit.of_mul_eq_one ⟨t, mS.2 (hS.mem_Sfr_of_mem_rigidDiscClosure _ (o_inv hl1 h11 (i_mem (mS.1 s.2))
        (by rw [← map_mul, ht, map_one])))⟩ (Subtype.ext ht)
    · obtain ⟨a, ha, a', ha', e⟩ := s_nonunit hU hS (mS.1 s.2) h1
      exact (hs (mem_span_pair.2 ⟨⟨a, mS.2 ha⟩, ⟨a', mS.2 ha'⟩, Subtype.ext e.symm⟩)).elim
  have col : ∀ {d} {m : Fin d → Fin N → Ainf p}, Ind I M m →
      ∀ i j, (b.X⁻¹.val * (Matrix.of m)ᵀ.map i0) i j ∈ RigidDiscClosure K (u ^ p) := fun hm i j => mO.1 (hm.1 j i)
  have inj : ∀ {d} {m : Fin d → Fin N → Ainf p}, Ind I M m → ∀ a, (Matrix.of m)ᵀ *ᵥ a = 0 → a = 0 :=
    fun hm => ind_A hl hJ hF b.X _ (col hm) fun s hs e => funext fun i =>
      ind_S S (fun a ha => mS.2 (hS.sat p hp a (mS.1 ha)))
        (ind_p S M sat (pow_ne_zero _ (u_ne hU)) (u_lt hU) hv hm) (fun i => ⟨s i, mS.2 (hs i)⟩)
        ((sum_eq _ _ _).trans e) i
  obtain ⟨d, m, hm, hg⟩ := ex_max I M hI N fun d m hm => le_of_inj _ (inj hm)
  obtain ⟨n, hn⟩ := pow_mem_J (b := tm (u ^ p)) (by rw [coeffZero_teichmuller]; exact u_lt hU)
  have := A_complete (p := p)
  have G := gen (J0 p) S (fun a ha => mS.2 (hS.closed p hp a fun k => (ha k).imp fun s hs => ⟨mS.1 hs.1, hs.2⟩))
    (I ^ (1 + n)) (fun s hs => by
      rw [show I = span {(p : S)} ⊔ span {⟨_, hv⟩} from span_insert _ _] at hs
      obtain ⟨y, z, rfl⟩ := sup_pow_mem hs
      exact add_mem (mul_mem_right _ _ (by simpa using p_mem_J)) (mul_mem_right _ _ hn))
    M m (le_pow I M hg _)
  have G' : ∀ x, (∀ i, (b.X⁻¹.val *ᵥ (i0 ∘ x)) i ∈ RigidDiscClosure K (u ^ p)) →
      ∃ s, (∀ i, s i ∈ Sfr K (u ^ p)) ∧ x = (Matrix.of m)ᵀ *ᵥ s := fun x hx => by
    obtain ⟨s, hs⟩ := G x fun i => mO.2 (hx i)
    exact ⟨_, fun i => mS.1 (s i).2, hs.trans (sum_eq _ _ _)⟩
  have D := dense hJ hF b.X (Matrix.of m)ᵀ C fun j a => by
    obtain ⟨a', ha⟩ := hC _ (hl j) a
    obtain ⟨s, -, hs⟩ := G' a' fun i => by
      rw [ha, ConjugatedFunctional, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      exact mO.1 (mul_mem (pow_mem (natCast_mem O p) _) (mO.2 ((hl j).mem _)))
    exact ⟨s, hs ▸ ha⟩
  obtain rfl : d = N := (le_of_inj _ (inj hm)).antisymm (ge_of_dense _ C D)
  exact ⟨_, col hm, G', fun s hs h0 => ind_p S M sat (pow_ne_zero _ (u_ne hU)) (u_lt hU) hv hm
    (fun i => ⟨s i, mS.2 (hs i)⟩) (by rw [sum_eq]; exact h0), det_of_dense _ C (inj hm) D⟩
end
end BreuilKisin.BoundedProjections
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

namespace BreuilKisin
open BoundedProjections
variable {p : ℕ} [Fact p.Prime]
theorem BoundedProjections.det_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) : (A.map f).det = f A.det := (f.map_det A).symm
theorem BoundedProjections.matrix_map_i0_injective (hF : T.Fn p) {N d : ℕ} {A B : Matrix (Fin N) (Fin d) (Ainf p)}
    (h : A.map i0 = B.map i0) : A = B := Matrix.ext fun i j => i0_inj hF (congrFun (congrFun h i) j)

theorem desc (hR : T.PeriodRingPropertiesAll p) (hF : T.Fn p) (hS : T.BreuilKisinRingAll p) (hP : T.Proj p) (hG : T.FarguesModuleFree p) (hI : T.LaurentIndependenceImpliesTilt p) :
    T.Desc p := by
  intro K u N h ρ π hU
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨b⟩ := hG N h π.P π.Q π.A0 π.PQ π.phi
  replace hS := hS K u hU
  obtain ⟨c, hc, hg, hi, n, w, hw⟩ := ex_gen hF (hR _ coef_padicInt₂) hU hS hP π b
  obtain ⟨-, ⟨l, hl, h1⟩, -⟩ := hP K u hU
  obtain ⟨O, hOe, hK⟩ := hS.closure_subring p hp
  have mO : ∀ {a}, a ∈ O ↔ a ∈ RigidDiscClosure K (u ^ p) := by rw [← hOe]; rfl
  let φ : Ainf p →+* Ainf p := φA.toRingHom
  have fi : ∀ A : Matrix (Fin N) (Fin N) (Ainf p), (A.map i0).map f0 = (A.map φ).map i0 := matrix_map_i0_map_frobenius
  have hphi : b.Z.map φ = b.Z * b.𝒜 := b.phi
  have e1 : b.X⁻¹.val * (b.𝒜 * c.map φ).map i0 = π.A0.val * (b.X⁻¹.val * c.map i0).map f0 := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, ← frobenius_matrix_mul_inv_eq, Matrix.map_mul, fi, Matrix.mul_assoc]
  choose s hs e using fun j => hg (fun i => (b.𝒜 * c.map φ) i j) fun i => by
    change (b.X⁻¹.val * (b.𝒜 * c.map φ).map i0) i j ∈ _
    rw [e1, Matrix.mul_apply]
    exact mO.1 (sum_mem fun k _ => mul_mem (hK (π.k0 i k).1) (mO.2 (hS.phi.2.2 _ (hc k j))))
  let A' : Matrix (Fin N) (Fin N) (Ainf p) := Matrix.of fun i j => s j i
  have e2 : b.𝒜 * c.map φ = c * A' := Matrix.ext fun i j => congrFun (e j) i
  have cφ : ∀ a, c0 (φ a) = c0 a ^ p := fun _ => rfl
  have hA : c0 b.𝒜.det ≠ 0 := fun h0 => by
    have := congrArg (fun X => c0 (Matrix.det X)) b.ht
    simp only [Matrix.det_mul, map_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      map_pow] at this
    exact pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero p c0_xi_ne)) this.symm
  have hA' : c0 A'.det ≠ 0 := fun h0 => by
    have h2 := congrArg Matrix.det e2
    have h3 := congrArg φ hw
    rw [Matrix.det_mul, Matrix.det_mul, det_map] at h2
    rw [map_mul, map_pow, map_natCast] at h3
    have h4 : b.𝒜.det * w = φ w * A'.det := mul_left_cancel₀ (pow_ne_zero n p_ne_A) (by
      linear_combination (w * φ w) * h2 - b.𝒜.det * w * h3 + φ w * A'.det * hw)
    have h5 := congrArg c0 h4
    rw [map_mul, map_mul, h0, mul_zero] at h5
    exact mul_ne_zero hA (w.isUnit.map c0).ne_zero h5
  have eP : (b.Z * c).map i0 = π.P * (b.X⁻¹.val * c.map i0) := by
    rw [← Matrix.mul_assoc, mul_inv_eq_basis_map_inclusion, Matrix.map_mul]
  have e3 : (b.Z * c).map φ = b.Z * c * A' := by
    rw [Matrix.map_mul, hphi, Matrix.mul_assoc, e2, Matrix.mul_assoc]
  have hd := hI K u N (fun g => (ρ g).val) ((b.Z * c).map c0) (A'.map c0) hU
    (fun g hg hu => by
      have h2 : (ρ g).val.map (algebraMap ℤ_[p] (Ainf p)) * (b.Z * c).map (σA g).toRingHom = b.Z * c := by
        refine matrix_map_i0_injective hF ?_
        have h3 : ((b.Z * c).map (σA g).toRingHom).map i0 = ((b.Z * c).map i0).map (gB _ g) :=
          Matrix.ext fun _ _ => (g_i _ _).symm
        have h4 : ((ρ g).val.map (algebraMap ℤ_[p] (Ainf p))).map i0 = (ρ g).val.map (aB _) :=
          Matrix.ext fun _ _ => congrArg (rB p _) ((coord _ coef_padicInt₂).alg _).symm
        have h5 : (b.X⁻¹.val * c.map i0).map (gB _ g) = b.X⁻¹.val * c.map i0 :=
          Matrix.ext fun i j => (hS.gal _ (hc i j) g hg).2 hu
        rw [Matrix.map_mul, h3, h4, eP, Matrix.map_mul, h5, ← Matrix.mul_assoc, π.inv g hg]
      have h3 := congrArg (·.map c0) h2
      simp only [Matrix.map_mul (f := c0)] at h3
      rw [← Matrix.map_mul (L := b.Z)] at h3
      exact h3)
    (fun i j => ⟨_, hs j i, rfl⟩) (by rwa [det_map])
    (by rw [← Matrix.map_mul, ← e3]; rfl)
    (fun a ha h0 => by
      choose t ht e using ha
      obtain rfl : a = c0 ∘ t := funext fun i => (e i).symm
      have h2 := congrArg (b.Y.map c0 *ᵥ ·) h0
      simp only [Matrix.mulVec_zero] at h2
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.mul_assoc, basis_mul_eq_mu_pow_smul_one, Matrix.smul_mul, Matrix.one_mul,
        ← mv, Matrix.smul_mulVec] at h2
      refine funext (hi t ht fun j => ?_)
      have h3 : c0 (mu p ^ h * (c *ᵥ t) j) = 0 := congrFun h2 j
      rw [map_mul, map_pow] at h3
      exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ mu_c0))
  have hu : IsUnit c := by
    rw [Matrix.isUnit_iff_isUnit_det]
    cases n with
    | zero => exact IsUnit.of_mul_eq_one _ (hw.trans (pow_zero _))
    | succ n =>
      have := congrArg c0 hw
      rw [map_mul, map_pow, c0_p, zero_pow n.succ_ne_zero] at this
      rw [det_map, Matrix.det_mul, map_mul] at hd
      exact (mul_ne_zero (right_ne_zero_of_mul hd) (w.isUnit.map c0).ne_zero this).elim
  obtain ⟨c, rfl⟩ := hu
  let ci : GL (Fin N) (B0 p) := Matrix.GeneralLinearGroup.map i0 c
  have hX : ∀ i j, (b.X⁻¹ * ci).val i j ∈ O := fun i j => mO.2 (hc i j)
  refine ⟨⟨b.Z * c.val, (b.X⁻¹ * ci)⁻¹, c⁻¹.val * b.Y, A', c⁻¹.val.map φ * b.ℬ * c.val, ?_, fun x hx => ?_,
    ?_, e3, ?_⟩, fun i j => ⟨mO.1 (inv_mem_GL O (fun o ho t e => mO.2 (o_inv hl h1 (mO.1 ho) e)) _ hX i j),
      mO.1 (by rw [inv_inv]; exact hX i j)⟩, fun i j => hs j i⟩
  · rw [Units.mul_inv_eq_iff_eq_mul]; exact eP
  · obtain ⟨a, rfl⟩ := b.gen x hx
    exact ⟨c⁻¹.val *ᵥ a, by rw [Matrix.mulVec_mulVec, Units.mul_inv_cancel_right]⟩
  · rw [← Matrix.mul_assoc, Units.mul_inv_cancel_right, b.ZY]
  · rw [← Units.inv_mul_cancel_left c A', ← e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (c.val.map φ), ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.mul_assoc _ b.𝒜, b.ht,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.inv_mul]
end BreuilKisin
end
