import Gln.AbelianVarieties.MumfordTate.ThetaModels.MumfordTateStatement
import Gln.AbelianVarieties.MumfordTate.ThetaModels.PeriodLatticeSpan
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.IdealZeros

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

open MvPolynomial

variable {n : ℕ}

noncomputable def matrixPairSubstitution {S : Type} [CommRing S] (A B : Mat S n) :
    MvPolynomial (Fin n × Fin n) S →+* MvPolynomial (Fin n × Fin n) S :=
  eval₂Hom C fun s => (A.map C * (of fun a b => (X (a, b) : MvPolynomial (Fin n × Fin n) S))
    * B.map C : Mat _ n) s.1 s.2

section
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (A B : Mat S n)

theorem eval_matrixPairSubstitution (T : Mat S' n) (p) : eval₂Hom f (fun s => T s.1 s.2) (matrixPairSubstitution A B p)
    = eval₂Hom f (fun s => (A.map f * T * B.map f : Mat _ n) s.1 s.2) p := by
  refine DFunLike.congr_fun (?_ : (eval₂Hom f fun s => T s.1 s.2).comp (matrixPairSubstitution A B) = _) p
  refine ringHom_ext (fun a => by simp [matrixPairSubstitution]) fun s => ?_
  simp [matrixPairSubstitution, Matrix.mul_apply]

theorem map_matrixPairSubstitution (p) : map f (matrixPairSubstitution A B p) = matrixPairSubstitution (A.map f) (B.map f) (map f p) := by
  refine DFunLike.congr_fun (?_ : (map f).comp (matrixPairSubstitution A B) = (matrixPairSubstitution _ _).comp (map f)) p
  refine ringHom_ext (fun a => by simp [matrixPairSubstitution]) fun s => ?_
  simp [matrixPairSubstitution, Matrix.mul_apply]

theorem matrixPairSubstitution_inverse (h : B * A = 1) (p) : matrixPairSubstitution A B (matrixPairSubstitution B A p) = p := by
  refine (eval_matrixPairSubstitution C B A _ p).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (B.map C) (A.map C), ← Matrix.map_mul, h,
    Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]
  exact eval₂_eta p
end

theorem matrixPairSubstitution_mem_mumfordTateVanishingIdeal {A B : Mat ℚ n} (h : B * A = 1) {ξ : Mat ℝ n} {p}
    (hp : p ∈ MumfordTateVanishingIdeal (qr A * ξ * qr B)) : matrixPairSubstitution A B p ∈ MumfordTateVanishingIdeal ξ := fun T hT => by
  have h' : A * B = 1 := mul_eq_one_comm.1 h
  have e : ∀ {P Q : Mat ℚ n}, P * Q = 1 →
      P.map (algebraMap ℚ ℂ) * Q.map (algebraMap ℚ ℂ) = 1 := fun k => by
    rw [← Matrix.map_mul, k, Matrix.map_one _ (map_zero _) (map_one _)]
  refine (eval_matrixPairSubstitution (algebraMap ℚ ℂ) A B T p).trans (hp _ ?_)
  induction hT using Submonoid.closure_induction with
  | mem T hT =>
    obtain ⟨σ, a, b, h0, rfl⟩ := hT
    refine Submonoid.subset_closure ⟨σ, a, b, h0, ?_⟩
    have q1 : qr A * qr B = 1 := by
      rw [← qr_mul, h']; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
    have : a • (1 : Mat ℝ n) + b • (qr A * ξ * qr B) = qr A * (a • 1 + b • ξ) * qr B := by
      simp [mul_add, add_mul, q1]
    have c : ∀ P : Mat ℚ n, (cx (qr P)).map σ = P.map (algebraMap ℚ ℂ) := fun P => by
      ext i j; simp [cx, qr]
    rw [this, complexifyMatrix_mul₂, complexifyMatrix_mul₂, Matrix.map_mul, Matrix.map_mul, c, c]
  | one => rw [mul_one, e h']; exact one_mem _
  | mul x y _ _ hx hy =>
    have := mul_mem hx hy
    rwa [mul_assoc (_ * x), ← mul_assoc (B.map _), ← mul_assoc (B.map _), e h, one_mul,
      ← mul_assoc, mul_assoc _ x] at this

theorem matrixPairSubstitution_mem_span_mumfordTateIdeal {S : Type} [Field S] [Algebra ℚ S] {A B : Mat ℚ n} (h : B * A = 1) {ξ : Mat ℝ n} {p}
    (hp : p ∈ Ideal.span (map (algebraMap ℚ S) '' MumfordTateVanishingIdeal (qr A * ξ * qr B))) :
    matrixPairSubstitution (A.map (algebraMap ℚ S)) (B.map (algebraMap ℚ S)) p ∈
      Ideal.span (map (algebraMap ℚ S) '' MumfordTateVanishingIdeal ξ) := by
  refine Ideal.mem_comap.1 (Ideal.span_le.2 ?_ hp)
  rintro _ ⟨q, hq, rfl⟩
  exact Ideal.mem_comap.2 (Ideal.subset_span ⟨_, matrixPairSubstitution_mem_mumfordTateVanishingIdeal h hq, map_matrixPairSubstitution _ _ _ _⟩)

theorem mem_span_mumfordTateIdeal_conj_iff {S : Type} [Field S] [Algebra ℚ S] {A B : Mat ℚ n} (h : B * A = 1)
    {ξ : Mat ℝ n} {p} : p ∈ Ideal.span (map (algebraMap ℚ S) '' MumfordTateVanishingIdeal (qr A * ξ * qr B)) ↔
    matrixPairSubstitution (A.map (algebraMap ℚ S)) (B.map (algebraMap ℚ S)) p ∈
      Ideal.span (map (algebraMap ℚ S) '' MumfordTateVanishingIdeal ξ) := by
  refine ⟨matrixPairSubstitution_mem_span_mumfordTateIdeal h, fun k => ?_⟩
  have h' : A * B = 1 := mul_eq_one_comm.1 h
  have q1 : qr B * qr A = 1 := by
    rw [← qr_mul, h]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have e : ξ = qr B * (qr A * ξ * qr B) * qr A := by
    rw [← mul_assoc, ← mul_assoc, q1, one_mul, mul_assoc, q1, mul_one]
  rw [e] at k
  have := matrixPairSubstitution_mem_span_mumfordTateIdeal h' k
  rwa [matrixPairSubstitution_inverse _ _ (by
    rw [← Matrix.map_mul, h', Matrix.map_one _ (map_zero _) (map_one _)])] at this

theorem aeval_matrix_map_entries {S S' : Type} [Field S] [Field S'] [CharZero S] [CharZero S'] (f : S →+* S')
    (T : Mat S n) (q : MvPolynomial (Fin n × Fin n) ℚ) :
    aeval (fun s => T.map f s.1 s.2) q = f (aeval (fun s => T s.1 s.2) q) :=
  (comp_aeval_apply (f := fun s : Fin n × Fin n => T s.1 s.2) f.toRatAlgHom q).symm

theorem mumfordTateIdeal_eq_vanishingIdeal {b : Fin n → Fin g → ℂ} {ξ : Mat ℝ n}
    (h : ∀ z x, IsHodgeMatrix b z x ↔ x = z.re • 1 + z.im • ξ) : MumfordTateIdeal b = MumfordTateVanishingIdeal ξ := by
  refine Set.Subset.antisymm ?_ (Set.subset_sUnion_of_mem ⟨fun q hq z x hz hx => ?_,
    fun x y hx hy => aeval_mumfordTateIdeal_mul_eq_zero hx hy⟩)
  · rintro p ⟨I, ⟨h1, h2⟩, hp⟩ T hT
    have gen : ∀ (σ : ℂ ≃+* ℂ) (a b : ℝ), (a, b) ≠ 0 → ∀ q ∈ I,
        aeval (fun s => (cx (a • 1 + b • ξ)).map σ s.1 s.2) q = 0 := fun σ a b h0 q hq => by
      have := h1 q hq ⟨a, b⟩ _ (fun e => h0 (Prod.ext (congrArg re e) (congrArg im e)))
        ((h _ _).2 rfl)
      refine (aeval_matrix_map_entries ((σ : ℂ →+* ℂ).comp ofRealHom) _ q).trans ?_
      exact (congrArg _ this).trans (map_zero _)
    revert p
    induction hT using Submonoid.closure_induction with
    | mem T hT =>
      obtain ⟨σ, a, b, h0, rfl⟩ := hT
      exact gen σ a b h0
    | one =>
      have := gen (RingEquiv.refl ℂ) 1 0 (by simp)
      have e : (cx ((1 : ℝ) • 1 + (0 : ℝ) • ξ)).map (RingEquiv.refl ℂ) = 1 := by
        ext i j; by_cases k : i = j <;> simp [cx, one_apply, k]
      rwa [e] at this
    | mul x y _ _ hx hy => exact h2 x y hx hy
  · obtain rfl := (h _ _).1 hx
    have := hq _ (Submonoid.subset_closure ⟨RingEquiv.refl ℂ, z.re, z.im,
      fun e => hz (Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)), rfl⟩)
    exact ofRealHom.injective (((aeval_matrix_map_entries ofRealHom _ q).symm.trans this).trans (map_zero _).symm)

variable {A : Type} [AddCommGroup A]

theorem mumford_tate_ideal_comparison {K : IntermediateField ℚ ℂ} (u : (Fin g → ℂ) →+ A)
    (hu : Function.Surjective u) (b : Module.Basis (Fin n) ℤ u.ker)
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m)
    {G : (ℂ ≃+* ℂ) → Prop} (φ : ∀ σ, G σ → A →+ A) (X : GalRep K n)
    (hrel : ∀ (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ), N ≠ 0 → ∃ U : Mat ℤ n, (∃ h : G γ.toRingEquiv,
      ∀ m : Fin n → ℤ, φ _ h (u (L fun a => (m a : ℝ) / N)) = u (L fun a => ((U *ᵥ m) a : ℝ) / N)) ∧
      U.map (Int.cast : ℤ → ZMod N) = X.r N γ)
    {ξ : Mat ℝ n} (hξ : ∀ x, L (ξ *ᵥ x) = I • L x) {l : ℕ} [hl : Fact l.Prime]
    {F : IntermediateField ℚ ℂ} (hF : K ≤ F)
    (hT : ∀ p, p ∈ Ideal.span (map (algebraMap ℚ ℚ_[l]) '' MumfordTateVanishingIdeal ξ) ↔
      ∀ γ, Opn F γ → ∀ R, Lim X l γ R → eval (fun s => R s.1 s.2) p = 0) (p) :
    p ∈ Ideal.span (map (algebraMap ℚ ℚ_[l]) '' MumfordTateIdeal fun i => (b i : Fin g → ℂ)) ↔
      ∀ σ (h : G σ), (∀ z ∈ F, σ z = z) → ∀ R, IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l
        (φ σ h) R → eval (fun s : Fin n × Fin n => (R s.1 s.2 : ℚ_[l])) p = 0 := by
  obtain ⟨M, hb, hM, hint⟩ := tateMatrix_intertwine_lattice_basis_change u b L h₁
  have det : ∀ (S : Type) [Field S] [CharZero S], (M.map (Int.cast : ℤ → S)).det ≠ 0 :=
    fun S _ _ => by rw [← Int.cast_det]; exact Int.cast_ne_zero.mpr hM
  have hz : ∀ (z : ℂ) x, L ((z.re • 1 + z.im • ξ) *ᵥ x) = z • L x := fun z x => by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, map_add, map_smul, map_smul, hξ]
    conv_rhs => rw [← re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hod : ∀ z h, IsHodgeMatrix (fun i => (b i : Fin g → ℂ)) z h ↔
      (z.re • 1 + z.im • ξ) * M.map Int.cast = M.map Int.cast * h := fun z h => by
    rw [← Matrix.ext_iff, forall_comm]
    refine forall_congr' fun j => ?_
    beta_reduce
    rw [← L.apply_symm_apply (b j), ← hz, ← L.eq_symm_apply, map_sum, funext_iff]
    refine forall_congr' fun a => ?_
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, hb, smul_eq_mul, Matrix.mul_apply,
      mulVec, dotProduct, Matrix.map_apply, mul_comm]
  have m1 : zq M * (zq M)⁻¹ = 1 := mul_nonsing_inv _ (det ℚ).isUnit
  have mr : qr (zq M) = M.map Int.cast := by ext i j; simp [qr, zq]
  have ml : (zq M).map (algebraMap ℚ ℚ_[l]) = M.map Int.cast := by ext i j; simp [zq]
  have m2 : ((zq M)⁻¹).map (algebraMap ℚ ℚ_[l]) * M.map Int.cast = 1 := by
    rw [← ml, ← Matrix.map_mul, mul_eq_one_comm.1 m1, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [mumfordTateIdeal_eq_vanishingIdeal (ξ := qr (zq M)⁻¹ * ξ * qr (zq M)) fun z x => ?_, mem_span_mumfordTateIdeal_conj_iff m1, hT]
  swap
  · have u := (det ℝ).isUnit
    have e : z.re • (1 : Mat ℝ n) + z.im • (qr (zq M)⁻¹ * ξ * qr (zq M)) =
        (M.map Int.cast)⁻¹ * ((z.re • 1 + z.im • ξ) * M.map Int.cast) := by
      rw [qr_inv, mr, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm, one_mul, nonsing_inv_mul _ u, mul_assoc]
    rw [hod, e]
    exact ⟨fun k => by rw [k, nonsing_inv_mul_cancel_left _ _ u],
      fun k => by rw [k, mul_nonsing_inv_cancel_left _ _ u]⟩
  have key : ∀ (γ : ℂ ≃ₐ[K] ℂ) (h : G γ.toRingEquiv) R R',
      IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l (φ _ h) R → Lim X l γ R' →
      eval (fun s => R' s.1 s.2) (matrixPairSubstitution (((zq M)⁻¹).map (algebraMap ℚ ℚ_[l]))
        ((zq M).map (algebraMap ℚ ℚ_[l])) p)
        = eval (fun s : Fin n × Fin n => (R s.1 s.2 : ℚ_[l])) p := by
    rintro γ h R _ hR ⟨R', rfl, hR'⟩
    have := hint l (φ _ h) R R' hR fun ν => by
      obtain ⟨U, ⟨h', hU⟩, hU'⟩ := hrel γ (l ^ ν) (pow_ne_zero _ hl.out.ne_zero)
      exact ⟨U, hU'.trans (hR' ν).symm, hU⟩
    have h2 := congrArg (fun Z => Matrix.map Z (PadicInt.Coe.ringHom (p := l))) this
    simp only [Matrix.map_mul] at h2
    have h3 : R'.map ((↑) : ℤ_[l] → ℚ_[l]) * M.map (Int.cast : ℤ → ℚ_[l])
        = M.map (Int.cast : ℤ → ℚ_[l]) * R.map (↑) := by
      convert h2 using 2 <;> first | rfl | (ext i j; simp)
    refine (eval_matrixPairSubstitution (RingHom.id _) _ _ _ p).trans ?_
    rw [RingHom.coe_id, Matrix.map_id, Matrix.map_id, ml, mul_assoc, h3, ← mul_assoc, m2, one_mul]
    rfl
  constructor
  · intro h σ hG hσ R hR
    obtain ⟨R', hR'⟩ := X.exists_padic l
    let γ : ℂ ≃ₐ[K] ℂ := AlgEquiv.ofRingEquiv (f := σ) fun z => hσ z (hF z.2)
    exact (key γ hG R _ hR ⟨R' γ, rfl, hR' γ⟩).symm.trans (h γ hσ _ ⟨R' γ, rfl, hR' γ⟩)
  · intro h γ hγ R' hR'
    obtain ⟨U, ⟨hG, -⟩, -⟩ := hrel γ 1 one_ne_zero
    obtain ⟨R, hR, -⟩ := existsUnique_tateMatrix u hu b l (φ _ hG)
    exact (key γ hG R R' hR hR').trans (h _ hG hγ R hR)

end MumfordTateTateForms
