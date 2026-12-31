import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.GoodPrimes
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
open Matrix Eis
variable {Λ D U n m : Type} [CommRing Λ] [CommRing D] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {b c : n → D}

theorem adj_right' {B : Matrix n n D} (h : B *ᵥ b = 0) (i j k : n) :
    B.adjugate i j * b k = B.adjugate k j * b i := by
  have e : B.updateRow j (Pi.single i 1) *ᵥ b = Pi.single j (b i) := by
    rw [updateRow_mulVec, h]; simp; rfl
  have := congrFun (congrArg ((B.updateRow j (Pi.single i 1)).adjugate *ᵥ ·) e) k
  simpa [adjugate_mul, smul_mulVec, adjugate_apply, mul_comm] using this

variable {ψ : Λ →+* D} {B B' : Matrix n n Λ}

theorem adj_map (i j : n) : (B.map ψ).adjugate i j = ψ (B.adjugate i j) :=
  (congrFun₂ (ψ.map_adjugate B) i j).symm

theorem adj_right (h : B.map ψ *ᵥ b = 0) (i j k : n) :
    ψ (B.adjugate i j) * b k = ψ (B.adjugate k j) * b i := by
  simpa only [adj_map] using adj_right' h i j k

theorem adj_left (h : c ᵥ* B.map ψ = 0) (i j l : n) :
    ψ (B.adjugate i j) * c l = ψ (B.adjugate i l) * c j := by
  simpa only [← adjugate_transpose, transpose_apply, adj_map] using
    adj_right' ((mulVec_transpose _ _).trans h) j i l

theorem adj_form (hb : B.map ψ *ᵥ b = 0) (hc : c ᵥ* B.map ψ = 0) (P : Matrix n n Λ) (i j : n) :
    ψ (B.adjugate i j) * (c ⬝ᵥ (P.map ψ *ᵥ b)) = b i * c j * ψ (trace (P * B.adjugate)) := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, map_sum, map_mul, Finset.mul_sum, map_apply]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  linear_combination ψ (P l k) * c l * adj_right hb i j k + ψ (P l k) * b i * adj_left hc k j l

variable {S : Eis Λ U} {𝔶 𝔤 : Ideal Λ} {γ : U → D}

omit [Fintype n] [DecidableEq n] in
theorem map_twist (h : ψ (S.p : Λ) = 0) : (B + S.q • B').map ψ = B.map ψ := by
  obtain ⟨e, he⟩ := S.pow
  rw [map_natCast] at h
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply]
  simp [he, h]

theorem adj_form_mod (hb : B.map ψ *ᵥ b = 0) (hc : c ᵥ* (B + S.q • B').map ψ = 0) (P : Matrix n n Λ) (i j : n) :
    (S.p : D) ∣ ψ (B.adjugate i j) * (c ⬝ᵥ (P.map ψ *ᵥ b)) - b i * c j * ψ (trace (P * B.adjugate)) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have hp : (Ideal.Quotient.mk (Ideal.span {(S.p : D)})).comp ψ S.p = 0 := by
    rw [RingHom.comp_apply, map_natCast ψ]; exact Ideal.Quotient.mk_singleton_self _
  generalize Ideal.Quotient.mk (Ideal.span {(S.p : D)}) = π at hp ⊢
  have := adj_form (ψ := π.comp ψ) (B := B) (b := π ∘ b) (c := π ∘ c)
    (funext fun i => (π.map_mulVec (B.map ψ) b i).symm.trans (by rw [hb]; simp))
    (by rw [← map_twist (B' := B') hp]
        exact funext fun i => (π.map_vecMul ((B + S.q • B').map ψ) c i).symm.trans (by rw [hc]; simp)) P i j
  simpa only [dotProduct, mulVec, map_sum, map_mul, map_apply, RingHom.comp_apply, Function.comp_apply] using this

omit [DecidableEq n] in
theorem form_eq_zero (site : S.Site 𝔶 ψ) (hb : B.map ψ *ᵥ b = 0) (hc : c ᵥ* (B + S.q • B').map ψ = 0) :
    c ⬝ᵥ (B'.map ψ *ᵥ b) = 0 := by
  have := site.dom
  obtain ⟨e, he⟩ := S.pow
  have h : (B + S.q • B').map ψ = B.map ψ + (S.q : D) • B'.map ψ := by
    ext i j; simp only [map_apply, Matrix.add_apply, Matrix.smul_apply]; simp
  have := dotProduct_mulVec c ((B + S.q • B').map ψ) b
  rw [hc, h, add_mulVec, hb, smul_mulVec] at this
  simpa [he, site.prime.ne_zero] using this

omit [DecidableEq n] [DecidableEq m] in
theorem trace_sub_equiv (A : Matrix n n D) (e : m ≃ n) : trace (A.submatrix e e) = trace A :=
  e.sum_comp fun i => A i i

theorem presents_reindex (h : S.Presents 𝔶 B B') (e : m ≃ n) :
    S.Presents 𝔶 (B.submatrix e e) (B'.submatrix e e) where
  noeth := h.noeth
  smooth := h.smooth
  le := h.le
  det₂ := by simpa using h.det₂
  det₁ := by have := h.det₁; rwa [← det_submatrix_equiv_self e] at this
  versal := by
    intro C C'
    let φ := reindexAlgEquiv (Λ ⧸ 𝔶) (Λ ⧸ 𝔶) e.symm
    obtain ⟨C, rfl⟩ := φ.surjective C
    obtain ⟨C', rfl⟩ := φ.surjective C'
    have h₁ (A : Matrix n n Λ) : (A.submatrix e e).map (Ideal.Quotient.mk 𝔶) = φ (A.map (Ideal.Quotient.mk 𝔶)) := rfl
    have h₂ (A : Matrix n n Λ) (a : U) : (A.submatrix e e).map (S.der a) = (A.map (S.der a)).submatrix e e := rfl
    have h₃ A : trace (φ A) = trace A := trace_sub_equiv A e
    simp only [h₂, h₁, ← map_mul, ← map_add, h₃, map_eq_zero_iff φ φ.injective]
    exact h.versal C C'
  corank v hv li := by
    refine h.corank (fun i => v i ∘ e.symm) (fun i => ?_)
      (li.map' (LinearEquiv.funCongrLeft (Λ ⧸ 𝔶) (Λ ⧸ 𝔶) e.symm).toLinearMap (LinearEquiv.ker _))
    have := hv i
    rw [← submatrix_map, submatrix_mulVec_equiv] at this
    exact e.surjective.injective_comp_right this

theorem positive (h : S.PositiveFor 𝔶 ψ B B' γ) : S.Positive 𝔶 ψ γ := by
  obtain ⟨b, c, P, hb, hc, hγ, hP⟩ := h.form
  have e := (Fintype.equivFin n).symm
  have hv (v : n → D) : (v ∘ e) ∘ e.symm = v := by ext; simp
  refine ⟨_, _, _, h.toModP, presents_reindex h.presents e, b ∘ e, c ∘ e, fun a => (P a).submatrix e e, ?_, ?_, ?_, ?_⟩
  · rw [← submatrix_map, submatrix_mulVec_equiv, hv, hb]; rfl
  · change _ ᵥ* ((B + S.q • B').map ψ).submatrix e e = 0
    rw [submatrix_vecMul_equiv, hv, hc]; rfl
  · simpa only [← submatrix_map, submatrix_mulVec_equiv, hv, comp_equiv_dotProduct_comp_equiv] using hγ
  · simpa only [adjugate_submatrix_equiv_self, submatrix_mul_equiv, trace_sub_equiv] using hP

end ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
