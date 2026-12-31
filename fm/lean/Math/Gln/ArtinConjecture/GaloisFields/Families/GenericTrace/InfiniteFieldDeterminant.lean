import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.SpanningAndInvertibility
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BoundaryPreservingTrace
variable {k L : Type} [Field k] [Field L] [Algebra k L] {J : Type} {r r' : ℕ}

theorem exists_dual {h : ℕ} (B : Submodule L (Fin r → L)) (v : Fin h → Fin r → L)
    (hv : ∀ a : Fin h → L, ∑ j, a j • v j ∈ B → a = 0) :
    ∃ W : Matrix (Fin h) (Fin r) L, (∀ x ∈ B, W *ᵥ x = 0) ∧ ∀ a : Fin h → L, W *ᵥ (∑ j, a j • v j) = a := by
  let ψ : (Fin h → L) →ₗ[L] (Fin r → L) ⧸ B := B.mkQ ∘ₗ Fintype.linearCombination L v
  have hψ : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    apply hv
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa only [ψ, LinearMap.comp_apply, Fintype.linearCombination_apply, Submodule.mkQ_apply] using ha
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ψ hψ
  refine ⟨LinearMap.toMatrix' (g ∘ₗ B.mkQ), fun x hx => ?_, fun a => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]
  · rw [LinearMap.toMatrix'_mulVec]
    have := LinearMap.congr_fun hg a
    simpa [ψ, Fintype.linearCombination_apply] using this

theorem exists_basis_mod {K : Type} [Field K] (G B : Submodule K (Fin r → K)) :
    ∃ (h : ℕ) (u : Fin h → Fin r → K), (∀ j, u j ∈ G) ∧ (∀ a : Fin h → K, ∑ j, a j • u j ∈ B → a = 0) ∧
      ∀ x ∈ G, ∃ a : Fin h → K, x - ∑ j, a j • u j ∈ B := by
  let φ : G →ₗ[K] (Fin r → K) ⧸ B := B.mkQ ∘ₗ G.subtype
  let b := Module.finBasis K (LinearMap.range φ)
  choose u hu using fun j => (b j).2
  refine ⟨Module.finrank K (LinearMap.range φ), fun j => (u j : Fin r → K), fun j => (u j).2, fun a ha => ?_,
    fun x hx => ?_⟩
  · have h0 : ∑ j, a j • b j = 0 := by
      apply Subtype.ext
      have : φ (∑ j, a j • u j) = 0 := by
        show Submodule.Quotient.mk ((∑ j, a j • u j : G) : Fin r → K) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        simpa [Submodule.coe_sum] using ha
      simpa [Submodule.coe_sum, map_sum, hu] using this
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent a h0)
  · refine ⟨fun j => b.repr ⟨φ ⟨x, hx⟩, LinearMap.mem_range_self _ _⟩ j, ?_⟩
    rw [← Submodule.Quotient.eq]
    have e := congrArg Subtype.val (b.sum_repr ⟨φ ⟨x, hx⟩, LinearMap.mem_range_self _ _⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e
    show B.mkQ x = B.mkQ (∑ j, _ • _)
    rw [map_sum]
    simp only [map_smul]
    refine e.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [← hu j]
    rfl

variable (h : J → Matrix (Fin r) (Fin r) k) (h' : J → Matrix (Fin r') (Fin r') k)

theorem hasInjectiveVanishingPolynomial_map [CharZero k] (G B : Submodule k (Fin r → k)) (G' B' : Submodule k (Fin r' → k))
    (hB : ∀ j, ∀ x ∈ B, h j *ᵥ x ∈ B) :
    HasInjectiveVanishingPolynomial (fun j => (h j).map (algebraMap k L)) (fun j => (h' j).map (algebraMap k L)) (ext G) (ext B) (ext G') (ext B')
      ↔ HasInjectiveVanishingPolynomial h h' G B G' B' := by
  constructor
  · rintro ⟨P, hP, hP'⟩
    set eL := FreeAlgebra.lift L (fun j => (h j).map (algebraMap k L)) P with heL
    obtain ⟨S, _, a, π, eM⟩ := decompM (k := k) eL
    choose Q hQ hQ' using fun s => alg_down h h' P (π s)
    obtain ⟨m, u, huG, huB, hus⟩ := exists_basis_mod G B
    let U : Matrix (Fin r) (Fin m) k := Matrix.of fun i j => u j i
    have hU : ∀ c : Fin m → k, U *ᵥ c = ∑ j, c j • u j := by
      intro c
      funext i
      simp [U, Matrix.mulVec, dotProduct, mul_comm]
    have hUL : ∀ c : Fin m → L, U.map (algebraMap k L) *ᵥ c = ∑ j, c j • (up (u j) : Fin r → L) := by
      intro c
      funext i
      simp [U, Matrix.mulVec, dotProduct, mul_comm, up]
    clear_value U
    have hindep : ∀ c : Fin m → L, ∑ j, c j • (eL *ᵥ (up (u j) : Fin r → L)) ∈ (ext B : Submodule L (Fin r → L)) → c = 0 := by
      intro c hc
      have hx : ∑ j, c j • (up (u j) : Fin r → L) ∈ ext G :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (up_mem (huG j))
      have hb : ∑ j, c j • (up (u j) : Fin r → L) ∈ ext B := by
        by_contra hn
        refine hP _ hx hn ?_
        rw [Matrix.mulVec_sum]
        simpa only [mulVec_smul] using hc
      funext j
      refine eq_zero_of_proj (k := k) fun π' => ?_
      have h3 := mem_ext_iff.1 hb π'
      rw [proj_sum] at h3
      simp only [proj_up] at h3
      exact congrFun (huB _ h3) j
    obtain ⟨W, hWB, hWv⟩ := exists_dual (ext B : Submodule L (Fin r → L)) _ hindep
    obtain ⟨S', _, a', π', eW⟩ := decompM (k := k) W
    have hWM : W * eL * U.map (algebraMap k L) = 1 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun c => ?_)
      simp only [Matrix.toLin'_apply, one_mulVec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hUL, Matrix.mulVec_sum]
      simpa only [mulVec_smul] using hWv c
    let Wp : Matrix (Fin m) (Fin r) (MvPolynomial (S' ⊕ S) k) :=
      ∑ s, (MvPolynomial.X (Sum.inl s) : MvPolynomial (S' ⊕ S) k) •
        (W.map (π' s)).map (MvPolynomial.C : k →+* MvPolynomial (S' ⊕ S) k)
    let Mp : Matrix (Fin r) (Fin r) (MvPolynomial (S' ⊕ S) k) :=
      ∑ s, (MvPolynomial.X (Sum.inr s) : MvPolynomial (S' ⊕ S) k) •
        (eL.map (π s)).map (MvPolynomial.C : k →+* MvPolynomial (S' ⊕ S) k)
    let Dp : MvPolynomial (S' ⊕ S) k := (Wp * Mp * U.map (MvPolynomial.C : k →+* MvPolynomial (S' ⊕ S) k)).det
    have hev : ∀ {A : Type} [CommRing A] (φ : MvPolynomial (S' ⊕ S) k →+* A) (g : k →+* A)
        (hg : φ.comp MvPolynomial.C = g),
        φ Dp = ((∑ s, φ (MvPolynomial.X (Sum.inl s)) • (W.map (π' s)).map g) *
          (∑ s, φ (MvPolynomial.X (Sum.inr s)) • (eL.map (π s)).map g) * U.map g).det := by
      intro A _ φ g hg
      subst hg
      simp only [Dp, Wp, Mp, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
      congr 3
      all_goals
        ext i j
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
          RingHom.comp_apply]
    have hne : Dp ≠ 0 := by
      intro h0
      have h1 := hev (MvPolynomial.eval₂Hom (algebraMap k L) (Sum.elim a' a)) (algebraMap k L)
        (RingHom.ext fun x => MvPolynomial.eval₂Hom_C _ _ x)
      simp only [h0, map_zero, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr] at h1
      rw [← eW, ← eM, hWM, Matrix.det_one] at h1
      exact zero_ne_one h1
    obtain ⟨x, hx⟩ : ∃ x : S' ⊕ S → k, MvPolynomial.eval x Dp ≠ 0 := by
      by_contra hn
      exact hne (MvPolynomial.funext fun x => by simpa using not_exists.1 hn x)
    have h1 := hev (MvPolynomial.eval x) (RingHom.id k) (RingHom.ext fun z => MvPolynomial.eval_C z)
    simp only [MvPolynomial.eval_X, RingHom.coe_id, Matrix.map_id] at h1
    set Wk := ∑ s, x (Sum.inl s) • W.map (π' s) with hWk
    set Mk := ∑ s, x (Sum.inr s) • eL.map (π s) with hMk
    have hdet : IsUnit (Wk * Mk * U) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (h1 ▸ hx))
    have hMQ : FreeAlgebra.lift k h (∑ s, x (Sum.inr s) • Q s) = Mk := by
      simp only [hMk, map_sum, map_smul, hQ]
      rfl
    refine ⟨∑ s, x (Sum.inr s) • Q s, fun v hv hvB hMv => ?_, fun v hv => ?_⟩
    · obtain ⟨c, hc⟩ := hus v hv
      have hWk0 : ∀ z ∈ B, Wk *ᵥ z = 0 := by
        intro z hz
        rw [hWk, Matrix.sum_mulVec]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [Matrix.smul_mulVec, ← proj_mul_up, hWB _ (up_mem hz)]
        funext i
        simp
      have hst := lift_stable h B hB (∑ s, x (Sum.inr s) • Q s) _ hc
      rw [hMQ] at hst hMv
      have h4 : (Wk * Mk * U) *ᵥ c = 0 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hU]
        have := hWk0 _ (B.sub_mem hMv hst)
        rwa [← mulVec_sub, sub_sub_cancel] at this
      have hc0 : c = 0 := Matrix.mulVec_injective_iff_isUnit.2 hdet (by rw [h4, mulVec_zero])
      apply hvB
      simpa [hc0] using hc
    · rw [map_sum, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun s _ => ?_
      rw [map_smul, Matrix.smul_mulVec, hQ', ← proj_mul_up]
      exact Submodule.smul_mem _ _ (mem_ext_iff.1 (hP' _ (up_mem hv)) (π s))
  · rintro ⟨P, hP, hP'⟩
    obtain ⟨P', e, e'⟩ := alg_up (L := L) h h' P
    refine ⟨P', fun v hv hvB hMv => hvB (mem_ext_iff.2 fun π => ?_), fun v hv => mem_ext_iff.2 fun π => ?_⟩
    · rw [e] at hMv
      by_contra hn
      refine hP _ (mem_ext_iff.1 hv π) hn ?_
      rw [← proj_map]
      exact mem_ext_iff.1 hMv π
    · rw [e', proj_map]
      exact hP' _ (mem_ext_iff.1 hv π)

end ArtinGaloisProofs.BoundaryPreservingTrace
