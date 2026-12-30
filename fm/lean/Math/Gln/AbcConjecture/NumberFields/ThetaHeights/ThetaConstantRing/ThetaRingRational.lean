module

public import Mathlib
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.ThetaRealisation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Ring

open MvPolynomial

private theorem rename_weightedHomogeneousComponent {α β : Type} (e : α ≃ β) (w : β → ℕ)
    (m : ℕ) (G : MvPolynomial α ℚ) :
    rename e (weightedHomogeneousComponent (w ∘ e) m G) =
      weightedHomogeneousComponent w m (rename e G) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial d a =>
    have hw : Finsupp.weight w (d.mapDomain e) = Finsupp.weight (w ∘ e) d := by
      simp only [Finsupp.weight_apply]
      rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      rfl
    rw [rename_monomial, weightedHomogeneousComponent_of_mem
        (isWeightedHomogeneous_monomial _ _ _ rfl), weightedHomogeneousComponent_of_mem
        (isWeightedHomogeneous_monomial _ _ _ rfl), hw]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem mem_siegelRelations {g : ℕ} {σ : Type} {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    {G : MvPolynomial σ ℚ} :
    G ∈ siegelRelations F ↔ ∀ τ, Siegel τ → aeval (fun s => F s τ) G = 0 := by
  simp only [siegelRelations, RingHom.mem_ker, funext_iff, Pi.zero_apply, Subtype.forall]
  refine forall₂_congr fun τ hτ => ?_
  suffices h : ∀ H : MvPolynomial σ ℚ,
      aeval (fun s (τ' : {τ // Siegel τ}) => F s τ'.1) H ⟨τ, hτ⟩ = aeval (fun s => F s τ) H by
    rw [h]
  intro H
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

private theorem continuousOn_aeval {g : ℕ} {σ : Type} {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, ContinuousOn (F s) {τ | Siegel τ}) (G : MvPolynomial σ ℚ) :
    ContinuousOn (fun τ => aeval (fun s => F s τ) G) {τ | Siegel τ} := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact continuousOn_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p s hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hF s)

section Fractions

variable {σ η : Type} [Fintype η] (P Q : η → MvPolynomial σ ℚ)

private abbrev fractionRelations : Ideal (MvPolynomial (σ ⊕ η) ℚ) :=
  Ideal.span (Set.range fun y => X (Sum.inr y) * rename Sum.inl (Q y) - rename Sum.inl (P y))

private theorem exists_pow_mul_sub_rename_mem (H : MvPolynomial (σ ⊕ η) ℚ) :
    ∃ (N : ℕ) (H₀ : MvPolynomial σ ℚ),
      rename Sum.inl (∏ y, Q y) ^ N * H - rename Sum.inl H₀ ∈ fractionRelations P Q := by
  classical
  have hK : ∀ y, X (Sum.inr y) * rename Sum.inl (Q y) - rename Sum.inl (P y) ∈
      fractionRelations P Q := fun y => Ideal.subset_span ⟨y, rfl⟩
  induction H using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨N₁, p₀, h₁⟩ := hp
    obtain ⟨N₂, q₀, h₂⟩ := hq
    refine ⟨N₁ + N₂, (∏ y, Q y) ^ N₂ * p₀ + (∏ y, Q y) ^ N₁ * q₀, ?_⟩
    convert Ideal.add_mem _ (Ideal.mul_mem_left _ (rename Sum.inl (∏ y, Q y) ^ N₂) h₁)
      (Ideal.mul_mem_left _ (rename Sum.inl (∏ y, Q y) ^ N₁) h₂) using 1
    simp only [map_add, map_mul, map_pow]
    ring
  | mul_X p z hp =>
    obtain ⟨N, p₀, h⟩ := hp
    cases z with
    | inl s =>
      refine ⟨N, p₀ * X s, ?_⟩
      convert Ideal.mul_mem_right (X (Sum.inl s)) _ h using 1
      simp only [map_mul, rename_X]
      ring
    | inr y =>
      refine ⟨N + 1, p₀ * P y * ∏ y' ∈ Finset.univ.erase y, Q y', ?_⟩
      convert Ideal.add_mem _
        (Ideal.mul_mem_left _ (rename Sum.inl (∏ y, Q y) * X (Sum.inr y)) h)
        (Ideal.mul_mem_left _ (rename Sum.inl (p₀ * ∏ y' ∈ Finset.univ.erase y, Q y')) (hK y))
        using 1
      rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ y)]
      simp only [map_mul]
      ring

end Fractions

section Relations

variable {g : ℕ} {σ η : Type} [Finite η] {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
  {v : η → Matrix (Fin g) (Fin g) ℂ → ℂ} {J : Ideal (MvPolynomial (σ ⊕ η) ℚ)}
  {P Q : η → MvPolynomial σ ℚ}

private theorem mem_iff_forall_siegel [J.IsPrime]
    (hJ : J.comap (rename Sum.inl) = siegelRelations F) (hQ : ∀ y, Q y ∉ siegelRelations F)
    (hPQ : ∀ y, X (Sum.inr y) * rename Sum.inl (Q y) - rename Sum.inl (P y) ∈ J)
    (hv : ∀ y τ, Siegel τ →
      aeval (fun s => F s τ) (Q y) * v y τ = aeval (fun s => F s τ) (P y))
    (hF : ∀ s, ContinuousOn (F s) {τ | Siegel τ}) (hvc : ∀ y, ContinuousOn (v y) {τ | Siegel τ})
    (hdense : ∀ Q ∉ siegelRelations F, ∀ τ, Siegel τ →
      τ ∈ closure {τ' | Siegel τ' ∧ aeval (fun s => F s τ') Q ≠ 0})
    (H : MvPolynomial (σ ⊕ η) ℚ) :
    H ∈ J ↔ ∀ τ, Siegel τ → aeval (Sum.elim (fun s => F s τ) fun y => v y τ) H = 0 := by
  classical
  have := Fintype.ofFinite η
  have hprime : (siegelRelations F).IsPrime := hJ ▸ Ideal.comap_isPrime _ J
  have hD : ∏ y, Q y ∉ siegelRelations F := by
    rw [hprime.prod_mem_iff]
    rintro ⟨y, -, hy⟩
    exact hQ y hy
  have hKJ : fractionRelations P Q ≤ J := Ideal.span_le.2 (Set.range_subset_iff.2 hPQ)
  have hK : ∀ τ, Siegel τ → fractionRelations P Q ≤
      RingHom.ker (aeval (Sum.elim (fun s => F s τ) fun y => v y τ)) := fun τ hτ =>
    Ideal.span_le.2 <| Set.range_subset_iff.2 fun y => by
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      simp only [map_sub, map_mul, aeval_X, Sum.elim_inr, aeval_rename, Sum.elim_comp_inl]
      rw [mul_comm, hv y τ hτ, sub_self]
  obtain ⟨N, H₀, hH⟩ := exists_pow_mul_sub_rename_mem P Q H
  have heval : ∀ τ, Siegel τ → aeval (fun s => F s τ) (∏ y, Q y) ^ N *
      aeval (Sum.elim (fun s => F s τ) fun y => v y τ) H = aeval (fun s => F s τ) H₀ :=
    fun τ hτ => by
      have := RingHom.mem_ker.1 (hK τ hτ hH)
      rwa [map_sub, sub_eq_zero, map_mul, map_pow, aeval_rename, aeval_rename,
        Sum.elim_comp_inl] at this
  constructor
  · intro hHJ τ hτ
    have hH₀ : H₀ ∈ siegelRelations F := by
      rw [← hJ, Ideal.mem_comap]
      simpa using J.sub_mem (J.mul_mem_left (rename Sum.inl (∏ y, Q y) ^ N) hHJ) (hKJ hH)
    have hc : ContinuousOn (fun τ => aeval (Sum.elim (fun s => F s τ) fun y => v y τ) H)
        {τ | Siegel τ} := by
      convert continuousOn_aeval (F := Sum.elim F v) (by rintro (s | y) <;> simp [hF, hvc]) H
        using 3 with τ
      congr 1
      ext (s | y) <;> rfl
    have hmem := ((hc τ hτ).mono fun τ' (h : _ ∧ _) => h.1).mem_closure_image (hdense _ hD τ hτ)
    refine Set.mem_singleton_iff.1 (closure_singleton (x := (0 : ℂ)) ▸ closure_mono ?_ hmem)
    rintro _ ⟨τ', ⟨hτ', hne⟩, rfl⟩
    have := heval τ' hτ'
    rw [mem_siegelRelations.1 hH₀ τ' hτ'] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hne)
  · intro h0
    have hH₀ : H₀ ∈ siegelRelations F :=
      mem_siegelRelations.2 fun τ hτ => by rw [← heval τ hτ, h0 τ hτ, mul_zero]
    rw [← hJ, Ideal.mem_comap] at hH₀ hD
    have := J.add_mem (hKJ hH) hH₀
    rw [sub_add_cancel] at this
    exact ((Ideal.IsPrime.mem_or_mem ‹_› this).resolve_left
      fun h => hD (by simpa using Ideal.IsPrime.mem_of_pow_mem ‹_› N h))

end Relations

section Integrality

private theorem isIntegralElem_mk_iff {R A : Type} [CommRing R] [CommRing A] (J : Ideal A)
    (f : R →+* A) (x : A) :
    ((Ideal.Quotient.mk J).comp f).IsIntegralElem (Ideal.Quotient.mk J x) ↔
      ∃ q : Polynomial R, q.Monic ∧ q.eval₂ f x ∈ J := by
  simp only [RingHom.IsIntegralElem, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]

private theorem exists_monic_of_integral {γ β η : Type}
    {J : Ideal (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ)}
    (hβ : ∀ b, ∃ q : Polynomial (MvPolynomial γ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr b)) ∈ J.comap (rename Sum.inl))
    (hη : ∀ y, ∃ q : Polynomial (MvPolynomial (γ ⊕ β) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) (z : (γ ⊕ β) ⊕ η) :
    ∃ q : Polynomial (MvPolynomial γ ℚ), q.Monic ∧
      q.eval₂ (rename (Sum.inl ∘ Sum.inl)).toRingHom (X z) ∈ J := by
  let _ : Algebra (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) :=
    ((Ideal.Quotient.mk J).comp (rename (Sum.inl ∘ Sum.inl)).toRingHom).toAlgebra
  let _ : Module (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) := Algebra.toModule
  have key : ∀ w, IsIntegral (MvPolynomial γ ℚ) (Ideal.Quotient.mk J (X w)) ↔
      ∃ q : Polynomial (MvPolynomial γ ℚ), q.Monic ∧
        q.eval₂ (rename (Sum.inl ∘ Sum.inl)).toRingHom (X w) ∈ J :=
    fun w => isIntegralElem_mk_iff J _ _
  rw [← key]
  have hgen : ∀ s, IsIntegral (MvPolynomial γ ℚ) (Ideal.Quotient.mk J (X (Sum.inl s))) := by
    rintro (c | b)
    · have : algebraMap (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) (X c) =
          Ideal.Quotient.mk J (X (Sum.inl (Sum.inl c))) := by
        simp [RingHom.algebraMap_toAlgebra]
      exact this ▸ isIntegral_algebraMap
    · obtain ⟨q, hq, hqb⟩ := hβ b
      refine (key _).2 ⟨q, hq, ?_⟩
      have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
        (rename (R := ℚ) (Sum.inl : γ ⊕ β → (γ ⊕ β) ⊕ η)).toRingHom (X (Sum.inr b))
      rw [show (rename (R := ℚ) (Sum.inl : γ ⊕ β → (γ ⊕ β) ⊕ η)).toRingHom.comp
          (rename Sum.inl).toRingHom = (rename (Sum.inl ∘ Sum.inl)).toRingHom from
          RingHom.ext fun p => rename_rename _ _ p] at h
      have hqb' : (rename (R := ℚ) (Sum.inl : γ ⊕ β → (γ ⊕ β) ⊕ η)).toRingHom
          (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr b)) q) ∈ J := hqb
      rw [h] at hqb'
      simpa using hqb'
  have hT : ∀ G : MvPolynomial (γ ⊕ β) ℚ,
      Ideal.Quotient.mk J (rename Sum.inl G) ∈
        integralClosure (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk J (rename Sum.inl (C a)) =
          algebraMap (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) (C a) := by
        simp [RingHom.algebraMap_toAlgebra]
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p s hp =>
      rw [map_mul, map_mul, rename_X]
      exact mul_mem hp ((mem_integralClosure_iff _ _).2 (hgen s))
  rcases z with s | y
  · exact hgen s
  · obtain ⟨q, hq, hqy⟩ := hη y
    let ρ : MvPolynomial (γ ⊕ β) ℚ →+*
        integralClosure (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) :=
      ((Ideal.Quotient.mk J).comp (rename Sum.inl).toRingHom).codRestrict _ hT
    refine isIntegral_trans
      (A := integralClosure (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J)) _
      ⟨q.map ρ, hq.map ρ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ _ _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hqy)

private theorem isIntegral_div_of_mul_sub_mem {σ η : Type} {𝔭 : Ideal (MvPolynomial σ ℚ)}
    [𝔭.IsPrime] {J : Ideal (MvPolynomial (σ ⊕ η) ℚ)} (hJ : J.comap (rename Sum.inl) = 𝔭)
    {y : η} {q : Polynomial (MvPolynomial σ ℚ)} (hq : q.Monic)
    (hqy : q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭) (hPQ : X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ J) :
    IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 P) /
        algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 Q)) := by
  set f := algebraMap (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := hJ.ge
  let ι := Ideal.quotientMap J _ hle
  have hι : Function.Injective ι := Ideal.quotientMap_injective' (le_of_eq hJ)
  have hιP : ι (Ideal.Quotient.mk 𝔭 P) =
      ι (Ideal.Quotient.mk 𝔭 Q) * Ideal.Quotient.mk J (X (Sum.inr y)) := by
    simp only [ι, Ideal.quotientMap_mk]
    rw [← map_mul, eq_comm, Ideal.Quotient.eq, mul_comm]
    exact hPQ
  have hY : (q.map (Ideal.Quotient.mk 𝔭)).eval₂ ι (Ideal.Quotient.mk J (X (Sum.inr y))) = 0 := by
    rw [Polynomial.eval₂_map, show ι.comp (Ideal.Quotient.mk 𝔭) =
        (Ideal.Quotient.mk J).comp (rename Sum.inl).toRingHom from Ideal.quotientMap_comp_mk _,
      ← Polynomial.hom_eval₂,
      Ideal.Quotient.eq_zero_iff_mem.2 hqy]
  have hQ0 : f (Ideal.Quotient.mk 𝔭 Q) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
    exact hQ
  have h0 : ((q.map (Ideal.Quotient.mk 𝔭)).scaleRoots (Ideal.Quotient.mk 𝔭 Q)).eval
      (Ideal.Quotient.mk 𝔭 P) = 0 :=
    hι <| by rw [map_zero, ← Polynomial.eval₂_hom, hιP, Polynomial.scaleRoots_eval₂_mul, hY,
      mul_zero]
  refine ⟨q.map (Ideal.Quotient.mk 𝔭), hq.map _, ?_⟩
  have := Polynomial.scaleRoots_eval₂_mul (p := q.map (Ideal.Quotient.mk 𝔭)) f
    (f (Ideal.Quotient.mk 𝔭 P) / f (Ideal.Quotient.mk 𝔭 Q)) (Ideal.Quotient.mk 𝔭 Q)
  rw [mul_div_cancel₀ _ hQ0, Polynomial.eval₂_hom, h0, map_zero, eq_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hQ0)

end Integrality

theorem theta_ring_rational_of_holds : ThetaRingRationalOf := by
  intro hN g M ε _ E wE hA
  classical
  have := Fintype.ofFinite ε
  obtain ⟨hprime, hhom, hint, hcont, hdense, hext⟩ := hA
  obtain ⟨η, _, wt, J, hJprime, hJ, hJhom, hJint, hJfrac, hJclosed⟩ :=
    hN _ (thetaWeights g M wE) (thetaRelations M E) hprime hhom
  choose P Q hQ hPQ using hJfrac
  choose v hvc hv using fun y =>
    hext (P y) (Q y) (hQ y) <| by
      obtain ⟨q, hq, hqy⟩ := hJint y
      exact isIntegral_div_of_mul_sub_mem hJ hq hqy (hQ y) (hPQ y)
  let e := (Equiv.sumAssoc (Characteristic g M) (Frame g M ⊕ ε) η).symm
  refine ⟨(Frame g M ⊕ ε) ⊕ η, inferInstance, inferInstance,
    Sum.elim (Sum.elim (fun _ => frameDegree g) wE) wt, J.comap (rename e),
    fun f => Sum.inl (Sum.inl f), Sum.elim (Sum.elim (fun f τ => frameJacobian M τ f) E) v,
    Ideal.comap_isPrime _ _, fun G hG m => ?_, fun y => ?_, fun _ => rfl, fun G => ?_,
    fun _ _ _ => rfl, ?_⟩
  · have hw : (Sum.elim (fun _ => 1) (Sum.elim (Sum.elim (fun _ => frameDegree g) wE) wt) :
        _ → ℕ) = Sum.elim (thetaWeights g M wE) wt ∘ e := by
      ext (a | (f | x) | y) <;> rfl
    rw [Ideal.mem_comap, hw, rename_weightedHomogeneousComponent]
    exact hJhom _ hG m
  · obtain ⟨q, hq, hqy⟩ := exists_monic_of_integral (fun b => hJ ▸ hint b) hJint (e (.inr y))
    refine ⟨q, hq, ?_⟩
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom (rename (R := ℚ) e).toRingHom
      (X (Sum.inr y))
    rw [show (rename (R := ℚ) e).toRingHom.comp (rename Sum.inl).toRingHom =
      (rename (Sum.inl ∘ Sum.inl)).toRingHom from RingHom.ext fun p => rename_rename _ _ p] at h
    change (rename (R := ℚ) e).toRingHom _ ∈ J
    rw [h]
    simpa using hqy
  · rw [Ideal.mem_comap, mem_iff_forall_siegel hJ hQ hPQ hv hcont hvc hdense]
    refine forall₂_congr fun τ _ => ?_
    rw [aeval_rename]
    have hval : (Sum.elim (fun s => thetaGenerators M E s τ) fun y => v y τ) ∘ e =
        Sum.elim (fun a => thetaConstant M τ a) fun y =>
          Sum.elim (Sum.elim (fun f τ => frameJacobian M τ f) E) v y τ := by
      ext (a | (f | x) | y) <;> rfl
    rw [hval]
  · exact IsIntegrallyClosed.of_equiv
      (Ideal.quotientEquiv J _ (renameEquiv ℚ e).symm.toRingEquiv
        (by rw [Ideal.map_comap_of_equiv]; rfl))

end AbcNumberFields.ThetaHeights.Ring
