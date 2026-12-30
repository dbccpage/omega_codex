import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
noncomputable section
namespace ArtinSoluble.L.Rep.PluckerCone
open Matrix IsLocalRing Function
variable {B O R k σ : Type} [CommRing B] [CommRing O] [CommRing R] [Field k] {r n : ℕ}

theorem exists_local [IsLocalRing R] (ξ : B →+* k) (x : B →+* R) (h : RingHom.ker ξ ≤ RingHom.ker x) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsLocalRing O) (y : B →+* O) (g : O →+* k) (f : O →+* R),
      Injective g ∧ IsLocalHom f ∧ g.comp y = ξ ∧ f.comp y = x := by
  let P := (maximalIdeal R).comap x
  have u (s : P.primeCompl) : IsUnit (x s) := not_not.1 s.2
  let f : Localization.AtPrime P →+* R := IsLocalization.lift u
  let g : Localization.AtPrime P →+* k := IsLocalization.lift (M := P.primeCompl) (g := ξ) fun s => Ne.isUnit fun e => (u s).ne_zero (h e)
  have := RingHom.ker_isPrime g
  refine ⟨_ ⧸ RingHom.ker g, inferInstance, .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective,
    (Ideal.Quotient.mk _).comp (algebraMap _ _), g.kerLift, Ideal.Quotient.lift _ f fun a ha => ?_, g.kerLift_injective, ⟨fun a ha => ?_⟩,
    RingHom.ext fun a => IsLocalization.lift_eq _ a, RingHom.ext fun a => IsLocalization.lift_eq u a⟩
  · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
    simp only [RingHom.mem_ker, f, g, IsLocalization.lift_mk'_spec, mul_zero] at ha ⊢
    exact h ha
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
    rw [Ideal.Quotient.lift_mk, IsLocalization.lift_mk'] at ha
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff _ P a s).2 (not_not.2 (isUnit_of_mul_isUnit_left ha))).map _

def IsFrac (ξ : B →+* k) : Prop := ∀ z, ∃ a s, ξ s ≠ 0 ∧ ξ a = ξ s * z

theorem exists_frac {P : Ideal B} (h : P.IsPrime) : ∃ (k : Type) (_ : Field k) (ξ : B →+* k), RingHom.ker ξ = P ∧ IsFrac ξ := by
  refine ⟨P.ResidueField, inferInstance, algebraMap _ _, P.ker_algebraMap_residueField, fun z => ?_⟩
  obtain ⟨⟨⟨a⟩, ⟨s⟩, hs⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (B ⧸ P)) z
  exact ⟨a, s, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := B ⧸ P) (K := P.ResidueField) hs, e.symm.trans (mul_comm _ _)⟩

structure IsCone (N : Matrix (Fin r ↪o Fin n) σ R) (F : Set (σ → R)) : Prop where
  eq : F = .range fun a => plucker₂ a ᵥ* N
  span : Submodule.span R F = LinearMap.range N.vecMulLinear

def Near (F : Set (σ → R)) (d : σ → R) : Prop := d ∈ Submodule.span R F ∧ (IsField R ∨ (∃ J, IsUnit (d J)) → d ∈ F)

theorem Near.map {τ : Type} {F : Set (σ → R)} {F' : Set (τ → R)} {d} (h : Near F d) (c : R) (e : τ → σ)
    (m : ∀ z ∈ F, c • (z ∘ e) ∈ F') : Near F' (c • (d ∘ e)) :=
  ⟨(Submodule.span_le (p := (Submodule.span R F').comap (c • LinearMap.funLeft R R e))).2 (fun z hz => Submodule.subset_span (m z hz)) h.1,
    fun u => m _ (h.2 (u.imp_right fun ⟨J, u⟩ => ⟨e J, isUnit_of_mul_isUnit_right u⟩))⟩

theorem comp_vecMul {τ : Type} [Fintype τ] (f : O →+* R) (v : τ → O) (N : Matrix τ σ O) : f ∘ (v ᵥ* N) = (f ∘ v) ᵥ* N.map f :=
  funext (f.map_vecMul N v)

theorem comp_pluckerVector_eq_map (f : O →+* R) (a : Matrix (Fin r) (Fin n) O) : f ∘ plucker₂ a = plucker₂ (a.map f) := funext fun _ => f.map_det _

theorem IsCone.injective_iff {N : Matrix (Fin r ↪o Fin n) σ k} {F} (h : IsCone N F) :
    Injective N.vecMul ↔ Fintype.card (Fin r ↪o Fin n) ≤ F.finrank k := by
  rw [vecMul_injective_iff, linearIndependent_iff_card_le_finrank_span, Set.finrank, Set.finrank, h.span, range_vecMulLinear]

open MvPolynomial in
theorem vanish [Infinite k] {g : O →+* k} (hg : Injective g) (f : O →+* R) {N : Matrix (Fin r ↪o Fin n) σ O} {P : MvPolynomial σ O}
    (h : ∀ a, P.eval₂ g (plucker₂ a ᵥ* N.map g) = 0) (a) : P.eval₂ f (plucker₂ a ᵥ* N.map f) = 0 := by
  have key {R : Type} [CommRing R] (f : O →+* R) (a : Matrix (Fin r) (Fin n) R) :
      eval₂Hom f (fun i => a i.1 i.2) (P.eval₂ C (plucker₂ (mvPolynomialX (Fin r) (Fin n) O) ᵥ* N.map C)) = P.eval₂ f (plucker₂ a ᵥ* N.map f) := by
    rw [eval₂_comp_left, comp_vecMul, comp_pluckerVector_eq_map, eval₂Hom_comp_C]
    refine congrArg₂ (fun a N => P.eval₂ f (plucker₂ a ᵥ* N)) ?_ ?_ <;> ext <;> simp
  rw [← key]
  refine (congrArg _ (MvPolynomial.map_injective g hg (MvPolynomial.funext fun z => ?_))).trans (map_zero _)
  rw [eval_map, map_zero, map_zero]
  exact (key g fun i j => z (i, j)).trans (h _)

variable [Fintype σ]

open Classical in
theorem IsCone.exists_inv [IsLocalRing O] {f : O →+* k} [IsLocalHom f] {N : Matrix (Fin r ↪o Fin n) σ O} {F} (h : IsCone (N.map f) F)
    (big : Fintype.card (Fin r ↪o Fin n) ≤ F.finrank k) : ∃ L : Matrix σ (Fin r ↪o Fin n) O, N * L = 1 := by
  obtain ⟨l, hl⟩ := (N.map (residue O)).toLinearMapRight'.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot.2 fun v w e =>
    (ResidueField.lift f).injective.comp_left <| h.injective_iff.2 big <|
      (comp_vecMul (ResidueField.lift f) v (N.map (residue O))).symm.trans ((congrArg _ e).trans (comp_vecMul _ w _))
  choose L hL using fun i j => residue_surjective (l.toMatrixRight' i j)
  have e : (N * of L).map (residue O) = 1 := by
    rw [Matrix.map_mul, show (of L).map (residue O) = l.toMatrixRight' from Matrix.ext hL]
    simpa [LinearMap.toMatrixRight'_comp] using congrArg LinearMap.toMatrixRight' hl
  refine ⟨of L * (N * of L)⁻¹, (Matrix.mul_assoc ..).symm.trans (mul_nonsing_inv _ (isUnit_of_map_unit (residue O) _ ?_))⟩
  rw [RingHom.map_det, RingHom.mapMatrix_apply, e]; simp

theorem IsCone.near [IsLocalRing O] [IsLocalRing R] {f : O →+* R} [IsLocalHom f] {g : O →+* k} (hg : Injective g)
    {N : Matrix (Fin r ↪o Fin n) σ O} {F F₀ F₁} (h : IsCone (N.map f) F) (h₀ : IsCone (N.map ((residue R).comp f)) F₀)
    (big : Fintype.card (Fin r ↪o Fin n) ≤ F₀.finrank (ResidueField R)) (h₁ : IsCone (N.map g) F₁) (hr : 0 < r) {d} (hd : g ∘ d ∈ F₁) :
    Near F (f ∘ d) := by
  classical
  obtain ⟨L, hL⟩ := h₀.exists_inv big
  obtain ⟨a, ha⟩ := h₁.eq ▸ hd
  have e : g ∘ (d ᵥ* L) = plucker₂ a := by rw [comp_vecMul, ← ha, vecMul_vecMul, ← Matrix.map_mul, hL]; simp
  generalize d ᵥ* L = v at e
  obtain rfl : d = v ᵥ* N := hg.comp_left (by simp only [comp_vecMul, e, ← ha])
  have pure := ((e ▸ isPure_pluckerVector a).of_map hg).map f
  rw [comp_vecMul]
  generalize f ∘ v = w at pure
  refine ⟨h.span ▸ ⟨w, rfl⟩, fun u => ?_⟩
  obtain ⟨b, rfl⟩ := pure.exists_eq hr <| or_iff_not_imp_right.2 fun no => by
    have m (I) : w I ∈ maximalIdeal R := fun u => no ⟨I, u⟩
    obtain u | ⟨J, u⟩ := u
    · rw [isField_iff_maximalIdeal_eq.1 u] at m; exact funext m
    · exact absurd u (Ideal.sum_mem (maximalIdeal R) fun I _ => Ideal.mul_mem_right _ _ (m I))
  exact h.eq ▸ ⟨b, rfl⟩

open MvPolynomial in
theorem IsCone.exists_poly {N : Matrix (Fin r ↪o Fin n) σ k} {F} (h : IsCone N F) (big : Fintype.card (Fin r ↪o Fin n) ≤ F.finrank k)
    (hr : 0 < r) {ξ : B →+* k} (frac : IsFrac ξ) {d} (hd : d ∉ F) :
    ∃ (P : MvPolynomial σ B) (s : B), ξ s ≠ 0 ∧ P.eval₂ ξ d = ξ s ∧ ∀ z ∈ F, P.eval₂ ξ z = 0 := by
  classical
  obtain ⟨L, hL⟩ := IsCone.exists_inv (f := .id k) (N := N) h big
  obtain ⟨P, h0, h1⟩ : ∃ P : MvPolynomial σ k, (∀ z ∈ F, P.eval z = 0) ∧ P.eval d ≠ 0 := by
    contrapose! hd
    obtain rfl := h.eq
    simp only [Set.forall_mem_range] at hd
    have e (z : σ → k) : MvPolynomial.eval z ∘ (X ᵥ* L.map C) = z ᵥ* L := by rw [comp_vecMul]; congr 1 <;> ext <;> simp
    have l (v) : (v ᵥ* N) ᵥ* L = v := by rw [vecMul_vecMul, hL, vecMul_one]
    generalize X ᵥ* L.map C = V at e
    have pure : IsPure (d ᵥ* L) := fun P hP => by
      have this (z) : MvPolynomial.eval z (aeval V P) = aeval (z ᵥ* L) P := e z ▸ comp_aeval_apply V (MvPolynomial.eval z).toIntAlgHom P
      exact this d ▸ hd _ fun a => by rw [this, l]; exact isPure_pluckerVector a P hP
    obtain ⟨a, ha⟩ := pure.exists_eq hr (or_iff_not_imp_left.2 fun h => (ne_iff.1 h).imp fun _ => Ne.isUnit)
    refine ⟨a, _root_.funext fun J => ?_⟩
    have this (z) : MvPolynomial.eval z ((V ᵥ* N.map C) J - X J) = ((z ᵥ* L) ᵥ* N) J - z J := by
      rw [map_sub, eval_X, RingHom.map_vecMul, e]; congr; ext; simp
    exact sub_eq_zero.1 (ha ▸ this d ▸ hd _ fun a => by rw [this, l, sub_self] : (plucker₂ a ᵥ* N) J - d J = 0)
  have clear (P : MvPolynomial σ k) : ∃ P₀ s, ξ s ≠ 0 ∧ ∀ z, eval₂ ξ z P₀ = ξ s * P.eval z := by
    induction P using MvPolynomial.induction_on with
    | C z => obtain ⟨a, s, h, e⟩ := frac z; exact ⟨C a, s, h, by simp [e]⟩
    | add _ _ a b =>
      obtain ⟨P, s, h, e⟩ := a
      obtain ⟨P', s', h', e'⟩ := b
      exact ⟨C s' * P + C s * P', s * s', by simp [h, h'], fun z => by simp [e, e']; ring⟩
    | mul_X _ i a => obtain ⟨P, s, h, e⟩ := a; exact ⟨P * X i, s, h, by simp [e, mul_assoc]⟩
  obtain ⟨P₀, s, h, e⟩ := clear (C (P.eval d)⁻¹ * P)
  exact ⟨P₀, s, h, by simp [e, h1], fun z hz => by simp [e, h0 z hz]⟩

end ArtinSoluble.L.Rep.PluckerCone
