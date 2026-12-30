import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Main

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def RigidityHypothesesFailForTwoZeros (p : ℕ) [Fact p.Prime] : Prop := ∀ (N : ℕ) (c : Fin (N + 1) ↪ PadicAlgCl p) (e : Option (Fin (N + 1)) → ℤ) (z : Fin N ↪ PadicAlgCl p), ∑ i, e i = 0 → (∀ i, e i ≠ 0) → {i | e i < 0}.ncard = 2 →
  (∃ i, ¬ (p : ℤ) ∣ e i) → (∀ j, z j ∉ Set.range c ∧ ∑ i, e (some i) / (z j - c i) = 0) →
  (∀ i j, i ≠ j → ¬ IsOfFinOrder (∏ t, ((z i - c t) / (z j - c t)) ^ e (some t))) → 2 ≤ N → ∃ᶠ m in Filter.atTop,
  ∀ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (I : Set (PadicAlgCl p ≃ₐ[k] PadicAlgCl p)) (ζ : k) (θ : ℂ_[p]), FiniteDimensional ℚ_[p] k → (∀ i, c i ∈ k) → IsPrimitiveRoot ζ (p ^ m) →
    IsPrimitiveRoot θ (p ^ m) → I = {s | ∀ x, ‖x‖ ≤ 1 → ‖s x - x‖ < 1} → (∀ i j, (∃ s ∈ I, s (z i) = z j) ∧ (i ≠ j → ∃ s ∈ I, (∀ t, s (z t) = z t) ∧
      ∃ w, w ^ p ^ m = ∏ t, ((z i - c t) / (z j - c t)) ^ e (some t) ∧ s (w ^ N) ≠ w ^ N)) →
  ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (u y : F) (Y : Fin 1 → IntermediateField (PadicAlgCl p) F) (d : F ≃ₐ[k⟮u⟯] F) (π : (F ≃ₐ[k⟮u⟯] F) → _ → _)
    (τ : (F ≃ₐ[k⟮u⟯] F) → Module.End ℂ_[p] (CurveHomProduct p Y)) (η : (F ≃ₐ[k⟮u⟯] F) →* Module.End ℂ_[p] ((τ d).eigenspace θ)), Y 0 = (PadicAlgCl p)⟮u, y⟯ → Cv (Y 0) ∅ →
    y ^ p ^ m = ∏ t, (u - algebraMap _ F (c t)) ^ e (some t) → π d = id → d y = algebraMap k F ζ * y →
    (∀ γ, IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, (η γ l).1 = τ γ l) →
    ∀ (Ω' : Type) [Field Ω'] [Algebra (PadicAlgCl p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (C : Fin r → IntermediateField (PadicAlgCl p) Ω') ε B, IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
      ∀ g s ρ σ s' ρ' (M : Module.End ℂ_[p] ((τ d).eigenspace θ)), IsCurvePermutingAction Y g 1 s ρ → Commute ρ (τ d) → IsCurvePermutingAction C g σ s' ρ' → Commute ε ρ' → (∀ T ∈ B, T ∘ₗ M = ρ' ∘ₗ T) → False
def RigidityHypothesesTwoZerosSatisfiable : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ RigidityHypothesesFailForTwoZeros p
def NonzeroPartsCutOutOfCurves {p : ℕ} [Fact p.Prime] {r : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) 0 r P E) : Prop := ∀ (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* Module.End ℂ_[p] H), IsLocallyConstant ψ →
      (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, X.j y = e * X.j x * e⁻¹ ∧ ψ y = ψ x) →
      (∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspidalInertiaGroups X.S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) →
      (∀ (e : Γ) (l : H) (x y : ψ.ker), X.j y.1 = e.1 * X.j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ →
      IsCutOutOfCurves (fun e : Γ => X.π e) η (Subfield.closure (Set.range ψ))
theorem nonzeroPartsCutOutOfCurves_of_extension : ForAllGenusZeroExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ X => IsHyperbolicCurveArithmeticGroup p {p} (CuspidalInertiaGroups X.S) X.j.toMonoidHom X.π.toMonoidHom → NonzeroPartsCutOutOfCurves X := by
  rintro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X - ⟨F, _, _, _, M, C, θ, h, i, mc, ic, is, ij, iπ⟩ O ψ Γ H η lc hΓ hH hη h0
  replace ij : ∀ s, X.j (h s) = i s.1 := ij
  replace iπ : ∀ s y, θ (X.π (i s) y) = s (θ y) := iπ
  let _ : Algebra Ω F := θ.toRingHom.toAlgebra
  have : IsScalarTower K Ω F := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C', r, mc', hr⟩ := change_of_constants_adjoin (k' := Ω) mc ht
  have := mc.1.2.2.2.1
  have := mc'.1.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  have ko : IsOpen (ψ.ker : Set O) := lc.isOpen_fiber 1
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  have := ψ.ker.quotient_finite_of_isOpen ko
  let ι : ψ.ker →* P := O.toSubgroup.subtype.comp ψ.ker.subtype
  have ie : Topology.IsOpenEmbedding ι := O.isOpen.isOpenEmbedding_subtypeVal.comp ko.isOpenEmbedding_subtypeVal
  obtain ⟨Y, le, hy, hz⟩ := exists_fixedField_of_isOpen₂ (ι.range.comap (h.comp r)) (ie.isOpen_range.preimage mc'.2.1)
  obtain ⟨cv, f, fs, hf, bij⟩ := markedGroupProP_holds p Ω F P ψ.ker _ Y C' _ _ ι mc' ie le hy
  have := cv.2.2.2.1
  obtain ⟨g, -, hg, gr⟩ := exists_continuous_inclusion_geometricGroup le
  obtain ⟨ρ, ε, T, hρ, hT, sp, e1, e2, e3⟩ := exists_idempotent_character_part (X.j.toMonoidHom.comp O.toSubgroup.subtype) ((X.j.continuous.isClosedEmbedding X.inj).isEmbedding.comp .subtypeVal)
    ψ f fs bij Γ H η (fun e x y => conj_mem_sUnion_inertia X e _ _) hΓ hH hη h0
  replace hρ : ∀ (e : Γ) l u v, X.j (ι (f v)) = e * X.j (ι (f u)) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u := hρ
  have fj : ∀ u, X.j (ι (f u)) = i (r (g u)).1 := fun u => (congrArg X.j (hf u (g u) fun z => (hg u z).symm)).trans (ij _)
  have sy : ∀ (e : Γ) s, i s = e → ∀ l (u v : Ge Y), (∀ z, v.1 (s z) = s (u.1 z)) → (ρ e l 0).1 v = (l 0).1 u := fun e s k l u v w => hρ e l u v (by
    rw [fj, fj, ← k, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg i (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => by simpa only [AlgEquiv.mul_apply, hr, hg] using w z)))
  have fx : ∀ s x, i s = X.j (ι x) → ∀ z ∈ Y, s z = z := fun s x k => by
    have c : ∀ c, s (algebraMap Ω F c) = algebraMap Ω F c := fun c => by
      refine (iπ s c).symm.trans ?_
      rw [k, (X.ex _).2 ⟨_, rfl⟩]; rfl
    let s' : Ge (adjoin Ω (t : Set F)) := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z =>
      ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv t c (fun z m => s.commutes ⟨z, ht ▸ subset_adjoin _ _ m⟩) z.1 z.2, algEquiv_mem_geometricGroup _⟩
    have : (r s').1 = s := AlgEquiv.ext (hr s')
    exact (hy s').1 ⟨x, X.inj (by rw [← k, ← this]; exact (ij _).symm)⟩
  have ag : ∀ s s', i s = i s' → ∀ z ∈ Y, s z = s' z := fun s s' k z m =>
    s'.symm_apply_eq.1 (fx (s'⁻¹ * s) 1 (by simp [k]) z m)
  have st : ∀ s, i s ∈ Γ → ∀ z ∈ Y, s z ∈ Y := fun s k z m => hz _ fun u ⟨x, w⟩ => by
    obtain ⟨y, a, b⟩ := (hΓ _).1 (inv_mem k) x
    have := fx (s⁻¹ * (r u).1 * s) ⟨y, b.trans x.2⟩ (by
      rw [map_mul, map_mul, map_inv, ← ij, ← show ι x = h (r u) from w]
      exact (a.trans (by rw [inv_inv]; rfl)).symm) z m
    rw [← hr]
    exact s.symm_apply_eq.1 this
  choose a ha using is
  refine ⟨F, _, _, inferInstance, 1, fun _ => Y, ε, {T}, 1, fun e _ => (a e).toRingEquiv, ρ, fun _ => ⟨cv, fun z m => ⟨?_, fun e e' => ?_⟩⟩,
    fun e => ⟨fun k => ⟨fun c => ?_, fun z => ⟨fun m => ?_, st _ (by rw [ha]; exact e.2) z⟩, ?_⟩, (hT e).1, fun _ k => k ▸ (hT e).2⟩, Submodule.span_mono ?_ sp, e1, e2, by simpa using e3⟩
  · have o : IsOpen {e | a e z = z} := (ic.isClosedMap.isQuotientMap ic fun e => ⟨_, ha e⟩).isOpen_preimage.1 (by
      convert stabilizer_isOpen_of_isIntegral (K := M) z using 1
      exact Set.ext fun s => iff_of_eq (congrArg (· = z) (ag _ s (ha _) z m)))
    convert o.preimage (continuous_subtype_val (p := (· ∈ Γ))) using 1
    exact Set.ext fun e => and_iff_right rfl
  · exact ag _ (a e' * a e) (by simp [ha]) z m
  · have := iπ (a e) c
    rw [ha] at this
    exact this.symm
  · have := st (a e)⁻¹ (by rw [map_inv, ha]; exact inv_mem e.2) _ m
    exact (a e).symm_apply_apply z ▸ this
  · obtain rfl := Subsingleton.elim k 0
    exact sy e _ (ha e)
  · rintro _ ⟨e, ⟨d, k⟩, rfl⟩
    obtain ⟨s, w⟩ := mc'.2.2.1 d
    have k' : i (r s).1 = e := (ij _).symm.trans ((congrArg X.j w).trans k)
    have ex : ∀ u : Ge Y, ∃ v, g v = s⁻¹ * g u * s := fun u => gr _ fun z m => s.1.symm_apply_eq.2 (by
      have := st _ (k' ▸ e.2) z m
      rw [hr] at this
      exact (hg u _).trans (u.1.commutes ⟨_, this⟩))
    choose c hc using ex
    have hc' : ∀ u z, u.1 (s.1 z) = s.1 ((c u).1 z) := fun u z => by
      rw [← hg (c u), hc, ← hg]
      exact (s.1.apply_symm_apply _).symm
    refine ⟨0, 0, s.1.symm.restrictScalars Ω, ⟨⊤, Subgroup.normal_top⟩, fun u => c u, fun u z => ?_, fun l => ⟨fun k o => (o (Subsingleton.elim _ _)).elim, fun u => ?_⟩⟩
    · exact s.1.eq_symm_apply.2 ((hc' _ _).symm.trans (congrArg _ (s.1.apply_symm_apply z)))
    · have : Subsingleton (Ge Y ⧸ (⊤ : Subgroup (Ge Y))) := QuotientGroup.subsingleton_quotient_top
      refine Eq.trans ?_ (finsum_eq_single _ 1 fun x o => (o (this.elim _ _)).elim).symm
      exact (hc_apply_conj (mem_hc_of_mem_span (ρ e l 0)) _ _).symm.trans (sy e _ k' l _ _ fun z => by rw [hr, hr]; exact hc' _ z)
open scoped Classical
def LmT {p : ℕ} [Fact p.Prime] (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (ζ : k) (θ : ℂ_[p]) (m : ℕ) (D : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℤ) : Prop :=
  ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (u y : F) (Y : Fin 1 → IntermediateField (PadicAlgCl p) F) (d : F ≃ₐ[k⟮u⟯] F) (π : (F ≃ₐ[k⟮u⟯] F) → _ → _)
    (τ : (F ≃ₐ[k⟮u⟯] F) → Module.End ℂ_[p] (CurveHomProduct p Y)) (η : (F ≃ₐ[k⟮u⟯] F) →* Module.End ℂ_[p] ((τ d).eigenspace θ)), Y 0 = (PadicAlgCl p)⟮u, y⟯ → Cv (Y 0) ∅ →
    y ^ p ^ m = ∏ v ∈ D, (u - algebraMap _ F v) ^ e v → π d = id → d y = algebraMap k F ζ * y →
    (∀ γ, IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, (η γ l).1 = τ γ l.1) →
    ∀ (Ω' : Type) [Field Ω'] [Algebra (PadicAlgCl p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (C : Fin r → IntermediateField (PadicAlgCl p) Ω') ε B, IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
      ∀ g s ρ σ s' ρ' (M : Module.End ℂ_[p] ((τ d).eigenspace θ)), IsCurvePermutingAction Y g 1 s ρ → Commute ρ (τ d) → IsCurvePermutingAction C g σ s' ρ' → Commute ε ρ' → (∀ T ∈ B, T ∘ₗ M = ρ' ∘ₗ T) → False
theorem lm_a {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (D e Z) (ln : RigidityHypothesesFailForTwoZeros p) (fd : FiniteDimensional ℚ_[p] L) (wd : IsAdmissibleWildDivisor L D e Z) (z2 : 2 ≤ Z.card) :
    ∃ᶠ m in Filter.atTop, ∀ ζ₀ : PadicAlgCl p, IsPrimitiveRoot ζ₀ (p ^ m) → ∃ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (ζ : k), L ≤ k ∧ ζ.1 = ζ₀ ∧ (∀ v ∈ D, v ∈ k) ∧
      ∀ θ, IsPrimitiveRoot θ (p ^ m) → LmT k ζ θ m D e := by
  obtain ⟨c, rfl⟩ := exists_fin_embedding_map_univ_eq D wd.2.2.2.2.1.symm
  generalize hN : Z.card = N at c wd z2 ⊢
  obtain ⟨z, rfl⟩ := exists_fin_embedding_map_univ_eq Z hN
  obtain ⟨w1, ⟨u₁, hu₁, w2⟩, ⟨u₀, ⟨hu₀, w3⟩, w3'⟩, w4, -, w6, w7⟩ := wd
  obtain ⟨i₁, -, rfl⟩ := Finset.mem_map.1 hu₁
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_map.1 hu₀
  have hc : ∀ i, c i ∈ Finset.univ.map c := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have hz : ∀ i, z i ∈ Finset.univ.map z := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  simp only [Finset.sum_map, Finset.prod_map] at w4 w6 w7
  have zc : ∀ j t, z j - c t ≠ 0 := fun j t h => ((w6 _).1 (hz j)).1 (sub_eq_zero.1 h ▸ hc t)
  have nf : ∀ i j, i ≠ j → ¬ IsOfFinOrder (∏ t, ((z i - c t) / (z j - c t)) ^ e (c t)) := fun i j h k => h (z.injective ((w7 _ (hz i) _ (hz j)).2 k))
  have H := ln N c (fun o => o.elim (-∑ i, e (c i)) fun i => e (c i)) z (by simp [Fintype.sum_option])
    (by rintro (_ | i); exacts [neg_ne_zero.2 w4.ne', w1 _ (hc i)])
    (by
      refine Set.ncard_eq_two.2 ⟨none, some i₀, by simp, ?_⟩
      ext (_ | i)
      · simpa using w4
      · simp only [Set.mem_setOf_eq, Option.elim, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, false_or, Option.some.injEq]
        exact ⟨fun h => c.injective (w3' _ ⟨hc i, h⟩), fun h => h ▸ w3⟩)
    ⟨some i₁, w2⟩ (fun j => ⟨fun ⟨t, h⟩ => zc j t (by rw [h, sub_self]), ((w6 _).1 (hz j)).2⟩) nf z2
  let L' : IntermediateField ℚ_[p] (PadicAlgCl p) := L ⊔ adjoin ℚ_[p] (Set.range c ∪ Set.range z)
  haveI : FiniteDimensional ℚ_[p] L' := finiteDimensional_sup_adjoin_of_finite L ((Set.finite_range c).union (Set.finite_range z))
  have cL : ∀ t, c t ∈ L' := fun t => (le_sup_right : _ ≤ L') (subset_adjoin _ _ (Or.inl ⟨t, rfl⟩))
  have zL : ∀ t, z t ∈ L' := fun t => (le_sup_right : _ ≤ L') (subset_adjoin _ _ (Or.inr ⟨t, rfl⟩))
  have G : ∀ᶠ m in Filter.atTop, ∀ i j, i ≠ j → ∀ r, r ^ p ^ m = ∏ t, ((z i - c t) / (z j - c t)) ^ e (c t) →
      ∃ σ ∈ InertiaFixingSet L' {x | x ^ p ^ m = 1}, σ (r ^ N) ≠ r ^ N := by
    simp only [Filter.eventually_all]
    intro i j h
    exact Filter.eventually_atTop.2 (rootsMovedByInertia_holds p L' _ N (prod_mem fun t _ => zpow_mem (div_mem (sub_mem (zL i) (cL t)) (sub_mem (zL j) (cL t))) _)
      (Finset.prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (div_ne_zero (zc i t) (zc j t))) (nf i j h) (Fin.pos i).ne')
  refine (H.and_eventually G).mono fun m HG ζ₀ hζ => ?_
  clear H G
  have H := HG.1
  have G := HG.2
  let k : IntermediateField ℚ_[p] (PadicAlgCl p) := L ⊔ adjoin ℚ_[p] (insert ζ₀ (Set.range c))
  have fk : FiniteDimensional ℚ_[p] k := finiteDimensional_sup_adjoin_of_finite L ((Set.finite_range c).insert _)
  have ck : ∀ t, c t ∈ k := fun t => (le_sup_right : _ ≤ k) (subset_adjoin _ _ (Or.inr ⟨t, rfl⟩))
  have ζk : ζ₀ ∈ k := (le_sup_right : _ ≤ k) (subset_adjoin _ _ (Or.inl rfl))
  refine ⟨k, ⟨ζ₀, ζk⟩, le_sup_left, rfl, fun v hv => ?_, fun θ hθ F _ _ _ u y Y d π τ η a b hy => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
    exact ck i
  rw [Finset.prod_map] at hy
  refine H k _ ⟨ζ₀, ζk⟩ θ fk ck (IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ) hθ rfl (fun i j => ⟨?_, fun h => ?_⟩) F u y Y d π τ η a b hy
  · obtain ⟨σ, ⟨s1, s2⟩, s3⟩ := (w7 _ (hz i) _ (hz j)).1
    obtain ⟨s, hs⟩ := exists_algEquiv_sup_adjoin_of_fixes le_rfl (insert ζ₀ (Set.range c)) σ (by
      rintro _ (rfl | ⟨t, rfl⟩)
      exacts [s1 _ (Or.inr ⟨m, hζ.pow_eq_one⟩), s1 _ (Or.inl (hc t))])
    exact ⟨s, fun x hx => by rw [hs]; exact s2 x hx, (hs _).trans s3⟩
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (∏ t, ((z i - c t) / (z j - c t)) ^ e (c t)) (pow_pos (Fact.out : p.Prime).pos m)
    obtain ⟨σ, ⟨s1, s2⟩, s3⟩ := G i j h w hw
    obtain ⟨s, hs⟩ := exists_algEquiv_sup_adjoin_of_fixes (le_sup_left : L ≤ L') (insert ζ₀ (Set.range c)) σ (by
      rintro _ (rfl | ⟨t, rfl⟩)
      exacts [s1 _ hζ.pow_eq_one, σ.commutes ⟨_, cL t⟩])
    exact ⟨s, fun x hx => by rw [hs]; exact s2 x hx, fun t => (hs _).trans (σ.commutes ⟨_, zL t⟩), w, hw, by rw [hs]; exact s3⟩
theorem lm_core {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) {K Ω Γ H F : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H]
    [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] {k : IntermediateField ℚ_[p] (PadicAlgCl p)} {ζ : k} {θ : ℂ_[p]} {m D e} (T : LmT k ζ θ m D e)
    (π : Γ →* (Ω ≃ₐ[K] Ω)) (η : Γ →* Module.End ℂ_[p] H) (ι : Ω →+* PadicAlgCl p) (mot : IsCutOutOfCurves (fun x => π x) η (Subfield.closure {θ}))
    {u y : F} {Y : Fin 1 → IntermediateField (PadicAlgCl p) F} {d : F ≃ₐ[k⟮u⟯] F} (f : (F ≃ₐ[k⟮u⟯] F) →* Γ) (π' : (F ≃ₐ[k⟮u⟯] F) →* RingAut (PadicAlgCl p))
    (τ : (F ≃ₐ[k⟮u⟯] F) → Module.End ℂ_[p] (CurveHomProduct p Y)) (Φ : H →ₗ[ℂ_[p]] CurveHomProduct p Y) (hY : Y 0 = (PadicAlgCl p)⟮u, y⟯) (cv : Cv (Y 0) ∅)
    (hy : y ^ p ^ m = ∏ v ∈ D, (u - algebraMap _ F v) ^ e v) (pd : ⇑(π' d) = id) (dy : d y = algebraMap k F ζ * y) (sy : ∀ γ, IsCurvePermutingAction Y (π' γ) 1 (fun _ => γ.toRingEquiv) (τ γ))
    (cf : Continuous f) (op : ∀ z, IsOpen {γ | π' γ z = z}) (pa : ∀ γ z, ι (π (f γ) z) = π' γ (ι z)) (inj : Function.Injective Φ) (rg : Φ.range = (τ d).eigenspace θ)
    (eq : ∀ γ l, Φ (η (f γ) l) = τ γ (Φ l)) : False := by
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_of_injective_range_eq inj rg
  obtain ⟨η', h', h₂, -⟩ := conj_action_intertwines_and_adjoin_eq_top φ η f
  have b := T F u y Y d (fun γ => π' γ) τ (η'.comp f) hY cv hy pd dy fun γ => ⟨sy γ, φ.surjective.forall.2 fun l =>
    (congrArg Subtype.val (h₂ (f γ) l)).trans ((hφ _).trans ((eq γ l).trans (congrArg (τ γ) (hφ l).symm)))⟩
  obtain ⟨Ω', _, _, _, r, C, ε, B, W⟩ := genusZeroStatement_holds p Ω Γ H _ (fun x => π x) η _ ι φ.symm p2 mot
  have w := W _ f π' (η'.comp f) cf op pa fun t l => h' (f t) l
  obtain ⟨σ, a, ρ, -, v, -⟩ := id w
  exact b Ω' r C ε B w _ _ _ _ _ _ _ (sy d) (.refl _) (v d).1 (v d).2.1 (v d).2.2
end ProPGrothendieck.AbsoluteGenusZero
