import Gln.GaussianModel.Cohomology.Variety.Jets
import Gln.GaussianModel.Cohomology.Variety.DoubleCover
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps

noncomputable section
namespace RamanujanBound.Variety
open GaussianCohomology.Bertini

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] {X : Variety k} {h : X.G} {s : σ → X.A} {t : σ → K}

theorem Map.exists_coords {Y : Variety K} (π : Map Y X) [l : π.Linear] (y : Y.Point) (ht : AlgebraicIndependent k t) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (θ : Y.A →+* L) (φ : X.Coords L) (u : σ → L), AlgebraicIndependent k u ∧
      (∀ a, a ∈ y.ideal ↔ θ a = 0) ∧ (∀ a, θ (π.ring a) = φ.eval a) ∧ ∀ i a, θ (t i • a) = θ a * u i := by
  obtain ⟨L, _, _, θ, e⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (θ : Y.A →ₐ[K] L), ∀ a, a ∈ y.ideal ↔ θ a = 0 :=
    ⟨_, _, _, y.coords.eval, fun _ => Ideal.algebraMap_residueField_eq_zero.symm⟩
  let := Algebra.compHom L (algebraMap k K)
  have : IsScalarTower k K L := .of_algebraMap_eq' rfl
  exact ⟨L, _, _, θ, ⟨⟨θ.toRingHom.comp π.ring, fun c => (congrArg θ (l.commutes c)).trans (θ.commutes _)⟩,
    fun i => π.irr_not_le y fun _ m => (e _).2 (i m)⟩, _, ht.map' (f := IsScalarTower.toAlgHom k K L) (algebraMap K L).injective, e, fun _ => rfl,
    by simp [Algebra.smul_def, mul_comm]⟩

variable [X.Projective]

theorem PureDim.comap {Y : Variety k} [Y.Projective] {d : ℕ} (p : X.PureDim d) (f : Map Y X) [f.Linear] [f.Finite] (flat : f.FlatOn .univ) :
    Y.PureDim d := .of_exists fun z => by
  obtain ⟨x, l, rfl⟩ := p.exists_le (f.pt z)
  obtain ⟨y, h, rfl⟩ := flat.exists_le trivial l
  exact ⟨y, h, (f.dim_pt y).symm⟩

theorem PureDim.cover {d : ℕ} (p : X.PureDim d) (D : X.Double h) : D.cover.PureDim d := p.comap D.proj (Map.flatOn_of_ring D.flat_proj)

variable [X.IsSmooth]

theorem VeryAmple.transversal_generic (hh : X.VeryAmple h) (hs : Submodule.span k (.range s) = X.deg h) (ht : AlgebraicIndependent k t)
    (f : (X.extend K).Form) (e : f.val = ∑ i, t i • (X.extendMap K).ring (s i)) : f.Transversal := fun y m => by
  by_contra! c
  obtain ⟨L, _, _, θ, φ, u, hu, z, a, b⟩ := (X.extendMap K).exists_coords y ht
  exact not_singular hh.embeds hs hu φ (by simpa only [z, e, map_sum, b, a] using m) fun D => by
    simpa only [z, e, map_sum, Derivation.map_smul, D.extend_val K, b, a] using c (D.extend K)

open MvPolynomial in
theorem Embeds.exists_discriminant (hh : X.Embeds h) (hs : Submodule.span k (.range s) = X.deg h) :
    ∃ P : MvPolynomial σ k, P ≠ 0 ∧ ∀ (c : σ → k) (f : X.Form), f.val = ∑ i, c i • s i → eval c P ≠ 0 → f.Transversal := by
  classical
  let F (u : σ → X.A) : MvPolynomial σ X.A := ∑ i, C (u i) * .X i
  let J := Ideal.span (insert (F s) (.range fun D : X.VectorField => F (D.val ∘ s)))
  let ι : MvPolynomial σ k →ₐ[k] MvPolynomial σ X.A := aeval .X
  have (a) (m : a ∈ X.irr) : ∃ P ≠ 0, ∃ n : ℕ, C a ^ n * ι P ∈ J := by
    by_contra! c
    obtain ⟨p, _, l, d⟩ := J.exists_le_prime_disjoint (.powers (C a) ⊔ (nonZeroDivisors _).map ι) <| Set.disjoint_right.2 fun _ m => by
      obtain ⟨_, ⟨n, rfl⟩, _, ⟨P, z, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 m
      exact c P (nonZeroDivisors.ne_zero z) n
    obtain ⟨L, _, _, θ, e⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (θ : MvPolynomial σ X.A →ₐ[k] L), ∀ a, a ∈ p ↔ θ a = 0 :=
      ⟨p.ResidueField, _, _, IsScalarTower.toAlgHom .., fun _ => Ideal.algebraMap_residueField_eq_zero.symm⟩
    refine not_singular (t := fun i => θ (.X i)) hh hs (algebraicIndependent_iff.2 fun P z => by_contra fun n => ?_)
      ⟨θ.comp (IsScalarTower.toAlgHom ..), fun i => ?_⟩ ?_ fun D => ?_
    · exact Set.disjoint_left.1 d ((e (ι P)).2 ((comp_aeval_apply ..).trans z)) (Submonoid.mem_sup_right ⟨P, mem_nonZeroDivisors_of_ne_zero n, rfl⟩)
    · exact Set.disjoint_left.1 d ((e (C a)).2 (i m)) (Submonoid.mem_sup_left (Submonoid.mem_powers _))
    · simpa [e, F] using l (Ideal.subset_span (.inl rfl))
    · simpa [e, F] using l (Ideal.subset_span (.inr ⟨D, rfl⟩))
  choose! P z n m using this
  obtain ⟨T, hT⟩ := X.irr_fg
  refine ⟨∏ a ∈ T, P a, Finset.prod_ne_zero_iff.2 fun a i => z a (hT.le (Ideal.subset_span i)), fun c f e ne x fx => ?_⟩
  by_contra! H
  let θ := (aeval (R := X.A) fun i => algebraMap k X.A (c i)).restrictScalars k
  have q (u) : θ (F u) = ∑ i, c i • u i := by simp [θ, F, Algebra.smul_def, mul_comm]
  have l : J ≤ x.ideal.comap θ := Ideal.span_le.2 (Set.insert_subset (by simpa [q, e] using fx) (Set.range_subset_iff.2 fun D => by simpa [q, e] using H D))
  have r (P) : θ (ι P) = algebraMap k X.A (eval c P) := congr($(show θ.comp ι = (Algebra.ofId k _).comp (aeval c) by ext; simp [θ, ι]) P)
  rw [map_prod, Finset.prod_ne_zero_iff] at ne
  refine x.relevant (hT.ge.trans (Ideal.span_le.2 fun a i => x.isPrime.mem_of_pow_mem (n a) ?_))
  have := l (m a (hT.le (Ideal.subset_span i)))
  rw [Ideal.mem_comap, map_mul, r, Ideal.mul_unit_mem_iff_mem _ ((ne a i).isUnit.map _)] at this
  simpa [θ] using this

theorem Embeds.exists_transversal [Infinite k] (hh : X.Embeds h) : ∃ f : X.Form, f.deg = h ∧ f.Transversal := by
  obtain ⟨n, s, hs⟩ := X.exists_span_deg h
  obtain ⟨P, z, H⟩ := hh.exists_discriminant hs
  obtain ⟨c, e⟩ : ∃ c, MvPolynomial.eval c P ≠ 0 := by_contra fun c => z (MvPolynomial.funext (by simpa using c))
  exact ⟨⟨h, _, hs.le ((Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, rfl⟩)⟩, rfl, H c _ rfl e⟩

theorem VeryAmple.exists_transversal [Infinite k] (hh : X.VeryAmple h) : ∃ f : X.Form, f.deg = h ∧ f.Transversal := hh.embeds.exists_transversal

open Polynomial in
theorem Double.isSmooth (D : X.Double h) (H : ∀ y : D.cover.Point, 2 * D.w - D.proj.ring D.f ∈ y.ideal →
    ∃ δ : Derivation k X.A X.A, D.w * D.proj.ring (δ D.f) + D.proj.ring (δ D.Q) ∉ y.ideal) : D.cover.IsSmooth := (isSmooth_iff _).2 fun y => by
  let F : X.A[X] := .X * (.X - C D.f) - C D.Q
  let φ : X.A[X] →ₐ[k] D.cover.A := (aeval D.w).restrictScalars k
  have c (a) : φ (C a) = D.proj.ring a := aeval_C ..
  have x : φ .X = D.w := aeval_X _
  obtain ⟨δ, n⟩ : ∃ δ : Derivation k X.A[X] X.A[X], φ (δ F) ∉ y.ideal := by
    by_cases m : 2 * D.w - D.proj.ring D.f ∈ y.ideal
    · obtain ⟨δ, n⟩ := H y m
      obtain ⟨E, a, b⟩ : ∃ E : Derivation k X.A[X] X.A[X], E .X = 0 ∧ ∀ a, E (C a) = C (δ a) :=
        ⟨PolynomialModule.equivPolynomialSelf.toLinearMap.compDer δ.mapCoeffs, by simp, by simp [PolynomialModule.equivPolynomialSelf_apply_eq]⟩
      exact ⟨E, fun m => n (by convert neg_mem m using 1; simp [F, a, b, c, x]; ring)⟩
    · exact ⟨derivative'.restrictScalars k, fun e => m (by convert e using 1; simp [F, c, x]; ring)⟩
  refine (Smoothness.Independent.of_det (p := y.ideal.comap φ) (t := fun _ : Unit => F) (fun _ => δ) (by simpa using n)).isSmoothAt φ (fun z => ?_)
    (IsNoetherian.noetherian _) rfl (isSmoothAt_of_under (A := X.A) _ ?_) (by simp [F, c, x, D.w_eq]) fun p z => ⟨1, Ideal.one_notMem _, ?_⟩
  · obtain ⟨a, b, rfl⟩ := D.exists_eq z
    exact ⟨C a + C b * .X, by simp [c, x]⟩
  · exact IsSmooth.out.isSmoothAt (fun i => D.proj.irr_not_le y fun a m => Set.mem_of_eq_of_mem (s := y.ideal) (c a).symm (i m)) bot_le
  · let ψ : D.cover.A →+* AdjoinRoot F := D.liftRing (AdjoinRoot.of F) (.root F) (sub_eq_zero.1 AdjoinRoot.mk_self)
    have : ψ.comp φ.toRingHom = AdjoinRoot.mk F := ringHom_ext
      (fun a => (congrArg ψ (c a)).trans (show AdjoinRoot.of F a + AdjoinRoot.of F 0 * _ = _ by simp))
      ((congrArg ψ x).trans (show AdjoinRoot.of F 0 + AdjoinRoot.of F 1 * _ = _ by simp))
    rw [one_mul, Set.range_const, Ideal.mem_span_singleton, ← AdjoinRoot.mk_eq_zero, ← this]
    exact (congrArg ψ z).trans ψ.map_zero

theorem Form.Transversal.isSmooth_cover {f : X.Form} (hf : f.Transversal) (hh : X.VeryAmple f.deg) (hs : Submodule.span k (.range s) = X.deg (f.deg + f.deg))
    (ht : AlgebraicIndependent k t) {l : (X.extend K).G} (D : (X.extend K).Double l) (ef : D.f = (X.extendMap K).ring f.val)
    (eQ : D.Q = ∑ i, t i • (X.extendMap K).ring (s i)) : D.cover.IsSmooth := D.isSmooth fun y m => by
  by_contra! c
  have : ((X.extendMap K).comp D.proj).Linear := ⟨fun c => (congrArg D.proj.ring (Map.Linear.commutes c)).trans rfl⟩
  obtain ⟨L, _, _, θ, φ, u, hu, z, a, b⟩ := ((X.extendMap K).comp D.proj).exists_coords y ht
  replace a (x) : θ (D.proj.ring ((X.extendMap K).ring x)) = φ.eval x := a x
  have l (c : K) (x) : D.proj.ring (c • x) = c • D.proj.ring x := map_smul D.proj.alg c x
  have q := congrArg θ D.w_eq
  simp only [z, ef, eQ, map_sub, map_mul, map_ofNat, map_sum, l, b, a] at m q
  refine not_singular_double hh hf hs hu φ (sub_eq_zero.1 m) (by linear_combination θ D.w * m - q) fun E => ?_
  have := c (E.extend K).val
  simp only [z, ef, eQ, map_add, map_mul, map_sum, Derivation.map_smul, E.extend_val K, l, b, a] at this
  linear_combination this

end RamanujanBound.Variety
