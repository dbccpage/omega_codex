import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GeometricIrreducibility.PrimitiveInteger
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GeometricIrreducibility.PowerSeriesRoots
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinAllFieldsProofs.GeometricallyIrreduciblePrime
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath Polynomial
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {E : PField p}

section
variable [FiniteDimensional ℚ_[p] E] {R : Type} [CommRing R] [CA.IsCNL R] [Algebra (IntegerSubring₂ E) R]
  [IsLocalHom (algebraMap (IntegerSubring₂ E) R)] [Finite (IsLocalRing.ResidueField R)] (𝔮 : Ideal R) [𝔮.IsPrime]

theorem exists_quot (f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (hf : 𝔮 ≤ RingHom.ker f) :
    ∃ (B : Dom E) (π : R →+* B), Function.Surjective π ∧ RingHom.ker π = 𝔮 ∧
      ∀ a : IntegerSubring₂ E, π (algebraMap _ R a) = algebraMap _ B a := by
  have s := Ideal.Quotient.mk_surjective (I := 𝔮)
  have := CA.isCNL_of_surjective_of_nontrivial _ s
  have := IsLocalHom.of_surjective _ s
  have := DomainFamilyAlgebra.finite_res _ (RingHom.Finite.of_surjective _ s)
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (R ⧸ 𝔮)) := RingHom.isLocalHom_comp (Ideal.Quotient.mk 𝔮) (algebraMap (IntegerSubring₂ E) R)
  have : CharZero (R ⧸ 𝔮) := RingHom.charZero (Ideal.Quotient.lift 𝔮 (f : R →+* PadicAlgCl p) fun a ha => hf ha)
  exact ⟨{ R := R ⧸ 𝔮 }, Ideal.Quotient.mk 𝔮, s, Ideal.mk_ker, fun a => rfl⟩

theorem mem_of_vanish (f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (hf : 𝔮 ≤ RingHom.ker f) {a : R}
    (h : ∀ g : R →ₐ[IntegerSubring₂ E] PadicAlgCl p, 𝔮 ≤ RingHom.ker g → g a = 0) : a ∈ 𝔮 := by
  obtain ⟨B, π, hs, hk, hl⟩ := exists_quot 𝔮 f hf
  rw [← hk, RingHom.mem_ker]
  refine B.dense (π a) fun b _ => ?_
  exact h ⟨b.f.comp π, fun t => (congrArg b.f (hl t)).trans (b.lin t)⟩ fun x hx => by
    have hx' : π x = 0 := by rwa [← RingHom.mem_ker, hk]
    show b.f (π x) = 0
    rw [hx', map_zero]

theorem pt_mem (f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (S : Set R) (hS : ∀ c ∈ S, f c ∈ E)
    (gen : ∀ (a : R) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) S, a - q ∈ IsLocalRing.maximalIdeal R ^ k) (a : R) : f a ∈ E := by
  have := RingHom.ker_isPrime f
  obtain ⟨B, π, hs, hk, hl⟩ := exists_quot (RingHom.ker f) f le_rfl
  have := IsLocalHom.of_surjective π hs
  obtain ⟨b, hb⟩ := B.exists_pt (RingHom.liftOfSurjective π hs ⟨(f : R →+* PadicAlgCl p), hk.le⟩) fun t => by
    rw [← hl, RingHom.liftOfSurjective_comp_apply]; exact f.commutes t
  have e : ∀ x, b.f (π x) = f x := fun x => by rw [hb, RingHom.liftOfSurjective_comp_apply]; rfl
  have hle : ∀ x, ‖f x‖ ≤ 1 := fun x => e x ▸ b.le _
  have hlt : ∀ x, ¬ IsUnit x → ‖f x‖ < 1 := fun x hx => e x ▸ b.lt _ fun hu => hx (IsUnit.of_map π x hu)
  have hmem : ∀ q ∈ Algebra.adjoin (IntegerSubring₂ E) S, f q ∈ E := fun q hq => by
    induction hq using Algebra.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap t => rw [f.commutes]; exact t.2.1
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hcl : IsClosed (E : Set (PadicAlgCl p)) := by
    have : FiniteDimensional ℚ_[p] E.toSubmodule := inferInstanceAs (FiniteDimensional ℚ_[p] E)
    exact E.toSubmodule.closed_of_finiteDimensional
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  let I : Ideal R := ⟨⟨⟨{x | ‖f x‖ < ε}, fun x y => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt x.out y.out)⟩,
    by simpa⟩, fun c x m => by simpa using (mul_le_of_le_one_left (norm_nonneg (f x)) (hle c)).trans_lt m⟩
  obtain ⟨j, hj⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := IsLocalRing.maximalIdeal R) (J := I)
    (fun x m => (exists_pow_lt_of_lt_one pos (hlt x m)).imp fun j h => show ‖_‖ < ε by simpa) (IsNoetherian.noetherian _)
  obtain ⟨q, hq, hd⟩ := gen a j
  refine ⟨f q, hmem q hq, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact hj hd

theorem geomIrrQ_of_series (f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (hf : 𝔮 ≤ RingHom.ker f) {d : ℕ}
    (ψ : R →+* MvPowerSeries (Fin d) E) (hker : RingHom.ker ψ = 𝔮)
    (hcc : ∀ a, ((MvPowerSeries.constantCoeff (ψ a) : E) : PadicAlgCl p) = f a) : GeomIrrQ E 𝔮 := by
  classical
  intro c c' hcd
  have halg : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) E
  have hnor : Normal E (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] E (PadicAlgCl p)
  obtain ⟨s, hs⟩ := exists_rep (E := E) c
  obtain ⟨t, ht⟩ := exists_rep (E := E) c'
  obtain ⟨θ, hθ1, hθ⟩ := exists_theta (E := E) (s ∪ t)
  obtain ⟨N, P, hP⟩ := hs θ fun x hx => hθ x (Finset.mem_union_left _ hx)
  obtain ⟨M, Q, hQ⟩ := ht θ fun x hx => hθ x (Finset.mem_union_right _ hx)
  obtain ⟨μ, μm, hμ⟩ := exists_monic_integral_map_eq_minpoly (E := E) θ hθ1
  have hint : IsIntegral E θ := Algebra.IsIntegral.isIntegral θ
  let m := μ.map (algebraMap (IntegerSubring₂ E) R)
  have mm : m.Monic := μm.map _
  have hmu : μ.map (IntegerSubring₂ E).subtype = (minpoly E θ).map (algebraMap E (PadicAlgCl p)) := by
    rw [← hμ, Polynomial.map_map]; rfl
  have hmg : ∀ g : R →ₐ[IntegerSubring₂ E] PadicAlgCl p, m.map (g : R →+* PadicAlgCl p) = μ.map (IntegerSubring₂ E).subtype := fun g => by
    rw [Polynomial.map_map, AlgHom.comp_algebraMap]; rfl
  have hroot : ∀ (g : R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (θ' : PadicAlgCl p), aeval θ' (minpoly E θ) = 0 →
      m.eval₂ (g : R →+* PadicAlgCl p) θ' = 0 := fun g θ' h0 => by
    rw [← Polynomial.eval_map, hmg, hmu, Polynomial.eval_map]; exact h0
  have hmod : ∀ (A : R[X]) (g : R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (θ' : PadicAlgCl p), aeval θ' (minpoly E θ) = 0 →
      (A %ₘ m).eval₂ (g : R →+* PadicAlgCl p) θ' = A.eval₂ (g : R →+* PadicAlgCl p) θ' := fun A g θ' h0 => by
    conv_rhs => rw [← Polynomial.modByMonic_add_div A m]
    rw [eval₂_add, eval₂_mul, hroot g θ' h0, zero_mul, add_zero]
  have hdegm : m.degree = (minpoly E θ).degree := by
    rw [← hμ, μm.degree_map, μm.degree_map]
  have hPQ : ∀ g : R →ₐ[IntegerSubring₂ E] PadicAlgCl p, 𝔮 ≤ RingHom.ker g → ∀ θ', aeval θ' (minpoly E θ) = 0 →
      (P * Q).eval₂ (g : R →+* PadicAlgCl p) θ' = 0 := fun g hg θ' h0 => by
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ) h0
    let g' : R →ₐ[IntegerSubring₂ E] PadicAlgCl p := ⟨(σ.symm : PadicAlgCl p →+* PadicAlgCl p).comp (g : R →+* PadicAlgCl p),
      fun a => (congrArg σ.symm (g.commutes a)).trans (σ.symm.commutes (ofIntegers a))⟩
    have hg' : 𝔮 ≤ RingHom.ker g' := fun x hx => by
      have hx' : g x = 0 := hg hx
      show σ.symm (g x) = 0
      rw [hx', map_zero]
    have h' : (P * Q).eval₂ (g' : R →+* PadicAlgCl p) θ = 0 := by
      rw [eval₂_mul, ← hP, ← hQ]; linear_combination ((p : PadicAlgCl p) ^ N * (p : PadicAlgCl p) ^ M) * hcd g' hg'
    have h2 := congrArg σ h'
    rw [map_zero] at h2
    rw [← h2]
    refine (Eq.trans ?_ (Polynomial.hom_eval₂ _ _ (σ : PadicAlgCl p →+* PadicAlgCl p) _).symm)
    congr 1
    ext x
    exact (σ.apply_symm_apply (g x)).symm
  let S := (P * Q) %ₘ m
  have hdeg : ∀ A : R[X], (A %ₘ m).degree < (minpoly E θ).degree := fun A =>
    (Polynomial.degree_modByMonic_lt A mm).trans_eq hdegm
  have hS : ∀ k, S.coeff k ∈ 𝔮 := fun k => mem_of_vanish 𝔮 f hf fun g hg => by
    have hz : S.map (g : R →+* PadicAlgCl p) = 0 := by
      by_contra hne
      have hsub : ∀ x ∈ ((minpoly E θ).rootSet (PadicAlgCl p)).toFinset, (S.map (g : R →+* PadicAlgCl p)).IsRoot x := fun x hx => by
        have h0 : aeval x (minpoly E θ) = 0 := ((Polynomial.mem_rootSet).1 (Set.mem_toFinset.1 hx)).2
        rw [Polynomial.IsRoot, Polynomial.eval_map, hmod _ g x h0, hPQ g hg x h0]
      have hcard : ((minpoly E θ).rootSet (PadicAlgCl p)).toFinset.card = (minpoly E θ).natDegree := by
        rw [Set.toFinset_card, Polynomial.card_rootSet_eq_natDegree (minpoly.irreducible hint).separable (IsAlgClosed.splits _)]
      have hle : (minpoly E θ).natDegree ≤ (S.map (g : R →+* PadicAlgCl p)).natDegree := hcard ▸
        (Finset.card_le_card fun x hx => Multiset.mem_toFinset.2 ((Polynomial.mem_roots hne).2 (hsub x hx))).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
      have h3 := Polynomial.natDegree_lt_natDegree hne ((Polynomial.degree_map_le).trans_lt (hdeg (P * Q)))
      omega
    have := congrArg (fun r : (PadicAlgCl p)[X] => r.coeff k) hz
    simpa using this
  let ι : MvPowerSeries (Fin d) E →+* MvPowerSeries (Fin d) (PadicAlgCl p) := MvPowerSeries.map (algebraMap E (PadicAlgCl p))
  let Ψ : R →+* MvPowerSeries (Fin d) (PadicAlgCl p) := ι.comp ψ
  have hΨ : MvPowerSeries.constantCoeff.comp Ψ = (f : R →+* PadicAlgCl p) := RingHom.ext fun a => by
    simp only [Ψ, ι, RingHom.comp_apply, MvPowerSeries.constantCoeff_map]; exact hcc a
  have hmc : (m.map Ψ).map MvPowerSeries.constantCoeff = (minpoly E θ).map (algebraMap E (PadicAlgCl p)) := by
    rw [Polynomial.map_map, hΨ, hmg, hmu]
  obtain ⟨Θ, hΘ, hΘ0⟩ := root_series (m.map Ψ) (mm.map _) θ
    (by rw [hmc, Polynomial.eval_map]; exact minpoly.aeval E θ)
    (by rw [hmc, Polynomial.derivative_map, Polynomial.eval_map]
        exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval E θ))
  have hmodΘ : ∀ A : R[X], ((A %ₘ m).map Ψ).eval Θ = (A.map Ψ).eval Θ := fun A => by
    conv_rhs => rw [← Polynomial.modByMonic_add_div A m]
    rw [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hΘ, zero_mul, add_zero]
  have hS0 : S.map Ψ = 0 := Polynomial.ext fun k => by
    rw [Polynomial.coeff_map, coeff_zero]
    have : ψ (S.coeff k) = 0 := by rw [← RingHom.mem_ker, hker]; exact hS k
    show ι (ψ (S.coeff k)) = 0
    rw [this, map_zero]
  have hprod : (P.map Ψ).eval Θ * (Q.map Ψ).eval Θ = 0 := by
    rw [← eval_mul, ← Polynomial.map_mul, ← hmodΘ]
    show (S.map Ψ).eval Θ = 0
    rw [hS0, eval_zero]
  have fin : ∀ (A : R[X]), (A.map Ψ).eval Θ = 0 → ∀ g : R →ₐ[IntegerSubring₂ E] PadicAlgCl p, 𝔮 ≤ RingHom.ker g →
      A.eval₂ (g : R →+* PadicAlgCl p) θ = 0 := fun A hA g hg => by
    have h0 : (A %ₘ m).map ψ = 0 := series_indep θ Θ hΘ0 hint _ (Polynomial.degree_map_le.trans_lt (hdeg A)) (by
      rw [Polynomial.map_map]; exact (hmodΘ A).trans hA)
    have hg0 : (A %ₘ m).map (g : R →+* PadicAlgCl p) = 0 := Polynomial.ext fun k => by
      have hk : (A %ₘ m).coeff k ∈ 𝔮 := by
        rw [← hker, RingHom.mem_ker, ← Polynomial.coeff_map, h0, coeff_zero]
      rw [Polynomial.coeff_map, coeff_zero]; exact hg hk
    rw [← hmod A g θ (minpoly.aeval E θ), ← Polynomial.eval_map, hg0, eval_zero]
  have hp0 : (p : PadicAlgCl p) ≠ 0 := NeZero.ne _
  rcases mul_eq_zero.1 hprod with h | h
  · exact Or.inl fun g hg => (mul_eq_zero.1 ((hP g).trans (fin P h g hg))).resolve_left (pow_ne_zero _ hp0)
  · exact Or.inr fun g hg => (mul_eq_zero.1 ((hQ g).trans (fin Q h g hg))).resolve_left (pow_ne_zero _ hp0)

end

theorem minimalPrime_geometricallyIrreducible : ST.kisinRingGeometricComponents (p := p) := by
  intro C w 𝒦 _ E₀ hE₀ hkr hsm V hV hL
  have : CompactSpace 𝒦.fixingSubgroup := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed 𝒦).isCompact
  obtain ⟨K, hK, hmem⟩ := hL.finite
  refine ⟨E₀ ⊔ K, inferInstance, le_sup_left, fun E hE hfd kr f hf 𝔮 h𝔮 hle => ?_⟩
  have : 𝔮.IsPrime := h𝔮.1.1
  have hval : ∀ a, f a ∈ E := pt_mem f _ (fun c hc => by
    obtain ⟨s, i, j, rfl⟩ := hc
    have := congrFun₂ (hf s) i j
    rw [Matrix.map_apply] at this
    rw [this]
    exact hE (le_sup_right (a := E₀) (hmem s i j))) kr.gen
  obtain ⟨d, ψ, hmin, hcc⟩ := hsm E (le_sup_left.trans hE) hfd kr E hfd f hval
  exact geomIrrQ_of_series 𝔮 f hle ψ ((hmin 𝔮 h𝔮).1 hle).symm hcc

end ArtinAllFieldsProofs.GeometricallyIrreduciblePrime
