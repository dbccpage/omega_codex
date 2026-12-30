import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace ExtensionByZeroVanishing
theorem dual_faithful {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k] {M : Type*} [AddCommGroup M] [Module Λ M]
    (h : ∀ φ : Module.Dual Λ M, φ = 0) : Subsingleton M := by
  obtain ⟨e⟩ := hΛ.iso
  have hp := hΛ.pr
  have : Fact l.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := hΛ.pos; omega⟩
  have hc : ∀ A : ℕ, (A : Λ) = 0 ↔ l ^ (k + 1) ∣ A := fun A => by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast e, map_eq_zero_iff _ e.injective]
  have hs : ∀ r : Λ, ∃ A : ℕ, r = A := fun r => by
    have : NeZero (l ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨A, hA⟩ := ZMod.natCast_zmod_surjective (e r)
    exact ⟨A, e.injective (by rw [map_natCast, hA])⟩
  let N : AddSubgroup M := (nsmulAddMonoidHom (α := M) l).range
  have key : ∀ x : M, x ∈ N := by
    intro x
    by_contra hx
    have hN : ∀ y : M ⧸ N, l • y = 0 := (fun y => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨y, rfl⟩)
    have hx' : (x : M ⧸ N) ≠ 0 := by rwa [Ne, QuotientAddGroup.eq_zero_iff]
    have hex : ∀ (V : Type _) [AddCommGroup V] [Module (ZMod l) V] (v : V), v ≠ 0 →
        ∃ g : V →+ ZMod l, g v = 1 := fun V _ _ v hv => by
      obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod l) hv
      exact ⟨g.toAddMonoidHom, hg⟩
    obtain ⟨g, hg⟩ := @hex (M ⧸ N) _ (AddCommGroup.zmodModule hN) _ hx'
    let ι : ZMod l →+ Λ := ZMod.lift l ⟨(AddMonoidHom.mulLeft ((l : Λ) ^ k)).comp (Int.castAddHom Λ), by
      have := (hc (l ^ (k + 1))).2 dvd_rfl
      simpa [pow_succ] using this⟩
    let ψ : M →+ Λ := ι.comp (g.comp (QuotientAddGroup.mk' N))
    let φ : Module.Dual Λ M := ⟨ψ, fun r y => by
      obtain ⟨A, rfl⟩ := hs r
      show ψ _ = _ • ψ _
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, RingHom.id_apply, Nat.cast_smul_eq_nsmul]⟩
    have h1 : ψ x = 0 := LinearMap.congr_fun (h φ) x
    have h2 : ψ x = (l : Λ) ^ k := by
      show ι (g (x : M ⧸ N)) = _
      rw [hg, ← Int.cast_one, ZMod.lift_coe]
      simp
    rw [h2, ← Nat.cast_pow, hc, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h1
    omega
  have key2 : ∀ (n : ℕ) (x : M), ∃ y, x = l ^ n • y := by
    intro n
    induction n with
    | zero => exact fun x => ⟨x, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨y, rfl⟩ := ih x
      obtain ⟨z, rfl⟩ := key y
      exact ⟨z, by simp [pow_succ, mul_smul]⟩
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := key2 (k + 1) x
  rw [← Nat.cast_smul_eq_nsmul Λ, (hc _).2 dvd_rfl, zero_smul]

theorem trdeg_le_of_quasiFinite {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {d : ℕ} (ψ : MvPolynomial (Fin d) κ →ₐ[κ] Ω)
    (h : (ψ : MvPolynomial (Fin d) κ →+* Ω).QuasiFinite) : Algebra.trdeg κ Ω ≤ d := by
  let s : Set Ω := Set.range fun i => ψ (MvPolynomial.X i)
  let F := IntermediateField.adjoin κ s
  have hF : ∀ a, ψ a ∈ F.toSubalgebra := fun a => by
    have : ψ a ∈ ψ.range := ⟨a, rfl⟩
    rw [MvPolynomial.aeval_unique ψ, ← Algebra.adjoin_range_eq_range_aeval] at this
    rw [MvPolynomial.aeval_unique ψ]
    exact IntermediateField.algebra_adjoin_le_adjoin κ s this
  let : Algebra (MvPolynomial (Fin d) κ) Ω := (ψ : MvPolynomial (Fin d) κ →+* Ω).toAlgebra
  let : Algebra (MvPolynomial (Fin d) κ) F := ((ψ.codRestrict _ hF : _ →ₐ[κ] F) : MvPolynomial (Fin d) κ →+* F).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin d) κ) F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.QuasiFinite (MvPolynomial (Fin d) κ) Ω := h
  have := Algebra.QuasiFinite.of_restrictScalars (MvPolynomial (Fin d) κ) F Ω
  have : Module.Finite F Ω := .of_quasiFinite
  have : Algebra.IsAlgebraic (Algebra.adjoin κ s) Ω := IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk κ s).trans (Cardinal.mk_range_le.trans (by simp))

theorem trdeg_smooth {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) (d : ℕ) [SmoothOfRelativeDimension d f]
    (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X) (hx : x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω)) (hp : IsPreimmersion x) :
    Algebra.trdeg κ Ω ≤ d := by
  obtain ⟨V, e, hV, -, he, hc⟩ := exists_chart f (isAff_spec κ (Fin d)) (x (IsLocalRing.closedPoint Ω))
  have hr : Set.range x ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩; rw [Subsingleton.elim p (IsLocalRing.closedPoint Ω)]; simpa using hV
  let y := IsOpenImmersion.lift V.ι x hr
  have hy : y ≫ V.ι = x := IsOpenImmersion.lift_fac _ _ _
  have : LocallyQuasiFinite (y ≫ V.ι) := by rw [hy]; infer_instance
  have := LocallyQuasiFinite.of_comp y V.ι
  have : LocallyQuasiFinite e := by
    rw [HasRingHomProperty.eq_affineLocally @Etale] at he
    rw [HasRingHomProperty.eq_affineLocally @LocallyQuasiFinite]
    refine affineLocally_le ?_ e he
    intro R S _ _ φ hφ
    algebraize [φ]
    exact (inferInstance : Algebra.QuasiFinite R S)
  have hq : LocallyQuasiFinite (y ≫ e) := inferInstance
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (y ≫ e)
  have h1 : CommRingCat.ofHom (algebraMap κ (MvPolynomial (Fin d) κ)) ≫ ψ = CommRingCat.ofHom (algebraMap κ Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, Category.assoc]
    exact (congrArg (y ≫ ·) hc).trans (by rw [← Category.assoc, hy, hx])
  rw [← hψ, HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)] at hq
  exact trdeg_le_of_quasiFinite ⟨ψ.hom, fun r => congr($h1 r)⟩ hq

theorem sum_fib {Λ M B I : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M] [Fintype I] {A : I → Type*}
    (S : ∀ a, Set (A a)) (hS : ∀ a, (S a).Finite) (g : ∀ a, A a → B) (m : ∀ a, A a → Λ) (n : I → Λ) (F : B → M)
    (h : ∀ b, ∑ a, n a * ∑ᶠ z ∈ {z | z ∈ S a ∧ g a z = b}, m a z = 0) :
    ∑ a, n a • ∑ᶠ z ∈ S a, m a z • F (g a z) = 0 := by
  classical
  let T : Finset B := Finset.univ.biUnion fun a => (hS a).toFinset.image (g a)
  have e1 : ∀ a b, ∑ᶠ z ∈ {z | z ∈ S a ∧ g a z = b}, m a z = ∑ z ∈ (hS a).toFinset with g a z = b, m a z :=
    fun a b => finsum_mem_eq_sum_of_inter_support_eq _ (by ext; simp)
  have e2 : ∀ a, ∑ᶠ z ∈ S a, m a z • F (g a z) = ∑ b ∈ T, (∑ z ∈ (hS a).toFinset with g a z = b, m a z) • F b := by
    intro a
    rw [finsum_mem_eq_finite_toFinset_sum _ (hS a),
      ← Finset.sum_fiberwise_of_maps_to (t := T) (g := g a) fun z hz =>
        Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2]
  simp only [e2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_smul, ← zero_smul Λ (F b), ← h b]
  simp only [e1]

theorem exists_supp {W X : SmallScheme₂} (p : W ⟶ X) [IsProper p] (I : Type) [Fintype I] (C : I → SmallScheme₂) (G : ∀ a, C a ⟶ W)
    [∀ a, IsFinite (G a ≫ p)] : ∃ (Γ : SmallScheme₂) (i : Γ ⟶ W) (r : ∀ a, C a ⟶ Γ), Mono i ∧ IsFinite (i ≫ p) ∧
      ∀ a, r a ≫ i = G a := by
  classical
  have hG : ∀ a, IsFinite (G a) := fun a => IsFinite.of_comp (G a) p
  let J : W.IdealSheafData := ∏ a, (G a).ker
  have h1 : ∀ a, J.subschemeι.ker ≤ (G a).ker := fun a => by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    simp only [J]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    intro U
    rw [Scheme.IdealSheafData.ideal_mul]
    exact Ideal.mul_le_left (I := (G a).ker.ideal U)
  have h2 : ∀ (s : Finset I) (w : W), w ∈ (∏ a ∈ s, (G a).ker).support → ∃ a, w ∈ Set.range (G a) := by
    intro s w
    induction s using Finset.induction_on with
    | empty => simp; exact fun h => h.elim
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul]
      rintro (h | h)
      · refine ⟨a, ?_⟩
        have h' : w ∈ ((G a).ker.support : Set W) := h
        rwa [Scheme.Hom.support_ker, (G a).isClosedMap.isClosed_range.closure_eq] at h'
      · exact ih h
  have : LocallyQuasiFinite (J.subschemeι ≫ p) := by
    refine .of_finite_preimage_singleton _ fun x => ?_
    refine Set.Finite.of_finite_image (f := J.subschemeι) ?_ J.subschemeι.isClosedEmbedding.injective.injOn
    refine (Set.finite_iUnion fun a => ((G a ≫ p).finite_preimage_singleton x).image (G a)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, z, hz⟩ := h2 Finset.univ (J.subschemeι y) (by
      have : J.subschemeι y ∈ Set.range J.subschemeι := ⟨y, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this)
    refine Set.mem_iUnion.2 ⟨a, z, ?_, hz⟩
    simpa [hz] using hy
  exact ⟨J.subscheme, J.subschemeι, fun a => IsClosedImmersion.lift _ _ (h1 a), inferInstance,
    .of_isProper_of_locallyQuasiFinite _, fun a => IsClosedImmersion.lift_fac _ _ _⟩
end ExtensionByZeroVanishing
end EtaleCohomologyTheory
