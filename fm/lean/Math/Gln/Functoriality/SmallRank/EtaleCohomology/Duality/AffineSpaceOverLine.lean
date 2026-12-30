import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.ProEtaleField
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.StandardCharts
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ComparisonArrowLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.PairingPullback
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.FinitePushforwardRightAdjoint
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.VanishingOffSmallClosed
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.WeakLefschetzOpen
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace AffineSpaceCharts

theorem isAff_sum {A B S : SmallScheme₂} {ι ι' : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} {g : B ⟶ A} {s : ι' → Γ(B, ⊤)}
    (hf : IsAff f t) (hg : IsAff g s) : IsAff (g ≫ f) (Sum.elim s fun i => fn g (t i)) := by
  intro T h u
  obtain ⟨a, ⟨ha1, ha2⟩, hau⟩ := hf T h fun i => u (Sum.inr i)
  obtain ⟨b, ⟨hb1, hb2⟩, hbu⟩ := hg T a fun i => u (Sum.inl i)
  refine ⟨b, ⟨by rw [← Category.assoc, hb1, ha1], ?_⟩, ?_⟩
  · rintro (i | i)
    · exact hb2 i
    · show fn b (fn g (t i)) = _
      rw [← fn_comp_g1, hb1, ha2]
  · rintro c ⟨hc1, hc2⟩
    have e : c ≫ g = a := hau (c ≫ g) ⟨by rw [Category.assoc, hc1], fun i => by
      rw [fn_comp_g1]; exact hc2 (Sum.inr i)⟩
    exact hbu c ⟨e, fun i => hc2 (Sum.inl i)⟩

theorem isAff_reindex {A S : SmallScheme₂} {ι ι' : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (ε : ι' ≃ ι) :
    IsAff f (t ∘ ε) := by
  intro T g s
  obtain ⟨a, ⟨h1, h2⟩, hu⟩ := h T g (s ∘ ε.symm)
  refine ⟨a, ⟨h1, fun i => by simpa using h2 (ε i)⟩, fun b ⟨b1, b2⟩ => hu b ⟨b1, fun i => ?_⟩⟩
  have := b2 (ε.symm i)
  simpa using this

def rho (κ : Type) [Field κ] (N : ℕ) (j : Fin N) : Polynomial κ →+* MvPolynomial (Fin N) κ :=
  (Polynomial.aeval (R := κ) (MvPolynomial.X j : MvPolynomial (Fin N) κ)).toRingHom

theorem exists_equiv_inr (N : ℕ) (j : Fin N) : ∃ ε : Fin N ≃ Fin (N - 1) ⊕ Unit, ε j = Sum.inr () := by
  have hN : 0 < N := j.pos
  have : Fintype.card (Fin N) = Fintype.card (Fin (N - 1) ⊕ Unit) := by simp; omega
  let ε₀ := Fintype.equivOfCardEq this
  exact ⟨ε₀.trans (Equiv.swap (ε₀ j) (Sum.inr ())), by simp⟩

theorem isAff_rho (κ : Type) [Field κ] (N : ℕ) (j : Fin N) :
    ∃ t : Fin (N - 1) → Γ(Sp (MvPolynomial (Fin N) κ), ⊤), IsAff (specMapOfRingHom₂ (rho κ N j)) t := by
  have h0 : IsAff (specMapOfRingHom₂ (algebraMap κ (Polynomial κ))) fun _ : Unit =>
      (Scheme.ΓSpecIso (.of (Polynomial κ))).inv Polynomial.X := isA1_spec κ
  have h1 := isAff_spec (Polynomial κ) (Fin (N - 1))
  have h2 := isAff_sum h0 h1
  obtain ⟨ε, hε⟩ := exists_equiv_inr N j
  have h3 := isAff_reindex h2 ε
  have h4 := isAff_spec κ (Fin N)
  obtain ⟨e, he1, he2⟩ := h4.uniq_g1 h3
  have key : specMapOfRingHom₂ (rho κ N j) = e.hom ≫ specMapOfRingHom₂ (algebraMap (Polynomial κ) (MvPolynomial (Fin (N - 1)) (Polynomial κ))) := by
    apply h0.ext_g1
    · rw [Category.assoc, he1, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      simp [rho]
    · intro _
      rw [fn_comp_g1]
      have := he2 j
      simp only [Function.comp_apply, hε, Sum.elim_inr] at this
      rw [this, fn_specMap_g2]
      simp [rho]
  rw [show specMapOfRingHom₂ (rho κ N j) = _ from key] ; exact ⟨_, IsAff.of_iso_g2 h1 e.hom⟩

theorem isMaximal_of_comap (κ : Type) [Field κ] (N : ℕ) (p : Ideal (MvPolynomial (Fin N) κ)) [p.IsPrime]
    (h : ∀ j, Ideal.comap (rho κ N j) p ≠ ⊥) : p.IsMaximal := by
  have hj : ∀ j, IsIntegral κ (Ideal.Quotient.mk p (MvPolynomial.X j)) := by
    intro j
    obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h j)
    have hz : Polynomial.aeval (Ideal.Quotient.mk p (MvPolynomial.X j)) q = 0 := by
      have := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ κ p) (MvPolynomial.X j) q
      have h2 : Ideal.Quotient.mk p (Polynomial.aeval (MvPolynomial.X j) q) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 hq
      exact this.trans h2
    exact (IsAlgebraic.isIntegral (⟨q, hq0, hz⟩ : IsAlgebraic κ _))
  have hall : Algebra.IsIntegral κ (MvPolynomial (Fin N) κ ⧸ p) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction f using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (x := a)
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f i hf => rw [map_mul]; exact hf.mul (hj i)
  exact Ideal.Quotient.maximal_of_isField p (isField_of_isIntegral_of_isField' (Field.toIsField κ))

abbrev RatFuncAlgebraicClosure₂ (κ : Type) [Field κ] : Type := AlgebraicClosure (RatFunc κ)

theorem exists_fib (κ : Type) [Field κ] (N : ℕ) (j : Fin N) :
    ∃ (A' W : SmallScheme₂) (f' : A' ⟶ Sp (RatFuncAlgebraicClosure₂ κ)) (t' : Fin (N - 1) → Γ(A', ⊤)) (a : A' ⟶ W)
      (b : W ⟶ Sp (MvPolynomial (Fin N) κ)),
      IsAff f' t' ∧ IsIntegralHom a ∧ UniversallyInjective a ∧ Surjective a ∧ IsProEt b ∧
      ∀ x : Sp (MvPolynomial (Fin N) κ), Ideal.comap (rho κ N j) x.asIdeal = ⊥ → x ∈ Set.range (a ≫ b) := by
  have hal : Algebra.IsAlgebraic (Polynomial κ) (RatFuncAlgebraicClosure₂ κ) :=
    (IsFractionRing.comap_isAlgebraic_iff (A := Polynomial κ) (K := RatFunc κ) (C := RatFuncAlgebraicClosure₂ κ)).2 inferInstance
  have inj : Function.Injective (algebraMap (Polynomial κ) (RatFuncAlgebraicClosure₂ κ)) := by
    rw [IsScalarTower.algebraMap_eq (Polynomial κ) (RatFunc κ) (RatFuncAlgebraicClosure₂ κ)]
    exact (algebraMap (RatFunc κ) (RatFuncAlgebraicClosure₂ κ)).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨T, o, s, hs, hos, ho1, ho2, ho3⟩ := generic_factor proEtFieldSt radSt (Polynomial κ) (RatFuncAlgebraicClosure₂ κ) inj
  obtain ⟨t, ht⟩ := isAff_rho κ N j
  have sq1 := (IsPullback.of_hasPullback s (specMapOfRingHom₂ (rho κ N j)))
  have sq2 := (IsPullback.of_hasPullback o (pullback.fst s (specMapOfRingHom₂ (rho κ N j))))
  have sq := sq2.flip.paste_horiz sq1.flip
  refine ⟨_, _, pullback.fst o _, _, pullback.snd o _, pullback.snd s _, ht.bc sq, ?_, ?_, ?_, IsProEt.bc hs sq1, ?_⟩
  · infer_instance
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @UniversallyInjective) sq2 ho2
  · infer_instance
  · intro x hx
    obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint (RatFuncAlgebraicClosure₂ κ)) (by
      rw [hos]
      apply PrimeSpectrum.ext
      show Ideal.comap (rho κ N j) x.asIdeal = Ideal.comap (algebraMap (Polynomial κ) (RatFuncAlgebraicClosure₂ κ)) (IsLocalRing.maximalIdeal (RatFuncAlgebraicClosure₂ κ))
      rw [hx, IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
      exact ((RingHom.injective_iff_ker_eq_bot _).1 inj).symm)
    exact ⟨p, hp⟩

end AffineSpaceCharts
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality

theorem stGeo : StGeo := by
  intro κ _ _ N
  refine ⟨?_, ?_⟩
  · intro A f t h
    obtain ⟨u, hu1, hu2, -⟩ := AffineSpaceCharts.exists_chart_iso κ N 0
    obtain ⟨e, he, -⟩ := h.uniq_g1 (isAff_spec κ (Fin N))
    refine ⟨e.hom ≫ u, inferInstance, ?_⟩
    rw [Category.assoc, hu2, he]
  · choose u hu1 hu2 hu3 using AffineSpaceCharts.exists_chart_iso κ N
    choose A' W f' t' a b h1 h2 h3 h4 h5 h6 using fun p : Fin (N + 1) × Fin N => AffineSpaceCharts.exists_fib κ N p.2
    refine ⟨Fin (N + 1) × Fin N, inferInstance, AffineSpaceCharts.RatFuncAlgebraicClosure₂ κ, inferInstance, inferInstance, inferInstance, A', W,
      fun _ => Sp (MvPolynomial (Fin N) κ), f', t', a, b, fun p => u p.1, ?_, ?_, ?_⟩
    · rintro rfl
      infer_instance
    · intro p
      exact ⟨h1 p, h2 p, h3 p, h4 p, h5 p, inferInstance, hu1 _⟩
    · intro x hx
      have hJ : JacobsonSpace (PP κ N) := LocallyOfFiniteType.jacobsonSpace (ProjSpace.π κ N)
      obtain ⟨i, hi⟩ := AffineSpaceCharts.exists_chart_mem κ N x
      rw [← hu3 i] at hi
      obtain ⟨z, rfl⟩ := hi
      have hz : ¬ z.asIdeal.IsMaximal := fun hm => hx (by
        have hc : IsClosed ({z} : Set (Sp (MvPolynomial (Fin N) κ))) :=
          (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).2 hm
        have := hu1 i
        apply isClosed_singleton_of_isLocallyClosed_singleton
        rw [← Set.image_singleton]
        exact hc.isLocallyClosed.image (u i).isOpenEmbedding.isInducing
          (u i).isOpenEmbedding.isOpen_range.isLocallyClosed)
      have hj : ∃ j, Ideal.comap (AffineSpaceCharts.rho κ N j) z.asIdeal = ⊥ := by
        by_contra hc
        have hp : z.asIdeal.IsPrime := z.2
        exact hz (AffineSpaceCharts.isMaximal_of_comap κ N _ fun j h => hc ⟨j, h⟩)
      obtain ⟨j, hj⟩ := hj
      obtain ⟨y, rfl⟩ := h6 (i, j) z hj
      exact ⟨(i, j), y, by simp⟩

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ProjectiveSpaceDualityPieces
variable {Λ : Type} [Field Λ] {X Y : SmallScheme₂}

theorem quasiSeparated_pp (κ : Type) [Field κ] (N : ℕ) : IsQuasiCompactSeparated (PP κ N) where
  qc := QuasiCompact.compactSpace_of_compactSpace (ProjSpace.π κ N)
  sep := ⟨by rw [← terminal.comp_from (ProjSpace.π κ N)]; infer_instance⟩

theorem isLocallyNoetherian_projectiveSpace (κ : Type) [Field κ] (N : ℕ) : IsLocallyNoetherian (PP κ N) :=
  LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π κ N)

theorem isNoetherian_projectiveSpace (κ : Type) [Field κ] (N : ℕ) : IsNoetherian (PP κ N) := by
  have := quasiSeparated_pp κ N
  have := isLocallyNoetherian_projectiveSpace κ N
  exact {}

theorem smooth_projectiveSpace (κ : Type) [Field κ] (N : ℕ) : SmoothOfRelativeDimension N (ProjSpace.π κ N) := by
  choose u h1 h2 h3 using AffineSpaceCharts.exists_chart_iso κ N
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension N) := HasRingHomProperty.instIsZariskiLocalAtSource
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension N))
  refine IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ _ u (fun x => by
    obtain ⟨i, hi⟩ := AffineSpaceCharts.exists_chart_mem κ N x
    rw [← h3 i] at hi
    obtain ⟨y, hy⟩ := hi
    exact ⟨i, y, hy⟩) h1) fun i => ?_
  exact (h2 i).symm ▸ (isAff_spec κ (Fin N)).smooth

theorem good_projectiveSpace {l k : ℕ} [Coef Λ l k] {κ : Type} [Field κ] (hl : (l : κ) ≠ 0) (N : ℕ) :
    Good Λ N (ProjSpace.π κ N) :=
  ⟨smooth_projectiveSpace κ N, inferInstance, properBaseChange_projSpace (n := l ^ k) (by
    rw [Nat.cast_pow]; exact (isUnit_iff_ne_zero.2 hl).pow k) N⟩

theorem isProj_projectiveSpace (κ : Type) [Field κ] (N : ℕ) : IsProj (ProjSpace.π κ N) :=
  ⟨N, 𝟙 _, inferInstance, by simp⟩

theorem finite_of_coef (l k : ℕ) [h : Coef Λ l k] : Finite Λ := by
  obtain ⟨e⟩ := h.iso
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ h.pr.ne_zero⟩
  exact Finite.of_equiv (ZMod (l ^ k)) e.symm.toEquiv

theorem exists_inv {n : ℤ} {K L : D Λ X} {w : DerivedArrowOver (𝟙 X) n K L} (h : w.IsCartesianOfDegree) :
    ∃ v : DerivedArrowOver (𝟙 X) (-n) L K, v.IsCartesianOfDegree ∧ v.comp w (𝟙 X) 0 = DerivedArrowOver.id L := by
  obtain ⟨v, hv⟩ := (h.bij (𝟙 X) (𝟙 X) (by simp) (-n) 0 (by omega) L).2 (DerivedArrowOver.id L)
  exact ⟨v, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hv ▸ DerivedArrowOver.id_isCartesianOfDegree L) h, hv⟩

theorem exists_shift (X : SmallScheme₂) (n : ℤ) : ∃ (ω : D Λ X) (w : DerivedArrowOver (𝟙 X) n (done Λ X) ω), w.IsCartesianOfDegree :=
  ⟨(shiftFunctor (D Λ X) n).obj (done Λ X), DerivedArrowOver.ofD (n := n) (𝟙 _), DerivedArrowOver.ofD_isCartesianOfDegree_of_isIso _ inferInstance⟩

theorem bdd_of_shiftedUnit {n : ℤ} {ω : D Λ X} {w : DerivedArrowOver (𝟙 X) n (done Λ X) ω} (h : w.IsCartesianOfDegree) : Bdd ω := by
  obtain ⟨v, hv, -⟩ := exists_inv h
  exact hv.bdd (bounded_single₂ _)

theorem shiftedUnit_pullback (g : X ⟶ Y) {ω : D Λ Y} (h : Sft ω) : Sft ((derivedEtalePullback Λ g).obj ω) := by
  obtain ⟨n, w, hw⟩ := h
  have hc := DerivedArrowOver.cart_isCartesianOfDegree g ω
  have hu : ((DerivedArrowOver.u g).comp w g n).IsCartesianOfDegree := (DerivedArrowOver.cst_isCartesianOfDegree _).comp hw _ _
  obtain ⟨a, ha⟩ := (hc.bij (𝟙 X) g (by simp) n n (by omega) (done Λ X)).2 ((DerivedArrowOver.u g).comp w g n)
  exact ⟨n, a, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ha ▸ hu) hc⟩

theorem exists_shiftedUnit_extension (j : X ⟶ Y) {ω' : D Λ X} (h : Sft ω') :
    ∃ ω₁ : D Λ Y, Sft ω₁ ∧ Bdd ω₁ ∧ ∃ x : DerivedArrowOver j 0 ω' ω₁, x.IsCartesianOfDegree := by
  obtain ⟨n, w, hw⟩ := h
  obtain ⟨ω₁, w₁, hw₁⟩ := exists_shift (Λ := Λ) Y n
  obtain ⟨v, hv, -⟩ := exists_inv hw
  exact ⟨ω₁, ⟨n, w₁, hw₁⟩, bdd_of_shiftedUnit hw₁, (v.comp (DerivedArrowOver.u j) j (-n)).comp w₁ j 0 (by simp) (by omega),
    (hv.comp (DerivedArrowOver.cst_isCartesianOfDegree _) _ _).comp hw₁ _ _⟩

theorem perf_shift {n e e₀ : ℤ} {ω : D Λ X} {w : DerivedArrowOver (𝟙 X) n (done Λ X) ω} (hw : w.IsCartesianOfDegree)
    {t : EtaleHypercohomology (done Λ X) e₀ →ₗ[Λ] Λ} (ht : Perfect t) (he : n + e = e₀) :
    ∃ t' : EtaleHypercohomology ω e →ₗ[Λ] Λ, PerfOn Set.univ t' := by
  refine ⟨t ∘ₗ w.actLinearMap e e₀ he, ?_⟩
  intro B a b _ _ _ i m h
  have P := ht B a b i (n + m) (by omega)
  have hb := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree w).2 hw).bij (𝟙 X) (𝟙 X) (by simp) m (n + m) rfl B
  have : (fun v : DerivedArrowOver (𝟙 X) m ω B => ((t ∘ₗ w.actLinearMap e e₀ he) ∘ₗ v.actLinearMap i e h : Module.Dual Λ (EtaleHypercohomology B i))) =
      (fun v' : DerivedArrowOver (𝟙 X) (n + m) (done Λ X) B => (t ∘ₗ v'.actLinearMap i e₀ (by omega) : Module.Dual Λ (EtaleHypercohomology B i))) ∘
        (fun v => w.comp v (𝟙 X) (n + m)) := by
    funext v
    refine LinearMap.ext fun c => ?_
    show t (w.act (v.act c e) e₀) = t ((w.comp v (𝟙 X) (n + m)).act c e₀)
    rw [DerivedArrowOver.act_act (ef := 𝟙 X) (d := n + m) w v c (by simp) h he rfl]
  rw [this]
  exact P.comp hb

theorem perf_up {ν : X ⟶ Y} [IsFinite ν] {ω' : D Λ X} {P ω : D Λ Y} {φ : DerivedArrowOver ν 0 ω' P} {τ : DerivedArrowOver (𝟙 Y) 0 ω P}
    (hU : IsUp φ τ) {t : EtaleHypercohomology ω 0 →ₗ[Λ] Λ} (ht : PerfOn Set.univ t) :
    ∃ t' : EtaleHypercohomology ω' 0 →ₗ[Λ] Λ, PerfOn Set.univ t' := by
  let eφ : EtaleHypercohomology P 0 ≃ₗ[Λ] EtaleHypercohomology ω' 0 := LinearEquiv.ofBijective (φ.actLinearMap 0 0 (by simp)) (hU.1.acyc 0 0 (by simp))
  refine ⟨t ∘ₗ τ.actLinearMap 0 0 (by simp) ∘ₗ eφ.symm.toLinearMap, ?_⟩
  intro B' a b _ _ _ i m h
  obtain ⟨B, β, hβ, hge, hle⟩ := exists_push_integral ν B'
  have : B.IsGE a := hge a inferInstance
  have : B.IsLE b := hle b inferInstance
  have Pm := ht B a b (fun x hx => absurd (Set.mem_univ _) hx) i m h
  let eb : EtaleHypercohomology B i ≃ₗ[Λ] EtaleHypercohomology B' i := LinearEquiv.ofBijective (β.actLinearMap i i (by simp)) (hβ.acyc i i (by simp))
  let U : DerivedArrowOver (𝟙 Y) m P B ≃ DerivedArrowOver ν m ω' B := Equiv.ofBijective _ (hU.1 m m (by simp) B)
  have hUs : ∀ x, φ.comp (U.symm x) ν m = x := fun x => U.apply_symm_apply x
  let G : DerivedArrowOver (𝟙 X) m ω' B' → DerivedArrowOver (𝟙 Y) m ω B := fun v => τ.comp (U.symm (v.comp β ν m)) (𝟙 Y) m
  have hG : Function.Bijective G := by
    constructor
    · intro v₁ v₂ e
      exact (hU.2 β hβ m (G v₂)).unique ⟨_, hUs _, e.symm ▸ rfl⟩ ⟨_, hUs _, rfl⟩
    · intro y
      obtain ⟨v, ⟨u, hu, hy⟩, -⟩ := hU.2 β hβ m y
      refine ⟨v, ?_⟩
      have : U.symm (v.comp β ν m) = u := by rw [← hu]; exact U.symm_apply_apply u
      show τ.comp (U.symm (v.comp β ν m)) (𝟙 Y) m = y
      rw [this, hy]
  have key : ∀ (v : DerivedArrowOver (𝟙 X) m ω' B') (c : EtaleHypercohomology B i),
      t (τ.act (eφ.symm (v.act (β.act c i) 0)) 0) = t ((G v).act c 0) := by
    intro v c
    have e1 : v.act (β.act c i) 0 = eφ ((U.symm (v.comp β ν m)).act c 0) := by
      show _ = φ.act _ 0
      rw [DerivedArrowOver.act_act (ef := ν) (d := m) v β c (by simp) (by simp) h (by simp),
        DerivedArrowOver.act_act (ef := ν) (d := m) φ _ c (by simp) h (by simp) (by simp), hUs]
    rw [e1, LinearEquiv.symm_apply_apply, DerivedArrowOver.act_act (ef := 𝟙 Y) (d := m) τ _ c (by simp) h (by simp) (by simp)]
  refine (Function.Bijective.of_comp_iff' eb.dualMap.bijective _).1 ?_
  have : (eb.dualMap ∘ fun v : DerivedArrowOver (𝟙 X) m ω' B' => ((t ∘ₗ τ.actLinearMap 0 0 (by simp) ∘ₗ eφ.symm.toLinearMap) ∘ₗ
      v.actLinearMap i 0 h : Module.Dual Λ (EtaleHypercohomology B' i))) =
      (fun y : DerivedArrowOver (𝟙 Y) m ω B => (t ∘ₗ y.actLinearMap i 0 h : Module.Dual Λ (EtaleHypercohomology B i))) ∘ G := by
    funext v
    exact LinearMap.ext fun c => key v c
  rw [this]
  exact Pm.comp hG

theorem dp_etale (T : DerivedTensorData Λ) (g : X ⟶ Y) [Etale g] : T.PullbackPreservesDuals g :=
  fun _ _ _ _ _ _ π' π w e b hw he hb hov _ _ hd => T.et g π' π w e b hw he hb hov hd

theorem dp_piece {T : DerivedTensorData Λ} (h2 : DualityFunctoriality T) (hCD : ConstructibleComplexCalculus Λ) (hE : StProEt T) {κ : Type} [Field κ] {N : ℕ} {A W V : SmallScheme₂}
    (a : A ⟶ W) (b : W ⟶ V) (c : V ⟶ PP κ N) [IsIntegralHom a] [UniversallyInjective a] [Surjective a]
    (hb : IsProEt b) [IsAffine V] [IsOpenImmersion c] : QuasiCompact (a ≫ b ≫ c) ∧ T.PullbackPreservesDuals (a ≫ b ≫ c) := by
  have := isLocallyNoetherian_projectiveSpace κ N
  have : IsLocallyNoetherian V := isLocallyNoetherian_of_isOpenImmersion c
  have : IsNoetherian V := {}
  have : IsQuasiCompactSeparated V := ⟨inferInstance, inferInstance⟩
  have : IsAffineHom b := hb.isAffineHom
  have := quasiSeparated_pp κ N
  have : QuasiCompact c := quasiCompact_of_compactSpace c
  have cp : ∀ {P Q : SmallScheme₂} (g : P ⟶ Q) [QuasiCompact g] (K : D Λ Q), IsConstructibleComplex K → IsConstructibleComplex ((derivedEtalePullback Λ g).obj K) :=
    fun g _ K hK => hCD.cart g (DerivedArrowOver.cartesianArrow g K) (DerivedArrowOver.cart_isCartesianOfDegree g K) hK
  exact ⟨inferInstance, h2.dp_comp a (b ≫ c) (cp _) (h2.homeo a)
    (h2.dp_comp b c (cp _) (hE b hb) (dp_etale T c))⟩

end ProjectiveSpaceDualityPieces
open ProjectiveSpaceDualityPieces

theorem stBidP {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (T : DerivedTensorData Λ) (_h1 : DualityFormalProperties T) (h2 : DualityFunctoriality T) (hCD : ConstructibleComplexCalculus Λ)
    (hG : StGeo) (hE : StProEt T) (hO : BidualityRestrictsToOpen T) (h5 : StGlob5 T) (hF : StFin Λ l) : BidualityProjectiveSpace T l := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro κ _ _ hl ω hω
  obtain ⟨n, w, hw⟩ := id hω
  have hg := good_projectiveSpace (Λ := Λ) (k := k) hl N
  obtain ⟨t₀, ht₀, -⟩ := poincare (Λ := Λ) hl N
  obtain ⟨t, ht⟩ := perf_shift (e := 2 * N - n) hw (ht₀ _ hg) (by omega)
  obtain ⟨ι, hι, κ', _, _, _, A', W, V, f', t', a, b, c, hN, hP, hcov⟩ := (hG κ N).2
  have exists_opens_agree_mem : ∀ i, QuasiCompact (a i ≫ b i ≫ c i) ∧ T.PullbackPreservesDuals (a i ≫ b i ≫ c i) := fun i => by
    obtain ⟨-, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hP i
    exact dp_piece h2 hCD hE (a i) (b i) (c i) h₅
  refine h5 (finite_of_coef l k) (X := PP κ N) (ω := ω)
    { κ := κ, f := ProjSpace.π κ N, qs := quasiSeparated_pp κ N, lft := inferInstance, bdd := bdd_of_shiftedUnit hw,
      e := 2 * N - n, t := t, perf := ht, d := 2 * N, cd := fun F m hm => hg.cd hl F m hm,
      fin := fun K hK m => hF κ hl _ (isProj_projectiveSpace κ N) K hK m, ι := ι, fι := hι, P := A',
      g := fun i => a i ≫ b i ≫ c i, qc := fun i => (exists_opens_agree_mem i).1, dp := fun i => (exists_opens_agree_mem i).2,
      auxiliaryComponent₄ := fun i => ?_, cov := hcov }
  obtain ⟨j, hj, -⟩ := (hG κ' (N - 1)).1 (f' i) (t' i) (hP i).1
  have hlt : N - 1 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact ((hN h).false i).elim
    · omega
  have hl' : (l : κ') ≠ 0 := by
    rw [← map_natCast (algebraMap κ κ')]
    exact (map_ne_zero_iff _ (algebraMap κ κ').injective).2 hl
  obtain ⟨ω₁, hS, hB, x, hx⟩ := exists_shiftedUnit_extension j (shiftedUnit_pullback (a i ≫ b i ≫ c i) hω)
  have := quasiSeparated_pp κ' (N - 1)
  have := isNoetherian_projectiveSpace κ' (N - 1)
  exact hO j x hx hB (ih (N - 1) hlt κ' hl' ω₁ hS)

theorem exists_dualizingObject_of_isProj {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (h3 : DescendedPairingCalculus T) (hCD : ConstructibleComplexCalculus Λ)
    (hU : StUp Λ) (hPF : StPushFin Λ) (hP : BidualityProjectiveSpace T l) (κ : Type) [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)
    {X : SmallScheme₂} (f : X ⟶ Sp κ) (hf : IsProj f) : Nonempty (DualizingObject T X) := by
  obtain ⟨M, ν, hν, -⟩ := hf
  have := hν
  have := quasiSeparated_pp κ M
  have := isNoetherian_projectiveSpace κ M
  have hg := good_projectiveSpace (Λ := Λ) (k := k) hl M
  obtain ⟨ω, w, hw⟩ := exists_shift (Λ := Λ) (PP κ M) (2 * M)
  obtain ⟨t₀, ht₀, -⟩ := poincare (Λ := Λ) hl M
  obtain ⟨t, ht⟩ := perf_shift (e := 0) hw (ht₀ _ hg) (by simp)
  obtain ⟨ω', P, φ, τ, hUp, hB'⟩ := hU ν ω (bdd_of_shiftedUnit hw)
  have hbid : T.Bid ω' := by
    intro E B π hπ hB
    obtain ⟨E₁, e, he, -, -⟩ := exists_push_integral ν E
    obtain ⟨B₁, b, hb, -, -⟩ := exists_push_integral ν B
    obtain ⟨π₁, hd⟩ := h3.dn_ex φ τ π e b hUp.1
    have d1 := (h3.dn_dual φ τ π π₁ e b hUp hB' he hb hd).1 hπ
    obtain ⟨c2, d2⟩ := hP M κ hl ω ⟨_, w, hw⟩ π₁ d1 (((hPF ν).2 b hb).1 hB)
    exact ⟨((hPF ν).2 e he).2 c2, (h3.dn_dual φ τ _ _ b e hUp hB' hb he (h3.dn_flip φ τ π π₁ e b hd)).2 d2⟩
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace ν
  obtain ⟨t', ht'⟩ := perf_up hUp ht
  exact ⟨⟨ω', t', ht', (hbid (T.un ω') (h1.isDualUnitMap ω') (hCD.done X)).1, hbid⟩⟩

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable {Λ : Type} [Field Λ] {l : ℕ} (k : ℕ) [hk : Coef Λ l k]
include hk
theorem stBidP_of (T : DerivedTensorData Λ) (hCD : ConstructibleComplexCalculus Λ) (hB : StBasic Λ) (hC : StCover Λ) (hS : ClosedPointSupportedSheaves Λ) (hN : ConstructibleIffNoetherian Λ)
    (hN' : NoetherianObjectLocal Λ) (hL : StLimHom Λ) (hF : StFin Λ l) : BidualityProjectiveSpace T l :=
  stBidP T (fm1 T) (fm2 T (fm1 T)) hCD stGeo (stProEt T (fm1 T) hL) (stBidOpen T (fm1 T) (fm2 T (fm1 T)) hCD)
    (stGlob5 T (fm1 T) hCD hS (stGlob4 T (fm1 T) hCD hB hC hS hN hN')) hF
theorem stDual_of (hCD : ConstructibleComplexCalculus Λ) (hB : StBasic Λ) (hC : StCover Λ) (hS : ClosedPointSupportedSheaves Λ) (hN : ConstructibleIffNoetherian Λ)
    (hN' : NoetherianObjectLocal Λ) (hL : StLimHom Λ) (hF : StFin Λ l) (hPF : StPushFin Λ) : StDual Λ l := by
  intro T κ _ _ hl X f hf
  exact exists_dualizingObject_of_isProj T (fm1 T) (fm3 T (fm1 T)) hCD (stUp Λ) hPF (stBidP_of k T hCD hB hC hS hN hN' hL hF) κ hl f hf
theorem openPushforwardConstructible_of_finiteness (hT : TensorDataExists Λ) (hCD : ConstructibleComplexCalculus Λ) (hB : StBasic Λ) (hC : StCover Λ) (hS : ClosedPointSupportedSheaves Λ) (hN : ConstructibleIffNoetherian Λ)
    (hN' : NoetherianObjectLocal Λ) (hL : StLimHom Λ) (hF : StFin Λ l) (hPF : StPushFin Λ) : OpenPushforwardConstructible Λ l := by
  obtain ⟨T⟩ := hT
  exact openPushforwardConstructible_of_biduality T (fm1 T) (fm2 T (fm1 T)) hCD hPF stGeo (stBidOpen T (fm1 T) (fm2 T (fm1 T)) hCD)
    (stBidP_of k T hCD hB hC hS hN hN' hL hF)
theorem weakLefschetzOfVanishing_of_finiteness (hT : TensorDataExists Λ) (hCD : ConstructibleComplexCalculus Λ) (hB : StBasic Λ) (hC : StCover Λ) (hS : ClosedPointSupportedSheaves Λ) (hN : ConstructibleIffNoetherian Λ)
    (hN' : NoetherianObjectLocal Λ) (hL : StLimHom Λ) (hF : StFin Λ l) (hPF : StPushFin Λ) : ProjectivePairStatement Λ l := by
  obtain ⟨T⟩ := hT
  exact v4_core T (fm1 T) (fm2 T (fm1 T)) (stBidOpen T (fm1 T) (fm2 T (fm1 T)) hCD) hCD
    (stDual_of k hCD hB hC hS hN hN' hL hF hPF) (stPure Λ l k)
end EtaleDuality
end
end
