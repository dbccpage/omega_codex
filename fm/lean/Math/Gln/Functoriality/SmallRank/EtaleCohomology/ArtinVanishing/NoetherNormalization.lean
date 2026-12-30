import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Defs
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}

theorem subsingleton_cohomology_of_push_finite {X Y : SmallScheme₂} (π : X ⟶ Y) [IsFinite π] (F : Sh Λ X) (n : ℤ)
    (h : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((push Λ π).obj F)) n)) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) :=
  ((DerivedArrowOver.counit_isPush (f := π) F).acyc n n (by omega)).2.subsingleton

theorem le_trdeg_of_mv {κ Ω : Type} [Field κ] [CommRing Ω] [IsDomain Ω] [Algebra κ Ω] {s : ℕ}
    (g : MvPolynomial (Fin s) κ →ₐ[κ] Ω) (hg : Function.Injective g) : (s : Cardinal) ≤ Algebra.trdeg κ Ω := by
  have := trdeg_le_of_injective g hg
  rwa [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] at this

theorem exists_noether {κ : Type} [Field κ] {X : SmallScheme₂} [IsAffine X] (f : X ⟶ Sp κ) [LocallyOfFiniteType f]
    {d : ℕ} (hT : TranscendenceDegreeLEOn f Set.univ d) : ∃ s ≤ d, ∃ π : X ⟶ Sp (MvPolynomial (Fin s) κ), IsFinite π := by
  set A := Γ(X, ⊤)
  let e : X ≅ Spec A := X.isoSpec
  let φ : CommRingCat.of κ ⟶ A := Spec.preimage (e.inv ≫ f)
  have hφ : Spec.map φ = e.inv ≫ f := Spec.map_preimage _
  let _ : Algebra κ A := φ.hom.toAlgebra
  have hft : Algebra.FiniteType κ A := by
    have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  rcases subsingleton_or_nontrivial A with hA | hA
  · let g : MvPolynomial (Fin 0) κ →+* A := (MvPolynomial.aeval (R := κ) (Fin.elim0 : Fin 0 → A)).toRingHom
    refine ⟨0, Nat.zero_le _, e.hom ≫ Spec.map (CommRingCat.ofHom g), ?_⟩
    have : IsFinite (Spec.map (CommRingCat.ofHom g)) := by
      rw [IsFinite.SpecMap_iff]
      let _ := g.toAlgebra
      exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩
    infer_instance
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg κ A
  refine ⟨s, ?_, e.hom ≫ Spec.map (CommRingCat.ofHom g.toRingHom), ?_⟩
  swap
  · have : IsFinite (Spec.map (CommRingCat.ofHom g.toRingHom)) := by
      rw [IsFinite.SpecMap_iff]; exact hfin
    infer_instance
  let _ : Algebra (MvPolynomial (Fin s) κ) A := g.toRingHom.toAlgebra
  have hint : Algebra.IsIntegral (MvPolynomial (Fin s) κ) A := ⟨fun a => hfin.to_isIntegral a⟩
  obtain ⟨Q, -, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := A) ⊥ ⊥ (by
    intro x hx
    simp only [Ideal.mem_comap, Ideal.mem_bot] at hx ⊢
    exact hinj (hx.trans (map_zero g).symm))
  let Ω := Q.ResidueField
  let alg : Algebra κ Ω := ((algebraMap A Ω).comp φ.hom).toAlgebra
  let x0 : Sp Ω ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A Ω))
  have hx0 : IsPreimmersion x0 := by
    let p : Spec A := ⟨Q, hQ⟩
    have H : Spec.map (Scheme.Spec.residueFieldIso A p).inv ≫ x0 = (Spec A).fromSpecResidueField p :=
      Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField A p
    have : x0 = inv (Spec.map (Scheme.Spec.residueFieldIso A p).inv) ≫ (Spec A).fromSpecResidueField p := by
      rw [← H, IsIso.inv_hom_id_assoc]
    rw [this]; infer_instance
  have h1 : (x0 ≫ e.inv) ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) := by
    rw [Category.assoc, ← hφ, ← Spec.map_comp]; rfl
  have htd := @hT Ω _ alg (x0 ≫ e.inv) h1 inferInstance trivial
  let g' : MvPolynomial (Fin s) κ →ₐ[κ] Ω :=
    { toRingHom := (algebraMap A Ω).comp g.toRingHom
      commutes' := fun c => by
        show algebraMap A Ω (g (MvPolynomial.C c)) = algebraMap A Ω (φ.hom c)
        rw [← MvPolynomial.algebraMap_eq, g.commutes]; rfl }
  have hg' : Function.Injective g' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : g a ∈ Q := by
      rw [← Ideal.ker_algebraMap_residueField Q]; exact ha
    have : a ∈ Q.comap (algebraMap (MvPolynomial (Fin s) κ) A) := this
    rw [hQc] at this
    simpa using this
  have := (le_trdeg_of_mv g' hg').trans htd
  exact_mod_cast this

theorem AV.of_aff [Coef Λ l k] {d : ℕ} (h : ∀ e ≤ d, ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
    ∀ (A : SmallScheme₂) (a : A ⟶ Sp κ) (t : Fin e → Γ(A, ⊤)), IsAff a t → ∀ (F : Sh Λ A) (n : ℤ), (e : ℤ) < n →
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ A).obj F) n)) : AV Λ d := by
  intro κ _ _ hl X _ f _ hT F n hn
  obtain ⟨s, hs, π, hπ⟩ := exists_noether f hT
  exact subsingleton_cohomology_of_push_finite π F n (h s hs κ hl _ _ _ (isAff_spec κ (Fin s)) _ n (by omega))

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}

theorem subsingleton_cohomology_of_isSepClosed {Ω : Type} [Field Ω] [IsSepClosed Ω] (F : Sh Λ (Sp Ω)) (n : ℤ) (hn : 0 < n) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) :=
  (isLE_iff_hypercohomology ((singleTerm₂ Λ _).obj F) 0).mp inferInstance n hn

theorem IsAff.isIso_zero {S A : SmallScheme₂} {a : A ⟶ S} {t : Fin 0 → Γ(A, ⊤)} (ht : IsAff a t) :
    ∃ b : S ⟶ A, b ≫ a = 𝟙 S ∧ a ≫ b = 𝟙 A := by
  obtain ⟨b, ⟨hb, -⟩, -⟩ := ht S (𝟙 _) Fin.elim0
  obtain ⟨c, -, hc⟩ := ht A a Fin.elim0
  refine ⟨b, hb, (hc _ ⟨by rw [Category.assoc, hb, Category.comp_id], fun i => Fin.elim0 i⟩).trans
    (hc _ ⟨Category.id_comp _, fun i => Fin.elim0 i⟩).symm⟩

theorem AV.zero [Coef Λ l k] : AV Λ 0 := AV.of_aff (fun e he κ _ _ _ A a t ht F n hn => by
  obtain rfl : e = 0 := by omega
  obtain ⟨b, hb, hab⟩ := ht.isIso_zero
  have : IsIso b := ⟨⟨a, hb, hab⟩⟩
  have hp : (DerivedArrowOver.cartesianArrow b ((singleTerm₂ Λ A).obj F)).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).mpr (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hK : ((derivedEtalePullback Λ b).obj ((singleTerm₂ Λ A).obj F)).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree b _) 0 0 (by simp)
  have : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ b).obj ((singleTerm₂ Λ A).obj F)) n) :=
    (isLE_iff_hypercohomology _ 0).mp hK n (by simpa using hn)
  exact (hp.acyc n n (by omega)).1.subsingleton)

end EtaleCohomologyTheory
end
end
