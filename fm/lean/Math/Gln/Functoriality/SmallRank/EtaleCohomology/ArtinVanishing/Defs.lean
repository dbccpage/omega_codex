import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
def TranscendenceDegreeLEOn {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) (T : Set X) (d : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x →
    x (IsLocalRing.closedPoint Ω) ∈ T → Algebra.trdeg κ Ω ≤ d
def AV (Λ : Type) [CommRing Λ] {l k : ℕ} [Coef Λ l k] (d : ℕ) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ (X : SmallScheme₂) [IsAffine X] (f : X ⟶ Sp κ)
    [LocallyOfFiniteType f], TranscendenceDegreeLEOn f Set.univ d → ∀ (F : Sh Λ X) (n : ℤ), (d : ℤ) < n →
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

section
variable {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ)

theorem TranscendenceDegreeLEOn.mono {T T' : Set X} {e : ℕ} (h : TranscendenceDegreeLEOn f T' e) (hT : T ⊆ T') : TranscendenceDegreeLEOn f T e :=
  fun Ω _ _ x h1 h2 h3 => h Ω x h1 h2 (hT h3)

theorem TranscendenceDegreeLEOn.union {T T' : Set X} {e : ℕ} (h : TranscendenceDegreeLEOn f T e) (h' : TranscendenceDegreeLEOn f T' e) : TranscendenceDegreeLEOn f (T ∪ T') e :=
  fun Ω _ _ x h1 h2 h3 => h3.elim (h Ω x h1 h2) (h' Ω x h1 h2)

theorem TranscendenceDegreeLEOn.empty (e : ℕ) : TranscendenceDegreeLEOn f ∅ e := fun _ _ _ _ _ _ h => h.elim

theorem TranscendenceDegreeLEOn.iUnion {ι : Type} {T : ι → Set X} {e : ℕ} (h : ∀ i, TranscendenceDegreeLEOn f (T i) e) : TranscendenceDegreeLEOn f (⋃ i, T i) e :=
  fun Ω _ _ x h1 h2 h3 => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h3
    exact h i Ω x h1 h2 hi

abbrev resAlg (x : X) : Algebra κ (X.residueField x) :=
  (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra

theorem TranscendenceDegreeLEOn.pt_iff (x : X) (e : ℕ) :
    TranscendenceDegreeLEOn f {x} e ↔ @Algebra.trdeg κ (X.residueField x) _ _ (resAlg f x) ≤ e := by
  let _ := resAlg f x
  constructor
  · intro h
    exact h (X.residueField x) (X.fromSpecResidueField x) (Spec.map_preimage _).symm inferInstance (X.fromSpecResidueField_apply x _)
  · intro h Ω _ _ q hq hp hx
    have hx' : q (IsLocalRing.closedPoint Ω) = x := hx
    subst hx'
    set φ := X.descResidueField (Scheme.stalkClosedPointTo q)
    have hqφ : Spec.map φ ≫ X.fromSpecResidueField _ = q :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X q
    have hpre : IsPreimmersion (Spec.map φ) := by
      rw [← hqφ] at hp; exact IsPreimmersion.of_comp _ (X.fromSpecResidueField _)
    have hsurj : Function.Surjective φ.hom :=
      (RingHom.surjectiveOnStalks_iff_of_isLocalHom).mp ((IsPreimmersion.SpecMap_iff φ).mp hpre).2
    have hcomm : Spec.preimage (X.fromSpecResidueField (q (IsLocalRing.closedPoint Ω)) ≫ f) ≫ φ =
        CommRingCat.ofHom (algebraMap κ Ω) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hqφ, hq]
    let g : X.residueField (q (IsLocalRing.closedPoint Ω)) →ₐ[κ] Ω :=
      { toRingHom := φ.hom
        commutes' := fun c => by
          show φ.hom ((Spec.preimage (X.fromSpecResidueField (q (IsLocalRing.closedPoint Ω)) ≫ f)).hom c) = algebraMap κ Ω c
          rw [← CommRingCat.comp_apply, hcomm]; rfl }
    exact (trdeg_le_of_surjective g hsurj).trans h
end

theorem trdeg_le_of_stalks {κ A Ω : Type} [Field κ] [CommRing A] [Field Ω] [Algebra κ A] [Algebra κ Ω]
    (ψ : A →ₐ[κ] Ω) (hψ : (ψ : A →+* Ω).SurjectiveOnStalks) :
    Algebra.trdeg κ Ω ≤ Algebra.trdeg κ (A ⧸ RingHom.ker (ψ : A →+* Ω)) := by
  set D := A ⧸ RingHom.ker (ψ : A →+* Ω)
  let ψ' : D →+* Ω := RingHom.kerLift (ψ : A →+* Ω)
  have hinj : Function.Injective ψ' := RingHom.kerLift_injective _
  let _ : Algebra D Ω := ψ'.toAlgebra
  have : Nontrivial D := ψ'.domain_nontrivial
  have : IsScalarTower κ D Ω := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap κ Ω c = ψ' (Ideal.Quotient.mk _ (algebraMap κ A c))
    rw [RingHom.kerLift_mk]
    exact (ψ.commutes c).symm
  have : FaithfulSMul κ D := (faithfulSMul_iff_algebraMap_injective κ D).mpr (algebraMap κ D).injective
  have : FaithfulSMul D Ω := (faithfulSMul_iff_algebraMap_injective D Ω).mpr hinj
  have : Algebra.IsAlgebraic D Ω := ⟨fun w => by
    obtain ⟨a, r, c, hc, hr, h⟩ := RingHom.surjectiveOnStalks_iff_forall_ideal.mp hψ ⊥ bot_ne_top w
    simp only [Submodule.mem_bot] at hc hr
    have h' : ψ r * w = ψ a := mul_left_cancel₀ hc (by rw [← mul_assoc]; exact h)
    refine ⟨Polynomial.C (Ideal.Quotient.mk _ r) * Polynomial.X - Polynomial.C (Ideal.Quotient.mk _ a), ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.coeff · 1) h0
      simp at this
      rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at this
      exact hr this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      exact sub_eq_zero.mpr h'⟩
  have := trdeg_add_eq (A := Ω) κ D
  rw [trdeg_eq_zero (R := D) (A := Ω), add_zero] at this
  exact this.symm.le

section aff
variable {κ : Type} [Field κ] {X : SmallScheme₂} [IsAffine X] (f : X ⟶ Sp κ)

theorem TranscendenceDegreeLEOn.spec {x y : X} {e : ℕ} (h : TranscendenceDegreeLEOn f {x} e) (hy : y ∈ closure {x}) : TranscendenceDegreeLEOn f {y} e := by
  intro Ω _ alg q hq hp hqy
  have hqy' : q (IsLocalRing.closedPoint Ω) = y := hqy
  set A := Γ(X, ⊤)
  let E : X ≅ Spec A := X.isoSpec
  let φ : CommRingCat.of κ ⟶ A := Spec.preimage (E.inv ≫ f)
  have hφ : Spec.map φ = E.inv ≫ f := Spec.map_preimage _
  let _ : Algebra κ A := φ.hom.toAlgebra
  let ψ0 : A ⟶ CommRingCat.of Ω := Spec.preimage (q ≫ E.hom)
  have hψ0 : Spec.map ψ0 = q ≫ E.hom := Spec.map_preimage _
  have hcomm : φ ≫ ψ0 = CommRingCat.ofHom (algebraMap κ Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ0, hφ, Category.assoc, E.hom_inv_id_assoc, hq]
  let ψ : A →ₐ[κ] Ω :=
    { toRingHom := ψ0.hom
      commutes' := fun c => by
        show ψ0.hom (φ.hom c) = algebraMap κ Ω c
        rw [← CommRingCat.comp_apply, hcomm]; rfl }
  have hpre : IsPreimmersion (Spec.map ψ0) := by rw [hψ0]; infer_instance
  have hsurj : (ψ : A →+* Ω).SurjectiveOnStalks := ((IsPreimmersion.SpecMap_iff ψ0).mp hpre).2
  let xP : PrimeSpectrum A := E.hom x
  let yP : PrimeSpectrum A := E.hom y
  have hker : RingHom.ker (ψ : A →+* Ω) = yP.asIdeal := by
    have h1 : PrimeSpectrum.comap ψ0.hom (IsLocalRing.closedPoint Ω) = yP := by
      have : (Spec.map ψ0) (IsLocalRing.closedPoint Ω) = E.hom y := by
        rw [hψ0]; exact congrArg (fun z => E.hom z) hqy'
      exact this
    rw [← h1]
    show RingHom.ker ψ0.hom = (IsLocalRing.maximalIdeal Ω).comap ψ0.hom
    rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]
  have hle : xP.asIdeal ≤ yP.asIdeal :=
    (PrimeSpectrum.le_iff_specializes xP yP).mpr ((specializes_iff_mem_closure.mpr hy).map E.hom.continuous)
  set P := xP.asIdeal
  let RF := P.ResidueField
  let alg' : Algebra κ RF := ((algebraMap A RF).comp φ.hom).toAlgebra
  let x0 : Sp RF ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A RF))
  have hx0 : IsPreimmersion x0 := by
    let p : Spec A := xP
    have H : Spec.map (Scheme.Spec.residueFieldIso A p).inv ≫ x0 = (Spec A).fromSpecResidueField p :=
      Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField A p
    have : x0 = inv (Spec.map (Scheme.Spec.residueFieldIso A p).inv) ≫ (Spec A).fromSpecResidueField p := by
      rw [← H, IsIso.inv_hom_id_assoc]
    rw [this]; infer_instance
  have h1 : (x0 ≫ E.inv) ≫ f = specMapOfRingHom₂ (algebraMap κ RF) := by
    rw [Category.assoc, ← hφ, ← Spec.map_comp]; rfl
  have h2 : (x0 ≫ E.inv) (IsLocalRing.closedPoint RF) = x := by
    have : x0 (IsLocalRing.closedPoint RF) = E.hom x := by
      show PrimeSpectrum.comap (algebraMap A RF) (IsLocalRing.closedPoint RF) = xP
      ext1
      show (IsLocalRing.maximalIdeal RF).comap (algebraMap A RF) = P
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
    exact (congrArg (fun z => E.inv z) this).trans (by simp)
  have htd := @h RF _ alg' (x0 ≫ E.inv) h1 inferInstance h2
  let g : A ⧸ P →ₐ[κ] RF :=
    { toRingHom := algebraMap (A ⧸ P) RF
      commutes' := fun c => by
        show algebraMap (A ⧸ P) RF (Ideal.Quotient.mk P (φ.hom c)) = algebraMap A RF (φ.hom c)
        exact (IsScalarTower.algebraMap_apply (↑A) (↑A ⧸ P) RF (φ.hom c)).symm }
  have hg : Function.Injective g := IsFractionRing.injective (A ⧸ P) RF
  calc Algebra.trdeg κ Ω ≤ Algebra.trdeg κ (A ⧸ RingHom.ker (ψ : A →+* Ω)) := trdeg_le_of_stalks ψ hsurj
    _ = Algebra.trdeg κ (A ⧸ yP.asIdeal) := by rw [hker]
    _ ≤ Algebra.trdeg κ (A ⧸ P) :=
        trdeg_le_of_surjective (Ideal.Quotient.factorₐ κ hle) (Ideal.Quotient.factor_surjective hle)
    _ ≤ @Algebra.trdeg κ RF _ _ alg' := trdeg_le_of_injective g hg
    _ ≤ e := htd

end aff

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

def LocSt (Λ : Type) [CommRing Λ] (l : ℕ) (c : ℕ) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ (X₀ : SmallScheme₂) [IsAffine X₀] (f₀ : X₀ ⟶ Sp κ)
    [LocallyOfFiniteType f₀], TranscendenceDegreeLEOn f₀ Set.univ (c + 1) → ∀ (A : Type) [CommRing A] [IsLocalRing A] (s : Sp A ⟶ X₀),
    IsProEt s → ∀ g : Γ(X₀, ⊤), (Scheme.ΓSpecIso (.of A)).hom (fn s g) ∈ IsLocalRing.maximalIdeal A →
    ∀ (W₀ : SmallScheme₂) (ι : W₀ ⟶ X₀) [IsOpenImmersion ι], Set.range ι = (X₀.basicOpen g : Set X₀) →
    ∀ (W : SmallScheme₂) (w : W ⟶ W₀) (v : W ⟶ Sp A), IsPullback w v ι s →
    ∀ (F : Sh Λ W₀) (n : ℤ), (c : ℤ) + 1 < n → Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ w).obj ((singleTerm₂ Λ W₀).obj F)) n)

def ArtinStalkBoundRational (Λ : Type) [CommRing Λ] (l : ℕ) (m : ℕ) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ (Y : SmallScheme₂) (b : Y ⟶ Sp κ) (s : Fin m → Γ(Y, ⊤)), IsAff b s →
    ∀ (B : SmallScheme₂) (q : B ⟶ Y) (t : Γ(B, ⊤)), IsAffineLineOver q t → ∀ (F : Sh Λ B) (L : D Λ Y) (φ : DerivedArrowOver q 0 ((singleTerm₂ Λ B).obj F) L),
    φ.IsPush → ∀ x : Sp κ ⟶ Y, x ≫ b = 𝟙 _ → ((derivedEtalePullback Λ x).obj L).IsLE (max 1 ((m : ℤ) + 1))

end EtaleCohomologyTheory
end
end
