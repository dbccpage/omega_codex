import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.ForMathlib.Compatibility.ShortNames
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
def Prim {R : Type} [CommRing R] (n : ℕ) (ζ : R) : Prop := ζ ^ n = 1 ∧ ∀ i, 0 < i → i < n → IsUnit (ζ ^ i - 1)
theorem Prim.map {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ} {ζ : R} (h : Prim n ζ) (φ : R →+* R') :
    Prim n (φ ζ) := ⟨by rw [← map_pow, h.1, map_one], fun i a b => by simpa using (h.2 i a b).map φ⟩
theorem Prim.fn {n : ℕ} {ζ : Γ(Y, ⊤)} (h : Prim n ζ) (g : Y' ⟶ Y) : Prim n (fn g ζ) := h.map g.appTop.hom
def Zer {ι : Type} (t : ι → Γ(Y, ⊤)) : Set Y := {y | ∀ i, y ∉ Y.basicOpen (t i)}
abbrev SectionZeroSet (t : Γ(Y, ⊤)) : Set Y := (Y.basicOpen t : Set Y)ᶜ
def IsRes (T : Set Y) {K P : D Λ Y} (ρ : DerivedArrowOver (𝟙 Y) 0 P K) : Prop :=
  VanOn P Tᶜ ∧ ∀ x : GPt Y, x.pt ∈ T → ((DerivedArrowOver.cartesianArrow x.x P).comp ρ x.x 0).IsCartesianOfDegree
def IsSub (T : Set Y) {K J : D Λ Y} (ι : DerivedArrowOver (𝟙 Y) 0 K J) : Prop :=
  VanOn J T ∧ ∀ x : GPt Y, x.pt ∉ T → ((DerivedArrowOver.cartesianArrow x.x K).comp ι x.x 0).IsCartesianOfDegree
def IsKum (n : ℕ) (π : Y' ⟶ Y) (z : Γ(Y', ⊤)) (u : Γ(Y, ⊤)) : Prop := z ^ n = fn π u ∧
  ∀ (T : SmallScheme₂) (g : T ⟶ Y) (s : Γ(T, ⊤)), s ^ n = fn g u → ∃! a : T ⟶ Y', a ≫ π = g ∧ fn a z = s
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
theorem exists_prim_pow_of_isAlgClosed {κ : Type} [Field κ] [IsAlgClosed κ] {l k : ℕ} (hl : (l : κ) ≠ 0) : ∃ ζ : κ, Prim (l ^ k) ζ := by
  have : NeZero ((l ^ k : ℕ) : κ) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hl⟩
  have hn : l ^ k ≠ 0 := fun h => (this.out) (by rw [h]; simp)
  have : NeZero (l ^ k) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ (l ^ k)
  refine ⟨ζ, hζ.pow_eq_one, fun i h₁ h₂ => ?_⟩
  exact (sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt h₁.ne' h₂)).isUnit
theorem exists_finite_le_trdeg_of_ker_eq (κ R : Type) [Field κ] [CommRing R] [Nontrivial R] [Algebra κ R] [Algebra.FiniteType κ R] :
    ∃ (s : ℕ) (φ : MvPolynomial (Fin s) κ →ₐ[κ] R) (𝔭 : PrimeSpectrum R), φ.toRingHom.Finite ∧
      ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (ψ : R →ₐ[κ] Ω), RingHom.ker ψ.toRingHom = 𝔭.asIdeal →
        (s : Cardinal) ≤ Algebra.trdeg κ Ω := by
  obtain ⟨s, φ, hi, hf⟩ := exists_finite_inj_algHom_of_fg κ R
  let _ : Algebra (MvPolynomial (Fin s) κ) R := φ.toRingHom.toAlgebra
  have hint : Algebra.IsIntegral (MvPolynomial (Fin s) κ) R := by
    have : φ.toRingHom.IsIntegral := hf.to_isIntegral
    exact ⟨this⟩
  have hb : (⊥ : Ideal R).comap (algebraMap (MvPolynomial (Fin s) κ) R) ≤ ⊥ := by
    intro x hx
    have : φ x = 0 := hx
    exact hi (by simpa using this)
  obtain ⟨Q, -, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal (MvPolynomial (Fin s) κ)) ⊥ hb
  refine ⟨s, φ, ⟨Q, hQ⟩, hf, fun Ω _ _ ψ hψ => ?_⟩
  have hinj : Function.Injective (ψ.comp φ) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : φ x ∈ Q := by
      have : φ x ∈ RingHom.ker ψ.toRingHom := hx
      rwa [hψ] at this
    have h2 : x ∈ Q.comap (algebraMap (MvPolynomial (Fin s) κ) R) := h1
    rw [hQc] at h2
    simpa using h2
  have hal : AlgebraicIndependent κ (fun i : Fin s => ψ (φ (MvPolynomial.X i))) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have : MvPolynomial.aeval (fun i : Fin s => ψ (φ (MvPolynomial.X i))) = ψ.comp φ := by
      apply MvPolynomial.algHom_ext; intro i; simp
    rw [this]; exact hinj
  simpa using hal.cardinalMk_le_trdeg
variable {κ : Type} [Field κ]
theorem exists_finite_isPreimmersion_le_trdeg {R : Type} [CommRing R] [Nontrivial R] {Z : SmallScheme₂} (g : Z ⟶ Sp κ) (w : Sp R ⟶ Z)
    [LocallyOfFiniteType (w ≫ g)] :
    ∃ (s : ℕ) (c₀ : Sp R ⟶ Sp (MvPolynomial (Fin s) κ)) (Ω : Type) (_ : Field Ω) (_ : Algebra κ Ω) (x : Sp Ω ⟶ Sp R),
      IsFinite c₀ ∧ c₀ ≫ specMapOfRingHom₂ (algebraMap κ _) = w ≫ g ∧ IsPreimmersion x ∧ x ≫ w ≫ g = specMapOfRingHom₂ (algebraMap κ Ω) ∧
        (s : Cardinal) ≤ Algebra.trdeg κ Ω := by
  obtain ⟨b, hb⟩ : ∃ b : κ →+* R, specMapOfRingHom₂ b = w ≫ g :=
    ⟨(Spec.preimage (w ≫ g)).hom, by simp [specMapOfRingHom₂]⟩
  let _ : Algebra κ R := b.toAlgebra
  have hb' : specMapOfRingHom₂ (algebraMap κ R) = w ≫ g := hb
  have hft : Algebra.FiniteType κ R := by
    have : LocallyOfFiniteType (specMapOfRingHom₂ (algebraMap κ R)) := by rw [hb']; infer_instance
    have h : (CommRingCat.ofHom (algebraMap κ R)).hom.FiniteType := HasRingHomProperty.Spec_iff.mp this
    exact RingHom.finiteType_algebraMap.1 h
  obtain ⟨s, φ, 𝔭, hfin, htr⟩ := exists_finite_le_trdeg_of_ker_eq κ R
  let pt : Sp R := 𝔭
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R →+* (Sp R).residueField pt, specMapOfRingHom₂ ψ = (Sp R).fromSpecResidueField pt :=
    ⟨(Spec.preimage ((Sp R).fromSpecResidueField pt)).hom, by simp [specMapOfRingHom₂]⟩
  let _ : Algebra κ ((Sp R).residueField pt) := (ψ.comp b).toAlgebra
  let ψa : R →ₐ[κ] ((Sp R).residueField pt) := { ψ with commutes' := fun _ => rfl }
  have hker : RingHom.ker ψa.toRingHom = 𝔭.asIdeal := by
    have h1 := (Sp R).fromSpecResidueField_apply pt (IsLocalRing.closedPoint _)
    rw [← hψ] at h1
    have h2 : Ideal.comap ψ (IsLocalRing.maximalIdeal ((Sp R).residueField pt)) = 𝔭.asIdeal :=
      congrArg PrimeSpectrum.asIdeal h1
    rw [← h2, IsLocalRing.maximalIdeal_eq_bot]
    exact RingHom.ker_eq_comap_bot ψ
  refine ⟨s, specMapOfRingHom₂ φ.toRingHom, (Sp R).residueField pt, inferInstance, inferInstance, specMapOfRingHom₂ ψ,
    (IsFinite.SpecMap_iff _).2 hfin, ?_, ?_, ?_, htr _ ψa hker⟩
  · rw [← hb', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact φ.comp_algebraMap
  · rw [hψ]; infer_instance
  · rw [← hb, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y A S : SmallScheme₂}

theorem ind_comp_apply (f : X ⟶ Y) (g : Y ⟶ S) (z : X) : (f ≫ g) z = g (f z) := by simp

theorem ind_fn_comp (f : X ⟶ Y) (g : Y ⟶ S) (r : Γ(S, ⊤)) : fn (f ≫ g) r = fn f (fn g r) := by simp [fn]; rfl

theorem ind_fn_id (r : Γ(S, ⊤)) : fn (𝟙 S) r = r := by simp [fn]

theorem ind_fn_sub (f : X ⟶ Y) (r s : Γ(Y, ⊤)) : fn f (r - s) = fn f r - fn f s := map_sub _ _ _

theorem ind_fn_zero (f : X ⟶ Y) : fn f 0 = 0 := map_zero _

instance locallyQuasiFinite_of_etale₃ (f : X ⟶ Y) [Etale f] : LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h := HasRingHomProperty.appLE @Etale f ‹_› U V e
  letI := (f.appLE U V e).hom.toAlgebra
  have : Algebra.Etale Γ(Y, U) Γ(X, V) := h
  exact (inferInstance : Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

theorem mem_zer_iff {ι : Type} (t : ι → Γ(Y, ⊤)) (y : Y) : y ∈ Zer t ↔ ∀ i, y ∉ Y.basicOpen (t i) := Iff.rfl

theorem zer_fn_eq_preimage {ι : Type} (c : X ⟶ Y) (t : ι → Γ(Y, ⊤)) : Zer (fun i => fn c (t i)) = c ⁻¹' Zer t := by
  ext z
  simp only [mem_zer_iff, Set.mem_preimage]
  refine forall_congr' fun i => not_congr ?_
  rw [← Scheme.preimage_basicOpen_top]
  rfl

theorem ind_isAff_shift {ι : Type} {a : A ⟶ S} {t : ι → Γ(A, ⊤)} (hA : IsAff a t) (s : ι → Γ(S, ⊤)) :
    IsAff a (fun i => t i - fn a (s i)) := by
  intro T g u
  obtain ⟨α, ⟨h₁, h₂⟩, h₃⟩ := hA T g (fun i => u i + fn g (s i))
  refine ⟨α, ⟨h₁, fun i => ?_⟩, fun β ⟨k₁, k₂⟩ => h₃ β ⟨k₁, fun i => ?_⟩⟩
  · beta_reduce
    rw [ind_fn_sub, h₂, ← ind_fn_comp, h₁]; ring
  · have := k₂ i
    beta_reduce at this
    rw [ind_fn_sub, ← ind_fn_comp, k₁] at this
    rw [← this]; ring

theorem zer_eq_range_of_section {ι : Type} {a : A ⟶ S} {t : ι → Γ(A, ⊤)} (hA : IsAff a t) {p : S ⟶ A} (hp : p ≫ a = 𝟙 S)
    (h0 : ∀ i, fn p (t i) = 0) : Zer t = Set.range p := by
  ext z
  constructor
  · intro hz
    set r := A.fromSpecResidueField z
    have hr : ∀ i, fn r (t i) = 0 := fun i => by
      rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen_top]
      refine eq_bot_iff.2 fun w hw => absurd ?_ (hz i)
      have : r w ∈ A.basicOpen (t i) := hw
      rwa [Scheme.fromSpecResidueField_apply] at this
    have hu := (hA _ (r ≫ a) fun _ => 0).unique (y₁ := r) (y₂ := (r ≫ a) ≫ p) ⟨rfl, hr⟩
      ⟨by rw [Category.assoc, hp, Category.comp_id], fun i => by rw [ind_fn_comp, h0]; simp⟩
    refine ⟨(r ≫ a) (IsLocalRing.closedPoint _), ?_⟩
    show ((r ≫ a) ≫ p) _ = z
    rw [← hu]
    exact Scheme.fromSpecResidueField_apply _ _
  · rintro ⟨w, rfl⟩ i hw
    have : w ∈ p ⁻¹ᵁ A.basicOpen (t i) := hw
    rw [Scheme.preimage_basicOpen_top] at this
    change w ∈ S.basicOpen (fn p (t i)) at this
    rw [h0, Scheme.basicOpen_zero] at this
    exact this

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {W X Y Z V : SmallScheme₂}

theorem apply_apply_eq_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : g (f x) = (f ≫ g) x := rfl

theorem gal_pt_eq {Ω : Type} [Field Ω] (a b : Sp Ω) : a = b := Subsingleton.elim a b

theorem isClosedImmersion_of_section_over_field {κ : Type} [Field κ] (q : Z ⟶ Sp κ) [IsSeparated q] (s : Sp κ ⟶ Z) (hs : s ≫ q = 𝟙 _) :
    IsClosedImmersion s := by
  have : IsClosedImmersion (s ≫ q) := by rw [hs]; infer_instance
  exact IsClosedImmersion.of_comp s q

theorem gal_isClosed_range {κ : Type} [Field κ] (q : Z ⟶ Sp κ) [IsSeparated q] (s : Sp κ ⟶ Z)
    (hs : s ≫ q = 𝟙 _) : IsClosed (Set.range s) := by
  have := isClosedImmersion_of_section_over_field q s hs
  exact s.isClosedEmbedding.isClosed_range

theorem gal_factor {κ Ω : Type} [Field κ] [Field Ω] (q : Z ⟶ Sp κ) [IsSeparated q] (s : Sp κ ⟶ Z)
    (hs : s ≫ q = 𝟙 _) (t : Sp Ω ⟶ Z) (ht : t (IsLocalRing.closedPoint Ω) ∈ Set.range s) : (t ≫ q) ≫ s = t := by
  have := isClosedImmersion_of_section_over_field q s hs
  have : Surjective (pullback.snd s t) := ⟨fun y => by
    obtain ⟨z, hz⟩ := ht
    obtain ⟨u, -, hu⟩ := Scheme.Pullback.exists_preimage_pullback (f := s) (g := t) z (IsLocalRing.closedPoint Ω) hz
    exact ⟨u, hu.trans (gal_pt_eq _ _)⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd s t)
  have e : (inv (pullback.snd s t) ≫ pullback.fst s t) ≫ s = t := by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  rw [← e, Category.assoc _ s q, hs, Category.comp_id]

theorem gal_isClosed_sub {T : Type*} [TopologicalSpace T] {F G : Set T} (hF : IsClosed F) (hd : IsDiscrete F)
    (hG : G ⊆ F) : IsClosed G := by
  have := hd.to_subtype
  have h := hF.isClosedEmbedding_subtypeVal.isClosedMap {p : F | p.1 ∈ G} (isClosed_discrete _)
  convert h using 1
  ext p; constructor
  · intro hp; exact ⟨⟨p, hG hp⟩, hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact hq

theorem zer_fn_fin_eq_preimage (c : V ⟶ W) {d : ℕ} (h : Fin d → Γ(W, ⊤)) : Zer (fun i => fn c (h i)) = c ⁻¹' Zer h := by
  ext p; simp only [Zer, Set.mem_setOf_eq, Set.mem_preimage]
  refine forall_congr' fun i => ?_
  rw [← Scheme.preimage_basicOpen_top]
  rfl

theorem gal_geom {κ : Type} [Field κ] (f : Y ⟶ Sp κ) [IsSeparated f] (c : X ⟶ Y) [IsFinite c] [Etale c]
    (x : Sp κ ⟶ X) (hx : x ≫ c ≫ f = 𝟙 _) {VY : SmallScheme₂} (vY : VY ⟶ Y) [IsOpenImmersion vY] (yV : Sp κ ⟶ VY)
    (hyV : yV ≫ vY = x ≫ c) :
    ∃ (V' : SmallScheme₂) (v' : V' ⟶ X) (_ : IsOpenImmersion v') (c' : V' ⟶ VY) (x' : Sp κ ⟶ V'),
      c' ≫ vY = v' ≫ c ∧ x' ≫ v' = x ∧ Etale c' ∧
      ∀ p : V', c' p = yV (IsLocalRing.closedPoint κ) → p = x' (IsLocalRing.closedPoint κ) := by
  set pt := IsLocalRing.closedPoint κ
  set y0 := (x ≫ c) pt
  set x0 := x pt
  have hy0 : IsClosed ({y0} : Set Y) := by
    have := gal_isClosed_range f (x ≫ c) (by rw [Category.assoc]; exact hx)
    convert this using 1; ext p; constructor
    · rintro rfl; exact ⟨_, rfl⟩
    · rintro ⟨q, rfl⟩; rw [gal_pt_eq q pt]; rfl
  have hF : IsClosed (c ⁻¹' {y0}) := hy0.preimage c.continuous
  have hsub : IsClosed (c ⁻¹' {y0} \ {x0}) :=
    gal_isClosed_sub hF (c.isDiscrete_preimage_singleton y0) Set.diff_subset
  let O : X.Opens := ⟨c ⁻¹' Set.range vY ∩ (c ⁻¹' {y0} \ {x0})ᶜ,
    ((IsOpenImmersion.isOpen_range vY).preimage c.continuous).inter hsub.isOpen_compl⟩
  have hxO : x0 ∈ (O : Set X) := ⟨⟨yV pt, congrArg (fun m => m pt) hyV⟩,
    fun h => h.2 rfl⟩
  have hmem : ∀ p : O.toScheme, O.ι p ∈ (O : Set X) := fun p => by
    rw [← Scheme.Opens.range_ι]; exact ⟨p, rfl⟩
  have r1 : Set.range (O.ι ≫ c) ⊆ Set.range vY := by
    rintro _ ⟨p, rfl⟩; rw [Scheme.Hom.comp_apply]; exact (hmem p).1
  have r2 : Set.range x ⊆ Set.range O.ι := by
    rintro _ ⟨q, rfl⟩; rw [Scheme.Opens.range_ι, gal_pt_eq q pt]; exact hxO
  refine ⟨O, O.ι, inferInstance, IsOpenImmersion.lift vY (O.ι ≫ c) r1, IsOpenImmersion.lift O.ι x r2,
    IsOpenImmersion.lift_fac _ _ _, IsOpenImmersion.lift_fac _ _ _, ?_, ?_⟩
  · have : Etale (IsOpenImmersion.lift vY (O.ι ≫ c) r1 ≫ vY) := by
      rw [IsOpenImmersion.lift_fac]; infer_instance
    exact Etale.of_comp _ vY
  · intro p hp
    have h1 : c (O.ι p) = y0 := by
      have e1 := congrArg (fun m => m p) (IsOpenImmersion.lift_fac vY (O.ι ≫ c) r1)
      have e2 := congrArg (fun m => m pt) hyV
      change (O.ι ≫ c) p = (x ≫ c) pt
      rw [← e1]
      change vY (IsOpenImmersion.lift vY (O.ι ≫ c) r1 p) = _
      rw [hp]; exact e2
    have h3 : O.ι p = x0 := by
      by_contra hne; exact (hmem p).2 ⟨h1, hne⟩
    apply O.ι.isOpenEmbedding.injective
    rw [h3]; exact (congrArg (fun m => m pt) (IsOpenImmersion.lift_fac O.ι x r2)).symm

theorem gal_lift {κ : Type} [Field κ] {V' : SmallScheme₂} (f : Y ⟶ Sp κ) [IsSeparated f] (g : V' ⟶ Y)
    [IsSeparated (g ≫ f)] (y : Sp κ ⟶ Y) (hy : y ≫ f = 𝟙 _) (x' : Sp κ ⟶ V') (hx' : x' ≫ g = y)
    (exists_place_above₆ : ∀ p : V', g p = y (IsLocalRing.closedPoint κ) → p = x' (IsLocalRing.closedPoint κ))
    (p : GPt Y) (hp : p.pt ∈ Set.range y) : ∃! q : Sp p.Ω ⟶ V', q ≫ g = p.x := by
  refine ⟨(p.x ≫ f) ≫ x', ?_, fun q hq => ?_⟩
  · show ((p.x ≫ f) ≫ x') ≫ g = p.x
    rw [Category.assoc, hx', gal_factor f y hy p.x hp]
  have hq' : q (IsLocalRing.closedPoint p.Ω) ∈ Set.range x' := by
    refine ⟨IsLocalRing.closedPoint κ, (exists_place_above₆ _ ?_).symm⟩
    obtain ⟨r, hr⟩ := hp
    have e := congrArg (fun m => m (IsLocalRing.closedPoint p.Ω)) hq
    change (q ≫ g) _ = _
    rw [e, gal_pt_eq (IsLocalRing.closedPoint κ) r]
    exact hr.symm
  rw [← gal_factor (g ≫ f) x' (by rw [← Category.assoc, hx', hy]) q hq', ← Category.assoc, hq]

end EtaleCohomologyTheory
end
end
