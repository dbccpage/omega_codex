import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.CMPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.CorrespondenceSpecialisation
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.AmbientScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace DerivedPatching.CMPointLiftSpread
theorem clopen_finite (X : Type) [TopologicalSpace X] [NoetherianSpace X] : {U : Set X | IsClopen U}.Finite := by
  have hf : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  have hm : ∀ U : Set X, IsClopen U → ∀ x ∈ U, irreducibleComponent x ⊆ U := fun U hU x hx =>
    (isIrreducible_irreducibleComponent.isPreirreducible.isPreconnected).subset_isClopen hU
      ⟨x, mem_irreducibleComponent, hx⟩
  refine Set.Finite.of_finite_image (f := fun U => {C ∈ irreducibleComponents X | C ⊆ U})
    (hf.finite_subsets.subset ?_) ?_
  · rintro _ ⟨U, -, rfl⟩ C hC
    exact hC.1
  · have key : ∀ U V : Set X, IsClopen U → {C ∈ irreducibleComponents X | C ⊆ U} = {C ∈ irreducibleComponents X | C ⊆ V} →
        U ⊆ V := fun U V hU h x hx => by
      have : irreducibleComponent x ∈ {C ∈ irreducibleComponents X | C ⊆ U} :=
        ⟨irreducibleComponent_mem_irreducibleComponents x, hm U hU x hx⟩
      rw [h] at this
      exact this.2 mem_irreducibleComponent
    exact fun U hU V hV h => (key U V hU h).antisymm (key V U hV h.symm)
theorem specMap_comp_eq₇ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f = specMapOfRingHom₂ (g.comp f) := by
  rw [← Spec.map_comp]; rfl
theorem exists_isPullback_factor_of_comp {P Y X A B C : SmallScheme₂} {a : P ⟶ X} {h : P ⟶ A} {f : X ⟶ C} {u : A ⟶ B} {w : B ⟶ C} {aa : Y ⟶ X}
    {fO : Y ⟶ B} (hZ : IsPullback a h f (u ≫ w)) (hO : IsPullback aa fO f w) :
    ∃ i : P ⟶ Y, i ≫ aa = a ∧ i ≫ fO = h ≫ u ∧ IsPullback i h fO u := by
  have hw : a ≫ f = (h ≫ u) ≫ w := by rw [hZ.w, Category.assoc]
  refine ⟨hO.lift a (h ≫ u) hw, hO.lift_fst _ _ _, hO.lift_snd _ _ _, ?_⟩
  refine IsPullback.of_right (h₁₂ := aa) (h₂₂ := w) (v₁₃ := f) ?_ (hO.lift_snd _ _ _) hO
  rwa [hO.lift_fst]
theorem noeth_of {K : Type} [Field K] {Z : SmallScheme₂} (h : Z ⟶ Sp K) [LocallyOfFiniteType h] [QuasiCompact h] :
    NoetherianSpace Z := by
  have := LocallyOfFiniteType.isLocallyNoetherian h
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace h
  have : IsNoetherian Z := {}
  infer_instance
theorem gen_meet {O K : Type} [CommRing O] [IsDomain O] [Field K] (φ : O →+* K) (hφ : Function.Injective φ) {Y Z : SmallScheme₂}
    (fO : Y ⟶ Sp O) [Flat fO] (q : Z ⟶ Y) (h : Z ⟶ Sp K) (hp : IsPullback q h fO (specMapOfRingHom₂ φ)) (C : Set Y) (hC : IsOpen C)
    (hne : C.Nonempty) : (q ⁻¹' C).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  let η : PrimeSpectrum O := ⟨⊥, Ideal.isPrime_bot⟩
  let y₀ : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : (η : Sp O) ⤳ fO x := (PrimeSpectrum.le_iff_specializes η _).1 bot_le
  obtain ⟨x', hx', hfx⟩ := Flat.generalizingMap fO hη
  have hy : (specMapOfRingHom₂ φ) (y₀ : Sp K) = (η : Sp O) := by
    apply PrimeSpectrum.ext
    exact (RingHom.ker_eq_bot_iff_eq_zero φ).2 (by simpa using (injective_iff_map_eq_zero φ).1 hφ) 
  obtain ⟨p, hp1, -⟩ := Scheme.exists_preimage_of_isPullback hp x' y₀ (hfx.trans hy.symm)
  exact ⟨p, by simpa [Set.mem_preimage, hp1] using hx'.mem_open hC hx⟩
theorem conn_pt {O : Type} [CommRing O] [IsDomain O] {Y : SmallScheme₂} (t : Sp O ⟶ Y) (C : Set Y) (hC : IsClopen C) (a b : Sp O)
    (ha : t a ∈ C) : t b ∈ C := by
  have : PreconnectedSpace (Sp O) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum O))
  have := (hC.preimage t.continuous).eq_univ ⟨a, ha⟩
  exact (Set.ext_iff.1 this b).2 trivial
theorem aff_pt {K : Type} [Field K] {X : SmallScheme₂} (x : Sp K ⟶ X) : ∃ U : X.Opens, IsAffineOpen U ∧ ⊤ ≤ x ⁻¹ᵁ U := by
  obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x (IsLocalRing.closedPoint K)) (U := ⊤) trivial
  refine ⟨W, hW, fun p _ => ?_⟩
  have : p = (IsLocalRing.closedPoint K : Sp K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
  rw [this]; exact hx
end DerivedPatching.CMPointLiftSpread
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace DerivedPatching.CMPointLiftSpread
open MiddleDegreeVanishing.SG (Dat Lev Sh NaiveModuliObject₃)
open MiddleDegreeVanishing.HeckeCorrespondence (CMe CMPointInEveryComponent CMSpread)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
  {s₀ : NumberField.RingOfIntegers k →+* R}
def LiftAt (S : Sh i s₀) (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) (ρ : R →+* 𝒪) : Prop :=
  ∀ ⦃UO Us : SmallScheme₂⦄ (a : UO ⟶ S.X) (fO : UO ⟶ Sp 𝒪), IsPullback a fO S.f (specMapOfRingHom₂ ρ) →
  ∀ (j : Us ⟶ UO) (fs : Us ⟶ Sp (ResidueField 𝒪)), IsPullback j fs fO (specMapOfRingHom₂ (residue 𝒪)) →
  ∀ C : Set Us, IsClopen C → ∃ C' : Set UO, IsClopen C' ∧ j ⁻¹' C' = C
def SpreadAt (S : Sh i s₀) {Z₀ : SmallScheme₂} (h₀ : Z₀ ⟶ Sp (AlgebraicClosure ℚ)) (a₀ : Z₀ ⟶ S.X) (U : Set Z₀) (l : ℕ)
    (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) (ρ : R →+* 𝒪) : Prop :=
  ∃ (j : D.I) (m : ℕ) (z₁ : Sp (AlgebraicClosure ℚ) ⟶ Z₀) (y : Sp 𝒪 ⟶ S.X), 0 < m ∧ ¬ l ∣ m ∧ z₁ ≫ h₀ = 𝟙 _ ∧
    z₁ (closedPoint (AlgebraicClosure ℚ)) ∈ U ∧ y ≫ S.f = specMapOfRingHom₂ ρ ∧ specMapOfRingHom₂ 𝒪.subtype ≫ y = z₁ ≫ a₀ ∧
    ∀ (κ : Type) [Field κ] (ρ₂ : 𝒪 →+* κ) (v : NaiveModuliObject₃ i κ), specMapOfRingHom₂ ρ₂ ≫ y ≫ S.c = S.pt (ρ₂.comp ρ) v →
      CMe D j m ((ρ₂.comp ρ).comp s₀) v.X
theorem sub_eq {𝒪 : ValuationSubring (AlgebraicClosure ℚ)} {A : Type} [CommRing A] {f g : A →+* 𝒪}
    (h : 𝒪.subtype.comp f = 𝒪.subtype.comp g) : f = g :=
  RingHom.ext fun x => Subtype.ext (RingHom.congr_fun h x)
theorem spread_of [Algebra.FiniteType ℤ R] (hT : MiddleDegreeVanishing.AlgebraicValuationRingsAbovePrime) (hS : CMSpread) (S : Sh i s₀)
    (ψ : R →+* AlgebraicClosure ℚ) (hC : CMPointInEveryComponent S ψ) {Z₀ : SmallScheme₂} (h₀ : Z₀ ⟶ Sp (AlgebraicClosure ℚ)) (a₀ : Z₀ ⟶ S.X)
    (hp : IsPullback a₀ h₀ S.f (specMapOfRingHom₂ ψ)) (U : Set Z₀) (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) (ρ : R →+* 𝒪),
      𝒪.subtype.comp ρ = ψ → (l : 𝒪) ∈ maximalIdeal 𝒪 → SpreadAt S h₀ a₀ U l 𝒪 ρ := by
  obtain ⟨z, o, j, m, hz, hzU, hc, hm, hme⟩ := hC Z₀ h₀ a₀ hp U hU hne
  obtain ⟨B, _, _, χ, s, y, hχ, hy, hys, hB⟩ := hS k D i R s₀ S _ ψ (z ≫ a₀) o j m (by simpa using hc) hme
  obtain ⟨bad, hbad⟩ := hT.2 B χ 1 (by simp)
  refine ⟨bad ∪ m.primeFactors, fun l hl hn 𝒪 ρ hρ hl𝒪 => ?_⟩
  obtain ⟨ρB, hρB, -⟩ := hbad l hl (fun h => hn (Finset.mem_union_left _ h)) 𝒪 hl𝒪
  have hs : ρB.comp s = ρ := sub_eq (by rw [hρ, ← RingHom.comp_assoc, hρB, hχ])
  refine ⟨j, m, z, specMapOfRingHom₂ ρB ≫ y, hm, fun h => hn (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hl, h, hm.ne'⟩)),
    hz, hzU, ?_, ?_, fun κ _ ρ₂ v hv => ?_⟩
  · rw [Category.assoc, hys, specMap_comp_eq₇, hs]
  · rw [← Category.assoc, specMap_comp_eq₇, hρB, hy]
  · have e : (ρ₂.comp ρB).comp s = ρ₂.comp ρ := by rw [RingHom.comp_assoc, hs]
    rw [Category.assoc] at hv
    have := hB κ (ρ₂.comp ρB) v (by
      rw [e, show _root_.UnitaryShimuraModels.spm (ρ₂.comp ρB) = specMapOfRingHom₂ ρ₂ ≫ specMapOfRingHom₂ ρB from (specMap_comp_eq₇ _ _).symm, Category.assoc]; exact hv)
    rwa [e] at this
theorem point_of (S : Sh i s₀) (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) [EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪)
    (ψ : R →+* AlgebraicClosure ℚ) (hρ : 𝒪.subtype.comp ρ = ψ) (l : ℕ) (hL : LiftAt S 𝒪 ρ) {Z₀ : SmallScheme₂}
    (h₀ : Z₀ ⟶ Sp (AlgebraicClosure ℚ)) (a₀ : Z₀ ⟶ S.X) (hp : IsPullback a₀ h₀ S.f (specMapOfRingHom₂ ψ))
    (hA : ∀ U : Set Z₀, IsClopen U → U.Nonempty → SpreadAt S h₀ a₀ U l 𝒪 ρ)
    (Z : SmallScheme₂) (h : Z ⟶ Sp (ResidueField 𝒪)) (a : Z ⟶ S.X) (hZ : IsPullback a h S.f (specMapOfRingHom₂ ((residue 𝒪).comp ρ)))
    (U : Set Z) (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ (z : Sp (ResidueField 𝒪) ⟶ Z) (j : D.I) (m : ℕ), z ≫ h = 𝟙 _ ∧ z (closedPoint _) ∈ U ∧ 0 < m ∧ ¬ l ∣ m ∧
      ∀ v : NaiveModuliObject₃ i (ResidueField 𝒪), z ≫ a ≫ S.c = S.pt ((residue 𝒪).comp ρ) v →
        CMe D j m (((residue 𝒪).comp ρ).comp s₀) v.X := by
  have : IsDomain 𝒪 := inferInstance
  have hO := IsPullback.of_hasPullback S.f (specMapOfRingHom₂ ρ)
  have : Flat S.f := S.flat
  have : Flat (pullback.snd S.f (specMapOfRingHom₂ ρ)) := MorphismProperty.of_isPullback hO ‹_›
  have hZ' : IsPullback a h S.f (specMapOfRingHom₂ (residue 𝒪) ≫ specMapOfRingHom₂ ρ) := by rwa [specMap_comp_eq₇]
  obtain ⟨j₁, hja, -, hi⟩ := exists_isPullback_factor_of_comp hZ' hO
  obtain ⟨C', hC', hCU⟩ := hL _ _ hO j₁ h hi U hU
  have hp' : IsPullback a₀ h₀ S.f (specMapOfRingHom₂ 𝒪.subtype ≫ specMapOfRingHom₂ ρ) := by rwa [specMap_comp_eq₇, hρ]
  obtain ⟨q, hqa, hqf, hq⟩ := exists_isPullback_factor_of_comp hp' hO
  obtain ⟨w, hw⟩ := hne
  have hCn : C'.Nonempty := ⟨j₁ w, by rw [← hCU] at hw; exact hw⟩
  obtain ⟨j, m, z₁, y, hm, hl, hz₁, hzU, hy, hsub, hB⟩ := hA (q ⁻¹' C') (hC'.preimage q.continuous)
    (gen_meet 𝒪.subtype Subtype.val_injective _ q h₀ hq C' hC'.isOpen hCn)
  let t : Sp 𝒪 ⟶ _ := hO.lift y (𝟙 _) (by simpa [Category.id_comp] using hy)
  have ht1 : t ≫ pullback.fst _ _ = y := hO.lift_fst _ _ _
  have ht2 : t ≫ pullback.snd _ _ = 𝟙 _ := hO.lift_snd _ _ _
  have e1 : specMapOfRingHom₂ 𝒪.subtype ≫ t = z₁ ≫ q := hO.hom_ext (by
    rw [Category.assoc, ht1, hsub, Category.assoc, hqa]) (by
    rw [Category.assoc, ht2, Category.comp_id, Category.assoc, hqf, ← Category.assoc, hz₁, Category.id_comp])
  have hin : ∀ b, t b ∈ C' := fun b => by
    let p : Sp (AlgebraicClosure ℚ) := closedPoint (AlgebraicClosure ℚ)
    have e2 : t (specMapOfRingHom₂ 𝒪.subtype p) = q (z₁ p) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e1]
    have hzU' : q (z₁ p) ∈ C' := hzU
    exact conn_pt t C' hC' _ b (by rw [e2]; exact hzU')
  let z : Sp (ResidueField 𝒪) ⟶ Z := hi.lift (specMapOfRingHom₂ (residue 𝒪) ≫ t) (𝟙 _) (by
    rw [Category.assoc, ht2, Category.comp_id, Category.id_comp])
  have hz1 : z ≫ j₁ = specMapOfRingHom₂ (residue 𝒪) ≫ t := hi.lift_fst _ _ _
  have hza : z ≫ a = specMapOfRingHom₂ (residue 𝒪) ≫ y := by
    rw [← hja, ← Category.assoc, hz1, Category.assoc, ht1]
  refine ⟨z, j, m, hi.lift_snd _ _ _, ?_, hm, hl, fun v hv => ?_⟩
  · let p : Sp (ResidueField 𝒪) := closedPoint (ResidueField 𝒪)
    have e3 : j₁ (z p) = t (specMapOfRingHom₂ (residue 𝒪) p) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hz1]
    rw [← hCU]
    show j₁ (z p) ∈ C'
    rw [e3]
    exact hin _
  · have := hB _ (residue 𝒪) v (by rw [← Category.assoc, ← hza, Category.assoc]; exact hv)
    exact this
end DerivedPatching.CMPointLiftSpread
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace DerivedPatching.CMPointLiftSpread
open MiddleDegreeVanishing.SG (Dat Lev Sh NaiveModuliObject₃ InfiniteLevelPoint₃ Rel IsImageAtLevel₃)
open MiddleDegreeVanishing.HeckeCorrespondence (CMe CMPointInEveryComponent CMPointsFromHeckeOrbitDensity)
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
  {s₀ : NumberField.RingOfIntegers k →+* R}
theorem quasiProjective_structure_map (S : Sh i s₀) : _root_.UnitaryShimuraModels.IsFiniteOverQuasiProjective S.f := by
  obtain ⟨m, M, h, j, hf, hj, hq, e⟩ := S.qp
  have := S.cl
  exact ⟨m, M, S.c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩
theorem lift_at [IsDedekindDomain R] [Algebra.FiniteType ℤ R] (R' : Type) [CommRing R'] [Algebra R R']
    [IsLocalization.Away (2 : R) R'] (hSt : EtaleDuality.StSc 2) (hCm : UniformisedCompactification.Cmp) (hT : MiddleDegreeVanishing.AlgebraicValuationRingsAbovePrime) (S : Sh i s₀) (ψ : R →+* AlgebraicClosure ℚ) (hψ : Function.Injective ψ) (hs₀ : Function.Injective s₀)
    (hOk : i.Ok s₀) [SmoothOfRelativeDimension D.g S.f] :
    ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ))
      [EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪), 𝒪.subtype.comp ρ = ψ → (l : 𝒪) ∈ maximalIdeal 𝒪 →
      LiftAt S 𝒪 ρ := by
  have e2 : ψ 2 = 2 := map_ofNat ψ 2
  have h2 : (2 : R) ≠ 0 := fun h => two_ne_zero (α := AlgebraicClosure ℚ) (e2.symm.trans (by rw [h, map_zero]))
  have hle : Submonoid.powers (2 : R) ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors h2
  have : IsDomain R' := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (2 : R)) R' hle
  have : IsNoetherianRing R' := IsLocalization.isNoetherianRing (Submonoid.powers (2 : R)) R' inferInstance
  have : Monoid.FG (Submonoid.powers (2 : R)) := inferInstance
  have : Algebra.FiniteType ℤ R' := .trans ‹Algebra.FiniteType ℤ R›
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (2 : R)) R')
  have hu : IsUnit (ψ 2) := by rw [e2]; exact IsUnit.mk0 2 two_ne_zero
  let ψ' : R' →+* AlgebraicClosure ℚ := IsLocalization.Away.lift 2 hu
  have hc : ψ'.comp (algebraMap R R') = ψ := IsLocalization.Away.lift_comp (2 : R) hu
  have hi : Function.Injective ψ' := (IsLocalization.lift_injective_iff _).2 fun x y =>
    ((IsLocalization.injective R' hle).eq_iff).trans hψ.eq_iff.symm
  obtain ⟨S', jM, jX, hp, -, -⟩ := ((MiddleDegreeVanishing.SG.Done.shEx k D i R s₀ hs₀ hOk).2 S).1 R' (Submonoid.powers 2)
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := D.g)
  have : SmoothOfRelativeDimension D.g S'.f :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension D.g) hp ‹_›
  obtain ⟨Xb, fb, jb, hoi, hpr, hjb⟩ := hCm R' _ S'.f (quasiProjective_structure_map S') (_root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj _ (quasiProjective_structure_map S'))
  have : IsOpenImmersion jb := hoi
  have : SmoothOfRelativeDimension D.g (jb ≫ fb) := hjb.symm ▸ ‹SmoothOfRelativeDimension D.g S'.f›
  have h2u : IsUnit (2 : R') := by
    have := IsLocalization.Away.algebraMap_isUnit (S := R') (2 : R)
    rwa [map_ofNat] at this
  obtain ⟨r, hr, hl⟩ := hSt R' (AlgebraicClosure ℚ) ψ' hi (by simpa using h2u)
    ⟨-1, by norm_num, fun j h1 h2 => by
      obtain rfl : j = 1 := by omega
      have : (-1 : R') ^ 1 - 1 = -2 := by norm_num
      rw [this]; exact h2u.neg⟩ fb hpr jb D.g
  obtain ⟨bad, hbad⟩ := hT.2 R' ψ' r (fun h => hr (hi (by simpa using h)))
  refine ⟨bad, fun l hl' hn 𝒪 _ ρ hρ hm UO Us a fO hq j fs hj C hC => ?_⟩
  obtain ⟨ρ', hρ', hun⟩ := hbad l hl' hn 𝒪 hm
  have hcomp : ρ'.comp (algebraMap R R') = ρ := sub_eq (by rw [hρ, ← RingHom.comp_assoc, hρ', hc])
  obtain ⟨a', -, -, hpa⟩ := exists_isPullback_factor_of_comp (u := specMapOfRingHom₂ ρ') (by rwa [specMap_comp_eq₇, hcomp]) hp
  exact hl 𝒪 ρ' hρ' hun a' fO (hjb.symm ▸ hpa) j fs hj C hC
theorem lift_of [IsDedekindDomain R] [Algebra.FiniteType ℤ R] (hSt : EtaleDuality.StSc 2) (hCm : UniformisedCompactification.Cmp) (hT : MiddleDegreeVanishing.AlgebraicValuationRingsAbovePrime)
    (S : Sh i s₀) (ψ : R →+* AlgebraicClosure ℚ) (hψ : Function.Injective ψ) (hs₀ : Function.Injective s₀)
    (hOk : i.Ok s₀) [SmoothOfRelativeDimension D.g S.f] :
    ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ))
      [EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪), 𝒪.subtype.comp ρ = ψ → (l : 𝒪) ∈ maximalIdeal 𝒪 →
      LiftAt S 𝒪 ρ :=
  lift_at (Localization.Away (2 : R)) hSt hCm hT S ψ hψ hs₀ hOk
end
variable {F : Type} [Field F] [NumberField F] [NumberField.IsCMField F]
theorem cmIn_of (hPt : MiddleDegreeVanishing.ExistsCMPoint) (hOrb : MiddleDegreeVanishing.Orb) (hO : CMPointsFromHeckeOrbitDensity) (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F) (i : Lev c.D) {R : Type} [CommRing R]
    [IsDedekindDomain R] {s₀ : NumberField.RingOfIntegers c.k →+* R} (S : Sh i s₀) (s : R →+* ℂ)
    (hs : Function.Injective s) (hs₀ : Function.Injective s₀) (hOk : i.Ok s₀) (hU : UnitaryLift.Unr F) (e : s.comp s₀ = c.sC) :
    CMPointInEveryComponent S s := by
  obtain ⟨p, β, j, m, hm, hb, d, Dβ, hD, hDe⟩ := hPt F c i hU
  have key : ∀ t, s.comp s₀ = t → ∀ p : InfiniteLevelPoint₃ c.D t, CMe c.D j m t p.X → (∀ (S' : Sh i t) (U : Set S'.X), IsClopen U →
      U.Nonempty → ∃ (δ : c.D.G) (p' : InfiniteLevelPoint₃ c.D t) (o : NaiveModuliObject₃ i ℂ) (y : Sp ℂ ⟶ S'.X), Rel δ p p' ∧ IsImageAtLevel₃ i p' o ∧
      y ≫ S'.f = 𝟙 _ ∧ y ≫ S'.c = S'.pt (RingHom.id ℂ) o ∧ y (closedPoint ℂ) ∈ U) → CMPointInEveryComponent S s := by
    intro t e p hp hq
    subst e
    exact hO _ c.D i R s₀ S s p j m hs hs₀ hOk hm hp hq
  refine key c.sC e p ⟨β, d, ?_, ?_⟩ fun S' U h1 h2 => hOrb F c i S' p U hU h1 h2
  · rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]; exact hb
  · rw [hDe] at hD; exact hD
theorem disc_ne {k : Type} [Field k] [NumberField k] (D : Dat k) : D.t₀ ^ 2 - 4 * D.m₀ ≠ 0 := fun h0 => by
  obtain ⟨w, hw⟩ := D.odd
  have : 4 * (w * w + w - D.m₀) + 1 = 0 := by rw [← h0, hw]; ring
  omega
end DerivedPatching.CMPointLiftSpread
open DerivedPatching.CMPointLiftSpread in
theorem MiddleDegreeVanishing.HeckeCorrespondence.ordAll_of (hPt : MiddleDegreeVanishing.ExistsCMPoint) (hOrb : MiddleDegreeVanishing.Orb) (hLoc : MiddleDegreeVanishing.LocEnd) (hO : MiddleDegreeVanishing.HeckeCorrespondence.CMPointsFromHeckeOrbitDensity) (hD : MiddleDegreeVanishing.HeckeCorrespondence.CMDown)
    (hS : MiddleDegreeVanishing.HeckeCorrespondence.CMSpread) (hOrd : MiddleDegreeVanishing.HeckeCorrespondence.CMPointOrdinaryAtSplitPrimes₂) (hSt : EtaleDuality.StSc 2) (hCm : UniformisedCompactification.Cmp) (hT : MiddleDegreeVanishing.AlgebraicValuationRingsAbovePrime) : MiddleDegreeVanishing.OrdAll := by
  intro F _ _ _ c i R _ _ _ ψ σ s₀ S _ _ hUnr hψ hs hOk
  have hs₀ : Function.Injective s₀ := by
    have h : Function.Injective ((σ.comp ψ).comp s₀) := hs ▸ c.sC_inj
    exact Function.Injective.of_comp (f := ⇑(σ.comp ψ)) (by simpa using h)
  have hC : MiddleDegreeVanishing.HeckeCorrespondence.CMPointInEveryComponent S ψ := hD c.k c.D i R s₀ S _ ℂ ψ σ
    (cmIn_of hPt hOrb hO c i S _ (σ.injective.comp hψ) hs₀ hOk hUnr hs)
  obtain ⟨bad₁, hb₁⟩ := lift_of hSt hCm hT S ψ hψ hs₀ hOk
  obtain ⟨bad₂, hb₂⟩ := hLoc F c hUnr
  obtain ⟨Z₀, a₀, h₀, hp₀⟩ : ∃ (Z₀ : SmallScheme₂) (a₀ : Z₀ ⟶ S.X) (h₀ : Z₀ ⟶ Sp (AlgebraicClosure ℚ)),
    IsPullback a₀ h₀ S.f (specMapOfRingHom₂ ψ) := ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have : QuasiCompact S.f := _root_.UnitaryShimuraModels.ShimuraModelExistence.of_qproj _ (quasiProjective_structure_map S)
  have : LocallyOfFiniteType S.f := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj _ (quasiProjective_structure_map S)
  have : QuasiCompact h₀ := MorphismProperty.of_isPullback hp₀ ‹_›
  have : LocallyOfFiniteType h₀ := MorphismProperty.of_isPullback hp₀ ‹_›
  have := noeth_of h₀
  have hfin := clopen_finite Z₀
  have hsp := fun (U : Set Z₀) (hU : IsClopen U ∧ U.Nonempty) =>
    spread_of hT hS S ψ hC _ _ hp₀ U hU.1 hU.2
  choose! bU hbU using hsp
  refine ⟨bad₁ ∪ bad₂ ∪ (c.D.t₀ ^ 2 - 4 * c.D.m₀).natAbs.primeFactors ∪ hfin.toFinset.biUnion bU,
    fun l hl hn hsplit 𝒪 _ ρ hρ hm Z h a hZ U hU hne => ?_⟩
  simp only [Finset.mem_union, not_or] at hn
  obtain ⟨⟨⟨hn₁, hn₂⟩, hn₃⟩, hn₄⟩ := hn
  obtain ⟨z, j, m, hz, hzU, hm0, hlm, hcm⟩ := point_of S 𝒪 ρ ψ hρ l (hb₁ l hl hn₁ 𝒪 ρ hρ hm) _ _ hp₀
    (fun U' h1 h2 => hbU U' ⟨h1, h2⟩ l hl (fun hb => hn₄ (Finset.mem_biUnion.2 ⟨U', by simpa using h1, hb⟩)) 𝒪 ρ hρ hm)
    Z h a hZ U hU hne
  have hov : (z ≫ a ≫ S.c) ≫ S.π = specMapOfRingHom₂ ((residue 𝒪).comp ρ) := by
    have := hZ.w
    simp only [MiddleDegreeVanishing.SG.Sh.f] at this
    rw [Category.assoc, Category.assoc, this, ← Category.assoc, hz, Category.id_comp]
  obtain ⟨v, hv⟩ := S.pt_surj _ _ hov
  refine ⟨z, v, hz, hzU, hv.symm, ?_⟩
  obtain ⟨W, hW, hWt⟩ := aff_pt (z ≫ a)
  have hK := (((MiddleDegreeVanishing.SG.Done.shEx _ c.D i R s₀ hs₀ hOk).2 S).2 _ _ v (z ≫ a) W hW hWt (by simpa using hv.symm)).1
  have h0 : (l : ResidueField 𝒪) ∈ maximalIdeal (ResidueField 𝒪) := by
    have : (l : ResidueField 𝒪) = 0 := by simpa using (residue_eq_zero_iff _).2 hm
    rw [this]; exact Ideal.zero_mem _
  obtain ⟨L, u, hLl, hOv, -⟩ := hb₂ l hl hn₂ hsplit (ResidueField 𝒪) (((residue 𝒪).comp ρ).comp s₀) h0
  have : IsAlgClosed (ResidueField 𝒪) := EtaleCohomologyTheory.Trait.cl' (O := 𝒪) (K := AlgebraicClosure ℚ)
  have := hOrd F c L (ResidueField 𝒪) _ ⟨v.X, v.ι⟩ j m hOv (hOk.2.2.map ((residue 𝒪).comp ρ)) hK hm0
    (hLl ▸ hlm) (hLl ▸ fun hd => hn₃ (Nat.mem_primeFactors.2 ⟨hl, Int.natCast_dvd.1 hd,
      Int.natAbs_ne_zero.2 (disc_ne c.D)⟩)) (hcm v hv.symm)
  rw [hLl] at this
  exact this
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace MiddleDegreeVanishing
open NumberFieldLocalDvr CorrespondenceComplexBaseChange
theorem packOf : PackOf := by
  intro hU hL hCU hV4 hSh hCL hCJP hCJE hObj hClo hOrd hTr hCmp hSI F _ _ _ hIQ hUnr
  obtain ⟨c, g, e𝒢, eΓ, hι, hε, hK⟩ := hU F hIQ hUnr
  refine ⟨g, fun p _ => ?_⟩
  obtain ⟨sQ, σ, hσ⟩ := exists_sQ c.sC c.sC_inj
  obtain ⟨t, ht, m, hm, hall⟩ := hV4 F hUnr c sQ σ hσ p Fact.out
  refine ⟨10 * m, by omega, fun n hn0 hmn => ?_⟩
  have hn : 10 ≤ n := by obtain ⟨q, rfl⟩ := hmn; rcases q with _ | q <;> simp_all; nlinarith
  obtain ⟨R, _, _, ψ, s₀, S, hψ, hs₀, hft, hok, hsm, ⟨Sx, jM, jS, hpb, hjc, hpt⟩, r, hr, hV⟩ :=
    hall n hn (dvd_trans (dvd_mul_left m 10) hmn)
  have hσ' : (σ.comp ψ).comp s₀ = c.sC := by rw [RingHom.comp_assoc, hs₀, hσ]
  obtain ⟨hKn, hUS⟩ := hK n t hn ht
  have hg : c.D.g = 2 * Module.finrank ℚ F := g_eq c
  revert Sx
  rw [hσ']
  intro Sx jM jS hpb hjc hpt
  obtain ⟨V, e, eD, hVf, hγ, hP⟩ := hUS Sx
  obtain ⟨Xb, fb, jX, hjX, hXb, hjf⟩ := hCmp R S.X S.f (DerivedPatching.CMPointLiftSpread.quasiProjective_structure_map S) (UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (DerivedPatching.CMPointLiftSpread.quasiProjective_structure_map S)).1
  haveI := hjX
  haveI : SmoothOfRelativeDimension (2 * Module.finrank ℚ F) (jX ≫ fb) := hjf ▸ hsm
  haveI hsm' : SmoothOfRelativeDimension c.D.g S.f := hg ▸ hsm
  obtain ⟨hSt, hIn⟩ := hSI p
  obtain ⟨r', hr', hSt'⟩ := hSt R (AlgebraicClosure ℚ) ψ hψ (by exact_mod_cast (Fact.out : p.Prime).ne_zero) fb hXb jX (2 * Module.finrank ℚ F)
  obtain ⟨bad₁, hLoc⟩ := hL F c hUnr
  obtain ⟨bad₂, hOrd'⟩ := hOrd F c _ R ψ σ s₀ S hIQ hUnr hψ hσ' hok
  obtain ⟨bad₃, hρ⟩ := hTr.2 R ψ (r * r') (by rw [map_mul]; exact mul_ne_zero (fun h => hr (hψ (h.trans (map_zero ψ).symm))) (fun h => hr' (hψ (h.trans (map_zero ψ).symm))))
  refine ⟨V, bad₁ ∪ bad₂ ∪ bad₃ ∪ n.primeFactors ∪ t.primeFactors, fun ℓ hℓ hbad hsplit ι _ w j hrep hj => ?_⟩
  simp only [Finset.mem_union, not_or, Nat.mem_primeFactors, not_and] at hbad
  obtain ⟨⟨⟨⟨hb₁, hb₂⟩, hb₃⟩, hbn⟩, hbt⟩ := hbad
  obtain ⟨𝒪, _, hℓ𝒪⟩ := hTr.1 ℓ hℓ
  obtain ⟨ρ, hρψ, hρu⟩ := hρ ℓ hℓ hb₃ 𝒪 hℓ𝒪
  have hn' : ¬ ℓ ∣ n := fun h => hbn hℓ h (by omega)
  have ht' : ¬ ℓ ∣ t := fun h => hbt hℓ h (by omega)
  have hOrdℓ := hOrd' ℓ hℓ hb₂ hsplit 𝒪 ρ hρψ hℓ𝒪
  have hLocℓ := hLoc ℓ hℓ hb₁ hsplit
  have hs₀inj : Function.Injective s₀ := fun x y h => c.sC_inj (by rw [← hσ']; simp [h])
  rw [← hg]
  obtain ⟨O₀, _, _, _, _, _, M₀, _, r₀, hloc, hr₀inj, hr₀ρ, halgInj, hnf, halg, hℓO₀⟩ := locDVR R ψ hψ 𝒪 ρ hρψ ℓ hℓ hℓ𝒪
  let lev := principalLevelOfType₂ c.D n t (by omega) ht
  let s₀' := (algebraMap R O₀).comp s₀
  have inj' : Function.Injective s₀' := halgInj.comp hs₀inj
  have ok' : lev.Ok s₀' := by
    have h1 : IsUnit (n : R) := hok.1
    have h2 : IsUnit (t : R) := hok.2.1
    have h1' : IsUnit (n : O₀) := by simpa using h1.map (algebraMap R O₀)
    have h2' : IsUnit (t : O₀) := by simpa using h2.map (algebraMap R O₀)
    exact ⟨h1', h2', hok.2.2.map (algebraMap R O₀)⟩
  obtain ⟨L, u, hLl, hov, hu1, hu2, huinj, hW⟩ := hLocℓ O₀ s₀' hℓO₀
  obtain ⟨S₀, jM₀, j₀, hpb₀, hjc₀, hpt₀⟩ := ((hSh c.k c.D lev R s₀ hs₀inj hok).2 S).1 O₀ M₀
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.D.g)
  haveI : SmoothOfRelativeDimension c.D.g S₀.f :=
    MorphismProperty.of_isPullback (P := fun {_ _} f => SmoothOfRelativeDimension c.D.g f) hpb₀ hsm'
  obtain ⟨Xb₀, fb₀, jX₀, hjX₀, hXb₀, hjf₀⟩ := hCmp O₀ S₀.X S₀.f (DerivedPatching.CMPointLiftSpread.quasiProjective_structure_map S₀) (UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (DerivedPatching.CMPointLiftSpread.quasiProjective_structure_map S₀)).1
  haveI := hjX₀
  have hℓ1 : ¬ L.l ∣ 1 := by rw [hLl]; exact hℓ.not_dvd_one
  let cx : HeckeCorrespondence.Cx := ⟨c.k, c.D, lev, L, O₀, s₀', inj', ok', hov, hLl ▸ hn', hLl ▸ ht', hℓ1, S₀, Xb₀, fb₀, hXb₀, jX₀, hjf₀⟩
  obtain ⟨A, aA, hsqA⟩ := HeckeCorrespondence.ambEx cx (AlgebraicClosure ℚ) 𝒪 r₀ hr₀inj halg inferInstance hnf
  haveI := hloc
  have lws : ∀ j, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (v : AutomorphyLiftingStatement.Pl E), Nonempty (SG.LocalDataAtPlace₂ c.D L j v) :=
    fun j => let ⟨W, _⟩ := hW j; ⟨F, _, _, u j, ⟨W⟩⟩
  let cy : HeckeCorrespondence.Cy := ⟨cx, AlgebraicClosure ℚ, 𝒪, r₀, hr₀inj, halg, inferInstance, hnf, lws, A, aA, hsqA⟩
  have hidx : ∀ v, ∃ j, u j = w v := fun v =>
    cover_places c hℓ u huinj (fun j => (hu1 j).1) (w v) ((hrep.1 v).1)
  choose a ha using hidx
  have hcov : ∀ j : c.D.I, ∃ v, j = a v ∨ j = L.c (a v) := by
    intro j
    obtain ⟨v, hv, -⟩ := hrep.2 (u j) (hu1 j).1
    refine ⟨v, hv.imp (fun h => huinj (h.trans (ha v).symm)) (fun h => huinj ?_)⟩
    rw [h, ← ha v, hu2]
  have hlw : ∀ v, ∃ W : SG.LocalDataAtPlace₂ c.D L (a v) (w v), ∀ (jl : GL (Fin 4) (AdelicSymplecticBasics.Fv F (w v)) →* ArithmeticGroupCohomology.UUa F),
      ArithmeticGroupCohomology.IsUnitaryLocalEmbedding (w v) jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1 := by
    intro v
    obtain ⟨W, hW1, -⟩ := hW (a v)
    have key : ∀ y (_ : u (a v) = y), ∃ W : SG.LocalDataAtPlace₂ c.D L (a v) y, ∀ (jl : GL (Fin 4) (AdelicSymplecticBasics.Fv F y) →* ArithmeticGroupCohomology.UUa F),
        ArithmeticGroupCohomology.IsUnitaryLocalEmbedding y jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1 := by
      rintro _ rfl; exact ⟨W, hW1⟩
    exact key _ (ha v)
  choose lw hlw using hlw
  have hpbO₀ : IsPullback (aA ≫ j₀) A.f S.f (specMapOfRingHom₂ ρ) := by
    have := hsqA.paste_horiz hpb₀
    rwa [specMap_comp_specMap₁₃, hr₀ρ] at this
  have hpbZ : IsPullback (A.i ≫ aA ≫ j₀) A.fs S.f (specMapOfRingHom₂ ((residue 𝒪).comp ρ)) := by
    have := A.sqs.paste_horiz hpbO₀
    rwa [specMap_comp_specMap₁₃] at this
  have exists_place_above₆ : ∀ x : A.Pts, (x.1 ≫ A.i ≫ aA) ≫ S₀.f = specMapOfRingHom₂ cy.sκ := fun x => by
    rw [Category.assoc, Category.assoc, hsqA.w, reassoc_of% A.sqs.w, reassoc_of% x.2, specMap_comp_specMap₁₃]
  have hk : cy.sκ.comp (algebraMap R O₀) = (residue 𝒪).comp ρ := by rw [← hr₀ρ]; rfl
  have hAt : ∀ (x : A.Pts) (v : SG.NaiveModuliObject₃ lev cy.κ), cy.AtK x v ↔
      x.1 ≫ (A.i ≫ aA ≫ j₀) ≫ S.c = S.pt ((residue 𝒪).comp ρ) v := fun x v => by
    have h := bridge S S₀ jM₀ j₀ (algebraMap R O₀) hjc₀ hpt₀ cy.sκ (x.1 ≫ A.i ≫ aA) (exists_place_above₆ x) v
    rw [hk] at h
    show (x.1 ≫ A.i ≫ aA) ≫ S₀.c = S₀.pt cy.sκ v ↔ _
    simpa only [Category.assoc] using h
  have hclo : ∀ U : Set cy.A.Xs, IsClopen U → U.Nonempty → ∃ (x : cy.A.Pts) (u : SG.NaiveModuliObject₃ cy.i cy.κ), x.pt ∈ U ∧ cy.AtK x u ∧
      Nat.card {y : u.X.P cy.κ // cy.L.l • y = 0} = cy.L.l ^ cy.D.g := fun U hU1 hU2 => by
    obtain ⟨z, v, hz1, hzU, hzc, hcard⟩ := hOrdℓ A.Xs A.fs (A.i ≫ aA ≫ j₀) hpbZ U hU1 hU2
    refine ⟨⟨z, hz1⟩, v, hzU, (hAt ⟨z, hz1⟩ v).2 hzc, ?_⟩
    show Nat.card {y : v.X.P cy.κ // L.l • y = 0} = L.l ^ c.D.g
    rw [hLl]; exact hcard
  obtain ⟨G, hRestrictionMapsStabilizers, hY, hJ⟩ := hCL cy ι a F w lw hcov hclo
  haveI : IsAlgClosed cy.κ := EtaleCohomologyTheory.Trait.cl' (O := 𝒪) (K := AlgebraicClosure ℚ)
  have hAρ : (algebraMap 𝒪 (AlgebraicClosure ℚ)).comp ρ = ψ := hρψ
  rw [map_mul] at hρu
  have hpbO : IsPullback (aA ≫ j₀) A.f (jX ≫ fb) (specMapOfRingHom₂ ρ) := hjf ▸ hpbO₀
  obtain ⟨hpu, -, hinjA⟩ := hSt' 𝒪 ρ hAρ (isUnit_of_mul_isUnit_right hρu) (aA ≫ j₀) A.f hpbO A.g A.fe A.sqe A.i A.fs A.sqs
  have hℓκ : ((ℓ : ℕ) : cy.κ) = 0 := by simpa using (IsLocalRing.residue_eq_zero_iff _).2 hℓ𝒪
  have hrκ : ((residue 𝒪).comp ρ) r ≠ 0 := ((isUnit_of_mul_isUnit_left hρu).map (residue 𝒪)).ne_zero
  obtain ⟨U₀, hU₀, hcpt⟩ := hV ℓ cy.κ ((residue 𝒪).comp ρ) hℓ hℓκ hrκ A.Xs A.fs (A.i ≫ aA ≫ j₀) hpbZ
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.D.g)
  haveI : SmoothOfRelativeDimension c.D.g A.fs :=
    MorphismProperty.of_isPullback (P := fun {_ _} f => SmoothOfRelativeDimension c.D.g f) A.sqs A.sm
  have hpκ : ((p : ℕ) : cy.κ) ≠ 0 := by simpa using (hpu.map (residue 𝒪)).ne_zero
  have hinjY := hIn cy.κ c.D.g A.Xs A.fs U₀ hpκ ((fun m (h : m = 2 * Module.finrank ℚ F) => by subst h; exact hcpt : ∀ m, m = 2 * Module.finrank ℚ F → UniformisedCompactification.IsFibreCompactification p m A.fs U₀) _ hg)
  have hkey : ∀ x : A.Pts, x.pt ∈ (⋃ v, (G v).Y) ↔ x.pt ∉ (U₀ : Set A.Xs) := fun x => by
    obtain ⟨u', hu'⟩ := S₀.pt_surj cy.sκ ((x.1 ≫ A.i ≫ aA) ≫ S₀.c) (by simpa [SG.Sh.f] using exists_place_above₆ x)
    have hA : cy.AtK x u' := hu'.symm
    have h2 := hU₀ x.1 u' x.2 ((hAt x u').1 hA)
    have h3 := top_le_pre x.1 U₀
    have h4 : Nat.card {y : u'.X.P cy.κ // cy.L.l • y = 0} = cy.L.l ^ cy.D.g ↔ x.pt ∈ (U₀ : Set A.Xs) := by
      show Nat.card {y : u'.X.P cy.κ // L.l • y = 0} = L.l ^ c.D.g ↔ _
      rw [hLl]
      exact h2.symm.trans h3
    exact (hY x u' hA).trans (not_congr h4)
  have hset : (⋃ v, (G v).Y) = ((U₀ : Set A.Xs))ᶜ := by
    have : Smooth A.fs := SmoothOfRelativeDimension.smooth (n := c.D.g) (f := A.fs)
    have C := (hClo cy.κ A.Xs A.fs).2.1
    exact Set.Subset.antisymm
      (C _ _ (isClosed_iUnion_of_finite fun v => (G v).clY) U₀.isOpen.isClosed_compl fun x hx => (hkey x).1 hx)
      (C _ _ U₀.isOpen.isClosed_compl (isClosed_iUnion_of_finite fun v => (G v).clY) fun x hx => (hkey x).2 hx)
  have hE : IsPullback (A.g ≫ aA ≫ j₀) A.fe S.f (specMapOfRingHom₂ ψ) := by
    have := A.sqe.paste_horiz hpbO₀
    rwa [specMap_comp_specMap₁₃, hAρ] at this
  obtain ⟨bSC, hbSC, hbSCj⟩ : ∃ bSC : Sx.X ⟶ A.Xe, IsPullback bSC Sx.f A.fe (specMapOfRingHom₂ σ) ∧ bSC ≫ A.g ≫ aA ≫ j₀ = jS :=
    base_ex hE (by rw [specMap_comp_specMap₁₃]; exact hpb)
  have hb' : IsPullback (e.hom ≫ bSC) (V.j ≫ V.f) A.fe (specMapOfRingHom₂ σ) := isPullback_iso_hom_comp₂ hbSC e hVf
  have hcb : ∀ v i, ∃ cb : CorrespondenceBaseChange₂ ((G v).T i).d₁ ((G v).T i).d₂ (e.hom ≫ bSC), cb.c₁ ≫ V.j ≫ V.f = cb.c₂ ≫ V.j ≫ V.f :=
    fun v i => correspondenceBaseChange₂_ex ((G v).T i) (V.j ≫ V.f) σ (e.hom ≫ bSC) hb'
  choose cb hcb using hcb
  refine ⟨𝒪, AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance, inferInstance, A, G, σ, e.hom ≫ bSC, cb, hb', hpu,
    hRestrictionMapsStabilizers, hinjA, fun Y₀ i _ hi b hb => hinjY i (hi.trans hset) b hb, hcb, ?_⟩
  intro v i h1 h4
  obtain ⟨J, bJ, hbJ, hbJ1⟩ := hJ v i h1 h4
  obtain ⟨δ, hδ⟩ := exists_isMinusculeDiagonal (w v) (hsplit (w v) (hrep.1 v).1).2 i
  refine ⟨δ, ?_⟩
  have hδT : δ ∈ _root_.UnitarySimilitudeShimura.HeckeDoubleCoset₂ (w v) 4 i := DoubleCosetOrbits.mem_doubleCoset_of_isMinusculeDiagonal hδ
  let sO : O₀ →+* ℂ := σ.comp (𝒪.subtype.comp r₀)
  have hsinj : Function.Injective sO := σ.injective.comp (Subtype.val_injective.comp hr₀inj)
  have hsr : sO.comp (algebraMap R O₀) = σ.comp ψ := RingHom.ext fun x => by
    show σ ((r₀ (algebraMap R O₀ x) : 𝒪) : AlgebraicClosure ℚ) = σ (ψ x)
    have h1 : r₀ (algebraMap R O₀ x) = ρ x := RingHom.congr_fun hr₀ρ x
    rw [h1, ← RingHom.congr_fun hρψ x]; rfl
  have hsO : sO.comp s₀' = c.sC := by
    show sO.comp ((algebraMap R O₀).comp s₀) = _
    rw [← RingHom.comp_assoc, hsr, hσ']
  have hpbS : IsPullback (bSC ≫ A.g ≫ aA) Sx.f S₀.f (specMapOfRingHom₂ sO) := by
    have := hbSC.paste_horiz (A.sqe.paste_horiz hsqA)
    rw [specMap_comp_specMap₁₃, specMap_comp_specMap₁₃] at this
    exact this
  have hobj : ∀ (o : SG.NaiveModuliObject₃ lev ℂ) (y : Sp ℂ ⟶ Sx.X), y ≫ Sx.c = Sx.pt (RingHom.id ℂ) o →
      y ≫ (bSC ≫ A.g ≫ aA) ≫ S₀.c = S₀.pt sO o := fun o y hy => by
    have hyf : y ≫ Sx.f = 𝟙 _ := by
      have h := Sx.pt_over (RingHom.id ℂ) o
      rw [← hy, Category.assoc] at h
      exact h.trans (Spec.map_id _)
    have hx : (y ≫ bSC ≫ A.g ≫ aA) ≫ S₀.f = specMapOfRingHom₂ sO := by
      rw [Category.assoc, hpbS.w, ← Category.assoc, hyf, Category.id_comp]
    have h1 : (y ≫ bSC ≫ A.g ≫ aA) ≫ j₀ = y ≫ jS := by
      simp only [Category.assoc]; rw [hbSCj]
    have h2 : (y ≫ bSC ≫ A.g ≫ aA) ≫ j₀ ≫ S.c = S.pt (sO.comp (algebraMap R O₀)) o := by
      rw [← Category.assoc, h1, Category.assoc, hjc, ← Category.assoc, hy]
      exact (hpt ℂ (RingHom.id ℂ) o).trans (by rw [hsr, RingHom.id_comp])
    have h3 := (bridge S S₀ jM₀ j₀ (algebraMap R O₀) hjc₀ hpt₀ sO _ hx o).2 h2
    rwa [Category.assoc] at h3
  have hpbC : IsPullback ((cb v i).bC ≫ ((G v).T i).gC ≫ bJ) (cb v i).c₂ J.c₂ (e.hom ≫ bSC ≫ A.g ≫ aA) := by
    have := (cb v i).sq₂.paste_horiz (((G v).T i).sq₂.paste_horiz hbJ)
    rw [Category.assoc] at this
    exact this
  have hc1 : (cb v i).c₁ ≫ e.hom ≫ bSC ≫ A.g ≫ aA = ((cb v i).bC ≫ ((G v).T i).gC ≫ bJ) ≫ J.c₁ := by
    have h1 := (cb v i).w₁
    rw [reassoc_of% h1, reassoc_of% ((G v).T i).w₁, hbJ1]
    simp only [Category.assoc]
  have geq : e𝒢.symm (c.eG ((lw v).inc δ)) = g.ε (j v δ) :=
    (MulEquiv.symm_apply_eq _).2 (Subtype.ext ((hlw v (j v) (hj v) δ).trans (hε _).symm))
  have := hCU F c g e𝒢 eΓ n t hn _ ht V Sx e eD L O₀ s₀' inj' ok' hov (hLl ▸ hn') (hLl ▸ ht') hℓ1 S₀ Xb₀ fb₀ hXb₀ jX₀ hjf₀ sO
    (bSC ≫ A.g ≫ aA) (a v) (w v) (lw v) i J δ _ _ (cb v i).c₁ (cb v i).c₂ hUnr hKn hVf hε hsinj hsO hpbS hobj hP hγ hι (hlw v) h1 h4 hδT
    (hcb v i).symm hpbC hc1 hCJP hCJE
  rw [geq] at this
  exact ⟨hδ, this⟩
end MiddleDegreeVanishing
end
end
