import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AttachedGaloisRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime]
def UnrAE (k : Fld) (R : Rep n (Ql l)) : Prop :=
  ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P R
def B2 : Prop := ∀ (n : ℕ) (π : FC n) (l : ℕ) [Fact l.Prime] ι P hP, Odd n → π.Pol →
  (l : Zb) ∈ P → WDl ι (π.pt P hP) (π.r l ι) (π.normalizedTwistParameter P hP)
def Clozel : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), π.IsRegularAlgebraic →
  (∀ σ, ∃ π', IsAct σ π π') ∧ ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧
    ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ M, σ a = a) → ∀ v, IsAutC σ (π.loc v) (π.loc v)
def AutomorphyTwist : Prop := ∀ (n : ℕ) (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep n (Ol l))
  (ψ : G → (Ol l)ˣ) (a : ℕ), 0 < n → TR F → ImaginaryQuadratic E₀ → IsRep (Gal (F ⊔ E₀)) R → PolOdd (F ⊔ E₀) (gen R) →
  IsRep (Gal (F ⊔ E₀)) (TensorProductLifting.dg (n := 1) fun _ => ψ) → UnrAE (F ⊔ E₀) (gen (TensorProductLifting.dg (n := 1) fun _ => ψ)) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → phD.IsPotentiallyCrystalline₂ (F ⊔ E₀) P (TensorProductLifting.dg (n := 1) fun _ => ψ)) →
  (∀ c, IsCx c → ∀ g ∈ Gal (F ⊔ E₀),
    eps l g ^ (2 * a) * (((ψ g : Ol l) : Ql l) * ((ψ (c * g * c) : Ol l) : Ql l)) = 1) →
  (Aut (F ⊔ E₀) ι (gen R) ↔ Aut (F ⊔ E₀) ι (twE (gen (TensorProductLifting.tw R ψ)) a))
def AutomorphySolubleDescent : Prop := ∀ (n : ℕ) (F F' : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep n (Ol l)), Odd n →
  TR F → TR F' → SolStep F F' →
  (∀ E₀, ImaginaryQuadratic E₀ → IsRep (Gal (F ⊔ E₀)) R → PolOdd (F ⊔ E₀) (gen R) → Irr (Gal (F' ⊔ E₀)) (gen R) →
    (Aut (F ⊔ E₀) ι (gen R) ↔ Aut (F' ⊔ E₀) ι (gen R))) ∧
  ∀ e, IsRep (Gal F) R → PolOddE F e (gen R) → Irr (Gal F') (gen R) →
    (IsAutomorphicTotallyReal F e ι (gen R) ↔ IsAutomorphicTotallyReal F' e ι (gen R))
def IsIndN {d : ℕ} {A : Type} [CommRing A] (L M : Fld) (σ : Fin d → G) (r : Rep n A)
    (R : Rep (n * d) A) : Prop := ∀ g ∈ Gal L, ∀ a i b j,
  (R g).val (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
    if (σ i)⁻¹ * g * σ j ∈ Gal M then (r ((σ i)⁻¹ * g * σ j)).val a b else 0
def AutomorphyInduction : Prop := ∀ (n d : ℕ) (F F' E₀ : Fld) σ (l : ℕ) [Fact l.Prime] ι (r : Rep n (Ol l))
  (R : Rep (n * d) (Ol l)), d.Prime → Odd n → Odd d → TR F → ImaginaryQuadratic E₀ → TensorProductLifting.Cyc d F F' E₀ σ →
  IsRep (Gal (F' ⊔ E₀)) r → Irr (Gal (F' ⊔ E₀)) (gen r) → IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ r R →
  Aut (F ⊔ E₀) ι (gen R) → Aut (F' ⊔ E₀) ι (twE (gen r) ((n * d - n) / 2 : ℕ))
def FC.PD (π : FC n) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) : Prop := ∀ P hP, (l : Zb) ∈ P →
  (∀ a ∈ π.par P hP, a.1.2 = 0) ∧ LocalLiftingRing.pd phD n l π.k P (π.r l ι)
def PotDiagonalizableAutomorphyLifting : Prop := ∀ (n : ℕ) (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep n (Ol l)) (π : FC n),
  0 < n → TR F → ImaginaryQuadratic E₀ → 2 * (n + 1) ≤ l → NoZeta l (F ⊔ E₀) → IsRep (Gal (F ⊔ E₀)) R →
  PolOdd (F ⊔ E₀) (gen R) → UnrAE (F ⊔ E₀) (gen R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → LocalLiftingRing.pd phD n l (F ⊔ E₀) P R) →
  Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red R) → π.k = F ⊔ E₀ → π.IsRegularAlgebraicConjSelfDualCM → π.PD l ι →
  Iso (Gal (F ⊔ E₀)) (red R) (red (π.r l ι)) → Aut (F ⊔ E₀) ι (gen R)
def ChangeOfWeightAndLevel : Prop := ∀ (n : ℕ) (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (π : FC n) (T : Finset (Ideal Zb))
  (ρ : Ideal Zb → Rep n (Ol l)), 0 < n → TR F → ImaginaryQuadratic E₀ → 2 * (n + 1) < l → NoZeta l (F ⊔ E₀) →
  π.k = F ⊔ E₀ → π.IsRegularAlgebraicConjSelfDualCM → π.PD l ι → Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red (π.r l ι)) →
  (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F E₀) → (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') →
  (∀ P : Ideal Zb, P.IsMaximal → (∀ P' ∈ T, ¬ Same F P' P) → (l : Zb) ∉ P ∧
    Unram (F ⊔ E₀) P (red (π.r l ι)) ∧ Ine P ⊓ Gal F ≤ Gal E₀) →
  (∀ P ∈ T, IsRep (loc (F ⊔ E₀) P) (ρ P) ∧ Iso (loc (F ⊔ E₀) P) (red (ρ P)) (red (π.r l ι)) ∧
    ((l : Zb) ∈ P → LocalLiftingRing.pd phD n l (F ⊔ E₀) P (ρ P))) →
  ∃ π' : FC n, π'.k = F ⊔ E₀ ∧ π'.IsRegularAlgebraicConjSelfDualCM ∧ Iso (Gal (F ⊔ E₀)) (red (π'.r l ι)) (red (π.r l ι)) ∧
    (∀ P hP, (∀ P' ∈ T, ¬ Same F P' P) → (π'.loc P hP).Sph) ∧
    ∀ P ∈ T, LocalLiftingRing.simB phD n l (F ⊔ E₀) P (ρ P) (π'.r l ι)
def IsWeaklyCompatibleFamily (k : Fld) (R : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l))
    (H : (k →+* ℂ) → Multiset ℤ) : Prop :=
  ∃ (M : IntermediateField ℚ ℂ) (B : Finset ℕ) (Q : Ideal Zb → Polynomial ℂ), FiniteDimensional ℚ M ∧
    (∀ P i, (Q P).coeff i ∈ M) ∧ ∀ (l : ℕ) [Fact l.Prime] ι, IsRep (Gal k) (R l ι) ∧
      IsSemisimpleOn₂ (Gal k) (gen (R l ι)) ∧ ∀ P : Ideal Zb, P.IsMaximal →
        ((l : Zb) ∉ P → Off B P → Unram k P (gen (R l ι)) ∧ ∀ φ, IsFrob k P φ →
          (gen (R l ι) φ⁻¹).val.charpoly.map ι.toRingHom = Q P) ∧
        ((l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights n l k P (R l ι)
            (fun j => H (ι.toRingHom.comp (j.comp (algebraMap k Qb)))) ∧
          (Off B P → PadicHodge.cris n l k P (R l ι)))
def ResidualIrreducibilityDensityOne : Prop := ∀ (n : ℕ) (k : Fld) (R : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)) H,
  FiniteDimensional ℚ k → IsWeaklyCompatibleFamily k R H → (∀ τ, (H τ).Nodup ∧ (H τ).card = n) → ∃ 𝓛, HasDirichletDensityOne 𝓛 ∧
    ∀ (l : ℕ) [Fact l.Prime] ι, l ∈ 𝓛 → Irr (Gal k) (gen (R l ι)) → Irr (Gal k ⊓ Gal (cyc l)) (red (R l ι))
def CompatibleSystemPotentialAutomorphy : Prop := ∀ (n : ℕ) (F : Fld) (R : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)) H e,
  0 < n → TR F → IsWeaklyCompatibleFamily F R H → (∀ τ, (H τ).Nodup ∧ (H τ).card = n) →
  (∀ (l : ℕ) [Fact l.Prime] ι, PolOddE F e (gen (R l ι))) →
  (∃ 𝓛, HasDirichletDensityOne 𝓛 ∧ ∀ (l : ℕ) [Fact l.Prime] ι, l ∈ 𝓛 → Irr (Gal F) (gen (R l ι))) →
  ∃ (π : FC n) (σ : ℂ ≃+* ℂ) (B : Finset ℕ), GalOver F π.k ∧ π.RegularAlgebraicEssSelfDual e ∧ ∀ P hP, Off B P →
    (π.loc P hP).Sph ∧ ∀ (l : ℕ) [Fact l.Prime] ι φ, (l : Zb) ∉ P → IsFrob π.k P φ →
      ((gen (R l ι) φ⁻¹).val.charpoly.map ι.toRingHom).map σ.toRingHom =
        ((SymmetricPowerDeduction.Loc.sat (π.normalizedTwistParameter P hP)).map fun α => Polynomial.X - Polynomial.C α).prod
def ThorneMinimalAutomorphyLifting : Prop := ∀ (n : ℕ) (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R R' : Rep n (Ol l)) (π : FC n),
  2 ≤ n → (Odd n ∨ l ≠ 2) → TR F → ImaginaryQuadratic E₀ → IsRep (Gal (F ⊔ E₀)) R → Polar F E₀ R →
  Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) → UnrAE (F ⊔ E₀) (gen R) →
  π.k = F ⊔ E₀ → π.IsRegularAlgebraicConjSelfDualCM → IsRep (Gal (F ⊔ E₀)) R' → Iso (Gal (F ⊔ E₀)) (gen R') (gen (π.r l ι)) →
  Iso (Gal (F ⊔ E₀)) (red R) (red R') →
  (∀ P : Ideal Zb, P.IsMaximal → LocalLiftingRing.thorneRelation phD n l (F ⊔ E₀) P R R') → Aut (F ⊔ E₀) ι (gen R)
section ord
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K}
def Iwb (v : AdelicSymplecticBasics.Pl K) (n b : ℕ) : Subgroup (GLv (Fin n) v) := Subgroup.closure {g | g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧
  ∀ i j, j ≤ i → ‖g.val i j - (1 : Matrix (Fin n) (Fin n) _) i j‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ b}
def HeckeEig {H : Type} [Group H] (ρ : Rp H) (J : Subgroup H) (t : H) (y : ρ.Y) (c : ℂ) : Prop :=
  ∃ X : Finset H, (∀ x ∈ X, ∃ a ∈ J, ∃ b ∈ J, x = a * t * b) ∧
    (∀ a ∈ J, ∃! x, x ∈ X ∧ x⁻¹ * (a * t) ∈ J) ∧ ∑ x ∈ X, ρ.π x y = c • y
end ord
def FC.IsIotaOrdinary (π : FC n) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) : Prop := ∀ a, π.π.Wt a → ∀ P hP,
  (l : Zb) ∈ P → ∃ (b : ℕ) (y : (π.loc P hP).Y), 0 < b ∧ y ≠ 0 ∧
    (∀ g ∈ Iwb _ n b, (π.loc P hP).π g y = y) ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ u : Ql l, ‖u‖ = 1 ∧
      HeckeEig (π.loc P hP) (Iwb _ n b) (SymplecticTransfer.tμ n _ (SymplecticTransfer.om n j)) y (ι (u *
        ∏ᶠ τ : {τ : (π.pt P hP).K →+* Ql l // Continuous τ}, ∏ i : Fin n with i.val < j,
          τ.1 (SymplecticTransfer.unif (π.pt P hP).v).val ^
            a (ι.toRingHom.comp (τ.1.comp (AdelicSymplecticBasics.toV (π.pt P hP).v))) i.rev))
def GeraghtySteinbergOrdinary : Prop := ∀ (n : ℕ) (π : FC n) (l : ℕ) [Fact l.Prime] ι, π.IsRegularAlgebraicConjSelfDualCM → π.π.Wt 0 →
  (∀ P hP, (l : Zb) ∈ P → IsSt (π.loc P hP)) → π.IsIotaOrdinary l ι
def IsOrdinaryWeightZero (k : Fld) (P : Ideal Zb) (R : Rep n (Ol l)) : Prop := ∃ (X : GL (Fin n) (Ol l)) (N : Fld),
  FiniteDimensional ℚ N ∧ (∀ g ∈ loc k P, (X * R g * X⁻¹).val.BlockTriangular id) ∧
  ∀ g ∈ LocalInertiaGroup k P ⊓ Gal N, ∀ i, (((X * R g * X⁻¹).val i i : Ol l) : Ql l) * eps l g ^ i.val = 1
def ThorneOrdinaryAutomorphyLifting : Prop := ∀ (n : ℕ) (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R R' : Rep n (Ol l)) (π : FC n),
  0 < n → l ≠ 2 → TR F → ImaginaryQuadratic E₀ → IsRep (Gal (F ⊔ E₀)) R → Polar F E₀ R → UnrAE (F ⊔ E₀) (gen R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsOrdinaryWeightZero (F ⊔ E₀) P R) → Irr (Gal (F ⊔ E₀)) (red R) →
  Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) → NoZeta l (F ⊔ E₀) →
  π.k = F ⊔ E₀ → π.IsRegularAlgebraicConjSelfDualCM → π.IsIotaOrdinary l ι → IsRep (Gal (F ⊔ E₀)) R' →
  Iso (Gal (F ⊔ E₀)) (gen R') (gen (π.r l ι)) → Iso (Gal (F ⊔ E₀)) (red R) (red R') →
  ∃ (ι' : Ql l ≃+* ℂ) (π' : FC n) (B : Finset ℕ), π'.k = F ⊔ E₀ ∧ π'.π.IsRegularAlgebraic ∧ ∀ P hP, Off B P →
    wdPar (π'.pt P hP) ι' (fun g => (gen R g).val) = π'.normalizedTwistParameter P hP
def ChevalleyTensorSemisimple₂ : Prop := ∀ (n n' l : ℕ) [Fact l.Prime] (H : Subgroup G) (r : Rep n (Ql l)) (r' : Rep n' (Ql l))
  (t : Rep (n * n') (Ql l)), IsHom H r → IsHom H r' → IsSemisimpleOn₂ H r → IsSemisimpleOn₂ H r' →
  (∀ g, (t g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) (r g).val (r' g).val)) → IsSemisimpleOn₂ H t
end AutomorphicRepresentationsGL
end
end
section
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas
open SymplecticTransfer
variable {G Y : Type} [Group G] [AddCommGroup Y] [Module ℂ Y]
theorem reps {H N : Subgroup G} (h : H.relIndex N ≠ 0) :
    ∃ R : Finset G, (∀ r ∈ R, r ∈ N) ∧ ∀ u ∈ N, ∃! r, r ∈ R ∧ r⁻¹ * u ∈ H := by
  have : (H.subgroupOf N).FiniteIndex := ⟨h⟩
  have := Fintype.ofFinite (N ⧸ H.subgroupOf N)
  refine ⟨Finset.univ.image fun q : N ⧸ H.subgroupOf N => (q.out : G), fun r hr => ?_, fun u hu => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr; exact q.out.2
  · refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨u, hu⟩)),
      (QuotientGroup.eq (s := H.subgroupOf N) (b := ⟨u, hu⟩)).1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := H.subgroupOf N) ⟨u, hu⟩))⟩, ?_⟩
    rintro r ⟨hr, e⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    rw [← (QuotientGroup.eq (s := H.subgroupOf N) (a := q.out) (b := ⟨u, hu⟩)).2 e, QuotientGroup.out_eq']
variable (P N : Subgroup G) (d : G →* ℂˣ)
def Om (g : G) : Prop := ∃ u ∈ N, g * u ∈ P
def fn (y : Y) (g : G) : Y := if Om P N g then (d g : ℂ) • y else 0
def Eqv (φ : G → Y) : Prop := ∀ p ∈ P, ∀ g, φ (p * g) = (d p : ℂ) • φ g
variable {P N d}
theorem memSubgroupProduct_mul_left {p g} (hp : p ∈ P) : Om P N (p * g) ↔ Om P N g :=
  exists_congr fun u => and_congr_right fun _ => by rw [mul_assoc, P.mul_mem_cancel_left hp]
theorem fn_eqv (y : Y) : Eqv P d (fn P N d y) := fun p hp g => by
  simp only [fn, memSubgroupProduct_mul_left hp]; split_ifs <;> simp [mul_smul]
theorem memSubgroupProduct_mul_right {J : Subgroup G} (hN : N ≤ J) (hJ : ∀ a ∈ J, ∃ u ∈ N, u * a ∈ P) {a} (ha : a ∈ J) {g} :
    Om P N (g * a) ↔ Om P N g := by
  have : ∀ a ∈ J, ∀ g, Om P N g → Om P N (g * a) := fun a ha g ⟨u, hu, h⟩ => by
    obtain ⟨u', hu', h'⟩ := hJ _ (mul_mem (inv_mem ha) (hN hu))
    exact ⟨u'⁻¹, inv_mem hu', by simpa [mul_assoc] using mul_mem h (inv_mem h')⟩
  exact ⟨fun h => by simpa using this _ (inv_mem ha) _ h, this a ha g⟩
theorem key (hPN : ∀ u ∈ N, u ∈ P → u = 1) (hd : ∀ u ∈ N, d u = 1) {t : G} (tP : t ∈ P)
    (tN : ∀ u ∈ N, t * u * t⁻¹ ∈ N) {R : Finset G} (RN : ∀ r ∈ R, r ∈ N)
    (hR : ∀ u ∈ N, ∃! r, r ∈ R ∧ t⁻¹ * (r⁻¹ * u) * t ∈ N) {φ : G → Y} (e : Eqv P d φ)
    (s : ∀ g, ¬ Om P N g → φ g = 0) (i : ∀ r ∈ N, ∀ u ∈ N, ∀ g, φ (g * (r * (t * u * t⁻¹) * r⁻¹)) = φ g) :
    φ = ∑ r ∈ R, ((d t)⁻¹ : ℂ) • rt (r * t) (fn P N d (φ r⁻¹)) := by
  funext g
  have o : ∀ r, Om P N (g * (r * t)) ↔ ∃ u ∈ N, g * (r * (t * u * t⁻¹)) ∈ P := fun r =>
    exists_congr fun u => and_congr_right fun _ => by
      rw [← P.mul_mem_cancel_right (inv_mem tP)]; simp [mul_assoc]
  simp only [Finset.sum_apply, Pi.smul_apply, rt, fn]
  by_cases h : Om P N g
  · obtain ⟨u, hu, h⟩ := h
    obtain ⟨r, ⟨r1, r2⟩, r3⟩ := hR u hu
    rw [Finset.sum_eq_single_of_mem r r1, if_pos ((o r).2 ⟨_, r2, by simpa [mul_assoc] using h⟩)]
    · have := e _ h u⁻¹
      rw [mul_inv_cancel_right, map_mul, hd u hu, mul_one] at this
      rw [this, ← i r (RN r r1) _ r2 u⁻¹]
      simp [mul_assoc, hd r (RN r r1), smul_smul, mul_left_comm]
    · intro b hb ne
      rw [if_neg, smul_zero]
      rw [o]
      rintro ⟨u', hu', h'⟩
      have := hPN _ (mul_mem (inv_mem hu) (mul_mem (RN b hb) (tN u' hu')))
        (by simpa [mul_assoc] using mul_mem (inv_mem h) h')
      rw [inv_mul_eq_one] at this
      exact ne (r3 b ⟨hb, by simpa [this, mul_assoc] using hu'⟩)
  · rw [s g h]
    refine (Finset.sum_eq_zero fun r hr => ?_).symm
    rw [if_neg, smul_zero]
    rw [o]
    exact fun ⟨u, hu, h'⟩ => h ⟨_, mul_mem (RN r hr) (tN u hu), h'⟩
theorem gen (hPN : ∀ u ∈ N, u ∈ P → u = 1) (hd : ∀ u ∈ N, d u = 1) {t : G} (tP : t ∈ P)
    {K C : Subgroup G} (NK : N ≤ K) (hC : ∀ k ∈ K, ∀ c ∈ C, k * c * k⁻¹ ∈ C)
    (oC : ∀ c ∈ C, ∀ g, Om P N (g * c) ↔ Om P N g)
    (tN : ∀ u ∈ N, t * u * t⁻¹ ∈ N ∧ t * u * t⁻¹ ∈ C) {R : Finset G} (RN : ∀ r ∈ R, r ∈ N)
    (hR : ∀ u ∈ N, ∃! r, r ∈ R ∧ t⁻¹ * (r⁻¹ * u) * t ∈ N) {W : Submodule ℂ (G → Y)} (hW : IsRightInvariantSpace W)
    (fW : ∀ y, fn P N d y ∈ W) (S : Finset G) (SK : ∀ s ∈ S, s ∈ K) : ∀ φ : G → Y, Eqv P d φ →
    (∀ c ∈ C, ∀ g, φ (g * c) = φ g) → (∀ g, (∀ s ∈ S, ¬ Om P N (g * s)) → φ g = 0) → φ ∈ W := by
  induction S using Finset.induction_on with
  | empty => intro φ _ _ h; rw [show φ = 0 from funext fun g => h g (by simp)]; exact zero_mem _
  | insert s S _ ih =>
    intro φ e i h
    have sK := SK s (Finset.mem_insert_self ..)
    have oc : ∀ c ∈ C, ∀ g, Om P N (g * c * s) ↔ Om P N (g * s) := fun c hc g => by
      rw [← oC _ (hC _ (inv_mem sK) c hc) (g * s)]; simp [mul_assoc]
    have h1 : (fun g => if Om P N (g * s) then 0 else φ g) ∈ W := by
      refine ih (fun s hs => SK s (Finset.mem_insert_of_mem hs)) _ (fun p hp g => ?_) (fun c hc g => ?_)
        fun g hg => ?_
      · simp only [mul_assoc, memSubgroupProduct_mul_left hp, e p hp]; split_ifs <;> simp
      · simp only [oc c hc, i c hc]
      · split_ifs with c
        exacts [rfl, h g (Finset.forall_mem_insert .. |>.2 ⟨c, hg⟩)]
    have h2 : (fun g => if Om P N g then φ (g * s⁻¹) else 0) ∈ W := by
      rw [key hPN hd tP (fun u hu => (tN u hu).1) RN hR (φ := fun g => if Om P N g then φ (g * s⁻¹) else 0)]
      · exact W.sum_mem fun r _ => W.smul_mem _ (hW _ _ (fW _))
      · intro p hp g; simp only [mul_assoc, memSubgroupProduct_mul_left hp, e p hp]; split_ifs <;> simp
      · exact fun g hg => if_neg hg
      · intro r hr u hu g
        have c := hC r (NK hr) _ (tN u hu).2
        simp only [oC _ c]
        rw [← i _ (hC s sK _ c) (g * s⁻¹)]; simp [mul_assoc]
    convert W.add_mem h1 (hW s _ h2) using 1
    funext g; simp only [Pi.add_apply, rt]; split_ifs <;> simp
end AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas
end
end
