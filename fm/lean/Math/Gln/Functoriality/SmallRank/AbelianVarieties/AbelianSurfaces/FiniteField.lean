import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEtaleKernelOfPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GroupTheory.AbelianGroups.PrimaryComponentKernelResultant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.CharacteristicPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.BasisAndProjectionSurjectiveTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open GoodReductionJacobian.RelativeGroupLaw
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity
namespace FiniteFieldAbelianVariety

theorem isHom_comp {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)}
    {L : RelativeGroupLaw R f} {β γ : SchemeHomOver f f} (hβ : IsHomE L β) (hγ : IsHomE L γ) :
    IsHomE L (NeronModelInfra.schemeHomOverComp β γ) := by
  intro T t x y
  have e : ∀ z : SchemeHomOver t f, NeronModelInfra.schemeHomOverComp z (NeronModelInfra.schemeHomOverComp β γ) =
      NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp z β) γ :=
    fun z => Subtype.ext (by simp [NeronModelInfra.schemeHomOverComp])
  rw [e (L.mul t x y), e x, e y, hβ t x y, hγ t _ _]

theorem ind_comp {R : Type} [CommRing R] {g : ℕ} (A : AV R g) (K : Type) [Field K] [Algebra R K]
    {β γ : SchemeHomOver (A.fK K) (A.fK K)} {φ ψ : Module.End ℤ (A.Pt K)}
    (hβ : A.Ind K β φ) (hγ : A.Ind K γ ψ) : A.Ind K (NeronModelInfra.schemeHomOverComp β γ) (ψ * φ) := by
  intro x y hy h1
  have a := hβ x y hy h1
  have b := hγ (φ x) (y ≫ β.1) (by rw [Category.assoc, β.2, hy]) (by rw [Category.assoc]; exact a)
  simpa [NeronModelInfra.schemeHomOverComp, Category.assoc] using b

theorem aeval_mem {S : Type} [Ring S] (E : Subring S) {x : S} (hx : x ∈ E) (P : ℤ[X]) : aeval x P ∈ E := by
  rw [aeval_eq_sum_range]
  exact E.sum_mem fun i _ => zsmul_mem (E.pow_mem hx i) _

theorem cast_ne {K : Type} [Field K] {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hlp : l ≠ p) (h : (p : K) = 0) :
    (l : K) ≠ 0 := by
  intro h'
  obtain ⟨a, b, hab⟩ := ((Nat.isCoprime_iff_coprime).2 ((Nat.coprime_primes hl hp).2 hlp)).map (Int.castRingHom K)
  simp [h, h'] at hab

theorem cp {M : Type} [AddCommGroup M] (K : Type) [Field K] (φ : Module.End ℤ M) (P : ℤ[X]) (hP : P.Monic)
    (hC : Cnt K φ P) (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (r : ℕ) (hcard : HasTorsionCardRank l r M)
    (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M)) :
    (mat b φ).charpoly = P.map (Int.castRingHom _) := by
  obtain ⟨T, rfl⟩ : ∃ T : M →+ M, T.toIntLinearMap = φ := ⟨φ.toAddMonoidHom, rfl⟩
  have e : ∀ G : ℤ[X], (aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ≃
      LinearMap.ker (aeval (R := ℤ) T.toIntLinearMap G) := fun G => Equiv.subtypeEquivRight (fun x => by simp)
  have h := fun G hG ℓ (_ : Fact ℓ.Prime) hℓ =>
    AddCommGroup.natCard_primaryComponent_ker_aeval_of_forall_natCard_ker_aeval_eq_natAbs_resultant T P hP K
      (fun G hG h0 => ⟨fun hr => (Nat.card_congr (e G)).trans ((hC G hG h0).1 hr),
        fun hr hf => (hC G hG h0).2 hr (@Finite.of_equiv _ _ hf (e G))⟩) G hG ℓ hℓ
  exact TateModule.charpoly_toMatrix_rep_eq_map_of_natCard_primaryComponent_ker_aeval l r hcard T P hP
    (fun G hG hr => (h G hG l inferInstance hl).1 hr) (fun G hG hr => (h G hG l inferInstance hl).2 hr) b

def rho (l : ℕ) [Fact l.Prime] (M : Type) [AddCommGroup M] : Module.End ℤ M →+* Module.End ℤ_[l] (TateModule l M) :=
  { TateModule.rep l M (Module.End ℤ M) with
    map_zero' := LinearMap.ext fun x => Subtype.ext (funext fun n => rfl)
    map_add' := fun a b => LinearMap.ext fun x => Subtype.ext (funext fun n => rfl) }

theorem ae {M : Type} [AddCommGroup M] (l : ℕ) [Fact l.Prime] (r : ℕ) (hcard : HasTorsionCardRank l r M) (φ : Module.End ℤ M)
    (P : ℤ[X]) (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M))
    (h : (mat b φ).charpoly = P.map (Int.castRingHom _)) (n : ℕ) (m : M) (hm : l ^ n • m = 0) :
    aeval φ P m = 0 := by
  haveI := Module.Free.of_basis b
  haveI := Module.Finite.of_basis b
  have h1 : (TateModule.rep l M (Module.End ℤ M) φ).charpoly = P.map (algebraMap ℤ ℤ_[l]) := by
    rw [← LinearMap.charpoly_toMatrix _ b, algebraMap_int_eq]; exact h
  have h2 := LinearMap.aeval_self_charpoly (TateModule.rep l M (Module.End ℤ M) φ)
  rw [h1, aeval_map_algebraMap] at h2
  have h3 : rho l M (aeval φ P) = 0 := by
    rw [← h2]
    exact (aeval_algHom_apply (rho l M).toIntAlgHom φ P).symm
  obtain ⟨x, hx⟩ := (TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow l M r hcard).2 n m
    (by rw [natCast_zsmul]; exact hm)
  have h4 := congrArg (fun t : Module.End ℤ_[l] (TateModule l M) => ((t x : TateModule l M) : ℕ → M) n) h3
  rw [← hx]
  exact h4

def bc {R : Type} [CommRing R] {g : ℕ} (A : AV R g) (K : Type) [Field K] [Algebra R K]
    (hc : (A.BaseChangedGroupLaw K).IsCommutative) (ab : AbelianSchemePropertyBundle K (A.fK K))
    (sm : SmoothOfRelativeDimension g (A.fK K)) : AV K g where
  X := baseChangeScheme (AV.sp R K) A.f
  f := A.fK K
  L := A.BaseChangedGroupLaw K
  hc := hc
  ab := ab
  sm := sm
  M := (Scheme.Modules.pullback (pullback.fst A.f (AV.sp R K))).obj A.M
  inv := A.inv.pullback _
  amp := A.amp.pullback_of_isPullback (algebraMap R K) _ (IsPullback.of_hasPullback _ _)

end FiniteFieldAbelianVariety
open FiniteFieldAbelianVariety

theorem fin (hD : T.CharpolyByDegrees) (hB : T.AbelianBaseChangeBasics) (hF : T.FrobeniusEndomorphismPullback) (hP : T.WeilBoundAbelianVariety) : T.AbelianFiniteFieldFacts := by
  intro R _ g A K _ _ _ p q σ hσ ψ hψ
  obtain ⟨hc, ab, sm, -, hcrd, ⟨E, hE⟩, hfaith, -, -, hcnt⟩ := hB R g A K
  obtain ⟨β, hβ, hi, hd, hl⟩ := hF R g A K p q σ hσ
  obtain ⟨δ, hδ, hind, hdz, hpull⟩ : ∃ δ : SchemeHomOver (A.fK K) (A.fK K), IsHomE (A.BaseChangedGroupLaw K) δ ∧
      A.Ind K δ (ψ * A.mp σ) ∧ HasZeroDifferential δ.1 ∧ (ψ = 1 → Nonempty ((Scheme.Modules.pullback δ.1).obj
        ((Scheme.Modules.pullback (pullback.fst A.f (AV.sp R K))).obj A.M) ≅
        ((Scheme.Modules.pullback (pullback.fst A.f (AV.sp R K))).obj A.M).tensorPow q)) := by
    by_cases h : ψ = 1
    · subst h
      refine ⟨β, hβ, ?_, ?_, fun _ => hl _ A.inv⟩
      · simpa using hi
      · simpa using hd (schemeHomOverId _)
    · obtain ⟨γ, hγ, hiγ⟩ := hψ
      exact ⟨NeronModelInfra.schemeHomOverComp β γ, isHom_comp hβ hγ, ind_comp A K hi hiγ, hd γ,
        fun e => absurd e h⟩
  obtain ⟨P, hm, hdeg, hdg⟩ := hD K _ (A.fK K) (A.BaseChangedGroupLaw K) hc g δ ab sm hδ
  have hC : Cnt K (ψ * A.mp σ) P := hcnt δ _ hc P hδ hind hdg fun Q hQ =>
    RelativeGroupLaw.etale_endKerStr_endAeval_of_map_maximalIdeal_le_sq K (A.fK K) (A.BaseChangedGroupLaw K) hc ab δ hdz Q hQ
  have hp := hσ.1
  have hCP : ∀ (l : ℕ) [Fact l.Prime] (b : Module.Basis (Fin (2 * g)) ℤ_[l] (TateModule l (A.Pt K))), l ≠ p →
      (mat b (ψ * A.mp σ)).charpoly = P.map (Int.castRingHom _) := fun l _ b hlp => by
    have hl' := cast_ne (K := K) (Fact.out : l.Prime) hp hlp hσ.2.1
    exact cp K _ P hm hC l hl' _ (hcrd l Fact.out hl') b
  refine ⟨P, hm, hdeg, hC, ?_, ?_, hCP⟩
  · obtain ⟨l, hlge, hlp⟩ := Nat.exists_infinite_primes (p + 1)
    haveI : Fact l.Prime := ⟨hlp⟩
    have hne : l ≠ p := by omega
    have hl' := cast_ne (K := K) hlp hp hne hσ.2.1
    obtain ⟨⟨b⟩, -⟩ := TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow l (A.Pt K)
      (2 * g) (hcrd l hlp hl')
    have hφ : ψ * A.mp σ ∈ E := E.mul_mem ((hE _).2 hψ) ((hE _).2 ⟨β, hβ, hi⟩)
    exact hfaith l _ hlp hl' ((hE _).1 (aeval_mem E hφ P)) fun n x hx =>
      ae l _ (hcrd l hlp hl') _ P b (hCP l b hne) n x hx
  · intro h1
    obtain ⟨n, hn, rfl⟩ := hσ.2.2.1
    exact hP K g (bc A K hc ab sm) δ _ P (Nat.one_lt_pow hn.ne' hp.one_lt) hδ hm hdeg hdg (hpull h1)

end AbelianSurfaceModularity
