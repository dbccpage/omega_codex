import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.SquareDeterminant
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.TwistedFormsAreAnchors
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
open ArtinGalois.Fam.TwistedFormsAreAnchors (SatAll SqDet BlocksAtLimitPrimes CoefficientsContainHeckeEigenvalues)

theorem sqDet_holds : SqDet := by
  intro B n M a ha h
  have hb : ∀ a : Multiset ℂ, hp B a = ((a.map B.iC.symm).map fun x => 1 - C x * X).prod := fun a => by
    rw [hp, Multiset.map_map]; rfl
  rw [hb] at h
  obtain ⟨h1, h2⟩ := sqDet_gen M.val (a.map B.iC.symm) (by simp [ha]) h
  refine ⟨by rw [map_multiset_prod]; exact h1, ?_⟩
  rw [hb, ← h2]
  simp only [Multiset.map_map, Function.comp_def, map_pow]

variable {B : Base} {D : Datum B}

theorem finite_places_above_p : {w : RamanujanSelberg.Pl D.K | (B.p : 𝓞 D.K) ∈ w.asIdeal}.Finite := by
  have hne : Ideal.span {(B.p : 𝓞 D.K)} ≠ 0 := by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast B.fp.out.ne_zero
  refine (Ideal.finite_factors hne).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hw

theorem eventually_p_notMem_asIdeal : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, (B.p : 𝓞 D.K) ∉ w.asIdeal :=
  finite_places_above_p.eventually_cofinite_notMem

theorem mem_span_of_isCuspForm_of_spherical {n : ℕ} {φ : RamanujanSelberg.G D.K n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hs, hc, Filter.Eventually.of_forall fun _ _ h => h⟩

theorem satAt_of {n : ℕ} {φ : RamanujanSelberg.G D.K n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ}
    (h : RamanujanSelberg.Sat w φ a) : SatAt w φ a := ⟨φ, mem_span_of_isCuspForm_of_spherical hc hs, hc.ne, h⟩

variable (A : F0 D)

theorem descE (hsq : SqDet) {η : A.Wax →* (Ql B.p)ˣ} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hs : ∀ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f : AbsGaloisRat) (a : Multiset ℂ), (B.p : 𝓞 D.K) ∉ w.asIdeal →
      Lies P w → IsFrob D.K P f → SatAt w φ a → hp B a = A.Pol η f⁻¹)
    (hPi : A.IsPi η φ) : A.IsDescE η D.K φ := by
  obtain ⟨hc, hbel, -, hunr⟩ := hPi
  refine ⟨hc, hunr, ?_⟩
  filter_upwards [eventually_p_notMem_asIdeal (D := D)] with w hw
  intro P f a hP hf ha
  have h1 := hs w P f a hw hP hf (satAt_of hc hbel.1 ha)
  obtain ⟨hdet, hsq2⟩ := hsq B B.p (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹) a ha.1 h1
  refine ⟨hdet, ?_⟩
  split_ifs
  · simpa [F0.Pol] using h1
  · exact hsq2


section chi
variable {B : Base} {D : Datum B} (A : F0 D)
def mkChi {η : A.Wax →* (Ql B.p)ˣ} (hc : Continuous fun g => (η g : Ql B.p)) (hf : IsOfFinOrder η)
    (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) : Arith D where
  μ := η.comp j
  δ := 1
  cμ := hc.comp hj.1
  cδ := continuous_const
  fδ := IsOfFinOrder.one
  χ := fun v => (η.comp j).comp ((QuotientGroup.mk' _).comp
    (MonoidHom.mulSingle (fun v : ↥D.P => (v.1.adicCompletionIntegers D.F)ˣ) v))
  fχ := fun v => by
    obtain ⟨m, hm, hη⟩ := hf.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, MonoidHom.ext fun x => by
      rw [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, ← MonoidHom.pow_apply, hη]; rfl⟩
  m := 0
  m0 := fun _ _ => rfl
  eq := fun v x => by simp [atv]

def toDatumWithoutLimitPrimes (χ : Arith D) (h : D.kF ≤ D.K) : Arith (D.noR D.K h) where
  μ := χ.μ
  δ := 1
  cμ := χ.cμ
  cδ := continuous_const
  fδ := IsOfFinOrder.one
  χ := χ.χ
  fχ := χ.fχ
  m := χ.m
  m0 := χ.m0
  eq := χ.eq

theorem form0 (χ : Arith D) (h : D.kF ≤ D.K) (hδ : χ.δ = 1) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hF : IsForm (D := D.noR D.K h) 0 (toDatumWithoutLimitPrimes χ h) φ) : IsForm 0 χ φ := by
  obtain ⟨hcu, -, hwt, hunr, hfix, hord, -⟩ := hF
  refine ⟨hcu, fun x => by simp [hδ], hwt, hunr, hfix, hord, fun _ _ h0 => absurd rfl h0⟩

theorem isForm_of_isForm_zero_of_blocks (χ : Arith D) (hδ : χ.δ = 1) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsForm 0 χ φ) (n : ℕ)
    (hb : ∀ (i : Fin D.r) (w : RamanujanSelberg.Pl D.K), n ≠ 0 → PlaceLiesAbove w (D.q i n) → Blk χ i n w φ) : IsForm n χ φ := by
  obtain ⟨hcu, -, hwt, hunr, hfix, hord, -⟩ := hF
  refine ⟨hcu, fun x => by simp [hδ], hwt, fun w hw => hunr w fun ⟨v, hv, hov⟩ => hw ⟨v, ?_, hov⟩, hfix, hord, hb⟩
  rcases hv with hv | hv
  · exact Or.inl hv
  · simp [Datum.AuxiliaryPlaceSet₂] at hv
end chi
end ArtinGaloisProofs.TwistedFormsAreAnchors
