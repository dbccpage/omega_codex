import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.HeckeStabilityRestriction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.RightTranslates
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainModelHeckeStable₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem rightTranslate_mem_span₂ {K : Type} [Field K] [NumberField K] {n : ℕ} {φ χ : RamanujanSelberg.G K n → ℂ} (hχ : χ ∈ ArtinGalois.Aut.SatakeSpan φ)
    (h : RamanujanSelberg.G K n) : (fun g => χ (g * h)) ∈ ArtinGalois.Aut.SatakeSpan φ := by
  suffices e : ArtinGalois.Aut.SatakeSpan φ ≤ (ArtinGalois.Aut.SatakeSpan φ).comap (LinearMap.funLeft ℂ ℂ (fun g : RamanujanSelberg.G K n => g * h)) from e hχ
  refine Submodule.span_le.2 ?_
  rintro ψ ⟨hs, hc, hsat⟩
  refine Submodule.subset_span ⟨hs, ArtinGaloisProofs.EllipticFormTranslates.cusp_tr hc h, ?_⟩
  filter_upwards [hsat, ArtinGaloisProofs.EllipticFormTranslates.eventually_localComponent_mem_integral h] with v hv hk a ha using ArtinGaloisProofs.EllipticFormTranslates.sat_tr (hv a ha) h hk

variable {B : Base} (D : Datum B)

abbrev pI : AdeleRing (𝓞 D.K) D.K →+* InfiniteAdeleRing D.K := RingHom.fst _ _
abbrev pF : AdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K := RingHom.snd _ _

theorem ext2 {A C : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K)} (h1 : (pI D).mapMatrix A = (pI D).mapMatrix C)
    (h2 : (pF D).mapMatrix A = (pF D).mapMatrix C) : A = C :=
  Matrix.ext fun a b => Prod.ext (congrFun (congrFun h1 a) b) (congrFun (congrFun h2 a) b)

theorem isFin_iff {u : FiniteAdelicGL₁₁ D} {h : RamanujanSelberg.G D.K D.N} :
    IsFinPartA D u h ↔ (pI D).mapMatrix h.val = 1 ∧ (pF D).mapMatrix h.val = u.val := by
  constructor
  · exact fun e => ⟨Matrix.ext fun a b => (e a b).1.trans Matrix.one_apply.symm, Matrix.ext fun a b => (e a b).2⟩
  · exact fun e a b => ⟨(congrFun (congrFun e.1 a) b).trans Matrix.one_apply, congrFun (congrFun e.2 a) b⟩

theorem isFin_exists (u : FiniteAdelicGL₁₁ D) : ∃ h, IsFinPartA D u h := by
  let m : FiniteAdelicGL₁₁ D → Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K) :=
    fun u => Matrix.of fun a b => (((1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) a b), u.val a b)
  have hm : ∀ v w : FiniteAdelicGL₁₁ D, v * w = 1 → m v * m w = 1 := fun v w e => by
    have e1 : ∀ x : FiniteAdelicGL₁₁ D, (pI D).mapMatrix (m x) = 1 := fun x => Matrix.ext fun a b => rfl
    have e2 : ∀ x : FiniteAdelicGL₁₁ D, (pF D).mapMatrix (m x) = x.val := fun x => Matrix.ext fun a b => rfl
    refine ext2 D ?_ ?_
    · rw [map_mul, map_one, e1, e1, mul_one]
    · rw [map_mul, map_one, e2, e2, ← Units.val_mul, e, Units.val_one]
  exact ⟨⟨m u, m u⁻¹, hm _ _ (mul_inv_cancel u), hm _ _ (inv_mul_cancel u)⟩,
    (isFin_iff D).2 ⟨Matrix.ext fun a b => rfl, Matrix.ext fun a b => rfl⟩⟩

theorem isFinPartA_finA (u : FiniteAdelicGL₁₁ D) : IsFinPartA D u (adelicOfFinitePart D u) := Classical.epsilon_spec (isFin_exists D u)

theorem isFin_mul {u u' : FiniteAdelicGL₁₁ D} {h h' : RamanujanSelberg.G D.K D.N} (e : IsFinPartA D u h) (e' : IsFinPartA D u' h') :
    IsFinPartA D (u * u') (h * h') := by
  rw [isFin_iff] at e e' ⊢
  rw [Units.val_mul, map_mul, map_mul, e.1, e'.1, e.2, e'.2, mul_one, Units.val_mul]
  exact ⟨rfl, rfl⟩

theorem isFin_unique {u : FiniteAdelicGL₁₁ D} {h h' : RamanujanSelberg.G D.K D.N} (e : IsFinPartA D u h) (e' : IsFinPartA D u h') : h = h' :=
  Units.ext (Matrix.ext fun a b => Prod.ext ((e a b).1.trans (e' a b).1.symm) ((e a b).2.trans (e' a b).2.symm))

theorem isFin_comm {u : FiniteAdelicGL₁₁ D} {h g : RamanujanSelberg.G D.K D.N} (e : IsFinPartA D u g)
    (hh : ∀ a b, (h.val a b).2 = if a = b then 1 else 0) : h * g = g * h := by
  rw [isFin_iff] at e
  have h2 : (pF D).mapMatrix h.val = 1 := Matrix.ext fun a b => (hh a b).trans Matrix.one_apply.symm
  refine Units.ext (ext2 D ?_ ?_)
  · simp only [Units.val_mul, map_mul, e.1, mul_one, one_mul]
  · simp only [Units.val_mul, map_mul, h2, mul_one, one_mul]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)}

omit [Module ℂ V] in
theorem shift (s : Finset (FiniteAdelicGL₁₁ D ⧸ U)) (hs : ∀ u : U, ∀ c, c ∈ s → u • c ∈ s) (F : RamanujanSelberg.G D.K D.N → V)
    (hF : ∀ u ∈ U, ∀ h x, IsFinPartA D u h → F (x * h) = F x) (u : U) {h : RamanujanSelberg.G D.K D.N}
    (hh : IsFinPartA D u.1 h) (x : RamanujanSelberg.G D.K D.N) :
    ∑ c ∈ s, F (x * h * adelicOfFinitePart D c.out) = ∑ c ∈ s, F (x * adelicOfFinitePart D c.out) := by
  refine Finset.sum_nbij' (fun c => u • c) (fun c => u⁻¹ • c) (fun c hc => hs u c hc) (fun c hc => hs u⁻¹ c hc)
    (fun c _ => inv_smul_smul u c) (fun c _ => smul_inv_smul u c) fun c _ => ?_
  have e : u • c = ((u.1 * c.out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) := by
    conv_lhs => rw [← c.out_eq']
    rfl
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * c.out)
  have e2 : adelicOfFinitePart D ((u • c).out) = h * adelicOfFinitePart D c.out * adelicOfFinitePart D k.1 := by
    rw [e, hk]
    exact isFin_unique D (isFinPartA_finA D _) (isFin_mul D (isFin_mul D hh (isFinPartA_finA D _)) (isFinPartA_finA D _))
  rw [e2, ← mul_assoc, ← mul_assoc]
  exact (hF k.1 k.2 _ _ (isFinPartA_finA D _)).symm

theorem stable (j : DworkFamily.St.Qb →+* ℂ) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) (t : FiniteAdelicGL₁₁ D) (hfin : (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite) {i : ℕ}
    {ω ω' : Alt D V i} (hω : ω ∈ Coch D j ρi U φ i) (hR : IsHeckeImageCochain D U t ω ω') : ω' ∈ Coch D j ρi U φ i := by
  have hX : ∀ X x, ω' X x = ∑ c ∈ hfin.toFinset, ω X (x * adelicOfFinitePart D (Quotient.out c)) := fun X x => by
    rw [hR X x, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hs : ∀ u : U, ∀ c, c ∈ hfin.toFinset → u • c ∈ hfin.toFinset := fun u c hc => by
    rw [Set.Finite.mem_toFinset] at hc ⊢
    exact (MulAction.mapsTo_smul_orbit u _) hc
  refine ⟨fun X hXk => ?_, fun X ℓ => ?_, fun X u hu h x hh => ?_, fun k hk h hh X x => ?_⟩
  · funext x
    simp [hX, hω.1 X hXk]
  · have e : (fun x => ℓ (ω' X x)) = ∑ c ∈ hfin.toFinset, fun x => ℓ (ω X (x * adelicOfFinitePart D (Quotient.out c))) := by
      funext x
      simp [hX, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun c _ => rightTranslate_mem_span₂ (hω.2.1 X ℓ) _
  · rw [hX, hX]
    exact shift D hfin.toFinset hs (ω X) (hω.2.2.1 X) ⟨u, hu⟩ hh x
  · rw [hX, hX, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hω.2.2.2 k hk h hh, mul_assoc, mul_assoc, isFin_comm D (isFinPartA_finA D _) hh.1]

end ArtinGaloisProofs.CochainModelHeckeStable₂

theorem ArtinGalois.HarmonicFormComparison.cochainModelHeckeStable_holds : ArtinGalois.HarmonicFormComparison.CochainModelHeckeStable := by
  unfold ArtinGalois.HarmonicFormComparison.CochainModelHeckeStable
  intro _ B D _ j wt V _ _ σ ρi _ _ U Uw S f A hn hL _ _ _ _ _ t i ω ω' hω hR
  exact ArtinGaloisProofs.CochainModelHeckeStable₂.stable D j ρi _ t (ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL t) hω hR
