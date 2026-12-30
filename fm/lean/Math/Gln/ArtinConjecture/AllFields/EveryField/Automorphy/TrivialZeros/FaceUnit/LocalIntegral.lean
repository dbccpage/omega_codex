import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.Fubini
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.BoundaryTwist
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.Weights
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter MC MC.MainConjecturePropagation.ThetaPropagation Iwasawa
open Gal (wildLev)
open ArtinSoluble.L.Op (Witt)
open scoped An
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {v : B.PrimesAboveP F.K} (𝒯 : An.Torus v.K) (a b : ℕ)
  {A C : Type} [CommRing A] [CommRing C] [Algebra (Witt p) A] [L.HasQuad v.K]

theorem exists_box (τ : 𝔬.Cyc A) (ψ : 𝕆 (Witt p) →+* LaurentRing₃ A) (h : ∀ s, ψ (𝕆.of _ s) = algebraMap _ _ s) : ∃ m : B.PrimesAboveP F.K → Set ((L.Loc.Z2 p)ˣ × (L.Loc.Z2 p)ˣ) → LaurentRing₃ A,
    (∀ v, Kron.IsDist .univ (m v)) ∧ (∀ U : B.PrimesAboveP F.K → Set _, (∀ v, IsClopen (U v)) → 𝔬.kapDist a b τ (Set.univ.pi U) = ∏ v, m v (U v)) ∧
    ∀ U, m v U = ψ (An.Diag.inf 𝒯 _ (EF.Op.kappa (𝔬.M v) 𝔨.s (a + 1) (b + 1) 𝒯.S (Witt p) U)) := by
  let _ := 𝔬.alg
  have root := EF.Op.Bd.CentralCharacter₄.root 𝔬.𝔰 𝔫.X
  refine ⟨_, fun v => (ArtinAllFieldsProofs.KappaDistributionProduct.isUnitDist_fac 𝔬.M (a + 1) (b + 1) τ.1.𝔟 τ.1.s 𝔨.Q root v).dist, (ArtinAllFieldsProofs.KappaDistributionProduct.kappaAll_spec 𝔬.M (a + 1) (b + 1) τ.1.𝔟 τ.1.s 𝔨.Q root).2, ?_⟩
  rw [← 𝔬.s_eq]
  refine kappa_bd 𝒯 (𝔬.M v) 𝔬.𝔰.s (a + 1) (b + 1) 𝔨.Q (root v) (τ.1.𝔟 v) (fun u n => ?_) ψ h
  obtain ⟨π, _, -, c, k⟩ := localIdele_spec₂ 𝔬 v
  rw [← τ.1.unit v u n, τ.2, An.Core.d_eps c 𝔫.X (k u).2 𝒯 (k u).1]; rfl

omit [Fact (7 ≤ p)] in
theorem exists_stage (φ : Witt p →+* C) {e : ℕ} (nil : (p : C) ^ e = 0) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra (Witt p) A), IsNilpotent (p : A) ∧
    Function.Surjective (algebraMap (Witt p) A) ∧ maximalIdeal _ ^ e ≤ RingHom.ker (algebraMap (Witt p) A) ∧ RingHom.ker (algebraMap (Witt p) A) ≤ RingHom.ker φ := by
  have gen {W : Type} [CommRing W] (I : Ideal W) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra W A), Function.Surjective (algebraMap W A) ∧ RingHom.ker (algebraMap W A) = I :=
    ⟨W ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  obtain ⟨A, i, j, s, k⟩ := gen (maximalIdeal (Witt p) ^ e)
  have := k.ge (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p (Witt p)) e)
  rw [RingHom.mem_ker, map_pow, map_natCast] at this
  refine ⟨A, i, j, ⟨e, this⟩, s, k.ge, k.le.trans ?_⟩
  rwa [EF.Op.WittRing.max_eq, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, map_natCast]

set_option synthInstance.maxHeartbeats 200000 in
theorem map_kap (Φ : 𝔸 (Witt p) ((wildLev F).H × (wildLev F).H) →+* C) (φ : 𝕆 (Witt p) →+* C) (η : (wildLev F).H × (wildLev F).H →* C)
    (hφ : ∀ x, Φ (algebraMap _ _ x) = φ x) (hη : ∀ g, Φ (of _ g) = η g) {e : ℕ} (nil : (p : C) ^ e = 0) {O : OpenSubgroup _} (tr : ∀ g ∈ O, η g = 1)
    (S : Subring C) (le : ∀ x, φ x ∈ S) (h : ∀ u ≠ v, ∀ z, η (pos 𝔬 (Pi.mulSingle u z)) ∈ S) :
    ∃ c ∈ S, Φ (𝔬.kap a b) = c * ArtinAllFields.Cx.integ (fun U => φ (An.Diag.inf 𝒯 _ (EF.Op.kappa (𝔬.M v) 𝔨.s (a + 1) (b + 1) 𝒯.S (Witt p) U)))
      fun z => φ (algebraMap _ _ (padicIntHom p (Witt p) (nu 𝔬 a b (Pi.mulSingle v z)).1)) * η (pos 𝔬 (Pi.mulSingle v z)) := by
  obtain ⟨A, _, _, nil, on, k₁, k₂⟩ := exists_stage (φ.comp (algebraMap (Witt p) _)) nil
  let _ := ((algebraMap (Witt p) A).comp (padicIntHom p (Witt p))).toAlgebra
  obtain ⟨τ⟩ := 𝔬.nonempty_cyc A nil
  obtain ⟨ψ, e₁, e₂⟩ : ∃ ψ : 𝕆 (Witt p) →+* LaurentRing₃ A, (∀ s, ψ (𝕆.of _ s) = algebraMap _ _ s) ∧ ∀ k x, LaurentRing₃.coeff k (ψ x) = algebraMap _ A (x.coeff k) :=
    An.Diag.exists_laurent _ k₁
  obtain ⟨su, ι, hι⟩ := exists_factor on e₂ φ k₂
  obtain ⟨m, d, box, here⟩ := exists_box 𝔬 𝒯 a b τ ψ e₁
  have zp (x : ℤ_[p]) : φ (algebraMap _ _ (padicIntHom p (Witt p) x)) = ι (algebraMap _ _ x) := by
    rw [← hι, ← 𝕆.of_C, e₁]
    exact congrArg ι ((congrArg (HahnSeries.ofPowerSeries ℤ A) (PowerSeries.map_C _ _)).trans (HahnSeries.ofPowerSeries_C _))
  obtain ⟨sm, eq⟩ := map_meas p Φ ι (fun g m => (hη g).trans (tr g m)) (unitDist 𝔬 a b τ).dist (pos_smooth 𝔬 O) (nu_smooth 𝔬 a b nil) (θ := 𝔬.kap a b) fun g => by
    rw [hφ, ← hι]
    exact congrArg ι (HahnSeries.ext (funext fun k => (e₂ k _).trans (kap_spec 𝔬 a b nil τ O g k)))
  have mul (x y) : pos 𝔬 (x * y) = pos 𝔬 x * pos 𝔬 y := by simp only [pos, (cens_mul_and_part_eq_one 𝔬).2.1, Prod.fst_mul, Prod.snd_mul, map_mul, ← mul_inv, Prod.mk_mul_mk]
  replace le : ∀ x, ι x ∈ S := su.forall.2 fun x => (hι x).symm ▸ le x
  simp only [hη] at sm eq
  simp only [zp]
  simp only [← hι, ← here, eq]
  exact fubini (unitDist 𝔬 a b τ).dist d box ι (χ := ((ι.comp (algebraMap ℤ_[p] _)).toMonoidHom.comp (Units.coeHom _)).comp (nu 𝔬 a b) * η.comp (.mk' _ mul)) sm S le v
    fun u n z => S.mul_mem (le _) (h u n z)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
