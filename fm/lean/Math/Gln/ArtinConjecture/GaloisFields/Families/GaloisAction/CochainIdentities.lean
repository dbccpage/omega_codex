import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LevelStability02
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisPOperator
open ArtinGalois.Fam CategoryTheory
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M}

section conj
variable (T : FiniteAdelicGL₁₁ D ≃* FiniteAdelicGL₁₁ D) (Q : M →ₗ[R] M)
  (hU : ∀ u, T u ∈ U ↔ u ∈ U) (hQ : ∀ v u : U, T v.1 = u.1 → ∀ x, Q (ρ v x) = ρ u (Q x))
  (F : Fu D U ρ →ₗ[R] Fu D U ρ) (hF : ∀ f g, (F f).1 (T g) = Q (f.1 g))
include hU

theorem reps_map {t u0 : FiniteAdelicGL₁₁ D} (hu0 : u0 ∈ U) {Rs : Finset (FiniteAdelicGL₁₁ D)} (h : IsReps D U t Rs) :
    IsReps D U (u0 * T t) (Rs.image T) := by
  have hUs : ∀ u ∈ U, T.symm u ∈ U := fun u hu => (hU _).1 (by simpa using hu)
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨u, hu, u', hu', rfl⟩ := h.1 x hx
    exact ⟨T u * u0⁻¹, mul_mem ((hU u).2 hu) (inv_mem hu0), T u', (hU u').2 hu', by
      simp only [map_mul]; group⟩
  · rintro y ⟨u, hu, u', hu', rfl⟩
    have he : T.symm (u * (u0 * T t) * u') = T.symm (u * u0) * t * T.symm u' := by
      apply T.injective; simp only [map_mul, MulEquiv.apply_symm_apply]; group
    obtain ⟨x, ⟨hx, hxU⟩, huniq⟩ := h.2 (T.symm (u * (u0 * T t) * u'))
      ⟨_, hUs _ (mul_mem hu hu0), _, hUs _ hu', he⟩
    refine ⟨T x, ⟨Finset.mem_image_of_mem T hx, ?_⟩, ?_⟩
    · have := (hU _).2 hxU
      rwa [map_mul, map_inv, MulEquiv.apply_symm_apply] at this
    · rintro z ⟨hz, hzU⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hz
      rw [huniq x' ⟨hx', (hU _).1 (by rwa [map_mul, map_inv, MulEquiv.apply_symm_apply])⟩]

include hF

theorem fn_comm_of_doubleCoset_conj {t : FiniteAdelicGL₁₁ D} {m m' : FiniteAdelicGL₁₁ D → M →ₗ[R] M} {ψ ψ' : FuR D U ρ ⟶ FuR D U ρ}
    (hex : ∃ Rs, IsReps D U t Rs) (hψ : IsDoubleCosetOperator D U ρ t m ψ) (hψ' : IsDoubleCosetOperator D U ρ (T t) m' ψ')
    (hm : ∀ u ∈ U, ∀ u' ∈ U, ∀ x, m' (T (u * t * u')) (Q x) = Q (m (u * t * u') x)) (f : Fu D U ρ) :
    Rep.fn D ψ' (F f) = F (Rep.fn D ψ f) := by
  obtain ⟨Rs, hRs⟩ := hex
  have h2 : IsReps D U (T t) (Rs.image T) := by
    simpa using reps_map T hU (one_mem U) hRs
  refine Subtype.ext (funext fun g' => ?_)
  obtain ⟨g, rfl⟩ := T.surjective g'
  rw [hψ' _ h2, hF, hψ _ hRs, map_sum, Finset.sum_image fun a _ b _ e => T.injective e]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨u, hu, u', hu', rfl⟩ := hRs.1 x hx
  rw [← map_mul T g, hF, hm u hu u' hu']

include hQ

theorem fn_eq_smul_of_dct_conj {t u0 : FiniteAdelicGL₁₁ D} (hu0 : u0 ∈ U) {A A' : M →ₗ[R] M} {s : R} {ψ ψ' : FuR D U ρ ⟶ FuR D U ρ}
    (hex : ∃ Rs, IsReps D U t Rs ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ U) (hψ : IsDoubleCosetOperatorOnReps D U ρ t A ψ)
    (hψ' : IsDoubleCosetOperatorOnReps D U ρ (u0 * T t) A' ψ')
    (hA : ∀ x, ρ ⟨u0⁻¹, inv_mem hu0⟩ (A' (Q x)) = s • Q (A x)) (f : Fu D U ρ) :
    Rep.fn D ψ' (F f) = s • F (Rep.fn D ψ f) := by
  obtain ⟨Rs, hRs, hxt⟩ := hex
  have key : ∀ x, T x * (u0 * T t)⁻¹ = T (x * t⁻¹) * u0⁻¹ := fun x => by rw [map_mul, map_inv]; group
  have hxt' : ∀ x ∈ Rs.image T, x * (u0 * T t)⁻¹ ∈ U := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [key]
    exact mul_mem ((hU _).2 (hxt x hx)) (inv_mem hu0)
  refine Subtype.ext (funext fun g' => ?_)
  obtain ⟨g, rfl⟩ := T.surjective g'
  show _ = s • (F (Rep.fn D ψ f)).1 (T g)
  rw [hψ' _ (reps_map T hU hu0 hRs) hxt', hF, hψ _ hRs hxt, map_sum, Finset.smul_sum,
    Finset.sum_image fun a _ b _ e => T.injective e]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos (hxt x hx), dif_pos (hxt' _ (Finset.mem_image_of_mem T hx)), ← map_mul T g, hF]
  have e : (⟨T x * (u0 * T t)⁻¹, hxt' _ (Finset.mem_image_of_mem T hx)⟩ : U) =
      ⟨T (x * t⁻¹), (hU _).2 (hxt x hx)⟩ * ⟨u0⁻¹, inv_mem hu0⟩ := Subtype.ext (key x)
  rw [e, map_mul]
  show ρ _ (ρ _ (A' _)) = s • Q (ρ _ (A _))
  rw [hA, map_smul, hQ ⟨x * t⁻¹, hxt x hx⟩ ⟨T (x * t⁻¹), (hU _).2 (hxt x hx)⟩ rfl]

end conj

theorem cochain_comm {G : Type} [Group G] {V : Rep R G} (σ : G →* G) (φ : Rep.res σ V ⟶ V) (ψ ψ' : V ⟶ V) (s : R)
    (h : ∀ f, ψ'.hom.toLinearMap (φ.hom.toLinearMap f) = s • φ.hom.toLinearMap (ψ.hom.toLinearMap f)) :
    groupCohomology.cochainsMap σ φ ≫ (groupCohomology.cochainsFunctor R G).map ψ' =
      s • ((groupCohomology.cochainsFunctor R G).map ψ ≫ groupCohomology.cochainsMap σ φ) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun g => ?_)
  exact h (x fun k => σ (g k))

theorem absNorm_rel {γ : AbsGaloisRat} {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : ArtinGaloisProofs.LevelGaloisStability.Rel hγ w w') :
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal := by
  let e : D.K ≃+* D.K := RingEquiv.ofBijective (gRes D γ hγ)
    ⟨(gRes D γ hγ).injective, fun y => ArtinGaloisProofs.LevelGaloisStability.gRes_surj hγ y⟩
  let eO : 𝓞 D.K ≃+* 𝓞 D.K := RingOfIntegers.mapRingEquiv e
  have hm : w'.asIdeal = w.asIdeal.map (eO : 𝓞 D.K →+* 𝓞 D.K) := by
    refine Ideal.ext fun y => ?_
    rw [Ideal.map_comap_of_equiv, Ideal.mem_comap]
    exact (hr (eO.symm y) y (by
      have h1 := congrArg (fun z : 𝓞 D.K => (z : D.K)) (eO.apply_symm_apply y)
      exact h1.symm)).symm
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv w.asIdeal w'.asIdeal eO hm).toEquiv).symm

end ArtinGaloisProofs.GaloisPOperator
