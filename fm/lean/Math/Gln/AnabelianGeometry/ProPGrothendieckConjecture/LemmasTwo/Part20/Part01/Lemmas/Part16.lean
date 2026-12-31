import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part15

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {O N : Subgroup Q} {ψ : O →* ℂ_[p]} {d : O} {θ : ℂ_[p]} {n a : ℕ} {D : Subgroup Q}
  {𝓞 : Set (Subgroup Q)} {ϖ : End ℚ_[p] (NewForms₂ p N ((d : Q) ^ a))} (S : j2S O N ψ d θ n)
  (W : j2W O N d θ a D 𝓞 ϖ)

theorem thetaPart_comp_of_comp_eq {k : MulAut Q} (K : j2K O N k) (g g' : NewForms₂ p N ((d : Q) ^ a)) (e : g'.1 ∘ k = g.1) :
    (j2a S g').1 ∘ k = (j2a S g).1 := by
  funext x
  simp only [j2a, thetaPartOfRationalForm, Function.comp_apply]
  rw [← e]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hν := K.nn _ (pow_mem d.2 i)
  have : k ((d : Q) ^ i * x * ((d : Q) ^ i)⁻¹) = (k ((d : Q) ^ i) * ((d : Q) ^ i)⁻¹) *
      ((d : Q) ^ i * k x * ((d : Q) ^ i)⁻¹) * (k ((d : Q) ^ i) * ((d : Q) ^ i)⁻¹)⁻¹ := by
    rw [map_mul, map_mul, map_inv]; group
  rw [Function.comp_apply, this, (mem_newForms_iff.1 g'.2).cj hν]

include S in
theorem conj_generator_compatible_automorphism : j2K O N (MulAut.conj (d : Q)) :=
  ⟨(continuous_const.mul continuous_id).mul continuous_const,
    fun x => by rw [MulAut.conj_apply, O.mul_mem_cancel_right (inv_mem d.2), O.mul_mem_cancel_left d.2],
    fun y hy => by
      rw [MulAut.conj_apply]
      exact (S.ke (d * ⟨y, hy⟩ * d⁻¹ * ⟨y, hy⟩⁻¹)).2 (by
        have h1 := j2_ne ψ d
        have h2 := j2_ne ψ ⟨y, hy⟩
        rw [map_mul, map_mul, map_mul, map_inv, map_inv]
        field_simp)⟩

def coordinateEndExtendedByZero (F : End ℂ_[p] (formEigenspace N (d : Q) θ)) (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) :
    End ℚ_[p] (NewForms₂ p N ((d : Q) ^ a)) where
  toFun g := j2c W φ (F (j2a S g))
  map_add' g g' := by
    have : j2a S (g + g') = j2a S g + j2a S g' := Subtype.ext (funext fun x => by
      change thetaPartOfRationalForm (d : Q) θ n (g.1 + g'.1) x = thetaPartOfRationalForm (d : Q) θ n g.1 x + thetaPartOfRationalForm (d : Q) θ n g'.1 x
      simp only [thetaPartOfRationalForm, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib])
    rw [this, map_add]
    exact Subtype.ext (funext fun x => map_add φ _ _)
  map_smul' r g := by
    have : j2a S (r • g) = algebraMap ℚ_[p] ℂ_[p] r • j2a S g := Subtype.ext (funext fun x => by
      change thetaPartOfRationalForm (d : Q) θ n (r • g.1) x = algebraMap ℚ_[p] ℂ_[p] r * thetaPartOfRationalForm (d : Q) θ n g.1 x
      simp only [thetaPartOfRationalForm, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    rw [this, map_smul]
    exact Subtype.ext (funext fun x => by
      change φ (algebraMap ℚ_[p] ℂ_[p] r * (F (j2a S g)).1 x) = r • φ ((F (j2a S g)).1 x)
      rw [← Algebra.smul_def, map_smul])

theorem coordinateEndExtendedByZero_commutes (F : End ℂ_[p] (formEigenspace N (d : Q) θ)) (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) {k : MulAut Q}
    (K : j2K O N k) (hF : ∀ u : formEigenspace N (d : Q) θ, (F ⟨u.1 ∘ k, j2_kl S K u.2⟩).1 = (F u).1 ∘ k) :
    CommutesWithMap (coordinateEndExtendedByZero S W F φ) k := by
  intro g g' e
  funext x
  change φ ((F (j2a S g')).1 (k x)) = φ ((F (j2a S g)).1 x)
  have h1 := congrFun (hF (j2a S g')) x
  have h2 : (⟨(j2a S g').1 ∘ k, j2_kl S K (j2a S g').2⟩ : formEigenspace N (d : Q) θ) = j2a S g :=
    Subtype.ext (thetaPart_comp_of_comp_eq S K g g' e)
  rw [h2] at h1
  rw [h1]
  rfl

include W in
theorem j2_main : ∃ π : End ℂ_[p] (IR.TwistedFirstCohomology ψ),
    (∀ c : ContinuousTwistedCocycles ψ, ((∀ x ∈ D, j2R S.le c.1 x = 0) → π (Submodule.Quotient.mk c) = 0) ∧
      ((∀ A ∈ 𝓞, ∀ x ∈ A, j2R S.le c.1 x = 0) →
        π (Submodule.Quotient.mk c) = Submodule.Quotient.mk c)) ∧
    (∀ k : MulAut Q, j2K O N k → CommutesWithMap ϖ k → ∀ (ck : O → O) A, (∀ y, (ck y).1 = k y) → IsActionOnCohomology ψ ck A →
      Commute π A) ∧
    ∀ (f : End ℂ_[p] (IR.TwistedFirstCohomology ψ)) (𝒦 : Set (MulAut Q)), (∀ k ∈ 𝒦, j2K O N k ∧
        ∀ (ck : O → O) A, (∀ y, (ck y).1 = k y) → IsActionOnCohomology ψ ck A → Commute f A) →
      (∀ T : End ℚ_[p] (NewForms₂ p N ((d : Q) ^ a)), (∀ k ∈ 𝒦, CommutesWithMap T k) → CommutesWithMap T (MulAut.conj (d : Q)) →
        Commute T ϖ) → Commute f π := by
  obtain ⟨Ξ, hΞ⟩ := j2_eq S
  obtain ⟨P, hP, hPa⟩ := j2_pi W S
  have hOn : ∀ (k : MulAut Q), j2K O N k → ∀ (ck : O → O) (A : End ℂ_[p] (IR.TwistedFirstCohomology ψ)),
      (∀ y, (ck y).1 = k y) → IsActionOnCohomology ψ ck A → ∀ ξ, (Ξ (A ξ)).1 = (Ξ ξ).1 ∘ k := by
    intro k K ck A h on ξ
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    obtain ⟨c', e1, e2⟩ := on c
    rw [e2, hΞ, hΞ, e1]
    exact (comp_mem_cocycles_and_restrictExtendByZero_comp S K ck h c.2).2
  refine ⟨Ξ.symm.toLinearMap ∘ₗ P ∘ₗ Ξ.toLinearMap, fun c => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · have : P (Ξ (Submodule.Quotient.mk c)) = 0 := Subtype.ext (isPartAtSubgroup_unique W (P _).2
      (0 : formEigenspace N (d : Q) θ).2 (hP _) ⟨fun x hx => by rw [hΞ, h x hx]; rfl, fun _ _ _ _ => rfl⟩)
    change Ξ.symm (P (Ξ (Submodule.Quotient.mk c))) = 0
    rw [this, map_zero]
  · have : P (Ξ (Submodule.Quotient.mk c)) = Ξ (Submodule.Quotient.mk c) :=
      Subtype.ext (isPartAtSubgroup_unique W (P _).2 (Ξ _).2 (hP _)
        ⟨fun _ _ => rfl, fun A hA x hx => by rw [hΞ]; exact h A hA x hx⟩)
    change Ξ.symm (P (Ξ (Submodule.Quotient.mk c))) = _
    rw [this, Ξ.symm_apply_apply]
  · intro k K ct ck A h on
    refine LinearMap.ext fun ξ => Ξ.injective (Subtype.ext ?_)
    change (Ξ (Ξ.symm (P (Ξ (A ξ))))).1 = (Ξ (A (Ξ.symm (P (Ξ ξ))))).1
    rw [Ξ.apply_symm_apply, hOn k K ck A h on, Ξ.apply_symm_apply]
    refine isPartAtSubgroup_unique W (P _).2 (j2_kl S K (P (Ξ ξ)).2) (hP _) ?_
    rw [hOn k K ck A h on ξ]
    exact isPartAtSubgroup_comp_of_commute W S K ct (hP (Ξ ξ))
  · intro f 𝒦 h𝒦 H
    let F : End ℂ_[p] (formEigenspace N (d : Q) θ) := Ξ.toLinearMap ∘ₗ f ∘ₗ Ξ.symm.toLinearMap
    have hF : ∀ k (hk : k ∈ 𝒦) (u : formEigenspace N (d : Q) θ),
        (F ⟨u.1 ∘ k, j2_kl S (h𝒦 k hk).1 u.2⟩).1 = (F u).1 ∘ k := by
      intro k hk u
      have K := (h𝒦 k hk).1
      let Ck : End ℂ_[p] (formEigenspace N (d : Q) θ) :=
        { toFun := fun u => ⟨u.1 ∘ k, j2_kl S K u.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let A : End ℂ_[p] (IR.TwistedFirstCohomology ψ) := Ξ.symm.toLinearMap ∘ₗ Ck ∘ₗ Ξ.toLinearMap
      have on : IsActionOnCohomology ψ (fun y => ⟨k y, (K.oo y).2 y.2⟩) A := fun c => by
        have z := comp_mem_cocycles_and_restrictExtendByZero_comp S K (fun y => ⟨k y, (K.oo y).2 y.2⟩) (fun _ => rfl) c.2
        refine ⟨⟨_, z.1⟩, rfl, Ξ.injective (Subtype.ext ?_)⟩
        change (Ξ (Ξ.symm (Ck (Ξ (Submodule.Quotient.mk c))))).1 = _
        rw [Ξ.apply_symm_apply, hΞ, z.2]
        change (Ξ (Submodule.Quotient.mk c)).1 ∘ k = _
        rw [hΞ]
      have c2 : f (A (Ξ.symm u)) = A (f (Ξ.symm u)) :=
        LinearMap.congr_fun ((h𝒦 k hk).2 _ A (fun _ => rfl) on).eq (Ξ.symm u)
      have a1 : A (Ξ.symm u) = Ξ.symm (Ck u) := by
        change Ξ.symm (Ck (Ξ (Ξ.symm u))) = _
        rw [Ξ.apply_symm_apply]
      change (Ξ (f (Ξ.symm (Ck u)))).1 = _
      rw [← a1, c2]
      change (Ξ (Ξ.symm (Ck (Ξ (f (Ξ.symm u)))))).1 = _
      rw [Ξ.apply_symm_apply]
      rfl
    have hFd : ∀ u : formEigenspace N (d : Q) θ, (F ⟨u.1 ∘ MulAut.conj (d : Q), j2_kl S (conj_generator_compatible_automorphism S) u.2⟩).1 =
        (F u).1 ∘ MulAut.conj (d : Q) := by
      intro u
      have e : (⟨u.1 ∘ MulAut.conj (d : Q), j2_kl S (conj_generator_compatible_automorphism S) u.2⟩ : formEigenspace N (d : Q) θ) = θ • u :=
        Subtype.ext (funext fun x => u.2.2 x)
      rw [e, map_smul]
      exact funext fun x => ((F u).2.2 x).symm
    have cmT : ∀ φ, Commute (coordinateEndExtendedByZero S W F φ) ϖ := fun φ =>
      H _ (fun k hk => coordinateEndExtendedByZero_commutes S W F φ (h𝒦 k hk).1 (hF k hk)) (coordinateEndExtendedByZero_commutes S W F φ (conj_generator_compatible_automorphism S) hFd)
    have key : ∀ g, isPartAtSubgroup D 𝓞 (F (j2a S g)).1 (F (j2a S (ϖ g))).1 := by
      intro g
      have e : ∀ (φ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) x,
          φ ((F (j2a S (ϖ g))).1 x) = (ϖ (coordinateEndExtendedByZero S W F φ g)).1 x := fun φ x =>
        congrFun (congrArg Subtype.val (LinearMap.congr_fun (cmT φ).eq g)) x
      constructor
      · intro x hx
        refine sub_eq_zero.1 (j2_sep fun φ => ?_)
        rw [map_sub, e, (W.pj _).1 x hx]
        exact sub_self _
      · intro A hA x hx
        exact j2_sep fun φ => by rw [e, (W.pj _).2 A hA x hx]
    have k2 : ∀ g, P (F (j2a S g)) = F (j2a S (ϖ g)) := fun g =>
      Subtype.ext (isPartAtSubgroup_unique W (P _).2 (F _).2 (hP _) (key g))
    refine LinearMap.ext fun ξ => Ξ.injective ?_
    change Ξ (f (Ξ.symm (P (Ξ ξ)))) = Ξ (Ξ.symm (P (Ξ (f ξ))))
    rw [Ξ.apply_symm_apply]
    obtain ⟨r, b, g, hu⟩ := exists_eq_sum_smul_thetaPart W S (Ξ ξ)
    have e1 : Ξ (f ξ) = F (Ξ ξ) := by
      change _ = Ξ (f (Ξ.symm (Ξ ξ)))
      rw [Ξ.symm_apply_apply]
    have e2 : Ξ (f (Ξ.symm (P (Ξ ξ)))) = F (P (Ξ ξ)) := rfl
    rw [e1, e2, hu]
    simp only [map_sum, map_smul, hPa, k2]
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
