import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FlatConnection.MaximalIndependentFamily

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {h R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p])
  (v : Module.Basis (Fin R) ℂ_[p] (Fin R → ℂ_[p])) (w : Fin R → ℕ)

theorem fib_sub₂ (σ : padicInertiaSubgroup p) (x y : Fin R → ℂ_[p]) :
    fib p U ζ σ (x - y) = fib p U ζ σ x - fib p U ζ σ y := by
  rw [eq_sub_iff_add_eq, ← fibreAction_add, sub_add_cancel]

theorem inertia_smul_natCast (σ : padicInertiaSubgroup p) (n : ℕ) : σ • (n : ℂ_[p]) = n :=
  map_natCast (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) n

theorem fib_mulVec_comm (H0 : Subgroup (padicInertiaSubgroup p)) (Tz : Matrix (Fin R) (Fin R) ℂ_[p])
    (hT : ∀ l, Tz.mulVec (v l) = (w l : ℂ_[p]) • v l)
    (hv : ∀ l, ∀ σ ∈ H0, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l) (σ : padicInertiaSubgroup p) (hσ : σ ∈ H0)
    (x : Fin R → ℂ_[p]) : fib p U ζ σ (Tz.mulVec x) = Tz.mulVec (fib p U ζ σ x) := by
  apply v.equivFun.injective
  rw [equivFun_fib_eq_chi_pow_mul_smul U ζ v w H0 hv σ hσ, equivFun_mulVec_eigenbasis v w Tz hT, equivFun_mulVec_eigenbasis v w Tz hT, equivFun_fib_eq_chi_pow_mul_smul U ζ v w H0 hv σ hσ]
  funext l
  rw [inertia_smul_mul₅, inertia_smul_natCast, mul_left_comm]

theorem mem_of_chi_smul_fib_sub_mem (hp : 3 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (Tz : Matrix (Fin R) (Fin R) ℂ_[p]) (hw : ∀ l, w l ≤ 1) (hT : ∀ l, Tz.mulVec (v l) = (w l : ℂ_[p]) • v l)
    (hv : ∀ l, ∀ σ ∈ H, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l)
    (S : Submodule ℂ_[p] (Fin R → ℂ_[p])) (h1 : ∀ x ∈ S, Tz.mulVec x ∈ S)
    (h2 : ∀ σ ∈ H, ∀ x ∈ S, fib p U ζ σ x ∈ S) (x : Fin R → ℂ_[p])
    (hx : ∀ σ ∈ H, chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ x - x ∈ S) : x ∈ S := by
  have hw' := fun l => Nat.le_one_iff_eq_zero_or_eq_one.1 (hw l)
  have e0 : ∀ σ ∈ H, ∀ x, v.equivFun (fib p U ζ σ (x - Tz.mulVec x)) =
      fun l => σ • v.equivFun (x - Tz.mulVec x) l := fun σ hσ x => by
    rw [equivFun_fib_eq_chi_pow_mul_smul U ζ v w H hv σ hσ, map_sub, equivFun_mulVec_eigenbasis v w Tz hT]
    funext l
    rcases hw' l with h | h <;> simp [h, inertia_smul_zero₄]
  have e1 : ∀ σ ∈ H, ∀ x, v.equivFun (fib p U ζ σ (Tz.mulVec x)) =
      chi p (σ : padicAbsGaloisGroup p) • fun l => σ • v.equivFun (Tz.mulVec x) l := fun σ hσ x => by
    rw [equivFun_fib_eq_chi_pow_mul_smul U ζ v w H hv σ hσ, equivFun_mulVec_eigenbasis v w Tz hT]
    funext l
    rcases hw' l with h | h <;> simp [h, inertia_smul_zero₄]
  have hc := fib_mulVec_comm U ζ v w H Tz hT hv
  let S' := S.map v.equivFun.toLinearMap
  have hm : ∀ x, v.equivFun x ∈ S' ↔ x ∈ S := fun x =>
    ⟨fun ⟨y, hy, e⟩ => v.equivFun.injective e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  have hst : ∀ σ ∈ H, ∀ f ∈ S', (fun y => σ • f y) ∈ S' := by
    rintro σ hσ _ ⟨y, hy, rfl⟩
    have a0 := (hm _).2 (h2 σ hσ _ (sub_mem hy (h1 y hy)))
    have a1 := S'.smul_mem (chi p (σ : padicAbsGaloisGroup p))⁻¹ ((hm _).2 (h2 σ hσ _ (h1 y hy)))
    rw [e0 σ hσ] at a0
    rw [e1 σ hσ, inv_smul_smul₀ (chi_inertia_ne_zero₂ p σ)] at a1
    convert add_mem a0 a1 using 1
    funext l
    rw [Pi.add_apply, ← inertia_smul_add₃, ← Pi.add_apply (v.equivFun _), ← map_add, sub_add_cancel]
    rfl
  have b0 : x - Tz.mulVec x ∈ S := (hm _).1 (mem_of_chi_pow_smul_sub_mem hp hH S' hst one_ne_zero _ fun σ hσ => by
    rw [pow_one, ← e0 σ hσ, ← map_smul, ← map_sub, hm, fib_sub₂, hc σ hσ]
    convert sub_mem (hx σ hσ) (h1 _ (hx σ hσ)) using 1
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub]
    abel)
  have b1 : Tz.mulVec x ∈ S := (hm _).1 (mem_of_chi_pow_smul_sub_mem hp hH S' hst two_ne_zero _ fun σ hσ => by
    rw [pow_two, mul_smul, ← e1 σ hσ, ← map_smul, ← map_sub, hm, hc σ hσ, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    exact h1 _ (hx σ hσ))
  simpa using add_mem b0 b1
end

theorem torsionPoint_fibre_mod_weight_one₂ (hJ : SenMatrixOnTorsionFibre p) (hp : 3 ≤ p) {d e R : ℕ} {act c up U T} (hB : Bare p d e R act c up U T)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {m q : ℕ} (E : Matrix (Fin R) (Fin m) ℂ_[p]) (W : Matrix (Fin R) (Fin q) ℂ_[p])
    (La : Matrix (Fin m) (Fin R) ℂ_[p]) (g : ℂ_[p]) (hg : g ≠ 0) (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℂ_[p])
    (h1 : La * E = g • (1 : Matrix (Fin m) (Fin m) ℂ_[p])) (h2 : La * W = 0) (hTW : T.map (evZ p ζ) * W = W)
    (hTE : ∀ y, ∃ z, (T.map (evZ p ζ)).mulVec (E.mulVec y) = W.mulVec z)
    (hE : ∀ σ ∈ H, ∀ y, ∃ z, fib p U ζ σ (E.mulVec y) = E.mulVec ((cc σ).mulVec fun j => σ • y j) + W.mulVec z)
    (hW : ∀ σ ∈ H, ∀ y, ∃ z, fib p U ζ σ (W.mulVec y) = W.mulVec z) :
    (∀ b : Matrix (Fin R) (Fin m) ℂ_[p], (∀ σ ∈ H, ∀ y, ∃ z z', chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ (b.mulVec y) -
      b.mulVec ((cc σ).mulVec fun j => σ • y j) = E.mulVec z + W.mulVec z') →
      ∀ y, ∃ z z', b.mulVec y = E.mulVec z + W.mulVec z') ∧
    ∀ Ω : Matrix (Fin m) (Fin m) ℂ_[p],
      (∀ σ ∈ H, chi p (σ : padicAbsGaloisGroup p) ^ 2 • (cc σ * Ω.map fun a => σ • a) = Ω * cc σ) → Ω = 0 := by
  obtain ⟨⟨H0, v, w, hH0, hv⟩, h3⟩ := hJ hp d e R act c up U T hB ζ hζ
  generalize T.map (evZ p ζ) = Tz at *
  have hT := fun l => (hv l).2.1
  have hv' : ∀ l, ∀ σ ∈ H ⊓ H0, _ := fun l σ hσ => (hv l).2.2 σ hσ.2
  have hH' : IsOpen ((H ⊓ H0 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hH0
  have hTW' : ∀ z, Tz.mulVec (W.mulVec z) = W.mulVec z := fun z => by rw [Matrix.mulVec_mulVec, hTW]
  obtain ⟨E', hE'⟩ : ∃ E' : Matrix (Fin R) (Fin m) ℂ_[p], ∀ y, E'.mulVec y = E.mulVec y - Tz.mulVec (E.mulVec y) :=
    ⟨E - Tz * E, fun y => by rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]⟩
  have hTE' : Tz * E' = 0 := Matrix.mulVec_injective (funext fun y => by
    obtain ⟨z, hz⟩ := hTE y
    rw [← Matrix.mulVec_mulVec, hE', Matrix.mulVec_sub, hz, hTW', sub_self, Matrix.zero_mulVec])
  have hL : ∀ y, La.mulVec (E'.mulVec y) = g • y := fun y => by
    obtain ⟨z, hz⟩ := hTE y
    rw [hE', hz, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, h2, Matrix.zero_mulVec,
      sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hinj : Function.Injective E'.mulVec := fun y y' h => smul_right_injective _ hg (by
    show g • y = g • y'
    rw [← hL, ← hL, h])
  have hf : ∀ σ ∈ H ⊓ H0, ∀ y, fib p U ζ σ (E'.mulVec y) = E'.mulVec ((cc σ).mulVec fun j => σ • y j) := by
    intro σ hσ y
    obtain ⟨z, hz⟩ := hE σ hσ.1 y
    rw [hE', hE', fib_sub₂, fib_mulVec_comm U ζ v w _ Tz hT hv' σ hσ, hz, Matrix.mulVec_add, hTW']
    abel
  have hcol : ∀ σ ∈ H ⊓ H0, ∀ j, fib p U ζ σ (fun r => E' r j) = fun r => (E' * cc σ) r j := by
    intro σ hσ j
    have h1 : (fun k => σ • (Pi.single j 1 : Fin m → ℂ_[p]) k) = Pi.single j 1 := by
      funext k
      rw [Pi.single_apply]
      split_ifs
      exacts [smul_one σ, inertia_smul_zero₄ σ]
    have := hf σ hσ (Pi.single j 1)
    rwa [h1, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  refine ⟨fun b hb y => ?_, fun Ω hΩ => (h3 _ m E' cc hH' hinj hTE' hcol).2 Ω fun σ hσ => hΩ σ hσ.1⟩
  let S := LinearMap.range (E.mulVecLin.coprod W.mulVecLin)
  have hS : ∀ y z, E.mulVec y + W.mulVec z ∈ S := fun y z => ⟨(y, z), rfl⟩
  have hle := le_span_fixed_vectors_of_stable₂ p (H ⊓ H0) (imageCoordinateSubmodule v E') (by
    simpa using smul_mem_imageCoordinateSubmodule U ζ v w (H ⊓ H0) (H ⊓ H0) _ hT hv' E' cc hTE' hcol)
  let G := v.equivFun.toLinearMap ∘ₗ E'.mulVecLin
  have hG : Function.Injective G := v.equivFun.injective.comp hinj
  have hsp : Submodule.span ℂ_[p] {f | f ∈ imageCoordinateSubmodule v E' ∧ ∀ σ ∈ H ⊓ H0, ∀ y, σ • f y = f y} ≤
      Submodule.map G (S.comap b.mulVecLin) := by
    rw [Submodule.span_le]
    rintro u ⟨hu, hfix⟩
    obtain ⟨x, rfl⟩ := (mem_imageCoordinateSubmodule v E' u).1 hu
    refine ⟨x, mem_of_chi_smul_fib_sub_mem U ζ v w hp _ hH' Tz (fun l => (hv l).1) hT hv' S ?_ ?_ (b.mulVec x) fun σ hσ => ?_, rfl⟩
    · rintro _ ⟨⟨y, z⟩, rfl⟩
      obtain ⟨z', hz⟩ := hTE y
      have := hS 0 (z' + z)
      rwa [Matrix.mulVec_zero, zero_add, Matrix.mulVec_add, ← hz, ← hTW' z, ← Matrix.mulVec_add] at this
    · rintro σ hσ _ ⟨⟨y, z⟩, rfl⟩
      obtain ⟨z1, hz1⟩ := hE σ hσ.1 y
      obtain ⟨z2, hz2⟩ := hW σ hσ.1 z
      have := hS ((cc σ).mulVec fun j => σ • y j) (z1 + z2)
      rwa [Matrix.mulVec_add, ← add_assoc, ← hz1, ← hz2, ← fibreAction_add] at this
    · have h4 : (cc σ).mulVec (fun j => σ • x j) = x := by
        apply hinj
        apply v.equivFun.injective
        rw [← hf σ hσ, equivFun_fib_mulVec U ζ v w _ _ hT hv' E' hTE' σ hσ x]
        exact funext (hfix σ hσ)
      obtain ⟨z, z', hz⟩ := hb σ hσ.1 x
      rw [h4] at hz
      exact hz ▸ hS z z'
  obtain ⟨x, ⟨⟨z, z'⟩, hz⟩, hxa⟩ := hsp (hle ((mem_imageCoordinateSubmodule v E' _).2 ⟨y, rfl⟩))
  rw [← hG hxa]
  exact ⟨z, z', hz.symm⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Fl
