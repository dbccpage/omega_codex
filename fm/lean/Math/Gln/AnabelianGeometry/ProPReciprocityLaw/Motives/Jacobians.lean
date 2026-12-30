import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Countable
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.JacobiansChevalleyWeil
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.JacobiansClasses
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.JacobiansTorus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Forms.Rigidity Jacobians
open Forms.Prym (Torus IsSemilinear)
open Finsupp (linearCombination single)

theorem Jacobians.IsAbelJacobi.exists_inverse {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {α : Place ℂ F → Torus τ} (h : IsAbelJacobi α) :
    ∃ j : Torus τ →+ ProPGrothendieck.FW.Pic ℂ F, Function.Injective j ∧
      ∀ D : Divisor ℂ F, D.degree = 0 → j (linearCombination ℤ α D) = divisorClass D := by
  choose E hE sum using h.jacobi
  have key (a) {D : Divisor ℂ F} (hD : D.degree = 0) :
      divisorClass (E a) = divisorClass D ↔ a = linearCombination ℤ α D := by
    rw [← sub_eq_zero, ← map_sub, divisorClass_eq_zero_iff, ← h.abel _ (by simp [hD, hE]), map_sub, sum,
      sub_eq_zero]
  exact ⟨.mk' (fun a => divisorClass (E a)) fun a b => by
    rw [← map_add, key _ (by simp [hE]), map_add, sum, sum],
    fun a b hab => ((key a (hE b)).1 hab).trans (sum b), fun D hD => (key _ hD).2 rfl⟩

theorem jacobiansExist (p : ℕ) [Fact p.Prime] : JacobiansExist p := by
  intro F _ _ hF
  have := (isFunctionField_iff ℂ F).2 ⟨IntermediateField.fg_top_iff.1 hF.1, hF.2⟩
  obtain ⟨g, τ, α, h⟩ := exists_isAbelJacobi F
  obtain ⟨j, injective, hj⟩ := h.exists_inverse
  obtain ⟨b, hb⟩ : ∃ b : (Fin (g + g) → ℚ_[p]) →+ ProPGrothendieck.FW.To ℂ F, ∀ v, (b v).1 = j (tatePoint τ v) :=
    ⟨(j.comp (tatePoint τ)).codRestrict _ fun v => j.isOfFinAddOrder (isOfFinAddOrder_tatePoint h.mem v),
      fun _ => rfl⟩
  have push {σ : ℂ ≃+* ℂ} {s : F ≃+* F} (hs : IsSemilinear σ s) {Φ : Torus τ → Torus τ}
      (hΦ : ∀ D : Divisor ℂ F, D.degree = 0 →
        Φ (linearCombination ℤ α D) = linearCombination ℤ α (D.mapDomain hs.points))
      {v w} (hv : Φ (tatePoint τ v) = tatePoint τ w) : ProPGrothendieck.FW.Ph s.symm.toRingHom (b v) (b w) := by
    obtain ⟨D, hD, sum⟩ := h.jacobi (tatePoint τ v)
    exact pushForward_divisorClass hs (D := D) (by rw [hb, ← sum, hj D hD])
      (by rw [hb, ← hv, ← sum, hΦ D hD, hj _ (by simpa)])
  refine ⟨g, τ, b, h.mem, fun v => ?_, fun x n hx => ?_, fun s => ?_, ?_, fun S G hS hG lift β β' => ?_⟩
  · rw [← tatePoint_eq_zero_iff h.mem, ← map_eq_zero_iff j injective, ← hb, ZeroMemClass.coe_eq_zero]
  · obtain ⟨D, hD⟩ := divisorClass_surjective x.1
    have torsion : p ^ n • divisorClass D = 0 := hD ▸ congrArg Subtype.val hx
    have sum := hj D (Forms.Prym.TorsionClasses.degree_eq_zero_of_nsmul_mem (n := p ^ n)
      (by rwa [← divisorClass_eq_zero_iff, map_nsmul]))
    rw [← sum, ← map_nsmul, map_eq_zero_iff j injective] at torsion
    exact (exists_tatePoint_eq torsion).imp fun v hv => Subtype.ext (by rw [hb, hv, sum, hD])
  · have hs : IsSemilinear (.refl ℂ) s.toRingEquiv := s.commutes
    obtain ⟨Ψ, ⟨M, hM⟩, hΨ⟩ := h.exists_endomorphism hs
    obtain ⟨M, rfl⟩ := Matrix.toLin'.surjective M
    obtain ⟨φ, hφ⟩ := exists_intMatrix (M := M) hM
    refine ⟨φ, ⟨M, hφ⟩, fun v => push hs hΨ (map_tatePoint_of_linear hM hφ v), fun hg finite free ζ hζ => ?_⟩
    have points (v w) : Ψ (α v - α w) = α (hs.points v) - α (hs.points w) := by
      have := hΨ (single v 1 - single w 1) (by simp)
      rw [Finsupp.linearCombination_mapDomain, LinearMap.map_sub, LinearMap.map_sub] at this
      simpa using this
    obtain ⟨z, ne, hz⟩ := h.chevalleyWeil (s := s) (M := M) hM points hg finite (fun v => free (placeEquiv v)) hζ
    exact isLieEigenvalue h.mem hφ ne hz
  · obtain ⟨X, finite, hX⟩ := h.exists_finite_equivariant
    have near : ∀ᶠ s in globalGalois F, ∀ x ∈ X, s x = x :=
      finite.eventually_all.2 fun x _ => Filter.mem_iInf_of_mem x (Filter.mem_principal_self _)
    filter_upwards [near] with s fixed σ (hs : IsSemilinear σ s)
    obtain ⟨u, Φ, hu, one, hΦ, takes⟩ := hX σ s hs fixed
    refine ⟨_, Adelic.isTateMatrix p hu one, fun v => push hs (fun D _ => ?_) (map_tatePoint_of_takes takes v)⟩
    rw [Jacobians.map_linearCombination, hΦ, Finsupp.linearCombination_mapDomain]
  · obtain ⟨⟨y, hy⟩, z, hz⟩ := exists_null_eq (τ := τ) β, exists_null_eq (τ := τ) β'
    rw [hy, hz]
    exact isAlgebraic_of_countable S G _ hS hG ((h.countable_conjugates y z).mono (Set.image_mono lift))

end MainClauses.AnabelianReciprocity.ProP.Motives
