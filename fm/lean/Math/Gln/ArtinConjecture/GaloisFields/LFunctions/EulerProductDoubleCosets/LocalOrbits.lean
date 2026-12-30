import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductDoubleCosets.GlobalSum
import Gln.ArtinConjecture.GaloisFields.Adeles.DoubleCosets.FiniteFibres
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6eul
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} (Λ : Lvl X)

theorem smul_mk' {w : RamanujanSelberg.Pl K} (x : Λ.J w) (b : GL (Fin N) (w.adicCompletion K)) :
    (x • (b : LocalLevelQuotient Λ w)) = (((x : GL (Fin N) (w.adicCompletion K)) * b : GL (Fin N) (w.adicCompletion K)) : LocalLevelQuotient Λ w) :=
  rfl

def Orb (γ : FiniteAdelicGeneralLinear₂ K N) (w : RamanujanSelberg.Pl K) : Set (LocalLevelQuotient Λ w) :=
  MulAction.orbit (Λ.J w) ((cpt w γ : GL (Fin N) (w.adicCompletion K)) : LocalLevelQuotient Λ w)

theorem doubleCoset_eq_iff_forall_mem_orbit (g γ : FiniteAdelicGeneralLinear₂ K N) :
    DoubleCoset.mk X.U X.U g = DoubleCoset.mk X.U X.U γ ↔ ∀ w, θ Λ g w ∈ Orb Λ γ w := by
  rw [eq_comm, DoubleCoset.eq]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩ w
    refine ⟨⟨cpt w h, (Λ.mem h).1 hh w⟩, ?_⟩
    show (((cpt w h * cpt w γ : GL (Fin N) (w.adicCompletion K))) : LocalLevelQuotient Λ w) =
      ((cpt w (h * γ * k) : GL (Fin N) (w.adicCompletion K)) : LocalLevelQuotient Λ w)
    rw [QuotientGroup.eq, map_mul, map_mul, inv_mul_cancel_left]
    exact (Λ.mem k).1 hk w
  · intro H
    choose x hx using H
    obtain ⟨h, hh⟩ := glue (fun w => (x w : GL (Fin N) (w.adicCompletion K)))
      (Filter.Eventually.of_forall fun w => (Λ.le w).2 ((Λ.le w).1 (x w).2))
    have hU : h ∈ X.U := (Λ.mem h).2 fun w => by rw [hh]; exact (x w).2
    refine ⟨h, hU, (h * γ)⁻¹ * g, ?_, (mul_inv_cancel_left (h * γ) g).symm⟩
    rw [Λ.mem]; intro w
    have := hx w
    simp only [θ] at this
    rw [smul_mk', QuotientGroup.eq] at this
    rw [map_mul, map_inv, map_mul, hh]; exact this

theorem orb_o {w : RamanujanSelberg.Pl K} : MulAction.orbit (Λ.J w) (o Λ w) = {o Λ w} := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    show x • ((1 : GL (Fin N) (w.adicCompletion K)) : LocalLevelQuotient Λ w) = o Λ w
    rw [smul_mk', mul_one, mk_eq_o]; exact x.2
  · rintro rfl; exact MulAction.mem_orbit_self _

theorem norm_det_eq_of_mem_orbit (γ : FiniteAdelicGeneralLinear₂ K N) {w : RamanujanSelberg.Pl K} (y : LocalLevelQuotient Λ w) (hy : y ∈ Orb Λ γ w) :
    ‖y.out.val.det‖ = ‖(cpt w γ).val.det‖ := by
  obtain ⟨x, rfl⟩ := hy
  show ‖(x • ((cpt w γ : GL (Fin N) (w.adicCompletion K)) : LocalLevelQuotient Λ w)).out.val.det‖ = _
  rw [smul_mk']
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (Λ.J w) ((x : GL (Fin N) (w.adicCompletion K)) * cpt w γ)
  rw [hk]
  simp only [Units.val_mul, Matrix.det_mul, norm_mul, norm_det_eq_one_of_mem_J Λ x.2, norm_det_eq_one_of_mem_J Λ k.2, one_mul, mul_one]

theorem fiber_fin (c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) :
    {a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U | DoubleCoset.mk X.U X.U a.out = c}.Finite :=
  ArtinGalois.HeckeEigenStandardLevel.doubleCosetFinite_holds K N X.U X.opn X.cptU c

theorem orb_fin (γ : FiniteAdelicGeneralLinear₂ K N) (w : RamanujanSelberg.Pl K) : (Orb Λ γ w).Finite := by
  let m : LocalLevelQuotient Λ w → FiniteAdelicGeneralLinear₂ K N ⧸ X.U := fun y => lift Λ (Function.update (θ Λ γ) w y)
  have hfx : ∀ y, {w' | Function.update (θ Λ γ) w y w' ≠ o Λ w'}.Finite := fun y =>
    ((θ_fin Λ γ).union (Set.finite_singleton w)).subset fun w' hw' => by
      by_cases h : w' = w
      · exact Or.inr h
      · left; simpa [Function.update_of_ne h] using hw'
  have hθ : ∀ y, θ Λ (m y).out = Function.update (θ Λ γ) w y := fun y => θ_lift Λ _ (hfx y)
  refine Set.Finite.of_finite_image (f := m) ((fiber_fin (DoubleCoset.mk X.U X.U γ)).subset ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    show DoubleCoset.mk X.U X.U (m y).out = DoubleCoset.mk X.U X.U γ
    rw [doubleCoset_eq_iff_forall_mem_orbit, hθ]
    intro w'
    by_cases h : w' = w
    · subst h; rw [Function.update_self]; exact hy
    · rw [Function.update_of_ne h]; exact MulAction.mem_orbit_self _
  · intro y _ y' _ hyy
    have h2 : Function.update (θ Λ γ) w y = Function.update (θ Λ γ) w y' := by
      rw [← hθ, ← hθ]; exact congrArg (fun a => θ Λ (Quotient.out a)) hyy
    simpa using congrFun h2 w

end ArtinGaloisProofs.z6eul
