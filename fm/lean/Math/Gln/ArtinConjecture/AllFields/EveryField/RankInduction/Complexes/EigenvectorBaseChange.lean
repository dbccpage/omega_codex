import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.InductionComplexes
open CategoryTheory TensorProduct
variable {R R' : Type} [CommRing R] [CommRing R'] {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ}

theorem cyc (c : Vec Y j) (f : Y ⟶ Y') : (Y'.d j (j + 1)).hom ((f.f j).hom c.v) = 0 :=
  (congrArg (·.hom c.v) (f.comm j (j + 1))).trans ((congrArg _ c.cyc).trans (f.f _).hom.map_zero)

theorem cocyc (c : Vec Y j) (f : Y' ⟶ Y) : (c.ℓ ∘ₗ (f.f j).hom) ∘ₗ (Y'.d (j - 1) j).hom = 0 := by
  rw [LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← f.comm, ModuleCat.hom_comp, ← LinearMap.comp_assoc, c.cocyc]; rfl

theorem proj_pair {c : Vec Y j} {e} (h : c.IsProj e) {x} (hx : (Y.d j (j + 1)).hom x = 0) {l : Y.X j →ₗ[R] R} (hl : l ∘ₗ (Y.d (j - 1) j).hom = 0) :
    l ((e.f j).hom x) = c.ℓ x * l c.v := by
  obtain ⟨a, b, k⟩ := h.eq
  simpa [k, hx] using LinearMap.congr_fun hl (a.hom x)

theorem val_eq {c c' : Vec Y j} {e} (h : c.IsProj e) (h' : c'.IsProj e) (f) : c.val f = c'.val f := by
  have a := (proj_pair h c.cyc (cocyc c f)).symm.trans (proj_pair h' c.cyc (cocyc c f))
  have b := (proj_pair h (cyc c' f) c'.cocyc).symm.trans (proj_pair h' (cyc c' f) c'.cocyc)
  simpa [Vec.one, Vec.val] using a.trans ((mul_comm _ _).trans b)

theorem vec_iso (c : Vec Y j) (e : Y ≅ Y') : ∃ c' : Vec Y' j, ∀ f f', f ≫ e.hom = e.hom ≫ f' → c'.val f' = c.val f ∧ (c.IsProj f → c'.IsProj f') := by
  have i (x) : (e.inv.f j).hom ((e.hom.f j).hom x) = x := congrArg (fun f => (f.f j).hom x) e.hom_inv_id
  refine ⟨⟨_, _, cyc c e.hom, cocyc c e.inv, (congrArg c.ℓ (i _)).trans c.one⟩, fun f f' k => ?_⟩
  obtain rfl := e.inv_comp_eq.2 k
  refine ⟨by simp [Vec.val, i], fun ⟨up, a, b, k⟩ => ⟨fun i l => ?_, e.inv.f _ ≫ a ≫ e.hom.f _, e.inv.f _ ≫ b ≫ e.hom.f _, ?_⟩⟩
  · obtain ⟨h, u, a, b, s, t, k⟩ := up i l
    refine ⟨h, u, e.inv.f _ ≫ a ≫ e.hom.f _, e.inv.f _ ≫ b ≫ e.hom.f _, e.inv.f _ ≫ s, t ≫ e.hom.f _, ?_⟩
    rw [show RingHom.ker (RingHom.id R) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot] at k ⊢
    simpa using congrArg (e.inv.f i ≫ · ≫ e.hom.f i) k
  · simp [k]; ext; simp

theorem vec_tens (c : Vec Y j) (φ : R →+* R') : ∃ c' : Vec ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y) j,
    ∀ f, c'.val ((ArtinAllFields.OperatorCalculus.tens φ).cx.map f) = φ (c.val f) ∧ (c.IsProj f → c'.IsProj ((ArtinAllFields.OperatorCalculus.tens φ).cx.map f)) := by
  let := φ.toAlgebra
  obtain ⟨l, hl⟩ : ∃ l : R' ⊗[R] Y.X j →ₗ[R'] R', ∀ x, l (1 ⊗ₜ x) = algebraMap R R' (c.ℓ x) := ⟨(Algebra.linearMap R R' ∘ₗ c.ℓ).liftBaseChange R', by simp⟩
  have a : (Y.d j (j + 1)).hom.baseChange R' (1 ⊗ₜ c.v) = 0 := by simp [c.cyc]
  have b : l ∘ₗ (Y.d (j - 1) j).hom.baseChange R' = 0 := by ext x; simpa [hl] using congrArg (algebraMap R R') (LinearMap.congr_fun c.cocyc x)
  have d : (c.ℓ.smulRight c.v).baseChange R' = l.smulRight (1 ⊗ₜ c.v) := by ext; simp [hl]
  refine ⟨⟨(1 : R') ⊗ₜ[R] c.v, l, a, b, (hl _).trans (by simp [c.one])⟩, fun f => ⟨hl _, fun ⟨up, a, b, k⟩ =>
    ⟨fun i l => (ArtinAllFields.OperatorCalculus.tens φ).rankAt ?_, (ArtinAllFields.OperatorCalculus.tens φ).F.map a, (ArtinAllFields.OperatorCalculus.tens φ).F.map b, ModuleCat.hom_ext ?_⟩⟩⟩
  · obtain ⟨h, u, a, b, s, t, k⟩ := up i l
    exact ⟨h, u.map φ, a, b, s, t, Submodule.smul_mono_left (bot_le (α := Ideal R)) k⟩
  · have := congrArg (·.hom.baseChange R') k
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.baseChange_add, LinearMap.baseChange_comp, d] at this
    exact this

end ArtinAllFields.EF.RankInduction₂.InductionComplexes
