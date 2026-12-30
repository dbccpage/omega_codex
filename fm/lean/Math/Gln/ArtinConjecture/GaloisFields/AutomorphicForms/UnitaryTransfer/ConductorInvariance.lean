import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryTransfer.ConductorBound
set_option autoImplicit false
open NumberField
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CuspidalIsomorphismTransfer

theorem rad_uni {A : Type} [CommRing A] {n i : ℕ} (hi : 0 < i) (hin : i < n) (g : GL (Fin n) A)
    (hg : SymplecticTransfer.Rad (fun a : Fin n => if a ≤ (⟨i - 1, by omega⟩ : Fin n) then (1 : ℤ) else 0) g.val) :
    g = RamanujanSelberg.uni (n := n) (i := i) (fun p => g.val p.1.1 p.1.2) := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  show g.val a b = (1 + RamanujanSelberg.blk (n := n) (i := i) (fun p => g.val p.1.1 p.1.2)) a b
  rw [Matrix.add_apply, RamanujanSelberg.blk, Matrix.of_apply]
  by_cases h : (a : ℕ) < i ∧ i ≤ (b : ℕ)
  · rw [dif_pos h, Matrix.one_apply, if_neg (fun e => by subst e; omega), zero_add]
  · rw [dif_neg h, add_zero]
    apply hg
    have hc : ∀ x : Fin n, x ≤ (⟨i - 1, by omega⟩ : Fin n) ↔ (x : ℕ) < i := fun x => by
      rw [Fin.le_def]; simp only; omega
    by_cases ha : (a : ℕ) < i
    · have hb : (b : ℕ) < i := by omega
      simp only [(hc a).2 ha, (hc b).2 hb, le_refl]
    · simp only [show ¬ a ≤ (⟨i - 1, by omega⟩ : Fin n) from fun e => ha ((hc a).1 e), if_false]
      split_ifs <;> norm_num

theorem sc_of {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} {w : RamanujanSelberg.Pl k} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)}
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hs : AutomorphicRepresentationsGL.SC ρ) (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (ArtinGalois.GL.localGeneralLinearRep σ)) : σ.SC := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨-, -, hsc⟩ := hs
  intro i hi hin
  let W := Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → LocalCorrespondence.LF.K (LocalCorrespondence.lf w)) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a}
  let T : Subgroup (AutomorphicComparison.GLv (Fin n) w) :=
    { carrier := {u | ∀ a : σ.V, σ.π u a - a ∈ W}
      one_mem' := fun a => by simp
      mul_mem' := fun {u u'} hu hu' a => by
        have e : σ.π (u * u') a - a = (σ.π u (σ.π u' a) - σ.π u' a) + (σ.π u' a - a) := by
          rw [map_mul, Module.End.mul_apply]; abel
        rw [e]; exact W.add_mem (hu _) (hu' a)
      inv_mem' := fun {u} hu a => by
        have e : σ.π u⁻¹ a - a = -(σ.π u (σ.π u⁻¹ a) - σ.π u⁻¹ a) := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]; abel
        rw [e]; exact W.neg_mem (hu _) }
  have hT : SymplecticTransfer.unipotentRadicalGL (fun a : Fin n => if a ≤ (⟨i - 1, by omega⟩ : Fin n) then (1 : ℤ) else 0) (AdelicSymplecticBasics.Fv k w) ≤ T := by
    refine (Subgroup.closure_le _).2 fun g hg a => ?_
    rw [rad_uni hi hin g hg]
    exact Submodule.subset_span ⟨_, a, rfl⟩
  refine eq_top_iff.2 fun z _ => ?_
  have hz := hsc ⟨i - 1, by omega⟩ ⟨⟨i, hin⟩, by rw [Fin.lt_def]; simp only; omega⟩ (E.symm z)
  have hz' := Submodule.mem_map_of_mem (f := E.toLinearMap) hz
  rw [Submodule.map_span] at hz'
  simp only [LinearEquiv.coe_coe] at hz'
  rw [E.apply_symm_apply z] at hz'
  refine Submodule.span_le.2 ?_ hz'
  rintro _ ⟨_, ⟨u, hu, y', rfl⟩, rfl⟩
  show E (ρ.π u y' - y') ∈ W
  rw [map_sub, hE]
  exact hT hu (E y')
theorem conductorExponentLe_iso {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} {w : AdelicSymplecticBasics.Pl k} {e₀ : ℕ}
    {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (hc : ArtinGalois.GL.ConductorExponentLe e₀ ρ) : ArtinGalois.GL.ConductorExponentLe e₀ ρ' := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨y, y0, hy⟩ := hc
  exact ⟨E y, by simpa using y0, fun g hg hg' => by rw [← hE, hy g hg hg']⟩
end ArtinGaloisProofs.CuspidalIsomorphismTransfer
