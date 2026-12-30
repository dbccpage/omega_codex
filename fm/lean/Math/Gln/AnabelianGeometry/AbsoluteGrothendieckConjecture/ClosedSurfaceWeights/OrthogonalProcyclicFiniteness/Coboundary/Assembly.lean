import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.ShapiroForMeasures

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem pairwiseCoboundary_of_lin_orbit_ind (hlin : crossedMapKillingInvariantsLemma p) (horb : coboundaryOrbitLemma p) (hind : existsCosetSpaceIndicator p) :
    pairwiseRestrictionH1Zero p := by
  intro F _ _ _ _ _ _ g a b k c H i j u hu
  classical
  have H' := H
  obtain ⟨hP, hS, -, -, -⟩ := H'
  apply hlin F (Cyc (c i)) u hu (c j)
  apply horb F (Cyc (c i)) u hu (c j)
  intro V hV hCV fV hfV t N hz
  obtain ⟨g', a', b', hS'⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g, a, b, hS⟩ V hV
  obtain ⟨ℓ, hℓ, hd⟩ := exists_surfaceForm_eq_eval p hS' hz
  have hvan := padicPairingVanishing_holds p F g a b k c H i j V hV hCV g' a' b' hS' t N hz ℓ hℓ hd
  let U' : Subgroup F :=
    { carrier := {x | x ∈ V ∧ PadicInt.toZMod (ℓ x) = 0}
      mul_mem' := fun {x y} hx hy => ⟨V.mul_mem hx.1 hy.1, by
        rw [hℓ.2 _ hx.1 _ hy.1, map_add, hx.2, hy.2, add_zero]⟩
      one_mem' := ⟨V.one_mem, by rw [padicHom_map_one p hℓ, map_zero]⟩
      inv_mem' := fun {x} hx => ⟨V.inv_mem hx.1, by
        rw [padicHom_map_inv p hℓ hx.1, map_neg, hx.2, neg_zero]⟩ }
  have hmem : ∀ x, x ∈ U' ↔ x ∈ V ∧ PadicInt.toZMod (ℓ x) = 0 := fun x => Iff.rfl
  have hU'V : U' ≤ V := fun x hx => ((hmem x).1 hx).1
  have hU'o : IsOpen (U' : Set F) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hx' := (hmem x).1 hx
    have hcont : ContinuousAt ℓ x := hℓ.1.continuousAt (hV.mem_nhds hx'.1)
    have hev := hcont.eventually ((IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_toZMod₂ p) (ℓ x))
    filter_upwards [hV.mem_nhds hx'.1, hev] with y hy1 hy2
    exact (hmem y).2 ⟨hy1, hy2.trans hx'.2⟩
  have hCU' : Cyc (c i) ≤ U' := fun x hx => (hmem x).2 ⟨hCV hx, by rw [hvan x hx, map_zero]⟩
  obtain ⟨f', hf'⟩ := hind F (Cyc (c i)) U' hU'o hCU'
  obtain ⟨hHom', -⟩ := shapiroForMeasures_holds p F (Cyc (c i)) u hu U' U' le_rfl hU'o hCU' f' f' hf' hf'
  obtain ⟨-, htr⟩ := shapiroForMeasures_holds p F (Cyc (c i)) u hu V U' hU'V hU'o hCU' fV f' hfV hf'
  have : Finite (F ⧸ U') := U'.quotient_finite_of_isOpen hU'o
  have : U'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have h1 : u 1 f' = 0 := by
    have := hHom'.2 1 U'.one_mem 1 U'.one_mem
    rw [mul_one] at this
    linear_combination -this
  let ϕ : U'.subgroupOf V →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (u ((x : V) : F) f')
      map_one' := by simp [h1]
      map_mul' := fun x y => by
        simp only [Subgroup.coe_mul]
        have e := hHom'.2 _ (Subgroup.mem_subgroupOf.mp x.2) _ (Subgroup.mem_subgroupOf.mp y.2)
        simp only at e
        rw [e, ofAdd_add] }
  have e1 : u (t⁻¹ * c j ^ N * t) fV = Multiplicative.toAdd (ϕ.transfer ⟨_, hz⟩) :=
    htr ϕ (fun x => rfl) ⟨_, hz⟩
  rw [e1]
  obtain ⟨g'', a'', b'', hS''⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g, a, b, hS⟩ U' hU'o
  exact transferModP_holds p F hP V U' hU'V hU'o g' g'' a' b' a'' b'' hS' hS'' ℓ ⟨_, hz⟩ hℓ hd
    (fun x hx => ((hmem x).1 hx).2) (fun h => u h f') hHom' ϕ (fun x => rfl)

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
