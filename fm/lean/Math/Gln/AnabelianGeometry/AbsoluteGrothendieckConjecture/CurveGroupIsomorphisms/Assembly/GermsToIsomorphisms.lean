import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem germIsomorphism_false_of_preservesCuspClasses (hK : IsoPreservesCuspClasses p) : IsomOverOpenSubgroupFromFields p False := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' n' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ φ hX hX' ho ho' hn h3 h3' hφ hG
  exact groupIsoFromFieldIsoPosCusps_holds p hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho ho'
    (hn.resolve_left id) h3 h3' hφ
    (hK hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho ho' h3 h3' hφ hG).1 hG

theorem germIsomorphism_true_of_preservesCuspClasses (hK : IsoPreservesCuspClasses p) (h0 : IsomTheoremCompleteCurves p) : IsomOverOpenSubgroupFromFields p True := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' n' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ φ hX hX' ho ho' _ h3 h3' hφ hG
  rcases Nat.eq_zero_or_pos n' with hn | hn
  · obtain ⟨-, e, -⟩ :=
      hK hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho ho' h3 h3' hφ hG
    subst e
    subst hn
    exact h0 hp G1 F ρ1 g x M b S π a ε G1' F' ρ1' g' x' M' b' S' π' a' ε' σ φ hX hX' ho ho' (by omega) (by omega)
      hφ hG
  · exact germIsomorphism_false_of_preservesCuspClasses hK hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho ho'
      (Or.inr hn) h3 h3' hφ hG

theorem curveIsomorphism_of_germIsomorphism {c : Prop} (hI : IsomOverOpenSubgroupFromFields p c) : Isom p c := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' n' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ hX hX' ho hσ hn h3 h3'
  have h := isomorphism_hypotheses_hold p
  have hZ := centralisers_torsion_holds p
  have hQ := cuspSectionOpenSubgroup_holds p
  have hU := field_isomorphisms_holds p
  have ho' : IsOpen (G1' : Set (padicAbsGaloisGroup p)) := by
    have : (G1' : Set (padicAbsGaloisGroup p)) = (fun τ => σ⁻¹ * τ * σ) ⁻¹' (G1 : Set (padicAbsGaloisGroup p)) := by
      ext τ
      have := hσ (σ⁻¹ * τ * σ)
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
      simpa [mul_assoc] using this.symm
    rw [this]
    exact ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨c1, c2, c3⟩ := grp_eps_cus_of_isCurveW hX
  obtain ⟨d1, d2, d3⟩ := grp_eps_cus_of_isCurveW hX'
  have hT : ∀ τ : G1, ∃ T, Ind π π (a τ) T (ρ1 τ) := fun τ => (hX.2.2.2.2.2.2.2.1 τ).2.2
  have hT' : ∀ τ : G1', ∃ T, Ind π' π' (a' τ) T (ρ1' τ) := fun τ => (hX'.2.2.2.2.2.2.2.1 τ).2.2
  constructor
  · intro φ hφ hO
    obtain ⟨⟨ψ, Ψ, k1, k2⟩, k3⟩ := hI hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho
      ho' hn h3 h3' hφ ⟨⊤, isOpen_univ, fun τ τ' _ e => hO τ τ' e⟩
    refine ⟨ψ, ⟨⟨k1, fun τ τ' e z => ?_, (hU M F n x b S π ε M' F' n' x' b' S' π' ε' σ ψ c1 c2 c3 d1 d2 d3 k1).2 Ψ φ k2
      (cusp_generator_ne_one h hZ hQ hp hX ho h3) (cusp_generator_ne_one h hZ hQ hp hX' ho' h3')⟩, Ψ, k2⟩, ?_⟩
    · obtain ⟨T, t1⟩ := hT τ
      obtain ⟨T', t2⟩ := hT' τ'
      obtain ⟨u, hu⟩ := hO τ τ' e
      obtain ⟨δ, -, t3⟩ := exists_induces_trans_of_conj (φ1 := φ) d1.2.1
        (induces_trans (induces_trans (ind_symm t1) k2) t2) u fun y => by
          obtain ⟨y, rfl⟩ := (ρ1 τ).surjective y
          rw [hu]
          simp
      have t4 := fieldEquiv_eq_of_induces_of_eq_on_kernelField k2 t3 (k3 _ _ _ _ k1 k2 (fun s => by
        obtain ⟨s, rfl⟩ := (τ : padicAbsGaloisGroup p).surjective s
        rw [← (hX.2.2.2.2.2.2.2.1 τ).1 s]
        show a' τ' (ψ ((a τ : M ≃+* M).symm (a τ _))) = _
        rw [RingEquiv.symm_apply_apply, k1 s, (hX'.2.2.2.2.2.2.2.1 τ').1, e]
        simp) t3)
      conv_lhs => rw [t4]
      show a' τ' (ψ ((a τ : M ≃+* M).symm (a τ _))) = _
      rw [RingEquiv.symm_apply_apply]
    · rintro ψ1 ⟨l1, Ψ1, l2⟩
      exact fieldEquiv_eq_of_induces_of_eq_on_kernelField l2 k2 (k3 _ _ _ _ l1.1 l2 k1 k2)
  · intro ψ hψ
    obtain ⟨Ψ, φ, k1, -, k3⟩ := (hU M F n x b S π ε M' F' n' x' b' S' π' ε' σ ψ c1 c2 c3 d1 d2 d3 hψ.1).1 hψ.2.2.1
      hψ.2.2.2
    refine ⟨φ, k1, fun τ τ' e => ?_, fun φ1 => ⟨fun ⟨Ψ1, l⟩ => exists_conj_of_ind c1.2.1 k3 l, fun ⟨t, ht⟩ => ?_⟩⟩
    · obtain ⟨T, t1⟩ := hT τ
      obtain ⟨T', t2⟩ := hT' τ'
      have t3 := induces_trans t1 k3
      have t4 : RingEquiv.trans (a τ) ψ = ψ.trans (a' τ') := RingEquiv.ext (hψ.2.1 τ τ' e)
      rw [t4] at t3
      exact exists_conj_of_ind c1.2.1 (induces_trans k3 t2) t3
    · obtain ⟨δ, -, l⟩ := exists_induces_trans_of_conj d1.2.1 k3 t ht
      exact ⟨_, l⟩

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
