import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.FiniteIndexNormalSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Defs


namespace AbsoluteGrothendieck.W77.ScAtEveryPrime
open AbsoluteGrothendieck.W77.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.W77.FormDecomposition AbsoluteGrothendieck.W77.NormBoundLevels
variable {p : ℕ} [Fact p.Prime]

theorem sc_U2 {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (V0 V' : Subgroup X.F) (hV0 : IsOpen (V0 : Set X.F))
    (hV' : IsOpen (V' : Set X.F)) (W : Subgroup (padicAbsGaloisGroup p)) (hW : IsOpen (W : Set (padicAbsGaloisGroup p))) :
    ∃ U2 : Subgroup (padicAbsGaloisGroup p), IsOpen (U2 : Set (padicAbsGaloisGroup p)) ∧ U2.Normal ∧ U2 ≤ W ∧
      ∀ τ : A.G1, (τ : padicAbsGaloisGroup p) ∈ U2 → ∀ g ∈ V0, A.ρ1 τ g * g⁻¹ ∈ V' := by
  have hK : IsCompact (V0 : Set X.F) := (V0.isClosed_of_isOpen hV0).isCompact
  have hΦ : Continuous fun q : A.G1 × X.F => A.ρ1 q.1 q.2 * q.2⁻¹ := A.cont.mul continuous_snd.inv
  have hev : ∀ᶠ τ in 𝓝 (1 : A.G1), ∀ g ∈ (V0 : Set X.F), A.ρ1 τ g * g⁻¹ ∈ V' :=
    hK.eventually_forall_of_forall_eventually fun g _ => by
      have h1 : (fun q : A.G1 × X.F => A.ρ1 q.1 q.2 * q.2⁻¹) (1, g) ∈ (V' : Set X.F) := by
        simp only [map_one, MulAut.one_apply, mul_inv_cancel]
        exact one_mem V'
      exact hΦ.continuousAt.preimage_mem_nhds (hV'.mem_nhds h1)
  obtain ⟨t, hts, hto, h1t⟩ := mem_nhds_iff.1 hev
  have hto' : IsOpen (Subtype.val '' t : Set (padicAbsGaloisGroup p)) := A.G1_open.isOpenMap_subtype_val t hto
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hto'.inter hW)
    ⟨⟨1, h1t, rfl⟩, one_mem W⟩
  refine ⟨H.toSubgroup, H.isOpen, inferInstance, fun x hx => (hH hx).2, fun τ hτ g hg => ?_⟩
  obtain ⟨τ', hτ't, hτ'⟩ := (hH hτ).1
  rw [Subtype.ext hτ'] at hτ't
  exact hts hτ't g hg

theorem sc_gam {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (b : sc_B0 A) (V' : Subgroup X.F) (hV' : IsOpen (V' : Set X.F))
    (hk : ∀ e ∈ b.E0, ∀ w ∈ V', cjAtEveryPrime e w ∈ V') (W : Subgroup (padicAbsGaloisGroup p)) (hW : IsOpen (W : Set (padicAbsGaloisGroup p))) :
    ∃ (U2 : Subgroup (padicAbsGaloisGroup p)) (Γ' : Subgroup b.E0), IsOpen (U2 : Set (padicAbsGaloisGroup p)) ∧ U2 ≤ W ∧ U2 ≤ b.U0 ∧
      Γ'.Normal ∧ Γ'.FiniteIndex ∧ ∀ e : b.E0, e ∈ Γ' ↔ (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ V' ∧ glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ U2 := by
  obtain ⟨U2, ho, hn, hle, hmv⟩ := sc_U2 A b.M.V V' b.M.ex.1 hV' (W ⊓ b.U0) (hW.inter b.U0_open)
  have hρ : ∀ e ∈ b.E0, ∀ w ∈ V', A.ρ1 e.right w ∈ V' := fun e he w hw => by
    have h := hk (SemidirectProduct.inr e.right) ((b.mem0 _).2 ⟨one_mem _, ((b.mem0 e).1 he).2⟩) w hw
    simpa [cjAtEveryPrime] using h
  let Γ' : Subgroup b.E0 :=
    { carrier := {e | (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ V' ∧ glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ U2}
      mul_mem' := fun {a c} ha hc => ⟨mul_mem ha.1 (hρ a a.2 _ hc.1), mul_mem ha.2 hc.2⟩
      one_mem' := ⟨one_mem _, one_mem _⟩
      inv_mem' := fun {a} ha => ⟨hρ _ (inv_mem a.2) _ (inv_mem ha.1), inv_mem ha.2⟩ }
  refine ⟨U2, Γ', ho, fun x hx => (hle hx).1, fun x hx => (hle hx).2, ⟨fun u hu e => ?_⟩, ?_, fun e => Iff.rfl⟩
  · have h2 : glAtEveryPrime ((e : ArithSemidirectProduct₂AtEveryPrime A) * (u : ArithSemidirectProduct₂AtEveryPrime A) * (e : ArithSemidirectProduct₂AtEveryPrime A)⁻¹) ∈ U2 := hn.conj_mem _ hu.2 (glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A))
    refine ⟨?_, h2⟩
    have h3 := mul_mem (hk e e.2 _ hu.1)
      (inv_mem (hmv ((e : ArithSemidirectProduct₂AtEveryPrime A) * (u : ArithSemidirectProduct₂AtEveryPrime A) * (e : ArithSemidirectProduct₂AtEveryPrime A)⁻¹).right h2 _ ((b.mem0 _).1 e.2).1))
    convert h3 using 1
    simp [cjAtEveryPrime, mul_assoc]
  · have := Subgroup.quotient_finite_of_isOpen V' hV'
    have := Subgroup.quotient_finite_of_isOpen U2 ho
    have : Finite (b.E0 ⧸ Γ') := Finite.of_injective
      (fun q : b.E0 ⧸ Γ' => (((q.out : ArithSemidirectProduct₂AtEveryPrime A).left : X.F ⧸ V'), (glAtEveryPrime (q.out : ArithSemidirectProduct₂AtEveryPrime A) : padicAbsGaloisGroup p ⧸ U2)))
      fun q q' h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        rw [← q.out_eq', ← q'.out_eq']
        refine QuotientGroup.eq.2 ⟨?_, QuotientGroup.eq.1 h2⟩
        have h3 := hρ _ (inv_mem q.out.2) _ (QuotientGroup.eq.1 h1)
        convert h3 using 1
        simp
    exact Subgroup.finiteIndex_of_finite_quotient

end

end AbsoluteGrothendieck.W77.ScAtEveryPrime
