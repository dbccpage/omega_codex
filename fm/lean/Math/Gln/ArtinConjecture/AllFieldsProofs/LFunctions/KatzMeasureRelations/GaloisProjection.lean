import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.ModulusLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
namespace ArtinAllFieldsLemmas.GaloisProjectionUnramified
open ArtinSoluble ArtinSoluble.Z

variable {X : Type} [TopologicalSpace X]

def stab (G : Subgroup GQ) (f : GQ → X) : Subgroup G where
  carrier := {k | ∀ g : G, f (g * k : G) = f g}
  one_mem' g := by rw [mul_one]
  mul_mem' {a b} ha hb g := by rw [← mul_assoc, hb, ha]
  inv_mem' {a} ha g := by rw [← ha (g * a⁻¹), inv_mul_cancel_right]

variable {G : Subgroup GQ} {S : Set QPlace} {f : GQ → X}

theorem swap (h : IsFn G S f) (g a b : G) : f (g * (a * b) : G) = f (g * (b * a) : G) :=
  h.comm g g.2 a a.2 b b.2

theorem stab_normal (h : IsFn G S f) : (stab G f).Normal where
  conj_mem k hk c g := by
    rw [mul_assoc c, swap h, inv_mul_cancel_right]
    exact hk g

theorem commutator_le_stab (h : IsFn G S f) : commutator G ≤ stab G f := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _ g
  rw [commutatorElement_def]
  calc f (g * (a * b * a⁻¹ * b⁻¹) : G) = f (g * (a * (b * a⁻¹ * b⁻¹)) : G) := by simp only [mul_assoc]
    _ = f (g * (b * a⁻¹ * b⁻¹ * a) : G) := swap h _ _ _
    _ = f (g * b * (a⁻¹ * b⁻¹ * a) : G) := by simp only [mul_assoc]
    _ = f (g * b * (a * (a⁻¹ * b⁻¹)) : G) := swap h _ _ _
    _ = f g := by rw [mul_inv_cancel_left, mul_inv_cancel_right]

theorem isClosed_stab [T2Space X] (h : IsFn G S f) : IsClosed (stab G f : Set G) := by
  have hc : Continuous fun x : G => f x := continuousOn_iff_continuous_domRestrict.1 h.cont
  show IsClosed {k : G | ∀ g : G, f (g * k : G) = f g}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_eq (hc.comp (continuous_const.mul continuous_id)) continuous_const

theorem galKer_le_stab [T2Space X] (K : IntermediateField ℚ Qb) [NumberField K] (h : IsFn K.fixingSubgroup S f) :
    ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S) ≤ stab K.fixingSubgroup f := by
  have := stab_normal h
  refine Subgroup.topologicalClosure_minimal _ (sup_le (commutator_le_stab h) ?_) (isClosed_stab h)
  refine Subgroup.normalClosure_le_normal ?_
  rintro i ⟨v, hv, hi⟩ g
  have hvS : v ∉ S := by
    intro hvS
    have hne : v.ideal.under (𝓞 K) ≠ ⊥ := by
      intro e
      have hm : (v.char : 𝓞 K) ∈ v.ideal.under (𝓞 K) := by
        rw [Ideal.mem_comap, map_natCast]
        exact v.char_mem
      rw [e, Ideal.mem_bot, Nat.cast_eq_zero] at hm
      exact v.char_prime.ne_zero hm
    have hp : (v.ideal.under (𝓞 K)).IsPrime := inferInstance
    exact hv ⟨v.ideal.under (𝓞 K), hp, hne⟩ ⟨v, hvS, rfl⟩ rfl
  exact h.unr v hvS g g.2 i i.2 hi

theorem eval_out [T2Space X] (K : IntermediateField ℚ Qb) [NumberField K] (h : IsFn K.fixingSubgroup S f)
    (x : K.fixingSubgroup) :
    f ((QuotientGroup.mk x : K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S)).out : GQ) = f x := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S)) x
  rw [hk]
  exact galKer_le_stab K h k.2 x

end ArtinAllFieldsLemmas.GaloisProjectionUnramified

open ArtinSoluble ArtinSoluble.Z in
theorem ArtinAllFieldsProofs.Z.G.headProjGalAll_holds : ArtinAllFieldsProofs.Z.G.HeadProjGalAll := by
  unfold ArtinAllFieldsProofs.Z.G.HeadProjGalAll
  intro p _
  unfold ArtinAllFieldsProofs.Z.G.HeadProjGal
  intro hcft K _ hK S S' _ hS' hSS rec rec' hrec hrec' φ hφ f hf g
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
  change ArtinAllFieldsProofs.Z.G.pull rec f (φ (ArtinAllFieldsProofs.Z.cls K _ y)) = ArtinAllFieldsProofs.Z.G.pull rec' f (ArtinAllFieldsProofs.Z.cls K _ y)
  rw [hφ]
  unfold ArtinAllFieldsProofs.Z.G.pull
  rw [hcft.2.2 K hK (ArtinAllFieldsProofs.Z.G.levelOf K S) (ArtinAllFieldsProofs.Z.G.levelOf K S') (fun w ⟨v, hv, e⟩ => ⟨v, hSS hv, e⟩)
    (ArtinAllFieldsLemmas.ModulusLevel.finite_levelOf K hS'.finite) rec rec' hrec hrec' y _
    (QuotientGroup.out_eq' _).symm]
  exact ArtinAllFieldsLemmas.GaloisProjectionUnramified.eval_out K hf _
