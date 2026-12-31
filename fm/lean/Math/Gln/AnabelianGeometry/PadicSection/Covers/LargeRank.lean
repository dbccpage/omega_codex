import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.Basic
import Gln.AnabelianGeometry.PadicSection.Basic.Padic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ IsLocalRing Forms Curve
open KaehlerDifferential (D)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {B : X.Cover} {v : ValuationSubring X.Ω}

theorem IsSmoothAt.isEtale (h : IsSmoothAt X v B) : X.IsEtale B := let ⟨_, _, h⟩ := h; h.isEtale

namespace LargeRank

theorem surjective_of_independent {G : Type} [Group G] {n : ℕ}
    (χ : G →* Multiplicative (Fin n → ZMod p))
    (h : ∀ c : Fin n → ZMod p, (∀ σ, ∑ i, c i * (χ σ).toAdd i = 0) → c = 0) :
    Function.Surjective χ := by
  intro a
  by_contra ha
  obtain ⟨f, hf, h0⟩ := Submodule.exists_le_ker_of_notMem
    (p := AddSubgroup.toZModSubmodule p χ.range.toAddSubgroup') (v := a.toAdd) ha
  have := h (fun i => f fun j => if i = j then 1 else 0) fun σ => by
    have : f (χ σ).toAdd = 0 := h0 ⟨σ, rfl⟩
    rw [f.pi_apply_eq_sum_univ] at this
    simpa only [smul_eq_mul, mul_comm] using this
  rw [f.pi_apply_eq_sum_univ] at hf
  exact hf (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (congrFun this i))

theorem exists_sub_mem_nonunits (deck : DeckActionStep) (hB : IsSmoothAt X v B) {Q : Type} [Group Q]
    {ρ : geometricGroup X B →* Q} (hρ : IsUnramified v ρ) {y : X.Ω} (hy : y ∈ v)
    (hfix : ∀ σ, ρ σ = 1 → σ.1 y = y) (h : ∀ σ : geometricGroup X B, σ.1 y - y ∈ v.nonunits) :
    ∃ f : integers X B v, f.1.1 - y ∈ v.nonunits := by
  have hρ' : IsUnramified v ρ.rangeRestrict := hρ.mono fun _ h => Subtype.ext h
  obtain ⟨Y, hY⟩ := hρ'.exists_isCoverOf hB.isEtale
  obtain ⟨-, act, -, hact, hinv⟩ := deck p X v B Y _ _ hB hρ' hY ρ.rangeRestrict_surjective
  have hyY : y ∈ Y ⊔ X.geometric := hY.mem_sup_iff.2 fun σ hσ => hfix σ (congrArg Subtype.val hσ)
  obtain ⟨f, hf, hv, e⟩ := hinv (reduce X Y v y) (ρ.rangeRestrict_surjective.forall.2 fun σ =>
    (hact σ y).trans ((reduce_eq_iff (hY.apply_mem σ hyY)
      (by simpa using add_mem (v.nonunits_subset (h σ)) hy) hyY hy).2 (h σ)))
  exact ⟨⟨⟨f, hf⟩, hv⟩, (reduce_eq_iff (sup_le_sup_right hY.le _ hf) hv hyY hy).1 e⟩

theorem exists_surjective (deck : DeckActionStep) (lift : LiftStep) (hB : IsSmoothAt X v B) {n : ℕ}
    (h : PRankAtLeast p (primeClosure (SpecialFibre X B v)) (SpecialFibre X B v) n) :
    ∃ χ : geometricGroup X B →* Multiplicative (Fin n → ZMod p),
      Function.Surjective χ ∧ IsUnramified v χ := by
  have hv : X.IsPadic v := let ⟨_, Φ, _⟩ := hB; Φ.isTypeTwo.isPadic
  have := hv.charP
  have zero (f : v) : f.1 ∈ v.nonunits ↔ residue v f = 0 := by
    rw [residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]
  obtain ⟨a, ha, hind⟩ := h
  choose b hb using fun i => residue_surjective (a i)
  choose χ y hχ hy hroot hfix hact using fun i =>
    lift p X v B (b i).1.1 hB (b i).1.2 (b i).2 (by rw [reduce_coe, hb]; exact ha i)
  let ψ : geometricGroup X B →* Multiplicative (Fin n → ZMod p) := .mk'
    (fun σ => .ofAdd fun i => (χ i σ).toAdd) fun σ τ => funext fun i => map_mul (χ i) σ τ
  have hψ : IsUnramified v ψ := by
    choose Z hZ hk using fun i => (hχ i).etale
    have := fun i => (hZ i).finite
    exact ⟨⟨⨆ i, Z i, ⟨inferInstance, iSup_le fun i => (hZ i).le⟩, fun σ hσ => funext fun i =>
      hk i σ (le_iff_fixingSubgroup_le.1 (le_iSup Z i) hσ)⟩,
      fun σ hσ => funext fun i => (hχ i).inertia σ hσ⟩
  refine ⟨ψ, surjective_of_independent ψ fun c hc => ?_, hψ⟩
  let s : v := ∑ i, (c i).val • ⟨y i, hy i⟩
  have hs : s.1 = ∑ i, (c i).val • y i := map_sum v.subtype _ _
  obtain ⟨f, hf⟩ := exists_sub_mem_nonunits deck hB hψ s.2
    (fun σ hσ => by simp only [hs, map_sum, map_nsmul, fun i => hfix i σ (congrFun hσ i)]) fun σ => by
      have h₁ := sum_mem (t := Finset.univ) fun i _ => nsmul_mem (hact i σ) (c i).val
      have h₂ := (hv.natCast_mem_nonunits (n := ∑ i, (c i).val * (χ i σ).toAdd.val)).2
        ((ZMod.natCast_eq_zero_iff _ _).1 (by push_cast [ZMod.natCast_zmod_val]; exact hc σ))
      convert add_mem h₁ h₂ using 1
      simp only [hs, map_sum, nsmul_eq_mul, map_mul, map_natCast, mul_sub, Finset.sum_sub_distrib,
        Nat.cast_sum, Nat.cast_mul, sub_add_cancel]
  let ι : integers X B v →+* v := (algebraMap ↥(B ⊔ X.geometric) X.Ω).restrict _ _ fun _ h => h
  have e₁ := (zero (ι f - s)).1 hf
  have e₂ (i) := (zero (⟨y i, hy i⟩ ^ p - ⟨y i, hy i⟩ - ι (b i))).1 (hroot i)
  simp only [map_sub, map_pow, sub_eq_zero] at e₁ e₂
  have e : residue _ (∑ i, ((c i).val : integers X B v) * b i - (f ^ p - f)) = 0 := by
    have key (g : integers X B v) (h : residue v (ι g) = 0) : residue _ g = 0 :=
      (reduce_coe g).symm.trans ((reduce_eq_zero_iff g.1.2 g.2).2 ((zero (ι g)).2 h))
    refine key _ ?_
    simp only [map_sub, map_sum, map_mul, map_pow, map_natCast, e₁, ← e₂]
    simp only [← frobenius_def, s, map_sum, nsmul_eq_mul, map_mul, map_natCast, mul_sub,
      Finset.sum_sub_distrib, sub_self]
  simp only [map_sub, map_sum, map_mul, map_pow, map_natCast, hb, sub_eq_zero] at e
  exact funext fun i => (ZMod.natCast_zmod_val _).symm.trans
    ((ZMod.natCast_eq_zero_iff _ _).2 (hind _ ⟨_, e⟩ i))

theorem exists_representatives {g : ℕ} (hB : IsGoodAt X B v g) {σ : X.Galois}
    (hmem : ∀ f ∈ B ⊔ X.geometric, σ f ∈ B ⊔ X.geometric) (φ : SpecialFibre X B v → SpecialFibre X B v)
    (hφ : ∀ f, φ (reduce X B v f) = reduce X B v (σ f)) (a : SpecialFibre X B v) :
    ∃ f f' : integers X B v, f'.1.1 = σ f.1.1 ∧ residue _ f = a ∧ residue _ f' = φ a := by
  obtain ⟨f, hf, hv, rfl⟩ := reduce_surjective a
  have hv' : σ f ∈ v := (hB.unique σ _ (hmem f hf)).1 (apply_mem_smul.2 hv)
  exact ⟨⟨⟨f, hf⟩, hv⟩, ⟨⟨σ f, hmem f hf⟩, hv'⟩, Eq.refl (σ f), (reduce_eq hf hv).symm,
    ((hφ f).trans (reduce_eq _ hv')).symm⟩

theorem differential_congr {κ R : Type} [Field κ] [Field R] [Algebra κ R] {a b a' b' : R} (ha : a = a')
    (hb : b = b') (h : D κ R a ∈ regular κ R → D κ R b = D κ R a) :
    D κ R a' ∈ regular κ R → D κ R b' = D κ R a' := ha ▸ hb ▸ h

end LargeRank

set_option maxHeartbeats 800000 in
theorem largeRankStep_of (good : GoodAtStep) (hurwitz : HurwitzStep) (deck : DeckActionStep)
    (lift : LiftStep) (raynaud : RaynaudStep) (rank : OrdinaryRankStep) : LargeRankStep := by
  intro p _ X v hX
  obtain ⟨l, χ, B, hl, hpl, hs, hχ, hB, hord⟩ := raynaud p X v ⊥ (p ^ 3) hX
  obtain ⟨hsm, act, hfree, hact, -⟩ := deck p X v ⊥ B _ χ hX hχ hB hs
  obtain ⟨-, -, g, hg, hgood⟩ := good p X v ⊥ hX
  obtain ⟨_, _, g', -, hgood'⟩ := good p X v B hsm
  have hgenus := hurwitz p X ⊥ B g g' bot_le hB.isEtale hgood.genus_eq hgood'.genus_eq
  rw [hB.relIndex_eq hs, show Nat.card (Multiplicative (ZMod l)) = l from Nat.card_zmod l] at hgenus
  have hlg : l < g' := by zify at hg ⊢; nlinarith only [hg, hgenus, Int.natCast_nonneg l]
  have hrank := rank p l _ _ act hgood'.isCurve hl hpl
    ((Nat.cast_lt.2 hlg).trans_eq hgood'.genusAt_eq.symm) hfree fun q a => by
      obtain ⟨σ, rfl⟩ := hs q
      obtain ⟨f, f', e, ha, hb⟩ :=
        LargeRank.exists_representatives hgood' (fun _ => hB.apply_mem σ) _ (hact σ) a
      exact LargeRank.differential_congr ha hb (hord σ.1 σ.2 f f' e)
  obtain ⟨ψ, hψ⟩ := LargeRank.exists_surjective deck lift hsm hrank
  exact ⟨B, ψ, hsm, hψ⟩

end MainClauses.AnabelianReciprocity.PadicSection.Covers
