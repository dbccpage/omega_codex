import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.CramerMinors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

theorem exists_cramer {σ : Type} [Fintype σ] [DecidableEq σ] (γ : Path 𝒯 t C m) {Fr : Blk.Frame K}
    {V : MatRep K.fixingSubgroup (Fin N) C} {w : Fin N → ℤ} {e : Chars 𝒯.G C → cmType K t × Fin N → K.fixingSubgroup → Fin N → C}
    (he : IsExps t m V Fr w e) (o : IsOrd V w) (anti : StrictAnti w) (hi : High t m w)
    (ind : ∀ (a : cmType K t × Fin N → C) v, (∀ g, ∑ k, a k • e γ.χ k g = cob (𝒯 := 𝒯) V γ.χ v g) → a = 0)
    (card : 2 * Fintype.card σ = Module.finrank ℚ_[p] K * N) :
    ∃ (s : Finset (K.fixingSubgroup × Fin N)) (h : Chars 𝒯.G C → σ → Form K.fixingSubgroup (Fin N) C),
      (∀ χ i, (h χ i).support ⊆ s) ∧ (∀ i a, HolOn (𝒯.hyp t C m) fun χ => h χ i a) ∧
      (∀ χ ∈ 𝒯.hyp t C m, ∀ i a, (h χ i).val (e χ a) = 0) ∧ (∀ χ ∈ 𝒯.hyp t C m, ∀ i v, (h χ i).val (cob V χ v) = 0) ∧
      (∃ y : σ → K.fixingSubgroup → Fin N → C, (∀ k, y k ∈ Blk.cocycles (tw (𝒯 := 𝒯) V γ.χ)) ∧
        (Matrix.of fun i k => (h γ.χ i).val (y k)).det ≠ 0) ∧
      ∀ z ∈ Blk.cocycles (tw (𝒯 := 𝒯) V γ.χ), (∀ i, (h γ.χ i).val z = 0) → z ∈ expCob V e γ.χ := by
  have hp : p ≠ 2 := RigidExponentials.odd
  have mem : γ.χ ∈ 𝒯.hyp t C m := fun σ _ => LocalAtP.CriticalPoints₂.wt_of_type γ.centre σ
  have cT : Continuous fun g => tw (𝒯 := 𝒯) V γ.χ g := (Units.continuous_val.comp (γ.χ.comp 𝒯.π).continuous).smul o.cont
  let r : K.fixingSubgroup →ₜ* Matrix (Fin N) (Fin N) C :=
    ⟨⟨⟨tw (𝒯 := 𝒯) V γ.χ, by simp [tw]⟩, fun g g' => by simp [tw, smul_smul, mul_comm]⟩, cT⟩
  let ρ : Blk.ContinuousWeilRep K C (Fin N) := .comp r weilToGalois
  let f : Fin N → K.fixingSubgroup →ₜ* Cˣ := fun i => γ.χ.comp 𝒯.π * LocalAtP.CriticalPoints₂.chG o i
  obtain ⟨⟨σ₀, hσ₀⟩⟩ := RigidExponentials.rigid K t
  have off (i) : Blk.Off (onUnits (f i)) := by
    refine CramerAux.off_of_wt (f i) (σ := σ₀) (k := m σ₀ + w i) (hi σ₀ hσ₀ i) ?_
    have e : onUnits (f i) = γ.χ.comp 𝒯.S.π * LocalAtP.CriticalPoints₂.ch o i := ContinuousMonoidHom.ext fun u => by rw [𝒯.π_eq]; rfl
    rw [e, Blk.BlockBundleRank.wt_mul', mem σ₀ hσ₀, RigidExponentials.weight_ordinary_character o, Int.cast_add]
  have solv : LocalAtP.Solv ρ Blk.Off := by
    refine ⟨ρ, 1, isUnit_one, ⟨⟨fun i => -w i, fun i j h => LocalAtP.CriticalPoints₂.ord_inj o (neg_injective h)⟩, fun s i j h => ?_, fun i => ⟨_, off i, fun s => ?_⟩⟩, by simp⟩
    · have h' : w i < w j := neg_lt_neg_iff.1 h
      show (γ.χ (𝒯.π (weilToGalois s)) : C) * V (weilToGalois s) i j = 0
      rw [o.tri _ _ _ h', mul_zero]
    · show (γ.χ (𝒯.π (weilToGalois s)) : C) * V (weilToGalois s) i i = _
      rw [Blk.onUnits_recip, LocalAtP.CriticalPoints₂.diag_eq_chG o]; rfl
  obtain ⟨fin, dim, inj⟩ := CramerAux.finrank_cocycles hp (r := r) (ρ := ρ) (fun _ => rfl) solv
  let u : Chars 𝒯.G C → (cmType K t × Fin N) ⊕ Fin N → K.fixingSubgroup → Fin N → C :=
    fun χ => Sum.elim (e χ) fun j => cob (𝒯 := 𝒯) V χ (Pi.single j 1)
  have lincob (a : Fin N → C) : ∑ j, a j • cob (𝒯 := 𝒯) V γ.χ (Pi.single j 1) = cob (𝒯 := 𝒯) V γ.χ a := by
    have ha : a = ∑ j, a j • Pi.single j (1 : C) := pi_eq_sum_univ' a
    conv_rhs => rw [ha]
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, cob, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_sub, Finset.sum_sub_distrib]
  have li : LinearIndependent C (u γ.χ) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    rw [Fintype.sum_sum_type] at hc
    simp only [u, Sum.elim_inl, Sum.elim_inr, lincob] at hc
    have hl : (fun k => c (.inl k)) = 0 := ind _ (-fun j => c (.inr j)) fun g => by
      have := congrFun hc g
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
      rw [eq_neg_of_add_eq_zero_left this]
      simp [cob, Matrix.mulVec_neg]; abel
    have hr : (fun j => c (.inr j)) = 0 := inj (funext fun g => by
      have := congrFun hc g
      simp only [congrFun hl, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at this
      exact this.trans (show (0 : Fin N → C) = r g *ᵥ 0 - 0 by rw [Matrix.mulVec_zero, sub_zero]))
    rintro (k | j)
    · exact congrFun hl k
    · exact congrFun hr j
  have le : ∀ j, u γ.χ j ∈ Blk.cocycles r := by
    rintro (a | j)
    · exact (he.pos _ mem a).1
    · have bd : ∀ v : Fin N → C, (fun g => r g *ᵥ v - v) ∈ Blk.cocycles r := fun v =>
        ⟨((map_continuous r).matrix_mulVec continuous_const).sub continuous_const, fun g g' => by
          simp [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]⟩
      exact bd _
  have rk : Module.finrank C (Blk.cocycles r) = Fintype.card ((cmType K t × Fin N) ⊕ Fin N) + Fintype.card σ := by
    have h2 : 2 * (cmType K t).card * N = Module.finrank ℚ_[p] K * N := by rw [CohomologyPosition.BoundarySplittingRank.two_card K t]
    rw [dim, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    nlinarith
  let S : Subalgebra C (Chars 𝒯.G C → C) :=
    { carrier := {f | HolOn (𝒯.hyp t C m) f}
      add_mem' := An.HolOn.add
      mul_mem' := An.HolOn.mul
      algebraMap_mem' := fun a => An.HolOn.of_hol fun U _ ε hε => ⟨Finsupp.single 1 a, fun χ _ => by simp [Chars.poly, hε.le]⟩ }
  have hu : ∀ j g i, (fun χ => u χ j g i) ∈ S := by
    rintro (a | j) g i
    · exact he.hol a g i
    · have e1 : (fun χ : Chars 𝒯.G C => (χ (𝒯.π g) : C)) ∈ S := An.HolOn.of_hol (Chars.Hol.apply _)
      have e2 := sub_mem (mul_mem e1 (S.algebraMap_mem (V g i j))) (S.algebraMap_mem ((Pi.single j 1 : Fin N → C) i))
      convert e2 using 1
      funext χ
      simp [u, cob, tw, Matrix.mulVec_single]
  obtain ⟨s, h, hs, hh, hk, ⟨y, hy, hdet⟩, hz⟩ := CramerAux.exists_minors (σ := σ) S u hu γ.χ (Blk.cocycles r) le li rk
  refine ⟨s, h, hs, hh, fun χ _ i a => hk χ (.inl a) i, fun χ _ i v => ?_, ⟨y, hy, by convert hdet⟩, fun z z' k => ?_⟩
  · have ha : v = ∑ j, v j • Pi.single j (1 : C) := pi_eq_sum_univ' v
    have : cob (𝒯 := 𝒯) V χ v = ∑ j, v j • u χ (.inr j) := by
      conv_lhs => rw [ha]
      funext g
      simp only [u, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, cob, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_sub, Finset.sum_sub_distrib]
    have lin : ∀ z, (h χ i).val z = Finsupp.linearCombination C (fun a => z a.1 a.2) (h χ i) := fun _ => rfl
    have k0 (j) := hk χ (.inr j) i
    simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] at k0 ⊢
    simp only [this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by simp only [mul_left_comm _ (v j), ← Finset.mul_sum, k0, mul_zero]
  · refine (Submodule.span_le.2 ?_ : _ ≤ expCob V e γ.χ) (hz z z' k)
    rintro _ ⟨a | j, rfl⟩
    · exact Submodule.subset_span (.inl ⟨a, rfl⟩)
    · exact Submodule.subset_span (.inr ⟨_, rfl⟩)

end ArtinAllFieldsProofs.CochainLinearForms
