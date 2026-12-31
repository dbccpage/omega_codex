import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.GeneratorsAgree
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part03
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.ValueOfPower

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_algebraicIndependent_fin₂ {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (n : ℕ) :
    ∃ z : Fin n → Ω, AlgebraicIndependent (k0 K k Ω).toSubfield z := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k Ω
  have hinf : Infinite s := by
    have h1 := hU.2.2.2
    rw [← hs.cardinalMk_eq_trdeg] at h1
    exact Cardinal.infinite_iff.mpr h1
  let emb := Infinite.natEmbedding s
  let z : Fin n → Ω := fun i => (emb i : Ω)
  have hzk : AlgebraicIndependent k z :=
    hs.1.comp _ (emb.injective.comp Fin.val_injective)
  refine ⟨z, ?_⟩
  let φ : k ≃+* (k0 K k Ω).toSubfield :=
    RingEquiv.ofBijective ((IsScalarTower.toAlgHom K k Ω).toRingHom.rangeRestrictField)
      ⟨fun a b h => (IsScalarTower.toAlgHom K k Ω).toRingHom.injective (congrArg Subtype.val h),
        fun ⟨y, ⟨a, ha⟩⟩ => ⟨a, Subtype.ext ha⟩⟩
  rw [algebraicIndependent_iff_injective_aeval] at hzk ⊢
  have hcomp : ∀ q : MvPolynomial (Fin n) k,
      MvPolynomial.aeval z (MvPolynomial.map φ.toRingHom q) = MvPolynomial.aeval z q := by
    intro q
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
  intro P P' hPP
  have e1 : ∀ P : MvPolynomial (Fin n) (k0 K k Ω).toSubfield,
      MvPolynomial.map φ.toRingHom (MvPolynomial.map φ.symm.toRingHom P) = P := by
    intro P
    rw [MvPolynomial.map_map]
    have : φ.toRingHom.comp φ.symm.toRingHom = RingHom.id _ := by ext a; simp
    rw [this, MvPolynomial.map_id]
  rw [← e1 P, ← e1 P', hcomp, hcomp] at hPP
  have := hzk hPP
  rw [← e1 P, ← e1 P', this]

theorem parameterMemRadical_of_parts (hSp0 : RingHomExtendsToSpecialization) (hPE : ExistsValueSpecialization) (hB1 : LocalRadicalMembership) (hB2 : PrimeIsKernelOfMapToField)
    (hB3 : SpecializationKillsParameters) (hB4 : ValueRingFiniteTrdeg) : ParameterMemRadical := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ τ hτ P hP l hl σ T hST z hz
  have : IsAlgClosed Ω := hU.2.2.1
  set R := GenericValueRing C (k0 K k Ω) p Q P with hRdef
  set μ := FullCoeffValueMatrix p τ P l with hμdef
  obtain ⟨sp₀, hsp₀⟩ := hPE p K k Ω hp hU C hC Q hQ τ hτ P hP
  have hGm := frobeniusCoeffRegularAtBase_holds p K k Ω hp hU C hC Q hQ τ hτ l hl
  have hμR : ∀ r m, μ r m ∈ R := fun r m =>
    Subring.subset_closure ⟨r.1, _, (hGm r.1 r.2 m).1, (hGm r.1 r.2 m).2, rfl⟩
  have hxR : ∀ i, LocalParameterValues τ P i ∈ R := fun i =>
    Subring.subset_closure ⟨i, τ i, ((Q i).1.valuation_le_one_iff _).1 (hτ i).2.1.le,
      (C.FunctionSubfieldOver (k0 K k Ω)).pow_mem (hτ i).1 p, rfl⟩
  obtain ⟨hdR, hadjR⟩ := det_mem_and_adjugate_mem_subring R (μ.submatrix σ id) (fun k m => hμR _ _)
  have hNR : ∀ r ρ, AdjugateAnnihilatingRows μ σ T r ρ ∈ R := by
    intro r ρ
    unfold AdjugateAnnihilatingRows
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.submatrix_apply, smul_eq_mul, id]
    refine R.sub_mem (R.mul_mem hdR ?_) (R.sum_mem fun k _ => R.mul_mem
      (R.sum_mem fun m _ => R.mul_mem (hμR _ _) (hadjR _ _)) ?_)
    · split_ifs; exacts [R.one_mem, R.zero_mem]
    · split_ifs; exacts [R.one_mem, R.zero_mem]
  have haR : ∀ i j, AnnihilatingRowsColumnBlock μ σ T z i j ∈ R := fun i j => hNR i (j, z)
  have hyR : ∀ r, (AnnihilatingRowsColumnBlock μ σ T z).mulVec (LocalParameterValues τ P) r ∈ R := fun r => by
    simp only [Matrix.mulVec, dotProduct]
    exact R.sum_mem fun j _ => R.mul_mem (haR r j) (hxR j)
  have hgen : ∀ a ∈ {z | ∃ i, ∃ f : C.F, f ∈ (Q i).1 ∧ f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ z = C.vl (P i) f},
      a ∈ sp₀.w := by
    rintro _ ⟨i, f, hf, hfp, rfl⟩; exact (hsp₀.2 i f hf hfp).1
  have hRw : R ≤ sp₀.w.toSubring := fun a ha => closure_subset_specialization_ring _ sp₀ hgen a ha
  let e : R →+* Ω := sp₀.ρ.comp (Subring.inclusion hRw)
  have he : ∀ a : R, sp₀.SpecializesTo₂ a (e a) := fun a => ⟨hRw a.2, rfl⟩
  have hg0 : 0 < C.g := hC.2.2.1
  have hk0R : ∀ c ∈ (k0 K k Ω).toSubfield, c ∈ R := by
    intro c hc
    refine Subring.subset_closure ⟨⟨0, hg0⟩, algebraMap Ω C.F c, (Q _).2.1 c,
      (C.FunctionSubfieldOver (k0 K k Ω)).pow_mem (Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)) p, ?_⟩
    rw [PlaceValueLinearity.value_algebraMap₃]
  have hrad := hB1 Ω R e C.g (fun i => ⟨_, hxR i⟩)
    (fun r => ⟨_, hyR r⟩) (by
      intro 𝔭 h𝔭 hle hy i
      obtain ⟨τ', L', hL', hτL', hker, hfix⟩ := hB2 Ω (k0 K k Ω).toSubfield R hk0R
        (exists_algebraicIndependent_fin₂ hU) (hB4 p K k Ω hp hU C hC Q hQ P hP) 𝔭 h𝔭
      have : IsAlgClosed L' := hL'
      obtain ⟨sp', hsp', -⟩ := hSp0 Ω R L' τ' hL' hτL'
      have hτ0 : ∀ (a : R), sp'.SpecializesTo₂ a 0 → τ' a = 0 := fun a h => specialization_value_unique₂ sp' (hsp' a) h
      have hOv : sp'.IsSpecializationOver (k0 K k Ω) := fun c hc => by
        have := hsp' ⟨c, hk0R c hc⟩
        rwa [hfix ⟨c, hk0R c hc⟩ hc] at this
      have hx0 := hB3 p K k Ω hp hU C hC Q hQ τ hτ P hP l hl σ T hST z hz sp₀ hsp₀ sp' hOv
        (fun a ha => (hsp' ⟨a, ha⟩).1)
        (fun a ha h => by
          have h1 : (⟨a, ha⟩ : R) ∈ 𝔭 := by rw [← hker]; exact hτ0 _ h
          have h2 := hle h1
          rw [RingHom.mem_ker] at h2
          have := he ⟨a, ha⟩
          rwa [h2] at this)
        (fun r => by
          have h1 : τ' ⟨_, hyR r⟩ = 0 := by rw [← RingHom.mem_ker, hker]; exact hy r
          have := hsp' ⟨_, hyR r⟩
          rwa [h1] at this) i
      rw [← hker, RingHom.mem_ker]
      exact hτ0 _ hx0)
  obtain ⟨s, M, b, hes, hM, hrel⟩ := hrad
  refine ⟨s, s.2, fun sp hsp => ?_, M, Matrix.of fun i r => (b i r : Ω), hM,
    fun i r => (b i r).2, fun i => ?_⟩
  · obtain ⟨c, hc1, hc2⟩ := specializations_agree_on_genericValueRing C _ p Q P sp₀ sp hsp₀ hsp s s.2
    refine ⟨c, ?_, hc2⟩
    rw [← specialization_value_unique₂ sp₀ (he s) hc1]; exact hes
  · have := congrArg Subtype.val (hrel i)
    push_cast at this
    rw [this]
    simp [Matrix.mulVec, dotProduct]

end PadicSections.G
