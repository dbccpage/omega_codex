import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.TameInertia.FrobeniusProjector
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.RigidityModEta
open IsLocalRing Filter
noncomputable section

namespace ArtinGaloisProofs.TameGeneratorCongruence₂

theorem main {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
    {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {S : NewtonLiftingData p} {x₀ x₁ r₀ r₁}
    (hAt : ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁) {d11 : ReflectionTowerDatum d10} {Q : ℕ → FrobeniusTameData d11.gs}
    (hQP : ∀ m (g : d11.gs), (Q m).P g = d11.q g m) (hOk : ∀ m, (Q m).Ok p m d9.F)
    (hFull : ∀ᶠ m in atTop, S.Full (Q m).φ) {A : Type} [CommRing A] [IsLocalRing A] [Algebra S.E A]
    (hJet : Jet S.E A) {d : d11.gs → A} (hd : ∀ i, d i - 1 ∈ maximalIdeal A)
    {ρ ρ' : (ℕ → G) → GL (Fin p) A} (hρ : IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ)
    (hρ' : IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ') {η : A} (hηk : ∀ m ∈ maximalIdeal A, η * m = 0)
    {X : GL (Fin p) A} (hX : ArtinGaloisProofs.RigidityModEta.ModEta d9.F S.δ η X ρ ρ') {Y : GL (Fin p) A}
    (hY : ∀ a b, Y.val a b - X.val a b ∈ Ideal.span {η}) (i : d11.gs) :
    ρ' (fun n => (Q n).τ i) = Y * ρ (fun n => (Q n).τ i) * th (ultralimitQuadraticCharacter S.δ fun n => (Q n).τ i) Y⁻¹ := by
  obtain ⟨A₀, f, ρ₀, hfo, -, hlim, hmap, hproj⟩ := hρ.model
  obtain ⟨A₀', f', ρ₀', hfo', -, hlim', hmap', hproj'⟩ := hρ'.model
  obtain ⟨e₀, he, hτρ⟩ := hproj i
  obtain ⟨e₀', he', hτρ'⟩ := hproj' i
  set φ : ℕ → G := fun n => (Q n).φ i with hφdef
  set τ : ℕ → G := fun n => (Q n).τ i with hτdef
  have hφG : φ ∈ EventuallyGaloisSequences d9.F := Filter.Eventually.of_forall fun n => inv_mem_iff.1 ((hOk n).frob i).1
  have hfix := ev_hyper hFull
  have hχφ : ultralimitQuadraticCharacter S.δ φ = 1 := by
    unfold ultralimitQuadraticCharacter
    rw [if_pos]
    exact hfix.mono fun n h => (full_fix hAt h i).1
  have hsφ : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), chi S.s (φ n) = -1 :=
    hfix.mono fun n h => by
      unfold chi
      rw [if_neg (full_fix hAt h i).2]
  have hχτ : ultralimitQuadraticCharacter S.δ τ = 1 := by
    have : FiniteDimensional ℚ d9.F := by
      have h := d11.fin 0
      have := h.1
      exact fd_le h.2.1
    have : NumberField d9.F := { to_charZero := inferInstance, to_finiteDimensional := this }
    unfold ultralimitQuadraticCharacter
    rw [if_pos]
    refine tau_fix (F := d9.F) (q := fun n => d11.q i n) (fun n => (d11.frob i.1 i.2 n).1)
      (fun n n' h => (d11.dist i.1 i.2 i.1 i.2 n n' h).2) (τ := τ)
      (fun n => by rw [← hQP]; exact (Subgroup.mem_inf.1 ((hOk n).tame i).1).1) (c := d2.q1)
      d2.prime.1.ne_zero ?_
    rw [hAt.δ]
    unfold ArtinGalois.Data.sq
    rw [Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb (-(d2.q1 : ℚ))) two_pos),
      map_neg, map_natCast]
  have hD := model_small hJet A₀ f hfo hlim hφG hsφ he
  have hD' := model_small hJet A₀' f' hfo' hlim' hφG hsφ he'
  have hM : (ρ' φ).val = (ρ₀' φ).val.map f' := by rw [hmap' φ hφG]; rfl
  have hN : (ρ φ).val = (ρ₀ φ).val.map f := by rw [hmap φ hφG]; rfl
  have hMN : EntriesMemIdeal₄ (Ideal.span {η}) ((ρ' φ).val - Y.val * (ρ φ).val * (Y⁻¹).val) := by
    have h0 : EntriesMemIdeal₄ (Ideal.span {η}) ((ρ' φ).val - X.val * (ρ φ).val * (X⁻¹).val) := by
      intro a b
      have := hX φ hφG a b
      rwa [hχφ, show th (1 : ℤˣ) X⁻¹ = X⁻¹ from if_pos rfl] at this
    have hYX : EntriesMemIdeal₄ (Ideal.span {η}) (Y.val - X.val) := fun a b => by rw [Matrix.sub_apply]; exact hY a b
    have hXY : EntriesMemIdeal₄ (Ideal.span {η}) (X.val - Y.val) := fun a b => by
      rw [Matrix.sub_apply, ← neg_sub]; exact neg_mem (hY a b)
    have hdiff : (Y⁻¹).val * (X.val - Y.val) * (X⁻¹).val = (Y⁻¹).val - (X⁻¹).val := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (Y⁻¹).val X.val, Units.mul_inv, Matrix.mul_one,
        Units.inv_mul, Matrix.one_mul]
    have h1 : EntriesMemIdeal₄ (Ideal.span {η}) ((Y⁻¹).val - (X⁻¹).val) :=
      im_congr hdiff (im_mul_right _ (im_mul_left _ hXY))
    have e : (ρ' φ).val - Y.val * (ρ φ).val * (Y⁻¹).val = ((ρ' φ).val - X.val * (ρ φ).val * (X⁻¹).val) -
        ((Y.val - X.val) * (ρ φ).val * (Y⁻¹).val + X.val * (ρ φ).val * ((Y⁻¹).val - (X⁻¹).val)) := by
      noncomm_ring
    rw [e]
    exact im_sub h0 (im_add (im_mul_right _ (im_mul_right _ hYX)) (im_mul_left _ h1))
  have key := proj_eta (two_norm d3.ge7) η ((ρ' φ).val) ((ρ φ).val) (e₀'.map f') (e₀.map f)
    (((ρ₀' φ).val - (1 - (e₀' + e₀'))).map f') (((ρ₀ φ).val - (1 - (e₀ + e₀))).map f) Y
    (by rw [← Matrix.map_mul, he'.1])
    (by rw [hM, ← Matrix.map_mul, ← Matrix.map_mul, he'.2.1.eq])
    (by rw [hM]; exact decomp f' _ _) hD'
    (by rw [← Matrix.map_mul, he.1])
    (by rw [hN, ← Matrix.map_mul, ← Matrix.map_mul, he.2.1.eq])
    (by rw [hN]; exact decomp f _ _) hD hMN
  apply Units.ext
  rw [hχτ, show th (1 : ℤˣ) Y⁻¹ = Y⁻¹ from if_pos rfl, Units.val_mul, Units.val_mul, hτρ', hτρ,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.mul_inv, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext a b
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_eq_zero, ← mul_sub]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (key a b)
  rw [Matrix.sub_apply] at ht
  rw [← ht, mul_comm t η, ← mul_assoc, mul_comm (d i - 1) η, hηk _ (hd i), zero_mul]

end ArtinGaloisProofs.TameGeneratorCongruence₂

theorem ArtinGaloisProofs.RigidityLimitStep.tauC_holds : ArtinGaloisProofs.RigidityLimitStep.AgreeOnTameGenerators := by
  unfold ArtinGaloisProofs.RigidityLimitStep.AgreeOnTameGenerators ArtinGaloisProofs.RigidityLimitStep.Data
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQP hOk hFull A _ _ _ hJet d hd ρ ρ' hρ hρ'
    η _ _ hηk X hX Y hY i
  exact ArtinGaloisProofs.TameGeneratorCongruence₂.main hAt hQP hOk hFull hJet hd hρ hρ' hηk hX hY i
