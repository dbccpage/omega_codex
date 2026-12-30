import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialIdentities
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.BandDescent
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂


variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem res_inj (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g)) (h : t.Zero (π s) (π γ)) :
    ∀ i, ∀ x ∈ cyc Y.E (.span {ϖ}) i, app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) i x - x ∈ boundary₂ Y.E (.span {ϖ}) i → app (op t.Z).E i x ∈ boundary₂ Y.E (.span {ϖ}) i →
      ((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) i x ∈ boundary₂ Y.E (.span {ϖ}) i → x ∈ boundary₂ Y.E (.span {ϖ}) i := by
  intro i x hx hex hZx hres
  classical
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem.tri
  have hc : ∀ ν, Commute σ (DegreewiseAddEnd.of ((fun ν => (op ν).E) (t.lift ν))) ∧ Commute τ (DegreewiseAddEnd.of ((fun ν => (op ν).E) (t.lift ν))) :=
    fun ν => const _ (Or.inl ⟨ν, rfl⟩)
  have hf : ∀ c, Commute σ (DegreewiseAddEnd.of (f c • (1 : End Y.E))) ∧ Commute τ (DegreewiseAddEnd.of (f c • (1 : End Y.E))) :=
    fun c => const _ (Or.inr ⟨f c, Or.inr ⟨c, rfl⟩, rfl⟩)
  have hϖ := const _ (Or.inr ⟨ϖ, Or.inl rfl, rfl⟩)
  by_cases h0 : ∃ a0 ∈ t.𝒯₀, t.θ₀ a0 ≠ 0
  swap
  · push_neg at h0
    have key : ∀ z ∈ Submodule.span O ((fun a => (t.v (t.lift a), t.θ (t.lift a))) '' t.𝒯₀), z.2 = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a0, ha0, rfl⟩ := hz
        simp [(t.const a0).2, h0 a0 ha0]
      | zero => rfl
      | add z z' _ _ hz hz' => simp [hz, hz']
      | smul c z _ hz => simp [hz]
    have hθ0 : t.θ t.Za = 0 := key _ (t.span _ t.Za.2)
    have h1 : (1 : O) = 0 := by
      have := h.Za
      rw [hθ0] at this
      exact (isUnit_zero_iff.1 this).symm
    simpa using smul_mem_boundaries_of_map_eq_zero (E := Y.E) ker (c := 1) (by rw [map_one, h1]) x
  obtain ⟨a0, ha0, hθa0⟩ := h0
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  have hθ : ∀ ν, (t.θ ∘ t.lift) ν = algebraMap k O (t.θ₀ ν) := fun ν => (t.const ν).2
  set a' := a.map (algebraMap k O) with ha'
  set b' := b.map (algebraMap k O) with hb'
  have hab' : a' * b' = evalWords id (t.v ∘ t.lift) t.e := by rw [← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hv _).symm
  have hba' : b' * a' = 1 := by rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hcw : ∀ w : List ι₀, (∀ ν ∈ w, ν ∈ t.𝒯) → ∀ i, ∀ j ≤ i,
      (b' * (w.map (t.v ∘ t.lift)).prod * a') i j = if j = i then algebraMap k O (ζ i ^ w.length) * (w.map (t.θ ∘ t.lift)).prod else 0 :=
    fun w hw i j hj => tensorSpan_key hv hθ htri (x := ((w.map (t.v ∘ t.lift)).prod, (w.map (t.θ ∘ t.lift)).prod)) (d := w.length)
      (Submodule.subset_span ⟨w, hw, fun _ => rfl, rfl⟩) i j hj
  have hGe : rGood t π (fun ν => (op ν).E) σ τ (a' * b') (evalWords f (fun ν => (op (t.lift ν)).E) t.e) := by
    rw [hab']; exact rGood.e sec hc hf
  have hL := (rGood.gen (π := π) (opE := fun ν => (op ν).E) (σ := σ) (τ := τ) a0 (hc a0)).rGood_smul_algebraMap sec (t.θ₀ a0)⁻¹ (hf _)
  have hΛ0 := (hGe.mul hL).mul hGe
  set Lc := b' * (algebraMap k O (t.θ₀ a0)⁻¹ • t.v (t.lift a0)) * a' with hLc
  have hΛ : rGood t π (fun ν => (op ν).E) σ τ (a' * Lc * b') (evalWords f (fun ν => (op (t.lift ν)).E) t.e *
      (f (t.θ₀ a0)⁻¹ • (op (t.lift a0)).E) * evalWords f (fun ν => (op (t.lift ν)).E) t.e) := by
    have e : a' * Lc * b' = a' * b' * (algebraMap k O (t.θ₀ a0)⁻¹ • t.v (t.lift a0)) * (a' * b') := by
      rw [hLc]; simp only [Matrix.mul_assoc]
    rw [e]; exact hΛ0
  have hkey : ∀ i, ∀ j ≤ i, (b' * t.v (t.lift a0) * a') i j = if j = i then algebraMap k O (ζ i ^ 1) * t.θ (t.lift a0) else 0 :=
    tensorSpan_key hv hθ htri (x := (t.v (t.lift a0), t.θ (t.lift a0))) (d := 1)
      (Submodule.subset_span ⟨[a0], by simpa using (t.le ha0).1, by simp, by simp⟩)
  have hLcij : ∀ i j, j ≤ i → Lc i j = if j = i then algebraMap k O (ζ i) else 0 := by
    intro i j hj
    rw [hLc, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hkey i j hj]
    split_ifs
    · rw [(t.const a0).2, smul_eq_mul, pow_one, ← map_mul, ← map_mul]
      congr 1
      field_simp
    · simp
  have hL0 : vanishesBelowBand 0 Lc := fun i l hil => by
    rw [hLcij i l (by rw [Fin.le_iff_val_le_val]; omega), if_neg (by intro e; subst e; omega)]
  have hLd : ∀ i, Lc i i = algebraMap k O (ζ i) := fun i => by rw [hLcij i i le_rfl, if_pos rfl]
  have hLp : ∀ i, Lc i i ^ (p - 1) = 1 := fun i => by
    rw [hLd, ← map_pow, show ζ i ^ (p - 1) = 1 from congrFun hζ i, map_one]
  have hZt : (t.v t.Z, t.θ t.Z) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 1 :=
    mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 (fun a ha => (t.le ha).1) _ t.Z.2
  have hp1 : 1 ≤ p - 1 := by omega
  have main : ∀ n, rKill t π (fun ν => (op ν).E) σ τ a' b' ϖ (evalWords f (fun ν => (op (t.lift ν)).E) t.e) n i x :=
    nat_downward_induction m (fun n hn => compression_vanishes_of_top_le_band faith hGe hx hex hn) (fun n hK =>
      bandDescent_step_single su ker sec faith hc hf hGe hba' hcw hΛ hL0 hLd hLp hp1 (IsPolynomiallyRealised.gen _) hZt h.Z.symm ch.1 hϖ.1 hx hZx hres hK)
  have h1 := main 0 1 1 rGood.one (by rw [Matrix.mul_one, hba']; exact vanishesBelowBand.one)
  rw [mul_one] at h1
  have := sub_mem h1 hex
  rwa [sub_sub_cancel] at this

theorem res_inj_pair (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g)) (h : t.Zero (π s) (π γ)) :
    ∀ i, ∀ x ∈ cyc Y.E (.span {ϖ}) i, ∀ x' ∈ cyc Y.E (.span {ϖ}) i,
      app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) i x - x ∈ boundary₂ Y.E (.span {ϖ}) i → app (op t.Z).E i x ∈ boundary₂ Y.E (.span {ϖ}) i →
      app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) i x' - x' ∈ boundary₂ Y.E (.span {ϖ}) i → app (op t.Z).E i x' ∈ boundary₂ Y.E (.span {ϖ}) i →
      app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Za).E * evalLetters f (fun ν => (op ν).E) t.ℓ) i x' + app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Zσ).E * evalLetters f (fun ν => (op ν).E) t.ℓ) i x
        ∈ boundary₂ Y.E (.span {ϖ}) i →
      ((DegreewiseAddEnd.of (evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (DegreewiseAddEnd.of (γ • 1) * τ) * (1 - σ * DegreewiseAddEnd.of (s • 1)) : DegreewiseAddEnd Y.E)) i x' ∈ boundary₂ Y.E (.span {ϖ}) i →
      x ∈ boundary₂ Y.E (.span {ϖ}) i := by
  intro i x hx x' hx' hex hZx hex' hZx' h62 hγ
  classical
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem.tri
  have hc : ∀ ν, Commute σ (DegreewiseAddEnd.of ((fun ν => (op ν).E) (t.lift ν))) ∧ Commute τ (DegreewiseAddEnd.of ((fun ν => (op ν).E) (t.lift ν))) :=
    fun ν => const _ (Or.inl ⟨ν, rfl⟩)
  have hf : ∀ c, Commute σ (DegreewiseAddEnd.of (f c • (1 : End Y.E))) ∧ Commute τ (DegreewiseAddEnd.of (f c • (1 : End Y.E))) :=
    fun c => const _ (Or.inr ⟨f c, Or.inr ⟨c, rfl⟩, rfl⟩)
  have hϖ := const _ (Or.inr ⟨ϖ, Or.inl rfl, rfl⟩)
  by_cases h0 : ∃ a0 ∈ t.𝒯₀, t.θ₀ a0 ≠ 0
  swap
  · push_neg at h0
    have key : ∀ z ∈ Submodule.span O ((fun a => (t.v (t.lift a), t.θ (t.lift a))) '' t.𝒯₀), z.2 = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a0, ha0, rfl⟩ := hz
        simp [(t.const a0).2, h0 a0 ha0]
      | zero => rfl
      | add z z' _ _ hz hz' => simp [hz, hz']
      | smul c z _ hz => simp [hz]
    have hθ0 : t.θ t.Za = 0 := key _ (t.span _ t.Za.2)
    have h1 : (1 : O) = 0 := by
      have := h.Za
      rw [hθ0] at this
      exact (isUnit_zero_iff.1 this).symm
    simpa using smul_mem_boundaries_of_map_eq_zero (E := Y.E) ker (c := 1) (by rw [map_one, h1]) x
  obtain ⟨a0, ha0, hθa0⟩ := h0
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  have hθ : ∀ ν, (t.θ ∘ t.lift) ν = algebraMap k O (t.θ₀ ν) := fun ν => (t.const ν).2
  set a' := a.map (algebraMap k O) with ha'
  set b' := b.map (algebraMap k O) with hb'
  have hab' : a' * b' = evalWords id (t.v ∘ t.lift) t.e := by rw [← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hv _).symm
  have hba' : b' * a' = 1 := by rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hcw : ∀ w : List ι₀, (∀ ν ∈ w, ν ∈ t.𝒯) → ∀ i, ∀ j ≤ i,
      (b' * (w.map (t.v ∘ t.lift)).prod * a') i j = if j = i then algebraMap k O (ζ i ^ w.length) * (w.map (t.θ ∘ t.lift)).prod else 0 :=
    fun w hw i j hj => tensorSpan_key hv hθ htri (x := ((w.map (t.v ∘ t.lift)).prod, (w.map (t.θ ∘ t.lift)).prod)) (d := w.length)
      (Submodule.subset_span ⟨w, hw, fun _ => rfl, rfl⟩) i j hj
  have hGe : rGood t π (fun ν => (op ν).E) σ τ (a' * b') (evalWords f (fun ν => (op (t.lift ν)).E) t.e) := by
    rw [hab']; exact rGood.e sec hc hf
  have hL := (rGood.gen (π := π) (opE := fun ν => (op ν).E) (σ := σ) (τ := τ) a0 (hc a0)).rGood_smul_algebraMap sec (t.θ₀ a0)⁻¹ (hf _)
  have hΛ0 := (hGe.mul hL).mul hGe
  set Lc := b' * (algebraMap k O (t.θ₀ a0)⁻¹ • t.v (t.lift a0)) * a' with hLc
  have hΛ : rGood t π (fun ν => (op ν).E) σ τ (a' * Lc * b') (evalWords f (fun ν => (op (t.lift ν)).E) t.e *
      (f (t.θ₀ a0)⁻¹ • (op (t.lift a0)).E) * evalWords f (fun ν => (op (t.lift ν)).E) t.e) := by
    have e : a' * Lc * b' = a' * b' * (algebraMap k O (t.θ₀ a0)⁻¹ • t.v (t.lift a0)) * (a' * b') := by
      rw [hLc]; simp only [Matrix.mul_assoc]
    rw [e]; exact hΛ0
  have hkey : ∀ i, ∀ j ≤ i, (b' * t.v (t.lift a0) * a') i j = if j = i then algebraMap k O (ζ i ^ 1) * t.θ (t.lift a0) else 0 :=
    tensorSpan_key hv hθ htri (x := (t.v (t.lift a0), t.θ (t.lift a0))) (d := 1)
      (Submodule.subset_span ⟨[a0], by simpa using (t.le ha0).1, by simp, by simp⟩)
  have hLcij : ∀ i j, j ≤ i → Lc i j = if j = i then algebraMap k O (ζ i) else 0 := by
    intro i j hj
    rw [hLc, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hkey i j hj]
    split_ifs
    · rw [(t.const a0).2, smul_eq_mul, pow_one, ← map_mul, ← map_mul]
      congr 1
      field_simp
    · simp
  have hL0 : vanishesBelowBand 0 Lc := fun i l hil => by
    rw [hLcij i l (by rw [Fin.le_iff_val_le_val]; omega), if_neg (by intro e; subst e; omega)]
  have hLd : ∀ i, Lc i i = algebraMap k O (ζ i) := fun i => by rw [hLcij i i le_rfl, if_pos rfl]
  have hLp : ∀ i, Lc i i ^ (p - 1) = 1 := fun i => by
    rw [hLd, ← map_pow, show ζ i ^ (p - 1) = 1 from congrFun hζ i, map_one]
  have hZt : (t.v t.Z, t.θ t.Z) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 1 :=
    mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 (fun a ha => (t.le ha).1) _ t.Z.2
  have hp2 : 2 ≤ p - 1 := by omega
  have hl : (evalLetters id t.v t.ℓ, evalLetters id t.θ t.ℓ) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 1 := by
    have h1 : (evalLetters id t.v t.ℓ, evalLetters id t.θ t.ℓ) = ∑ ν ∈ t.ℓ.support, algebraMap k O (t.ℓ ν) • (t.v ν, t.θ ν) := by
      ext <;> simp [evalLetters, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, algebraMap_smul, Matrix.sum_apply]
    rw [h1]
    exact Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 (fun a ha => (t.le ha).1) ν (t.support_subset₂ hν))
  have hAt : (t.v t.Za * evalLetters id t.v t.ℓ, t.θ t.Za * evalLetters id t.θ t.ℓ) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 2 := by
    have := tensorSpan_mul (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 (fun a ha => (t.le ha).1) _ t.Za.2) hl
    exact this
  have hSt : (t.v t.Zσ * evalLetters id t.v t.ℓ, t.θ t.Zσ * evalLetters id t.θ t.ℓ) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 2 := by
    have := tensorSpan_mul (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 (fun a ha => (t.le ha).1) _ t.Zσ.2) hl
    exact this
  obtain ⟨α, hα⟩ := su (t.θ t.Za * evalLetters id t.θ t.ℓ)
  have hαu : IsUnit (π α) := by rw [hα]; exact h.Za.mul t.unit
  obtain ⟨u0, hu0⟩ := h.Zσ
  obtain ⟨w, hw⟩ := su (↑u0⁻¹ * evalLetters id t.θ t.ℓ)
  have hw' : π (γ * w) = t.θ t.Zσ * evalLetters id t.θ t.ℓ := by
    rw [map_mul, hw, ← hu0, mul_assoc, Units.mul_inv_cancel_left]
  have hwu : IsUnit (π w) := by rw [hw]; exact (Units.isUnit _).mul t.unit
  have main : ∀ n, rKill t π (fun ν => (op ν).E) σ τ a' b' ϖ (evalWords f (fun ν => (op (t.lift ν)).E) t.e) n i x ∧
      rKill t π (fun ν => (op ν).E) σ τ a' b' ϖ (evalWords f (fun ν => (op (t.lift ν)).E) t.e) n i x' :=
    nat_downward_induction m (fun n hn => ⟨compression_vanishes_of_top_le_band faith hGe hx hex hn, compression_vanishes_of_top_le_band faith hGe hx' hex' hn⟩) (fun n hK =>
      bandDescent_step_pair su ker sec faith hc hf hGe hba' hcw hΛ hL0 hLd hLp hp2 (IsPolynomiallyRealised.gen _) hZt h.Z.symm
        ((IsPolynomiallyRealised.gen _).mul (IsPolynomiallyRealised.evalLinear_realised sec t.ℓ)) hAt ((IsPolynomiallyRealised.gen _).mul (IsPolynomiallyRealised.evalLinear_realised sec t.ℓ)) hSt hα hαu hw' hwu ch.1 hϖ.1 ch.2 hϖ.2 left
        hx hx' hZx' hex' (by simpa only [mul_assoc] using h62) hγ hK.1 hK.2)
  have h1 := (main 0).1 1 1 rGood.one (by rw [Matrix.mul_one, hba']; exact vanishesBelowBand.one)
  rw [mul_one] at h1
  have := sub_mem h1 hex
  rwa [sub_sub_cancel] at this

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
