import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LastEntryUnit
set_option autoImplicit false
open NumberField IsDedekindDomain Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusWeightPart
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

lemma finite_continuous_embeddings (w : RamanujanSelberg.Pl D.K) : Finite {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ} := by
  refine Finite.of_injective (fun σ => σ.1.comp (algebraMap D.K (w.adicCompletion D.K))) ?_
  intro σ σ' h
  apply Subtype.ext
  have hd := HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 D.K) D.K w
  exact RingHom.ext (congrFun (hd.equalizer σ.2 σ'.2 (funext fun x => RingHom.congr_fun h x)))

lemma fp_mul {α M : Type} [CommMonoid M] [Finite α] (P : α → Prop) (f g : α → M) :
    (∏ᶠ (a) (_ : P a), f a * g a) = (∏ᶠ (a) (_ : P a), f a) * ∏ᶠ (a) (_ : P a), g a :=
  finprod_mem_mul_distrib (s := {a | P a}) (Set.toFinite _)

lemma isNorm_mul {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} {x x' : w.adicCompletion D.K} {y y' : v.adicCompletion D.F}
    (h : IsNorm (D := D) x y) (h' : IsNorm (D := D) x' y') : IsNorm (D := D) (x * x') (y * y') := by
  intro τ
  have := finite_continuous_embeddings (D := D) w
  rw [map_mul, h τ, h' τ, ← fp_mul]
  simp only [map_mul]

lemma isNorm_unique {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (hE : Nonempty (Emb (D := D) v))
    {x : w.adicCompletion D.K} {y y' : v.adicCompletion D.F}
    (h : IsNorm (D := D) x y) (h' : IsNorm (D := D) x y') : y = y' := by
  obtain ⟨τ⟩ := hE
  exact τ.1.injective (by rw [h τ, h' τ])

lemma natCast_under {A : Fld} (Q : Ideal Zb) (n : ℕ) : (n : 𝓞 A) ∈ Q.under (𝓞 A) ↔ (n : Zb) ∈ Q := by
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]

lemma p_mem_of_P {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  unfold Datum.P at hv
  split_ifs at hv with hu
  · obtain ⟨w', ⟨Q, _, hQw, hQv⟩, _, ⟨Q', _, hQ'w, hQ'v⟩⟩ := hv
    have h1 : (B.p : Zb) ∈ Q' := (natCast_under Q' B.p).1 (hQ'v ▸ D.hvv)
    have h2 : (B.p : 𝓞 D.kF) ∈ w'.asIdeal := hQ'w ▸ (natCast_under Q' B.p).2 h1
    have h3 : (B.p : Zb) ∈ Q := (natCast_under Q B.p).1 (hQw ▸ h2)
    exact hQv ▸ (natCast_under Q B.p).2 h3
  · exact absurd hv (Set.notMem_empty v)

lemma p_mem_of_In {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) : (B.p : 𝓞 D.K) ∈ w.asIdeal := by
  obtain ⟨v, hv, Q, _, hQw, hQv⟩ := hw
  have h3 : (B.p : Zb) ∈ Q := (natCast_under Q B.p).1 (hQv ▸ p_mem_of_P hv)
  exact hQw ▸ (natCast_under Q B.p).2 h3

lemma finite_In : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.P w}.Finite := by
  have hne : Ideal.span {(B.p : 𝓞 D.K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast B.fp.out.ne_zero
  refine (Ideal.finite_factors hne).subset fun w hw => ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact p_mem_of_In hw

lemma exists_exp_lt {g : WithZero (Multiplicative ℤ)} (hg : g ≠ 0) : ∃ k : ℕ, WithZero.exp (-(k : ℤ)) < g := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, WithZero.exp a = g := ⟨_, WithZero.exp_log hg⟩
  refine ⟨a.natAbs + 1, ?_⟩
  rw [WithZero.exp_lt_exp]
  omega

lemma restrict_small {R : Type} [Ring R] [Valued R (WithZero (Multiplicative ℤ))]
    (γ : (MonoidWithZeroHom.ValueGroup₀ (MonoidWithZeroHom.ofClass
      (Valued.v : Valuation R (WithZero (Multiplicative ℤ)))))ˣ) :
    ∃ k : ℕ, ∀ z : R, Valued.v z ≤ WithZero.exp (-(k : ℤ)) → Valued.v.restrict z < γ.1 := by
  have hpos : (0 : WithZero (Multiplicative ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    have := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (zero_lt_iff.2 γ.ne_zero)
    simpa using this
  obtain ⟨k, hk⟩ := exists_exp_lt hpos.ne'
  exact ⟨k, fun z hz => (Valuation.restrict_lt_iff_lt_embedding _).2 (lt_of_le_of_lt hz hk)⟩

lemma unit_v {L : Type} [Field L] [NumberField L] {v : HeightOneSpectrum (𝓞 L)} (y : (v.adicCompletionIntegers L)ˣ) :
    Valued.v ((y : v.adicCompletionIntegers L) : v.adicCompletion L) = 1 := by
  have h1 : ((y : v.adicCompletionIntegers L) : v.adicCompletion L) * (((y⁻¹ : (v.adicCompletionIntegers L)ˣ) :
      v.adicCompletionIntegers L) : v.adicCompletion L) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  exact val_eq_one_of (y : v.adicCompletionIntegers L).2 (y⁻¹ : (v.adicCompletionIntegers L)ˣ).1.2
    (by rw [h1, sub_self, map_zero]; exact zero_lt_one)

lemma units_nhds {L : Type} [Field L] [NumberField L] {v : HeightOneSpectrum (𝓞 L)}
    {V : Set (v.adicCompletionIntegers L)ˣ} (hV : V ∈ 𝓝 1) : ∃ k : ℕ, ∀ y : (v.adicCompletionIntegers L)ˣ,
      Valued.v (((y : v.adicCompletionIntegers L) : v.adicCompletion L) - 1) ≤ WithZero.exp (-(k : ℤ)) → y ∈ V := by
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap, Filter.mem_comap] at hV
  obtain ⟨t, ht, hsub⟩ := hV
  rw [map_one, Prod.one_eq_mk, mem_nhds_prod_iff] at ht
  obtain ⟨a, ha, b, hb, hab⟩ := ht
  have hb' : MulOpposite.op ⁻¹' b ∈ 𝓝 (1 : v.adicCompletionIntegers L) :=
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hb
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at ha hb'
  obtain ⟨a', ha', hsa⟩ := ha
  obtain ⟨b', hb'', hsb⟩ := hb'
  obtain ⟨γ1, hγ1⟩ := Valued.mem_nhds.1 ha'
  obtain ⟨γ2, hγ2⟩ := Valued.mem_nhds.1 hb''
  obtain ⟨k1, hk1⟩ := restrict_small γ1
  obtain ⟨k2, hk2⟩ := restrict_small γ2
  refine ⟨max k1 k2, fun y hy => hsub (hab ?_)⟩
  have hle : ∀ k, k ≤ max k1 k2 → WithZero.exp (-((max k1 k2 : ℕ) : ℤ)) ≤ WithZero.exp (-(k : ℤ)) := by
    intro k hk; rw [WithZero.exp_le_exp]; omega
  rw [Units.embedProduct_apply]
  refine Set.mk_mem_prod (hsa (hγ1 (hk1 _ ?_))) (hsb (hγ2 (hk2 _ ?_)))
  · simp only [OneMemClass.coe_one]
    exact hy.trans (hle k1 (le_max_left _ _))
  · simp only [OneMemClass.coe_one]
    have h1 : ((y : v.adicCompletionIntegers L) : v.adicCompletion L) * (((y⁻¹ : (v.adicCompletionIntegers L)ˣ) :
        v.adicCompletionIntegers L) : v.adicCompletion L) = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
    have h2 : (((y⁻¹ : (v.adicCompletionIntegers L)ˣ) : v.adicCompletionIntegers L) : v.adicCompletion L) - 1 =
        -((((y : v.adicCompletionIntegers L) : v.adicCompletion L) - 1) *
          (((y⁻¹ : (v.adicCompletionIntegers L)ˣ) : v.adicCompletionIntegers L) : v.adicCompletion L)) := by
      linear_combination h1
    rw [h2, Valuation.map_neg, Valuation.map_mul, unit_v y⁻¹, mul_one]
    exact hy.trans (hle k2 (le_max_right _ _))

lemma weightGroup_mem_nhds_of_congr_one (U : OpenSubgroup (WeightGroup D)) (v : D.P) : ∃ k : ℕ, ∀ y : (v.1.adicCompletionIntegers D.F)ˣ,
    Valued.v (((y : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) - 1) ≤ WithZero.exp (-(k : ℤ)) →
      (QuotientGroup.mk (atv v y) : WeightGroup D) ∈ U := by
  have hc : Continuous fun y : (v.1.adicCompletionIntegers D.F)ˣ => (QuotientGroup.mk (atv v y) : WeightGroup D) := by
    unfold atv; exact QuotientGroup.continuous_mk.comp (continuous_mulSingle (A := fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v)
  have hV : (fun y : (v.1.adicCompletionIntegers D.F)ˣ => (QuotientGroup.mk (atv v y) : WeightGroup D)) ⁻¹' (U : Set (WeightGroup D)) ∈ 𝓝 1 :=
    hc.continuousAt.preimage_mem_nhds (by
      have : (QuotientGroup.mk (atv v 1) : WeightGroup D) = 1 := by simp [atv]
      rw [this]; exact U.isOpen.mem_nhds U.one_mem)
  exact units_nhds hV

end ArtinGaloisProofs.NebentypusWeightPart
