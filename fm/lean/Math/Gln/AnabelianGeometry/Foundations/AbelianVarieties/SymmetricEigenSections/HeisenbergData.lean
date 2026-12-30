import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.TorsionLifts
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.JointEigenspace

noncomputable section

namespace PadicSections.G.HeisenbergData

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.SimilarTranslates PadicSections.G.Uniqueness₄ PadicSections.G.TranslationLinearMap PadicSections.G.EigenvectorScalar
  PadicSections.G.TranslationOfSum PadicSections.G.TorsionLifts PadicSections.G.JointEigenspace₂

theorem finrank_span_sections_sq_level (hC0 : C0) (hDv : Dv) (hS3 : S3) (hCn : ThetaFunctionFifthStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : ℕ} (ha2 : 2 ≤ a) (hpa : ¬ p ∣ a) {P : T.M}
    (hP : T.IsFixedOverSubfield L P) :
    Module.finrank L (Submodule.span L (T.Sec L (a ^ 2) (a ^ 2 • P))) = a ^ (2 * h) := by
  have hex := fun x => lift_ex hC0 hDv hp hU hT hpa x
  choose b hb using hex
  obtain ⟨hli, hsp⟩ := hS3 p K k Ω hp hU h T hT L hL a (a • P) ha2 hpa
    (galoisFixed_nsmul₂ _ hP _) b (fun x => by obtain ⟨hB, h1, -⟩ := hb x; exact ⟨hB, h1⟩)
    (fun x => by obtain ⟨-, -, h2⟩ := hb x; exact h2)
  haveI : Finite (T.TorsionQuotient a) := (hDv p K k Ω hp hU h T hT _ hpa).2.1
  haveI : Fintype (T.TorsionQuotient a) := Fintype.ofFinite _
  have hfin := finrank_span_eq_card hli
  rw [hsp] at hfin
  have e2 : a ^ 2 • P = a • (a • P) := by rw [smul_smul, ← pow_two]
  rw [e2, hfin, Fintype.card_eq_nat_card, hCn p K k Ω hp hU h T hT _ hpa]

theorem setup (hS0c : S0c) (hS2 : S2) (hS3 : S3) (hDv : Dv) (hCn : ThetaFunctionFifthStatement) {p : ℕ} {K k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : ℕ} (ha2 : 2 ≤ a) (hpa : ¬ p ∣ a) {P : T.M}
    (hP : T.IsFixedOverSubfield L P) :
    ∃ lift : T.TorsionQuotient (a ^ 2) → T.M,
      (∀ x, ∃ hx : lift x ∈ T.TorsionPreimageSubgroup (a ^ 2),
        (QuotientAddGroup.mk (⟨lift x, hx⟩ : T.TorsionPreimageSubgroup (a ^ 2)) : T.TorsionQuotient (a ^ 2)) = x) ∧
      (∀ x, T.IsFixedOverSubfield (k0 K k Ω) (lift x)) ∧
      ∀ (W' : AddSubgroup (T.TorsionQuotient (a ^ 2))),
        (∀ x ∈ W', ∀ y ∈ W', T.ee (a ^ 2) (lift y) (lift x) = 1) → ∀ α : T.TorsionQuotient (a ^ 2) → L,
        EgS L (Submodule.span L (T.Sec L (a ^ 2) (a ^ 2 • P)))
          (fun x => trL L (a ^ 2) (lift x)) W' α ≠ ⊥ →
        Module.finrank L (EgS L (Submodule.span L (T.Sec L (a ^ 2) (a ^ 2 • P)))
            (fun x => trL L (a ^ 2) (lift x)) W' α) * Nat.card W' = a ^ (2 * h) ∧
        ∀ U : Submodule L (T.M → Ω), U ≤ EgS L (Submodule.span L (T.Sec L (a ^ 2) (a ^ 2 • P)))
            (fun x => trL L (a ^ 2) (lift x)) W' α →
          (∀ b, (∀ x ∈ W', T.ee (a ^ 2) (lift b) (lift x) = 1) →
            ∀ v ∈ U, T.Tr (a ^ 2) (lift b) v ∈ U) →
          U = ⊥ ∨ U = EgS L (Submodule.span L (T.Sec L (a ^ 2) (a ^ 2 • P)))
            (fun x => trL L (a ^ 2) (lift x)) W' α := by
  haveI : IsAlgClosed L := hL.1
  have hν : ¬ p ∣ a ^ 2 := fun hd => hpa (hp.dvd_of_dvd_pow hd)
  have hν2 : 2 ≤ a ^ 2 := le_trans ha2 (Nat.le_self_pow (by norm_num) a)
  set ν := a ^ 2 with hνd
  have hAν : T.IsFixedOverSubfield L (ν • P) := galoisFixed_nsmul₂ _ hP _
  set V := Submodule.span L (T.Sec L ν (ν • P)) with hV
  haveI : FiniteDimensional L V := by
    obtain ⟨C, hC⟩ := hT.o13
    exact (hC L ν (ν • P) hL hAν hν2).1
  haveI : Finite (T.TorsionQuotient ν) := (hDv p K k Ω hp hU h T hT ν hν).2.1
  choose lift hlift using fun x : T.TorsionQuotient ν => lift_ex c0_of hDv hp hU hT hν x
  have hlT : ∀ x, lift x ∈ T.TorsionPreimageSubgroup ν := fun x => (hlift x).1
  have hk0L : k0 K k Ω ≤ L := ((c0_of p K k Ω hp hU).2.1 L hL).1
  have hlF : ∀ x, T.IsFixedOverSubfield L (lift x) := fun x σ hσ => (hlift x).2.2 σ (fun c hc => hσ c (hk0L hc))
  have hlmk : ∀ x, (QuotientAddGroup.mk (⟨lift x, hlT x⟩ : T.TorsionPreimageSubgroup ν) : T.TorsionQuotient ν) = x :=
    fun x => (hlift x).2.1
  refine ⟨lift, fun x => ⟨hlT x, hlmk x⟩, fun x => (hlift x).2.2, ?_⟩
  intro W' hiso0 α hne
  let Φ : T.TorsionQuotient ν → (T.M → Ω) →ₗ[L] (T.M → Ω) := fun x => trL L ν (lift x)
  have hstab : ∀ x, ∀ v ∈ V, Φ x v ∈ V := by
    intro x v hv
    have hle : V ≤ V.comap (Φ x) := Submodule.span_le.2 fun f hf =>
      Submodule.subset_span (tr_sec hS0c hp hU hT hL hν2 hAν (hlF x) (hlT x) hf)
    exact hle hv
  have hinj : ∀ x v, Φ x v = 0 → v = 0 := fun x v h0 => tr_eq_zero h0
  have hVne : V ≠ ⊥ := by
    intro h0
    apply hne
    rw [eq_bot_iff]
    intro v hv
    have := hv.1
    rw [h0] at this
    exact this
  obtain ⟨-, -, hpow, -, -, -, hnd7, ε, hε⟩ := hS2 p K k Ω hp hU h T hT ν hν
  have hee : ∀ x y, T.ee ν (lift y) (lift x) ^ (ε : ℤ) ∈ L := fun x y =>
    scal_of_rel L V hVne ((Φ x).comp (Φ y)) ((Φ y).comp (Φ x))
      (fun v hv => hstab x _ (hstab y v hv)) (fun v hv => hstab y _ (hstab x v hv))
      (fun v h0 => hinj x v (hinj y _ h0)) _ (fun v _ => hε (lift x) (lift y) v (hlT x) (hlT y))
  have hee0 : ∀ x y, T.ee ν (lift y) (lift x) ^ (ε : ℤ) ≠ 0 := fun x y =>
    zpow_ne_zero _ (fun h0 => by
      have := hpow _ _ (hlT y) (hlT x)
      rw [h0, zero_pow (by omega)] at this
      exact zero_ne_one this)
  let e : T.TorsionQuotient ν → T.TorsionQuotient ν → Lˣ := fun x y =>
    Units.mk0 ⟨_, hee x y⟩ (fun h0 => hee0 x y (congrArg Subtype.val h0))
  have he : ∀ x y, ((e x y : L) : Ω) = T.ee ν (lift y) (lift x) ^ (ε : ℤ) := fun x y => rfl
  have hone : ∀ x y, e x y = 1 → T.ee ν (lift y) (lift x) = 1 := by
    intro x y hxy
    have h1 := congrArg (fun u : Lˣ => ((u : L) : Ω)) hxy
    simp only [he, Units.val_one, OneMemClass.coe_one] at h1
    rcases Int.units_eq_one_or ε with h2 | h2 <;> rw [h2] at h1 <;> simpa using h1
  have hone' : ∀ x y, T.ee ν (lift y) (lift x) = 1 → e x y = 1 := by
    intro x y hxy
    apply Units.ext
    apply Subtype.ext
    rw [he, hxy, one_zpow]
    rfl
  have hrep : ∀ (C B : T.M) (hB : B ∈ T.TorsionPreimageSubgroup ν), C ∈ T.TorsionPreimageSubgroup ν →
      T.ee ν C B = T.ee ν C (lift (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup ν))) := by
    intro C B hB hC
    have hsub := mk_eq_sub (hlT _) hB (hlmk (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup ν)))
    have k1 := weilPairing_add_mem_Lambda_right hS2 hp hU hT hν hC (hlT (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup ν))) hsub
    rw [add_sub_cancel] at k1
    exact k1
  have hnd : ∀ a, (∀ b, e a b = 1) → a = 0 := by
    intro a ha
    have h2 : ∀ B ∈ T.TorsionPreimageSubgroup ν, T.ee ν (lift a) B = 1 := by
      intro B hB
      rw [hrep (lift a) B hB (hlT a)]
      exact weilPairing_eq_one_swap hS2 hp hU hT hν (hlT a) (hlT _) (hone _ _ (ha _))
    have h3 : lift a ∈ T.Λ := hnd7 _ (hlT a) h2
    rw [← hlmk a]
    exact (QuotientAddGroup.eq_zero_iff _).2 ((AddSubgroup.mem_addSubgroupOf).2 h3)
  have hcomm : ∀ a b, ∀ v ∈ V, Φ a (Φ b v) = (e a b : L) • Φ b (Φ a v) := by
    intro a b v _
    rw [lsmul_eq, he]
    exact hε (lift a) (lift b) v (hlT a) (hlT b)
  have hadd : ∀ a b, ∃ c : Lˣ, ∀ v ∈ V, Φ (a + b) v = (c : L) • Φ a (Φ b v) := by
    intro a b
    have hh : (QuotientAddGroup.mk (⟨lift a + lift b, (T.TorsionPreimageSubgroup ν).add_mem (hlT a) (hlT b)⟩ :
        T.TorsionPreimageSubgroup ν) : T.TorsionQuotient ν) = QuotientAddGroup.mk ⟨lift (a + b), hlT (a + b)⟩ := by
      rw [hlmk (a + b)]
      show QuotientAddGroup.mk ((⟨lift a, hlT a⟩ : T.TorsionPreimageSubgroup ν) + ⟨lift b, hlT b⟩) = a + b
      rw [QuotientAddGroup.mk_add, hlmk, hlmk]
    have hy := mk_eq_sub _ _ hh
    have e0 : lift (a + b) = lift a + lift b + (lift (a + b) - (lift a + lift b)) := by abel
    have hrel : ∀ v ∈ V, Φ (a + b) v =
        (T.cx (lift (a + b) - (lift a + lift b)) ^ ν *
          T.χx (lift (a + b) - (lift a + lift b)) (ν • (lift a + lift b) + ν • P) *
          T.χx (ν • lift b) (lift a)) • Φ a (Φ b v) := by
      intro v hv
      have h1 := tr_add_span hS0c hp hU hT hL hν2 hAν (hlT a) (hlT b) hy hv
      rw [← e0] at h1
      exact h1
    have hcL := scal_of_rel L V hVne (Φ (a + b)) ((Φ a).comp (Φ b)) (hstab _)
      (fun v hv => hstab a _ (hstab b v hv)) (fun v h0 => hinj b v (hinj a _ h0)) _ hrel
    obtain ⟨g, hgV, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
    have hc0 : (T.cx (lift (a + b) - (lift a + lift b)) ^ ν *
          T.χx (lift (a + b) - (lift a + lift b)) (ν • (lift a + lift b) + ν • P) *
          T.χx (ν • lift b) (lift a)) ≠ 0 := by
      intro h0
      have := hrel g hgV
      rw [h0, zero_smul] at this
      exact hg0 (hinj _ _ this)
    refine ⟨Units.mk0 ⟨_, hcL⟩ (fun h0 => hc0 (congrArg Subtype.val h0)), fun v hv => ?_⟩
    rw [lsmul_eq]
    exact hrel v hv
  have hdim : Module.finrank L V ^ 2 = Nat.card (T.TorsionQuotient ν) := by
    rw [hV, hνd, finrank_span_sections_sq_level c0_of hDv hS3 hCn hp hU hT hL ha2 hpa hP,
      hCn p K k Ω hp hU h T hT _ hν, ← pow_mul, ← pow_mul]
    ring_nf
  have hcard : (Nat.card (T.TorsionQuotient ν) : L) ≠ 0 := by
    refine card_ne hU L fun hd => hν (hp.dvd_of_dvd_pow (n := 2 * h) ?_)
    rw [← hCn p K k Ω hp hU h T hT ν hν]
    exact hd
  have hiso : ∀ x ∈ W', ∀ y ∈ W', e x y = 1 := fun x hx y hy => hone' x y (hiso0 x hx y hy)
  obtain ⟨h1, h2⟩ := finrank_EgS_mul_card_eq_finrank L V Φ hstab hinj e hcard hnd hcomm hadd hdim W' hiso α hne
  refine ⟨?_, fun U hU hst => h2 U hU fun b hb v hv => hst b (fun x hx => hone x b (hb x hx)) v hv⟩
  rw [h1, hV, hνd, finrank_span_sections_sq_level c0_of hDv hS3 hCn hp hU hT hL ha2 hpa hP]

end PadicSections.G.HeisenbergData

end
