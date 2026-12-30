import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.TorsionLifts
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.EigenvectorsTranslate

noncomputable section

namespace PadicSections.G.UniquenessCore

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.SimilarTranslates PadicSections.G.Uniqueness₄ PadicSections.G.TranslationLinearMap PadicSections.G.EigenvectorScalar
  PadicSections.G.TranslationOfSum PadicSections.G.TorsionLifts

theorem core_of (hS0c : S0c) (hS2 : S2) (hS3 : S3) (hDv : Dv) (hCn : ThetaFunctionFifthStatement) : Core := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m W hl hlp hm hMi A g f' hA hg hf' hg0 hf0 hgeig hfeig
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  set L := k0 K k Ω with hLd
  haveI : IsAlgClosed L := hL.1
  have hν : ¬ p ∣ l ^ (2 * m) := not_dvd_pow hp hl hlp _
  have hν2 : 2 ≤ l ^ (2 * m) := two_le_pow hl hm
  set ν := l ^ (2 * m) with hνd
  have hAν : T.IsFixedOverSubfield L (ν • A) := galoisFixed_nsmul₂ _ hA _
  set V := Submodule.span L (T.Sec L ν (ν • A)) with hV
  haveI : FiniteDimensional L V := by
    obtain ⟨C, hC⟩ := hT.o13
    exact (hC L ν (ν • A) hL hAν hν2).1
  haveI : Finite (T.TorsionQuotient ν) := (hDv p K k Ω hp hU h T hT ν hν).2.1
  choose lift hlift using fun x : T.TorsionQuotient ν => lift_ex c0_of hDv hp hU hT hν x
  have hlT : ∀ x, lift x ∈ T.TorsionPreimageSubgroup ν := fun x => (hlift x).1
  have hlF : ∀ x, T.IsFixedOverSubfield L (lift x) := fun x => (hlift x).2.2
  have hlmk : ∀ x, (QuotientAddGroup.mk (⟨lift x, hlT x⟩ : T.TorsionPreimageSubgroup ν) : T.TorsionQuotient ν) = x :=
    fun x => (hlift x).2.1
  let Φ : T.TorsionQuotient ν → (T.M → Ω) →ₗ[L] (T.M → Ω) := fun x => trL L ν (lift x)
  have hstab : ∀ x, ∀ v ∈ V, Φ x v ∈ V := by
    intro x v hv
    have hle : V ≤ V.comap (Φ x) := Submodule.span_le.2 fun f hf =>
      Submodule.subset_span (tr_sec hS0c hp hU hT hL hν2 hAν (hlF x) (hlT x) hf)
    exact hle hv
  have hinj : ∀ x v, Φ x v = 0 → v = 0 := fun x v h0 => tr_eq_zero h0
  have hgV : g ∈ V := Submodule.subset_span hg
  have hfV : f' ∈ V := Submodule.subset_span hf'
  have hVne : V ≠ ⊥ := fun h0 => hg0 (by
    have := hgV; rw [h0, Submodule.mem_bot] at this; exact this)
  obtain ⟨-, hlam, hpow, -, -, -, hnd7, ε, hε⟩ := hS2 p K k Ω hp hU h T hT ν hν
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
          T.χx (lift (a + b) - (lift a + lift b)) (ν • (lift a + lift b) + ν • A) *
          T.χx (ν • lift b) (lift a)) • Φ a (Φ b v) := by
      intro v hv
      have h1 := tr_add_span hS0c hp hU hT hL hν2 hAν (hlT a) (hlT b) hy hv
      rw [← e0] at h1
      exact h1
    have hcL := scal_of_rel L V hVne (Φ (a + b)) ((Φ a).comp (Φ b)) (hstab _)
      (fun v hv => hstab a _ (hstab b v hv)) (fun v h0 => hinj b v (hinj a _ h0)) _ hrel
    have hc0 : (T.cx (lift (a + b) - (lift a + lift b)) ^ ν *
          T.χx (lift (a + b) - (lift a + lift b)) (ν • (lift a + lift b) + ν • A) *
          T.χx (ν • lift b) (lift a)) ≠ 0 := by
      intro h0
      have := hrel g hgV
      rw [h0, zero_smul] at this
      exact hg0 (hinj _ _ this)
    refine ⟨Units.mk0 ⟨_, hcL⟩ (fun h0 => hc0 (congrArg Subtype.val h0)), fun v hv => ?_⟩
    rw [lsmul_eq]
    exact hrel v hv
  have hdim := dim_sq c0_of hDv hS3 hCn hp hU hT hl hlp hm hA
  have hcard : (Nat.card (T.TorsionQuotient ν) : L) ≠ 0 := by
    refine card_ne hU L fun hd => hν (hp.dvd_of_dvd_pow (n := 2 * h) ?_)
    rw [← hCn p K k Ω hp hU h T hT ν hν]
    exact hd
  have hΛW : ∀ y ∈ T.Λ, y ∈ W := fun y hy =>
    (hMi.1 y).2 ⟨T.Λ.nsmul_mem hy ν, fun B hB => (hlam B y ((hMi.1 B).1 hB).1 hy).2⟩
  let W' : AddSubgroup (T.TorsionQuotient ν) :=
    (W.addSubgroupOf (T.TorsionPreimageSubgroup ν)).map (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup ν)))
  have hW'W : ∀ x ∈ W', lift x ∈ W := by
    intro x hx
    obtain ⟨⟨w, hwT⟩, hwW, rfl⟩ := AddSubgroup.mem_map.1 hx
    have hsub := mk_eq_sub (hlT _) hwT (hlmk _)
    have e1 : lift (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup ν)) ⟨w, hwT⟩) =
        w - (w - lift (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup ν)) ⟨w, hwT⟩)) := by abel
    rw [e1]
    exact W.sub_mem ((AddSubgroup.mem_addSubgroupOf).1 hwW) (hΛW _ hsub)
  have hmemW' : ∀ (B : T.M) (hB : B ∈ T.TorsionPreimageSubgroup ν), B ∈ W →
      (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup ν) : T.TorsionQuotient ν) ∈ W' := fun B hB hBW =>
    AddSubgroup.mem_map.2 ⟨⟨B, hB⟩, (AddSubgroup.mem_addSubgroupOf).2 hBW, rfl⟩
  have hiso : ∀ a ∈ W', ∀ b ∈ W', e a b = 1 := fun a ha b hb =>
    hone' a b (((hMi.1 (lift b)).1 (hW'W b hb)).2 (lift a) (hW'W a ha))
  have heigL : ∀ {u : T.M → Ω}, u ∈ V → u ≠ 0 → (∀ w ∈ W, ∃ c : Ω, T.Tr ν w u = c • u) →
      ∀ a, lift a ∈ W → ∃ c : L, Φ a u = c • u := by
    intro u hu hu0 hueig a ha
    obtain ⟨c, hc⟩ := hueig (lift a) ha
    have hcL := eig_mem L V (Φ a) (hstab a) (fun c v => tr_smul _ _ c v) hu hu0 hc
    exact ⟨⟨c, hcL⟩, by rw [lsmul_eq]; exact hc⟩
  have hμex : ∀ a, ∃ c : L, a ∈ W' → Φ a g = c • g := fun a => by
    by_cases ha : a ∈ W'
    · obtain ⟨c, hc⟩ := heigL hgV hg0 hgeig a (hW'W a ha); exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' ha⟩
  have hμex' : ∀ a, ∃ c : L, a ∈ W' → Φ a f' = c • f' := fun a => by
    by_cases ha : a ∈ W'
    · obtain ⟨c, hc⟩ := heigL hfV hf0 hfeig a (hW'W a ha); exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' ha⟩
  choose μ hμ using hμex
  choose μ' hμ' using hμex'
  have hperp : ∀ b, (∀ a ∈ W', e a b = 1) → ∃ c : L, Φ b g = c • g := by
    intro b hb
    refine heigL hgV hg0 hgeig b ((hMi.1 (lift b)).2 ⟨hlT b, fun B hBW => ?_⟩)
    have hBT : B ∈ T.TorsionPreimageSubgroup ν := ((hMi.1 B).1 hBW).1
    rw [hrep (lift b) B hBT (hlT b)]
    exact hone _ _ (hb _ (hmemW' B hBT hBW))
  obtain ⟨b, c, hbc⟩ := PadicSections.G.HeisenbergCorollary.heisenberg_eigenvectors_translate_of_isotropic L V Φ hstab hinj e hcard hnd hcomm hadd hdim W' hiso
    hgV hfV hg0 hf0 μ μ' (fun a ha => hμ a ha) (fun a ha => hμ' a ha) hperp
  refine ⟨lift b, hlT b, (c : Ω), ?_⟩
  rw [hbc, lsmul_eq]
  rfl

end PadicSections.G.UniquenessCore

end
