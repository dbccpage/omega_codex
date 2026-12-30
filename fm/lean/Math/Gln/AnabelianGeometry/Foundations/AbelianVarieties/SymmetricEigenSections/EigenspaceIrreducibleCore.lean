import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.IsotropicSubgroupOrderSquareLevel

noncomputable section

namespace PadicSections.G.EigenspaceIrreducibleCore

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.SimilarTranslates PadicSections.G.Uniqueness₄ PadicSections.G.TranslationLinearMap PadicSections.G.EigenvectorScalar
  PadicSections.G.TranslationOfSum PadicSections.G.TorsionLifts PadicSections.G.JointEigenspace₂ PadicSections.G.HeisenbergData PadicSections.G.SectionProductClosure₂ PadicSections.G.IsotropicSubgroupOrder PadicSections.G.IsotropicSubgroupOrderSquareLevel

theorem f3_main (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hS2 : S2) (hS3 : S3)
    (hDv : Dv) (hCn : ThetaFunctionFifthStatement) : F3 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m W β f e L hl hlp hm hSy hMi hpe hle he2 hLc
  have hSy0 := hSy
  obtain ⟨hβ, -, hf, hf0, heig, -⟩ := hSy
  have hC0 := c0_of p K k Ω hp hU
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hC0.1
  have hk0L : k0 K k Ω ≤ L := (hC0.2.1 L hLc).1
  haveI : IsAlgClosed L := hLc.1
  have fxL : ∀ {X : T.M}, T.IsFixedOverSubfield (k0 K k Ω) X → T.IsFixedOverSubfield L X := fun hX σ hσ =>
    hX σ (fun c hc => hσ c (hk0L hc))
  have ha2 : 2 ≤ l ^ m := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hpa : ¬ p ∣ l ^ m := not_dvd_pow hp hl hlp m
  have hpe2 : ¬ p ∣ e ^ 2 := fun hd => hpe (hp.dvd_of_dvd_pow hd)
  have hpea : ¬ p ∣ e * l ^ m := fun hd => ((Nat.Prime.dvd_mul hp).1 hd).elim hpe hpa
  have hea2 : 2 ≤ e * l ^ m := le_trans he2 (Nat.le_mul_of_pos_right e (by omega))
  have hν : ¬ p ∣ (l ^ (2 * m)) := not_dvd_pow hp hl hlp _
  have hν2 : 2 ≤ (l ^ (2 * m)) := two_le_pow hl hm
  have hn1 : (l ^ (2 * m)) = (l ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  have hN1 : (e ^ 2 * l ^ (2 * m)) = (e * l ^ m) ^ 2 := by rw [mul_pow, hn1]
  have hpN : ¬ p ∣ (e ^ 2 * l ^ (2 * m)) := by rw [hN1]; exact fun hd => hpea (hp.dvd_of_dvd_pow hd)
  have hN2 : 2 ≤ (e ^ 2 * l ^ (2 * m)) := le_trans hν2 (Nat.le_mul_of_pos_left _ (by positivity))
  have hcop : Nat.Coprime (l ^ (2 * m)) (e ^ 2) := by
    rw [hn1]
    exact Nat.Coprime.pow 2 2 (Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd hl).2 hle))
  have hβL : T.IsFixedOverSubfield L β := fxL hβ
  have hfL : f ∈ T.Sec L (l ^ (2 * m)) ((l ^ (2 * m)) • β) :=
    ((hS0b p K k Ω hp hU h T hT (k0 K k Ω) hk0 (l ^ (2 * m)) _ f hν2 (galoisFixed_nsmul₂ _ hβ _) hf).2.1 L hLc hk0L)
  obtain ⟨F0, hF0d⟩ : ∃ F0 : T.M → Ω, F0 = fun X => f X ^ (e ^ 2) := ⟨_, rfl⟩
  have hF0 : F0 ∈ T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β) := by
    have := pow_sec hS0a hp hU hT hLc hν2 (galoisFixed_nsmul₂ _ hβL _) hfL (e ^ 2 - 1)
    have e1 : e ^ 2 - 1 + 1 = e ^ 2 := by
      have : 1 ≤ e ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    rw [e1, smul_smul] at this
    rw [hF0d]
    exact this
  have hyp155 : F0 ≠ 0 := by
    intro h0
    apply hf0
    funext X
    have := congrFun h0 X
    rw [hF0d] at this
    exact (pow_eq_zero_iff (pow_ne_zero 2 (by omega : e ≠ 0))).1 this
  have htrF0 : ∀ (w : T.M) (c : Ω), (l ^ (2 * m)) • w ∈ T.Λ → T.Tr (l ^ (2 * m)) w f = c • f →
      T.Tr (e ^ 2 * l ^ (2 * m)) w F0 = c ^ (e ^ 2) • F0 := by
    intro w c hw hc
    rw [hF0d, tr_pow hw (e ^ 2) f, hc]
    funext X
    simp [mul_pow]
  obtain ⟨φ, hφinj, hφmk⟩ := exists_torsion_inclusion_hom T (l ^ (2 * m)) (e ^ 2)
  have hcardν := card_W' hS0c hS2 hS3 hDv hCn hp hU hT ha2 hpa (l ^ (2 * m)) hn1 hSy0 hMi
  have hcardN : Nat.card ((((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ)) = (l ^ m) ^ (2 * h) := by
    rw [AddSubgroup.card_map_of_injective hφinj, hcardν]
  obtain ⟨lift, hl1, hl2, H⟩ := setup' hS0c hS2 hS3 hDv hCn hp hU hT hLc hea2 hpea hβL (e ^ 2 * l ^ (2 * m)) hN1
  have hlT : ∀ x, lift x ∈ T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)) := fun x => (hl1 x).1
  have hlmk : ∀ x, (QuotientAddGroup.mk (⟨lift x, hlT x⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m))) : T.TorsionQuotient (e ^ 2 * l ^ (2 * m))) = x :=
    fun x => (hl1 x).2
  obtain ⟨-, hlamν, hpowν, -, -, hmulν, -⟩ := hS2 p K k Ω hp hU h T hT (l ^ (2 * m)) hν
  obtain ⟨hbilN, -, -, -, -, -, -, ε, hεN⟩ := hS2 p K k Ω hp hU h T hT (e ^ 2 * l ^ (2 * m)) hpN
  obtain ⟨-, hlamE, -, -, -, hmulE, -⟩ := hS2 p K k Ω hp hU h T hT (e ^ 2) hpe2
  have hΛW : ∀ y ∈ T.Λ, y ∈ W := fun y hy =>
    (hMi.1 y).2 ⟨T.Λ.nsmul_mem hy (l ^ (2 * m)), fun B hB => (hlamν B y ((hMi.1 B).1 hB).1 hy).2⟩
  have hWT : ∀ w ∈ W, w ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)) := fun w hw => ((hMi.1 w).1 hw).1
  have hWTN : ∀ w ∈ W, w ∈ T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)) := fun w hw => mem_torsion_mul_left (hWT w hw) (e ^ 2)
  have hmemN : ∀ (B : T.M) (hB : B ∈ W),
      (QuotientAddGroup.mk (⟨B, hWTN B hB⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m))) : T.TorsionQuotient (e ^ 2 * l ^ (2 * m))) ∈
        (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
          (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) := by
    intro B hB
    rw [← hφmk B (hWT B hB)]
    exact AddSubgroup.mem_map_of_mem φ (AddSubgroup.mem_map.2
      ⟨⟨B, hWT B hB⟩, (AddSubgroup.mem_addSubgroupOf).2 hB, rfl⟩)
  have hliftW : ∀ x ∈ (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ), lift x ∈ W := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hx
    obtain ⟨⟨w, hwT⟩, hwW, rfl⟩ := AddSubgroup.mem_map.1 hy
    have hwW' : w ∈ W := (AddSubgroup.mem_addSubgroupOf).1 hwW
    have e1 : φ (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))) ⟨w, hwT⟩) =
        QuotientAddGroup.mk (⟨w, mem_torsion_mul_left hwT (e ^ 2)⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m))) := hφmk w hwT
    have hsub := mk_eq_sub (hlT _) (mem_torsion_mul_left hwT (e ^ 2)) ((hlmk _).trans e1)
    have e2 : lift (φ (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))) ⟨w, hwT⟩)) =
        w - (w - lift (φ (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))) ⟨w, hwT⟩))) := by abel
    rw [e2]
    exact W.sub_mem hwW' (hΛW _ hsub)
  have heeW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, T.ee (e ^ 2 * l ^ (2 * m)) w₁ w₂ = 1 := by
    intro w₁ h₁ w₂ h₂
    rw [hmulν (e ^ 2) w₁ w₂ (hWTN w₁ h₁) (hWT w₂ h₂),
      weilPairing_nsmul_left_of_not_dvd hS2 hp hU hT hν (hWT w₁ h₁) (hWT w₂ h₂), ((hMi.1 w₁).1 h₁).2 w₂ h₂, one_pow]
  have hiso : ∀ x ∈ (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ),
      ∀ y ∈ (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ),
      T.ee (e ^ 2 * l ^ (2 * m)) (lift y) (lift x) = 1 := fun x hx y hy => heeW _ (hliftW y hy) _ (hliftW x hx)
  have heeE : ∀ b ∈ T.TorsionPreimageSubgroup (e ^ 2), ∀ w ∈ W, T.ee (e ^ 2 * l ^ (2 * m)) b w = 1 := by
    intro b hb w hw
    have h1 := hmulE (l ^ (2 * m)) w b (mem_Tn_mul_of_mem (hWT w hw) (e ^ 2)) hb
    rw [(hlamE b ((l ^ (2 * m)) • w) hb (hWT w hw)).2, mul_comm (l ^ (2 * m)) (e ^ 2)] at h1
    exact weilPairing_eq_one_swap hS2 hp hU hT hpN (mem_Tn_mul_of_mem hb (l ^ (2 * m))) (hWTN w hw) h1
  have hAN : T.IsFixedOverSubfield L ((e ^ 2 * l ^ (2 * m)) • β) := galoisFixed_nsmul₂ _ hβL _
  haveI hfd : FiniteDimensional L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) := by
    obtain ⟨C, hC⟩ := hT.o13
    exact (hC L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β) hLc hAN hN2).1
  have hstabV : ∀ (B : T.M), T.IsFixedOverSubfield L B → (e ^ 2 * l ^ (2 * m)) • B ∈ T.Λ →
      ∀ v ∈ Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β)), trL L (e ^ 2 * l ^ (2 * m)) B v ∈
        Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β)) := by
    intro B hB hBN v hv
    have hle : Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β)) ≤
        (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))).comap (trL L (e ^ 2 * l ^ (2 * m)) B) :=
      Submodule.span_le.2 fun g hg =>
        Submodule.subset_span (tr_sec hS0c hp hU hT hLc hN2 hAN hB hBN hg)
    exact hle hv
  have hF0V : F0 ∈ Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β)) := Submodule.subset_span hF0
  have hαex : ∀ x, ∃ c : L, x ∈ (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) → trL L (e ^ 2 * l ^ (2 * m)) (lift x) F0 = c • F0 := by
    intro x
    by_cases hx : x ∈ (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ)
    · obtain ⟨c, hc⟩ := heig (lift x) (hliftW x hx)
      have h1 := htrF0 (lift x) _ (hWT _ (hliftW x hx)) hc
      have hcL := eig_mem L _ (trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (hstabV _ (fxL (hl2 x)) (hlT x))
        (fun c v => tr_smul _ _ c v) hF0V hyp155 h1
      exact ⟨⟨_, hcL⟩, fun _ => by rw [lsmul_eq]; exact h1⟩
    · exact ⟨0, fun h' => absurd h' hx⟩
  choose α hα using hαex
  have hF0E : F0 ∈ (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α) := ⟨hF0V, fun x hx => hα x hx⟩
  have hne : (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α) ≠ ⊥ := by
    intro h0; rw [h0, Submodule.mem_bot] at hF0E; exact hyp155 hF0E
  obtain ⟨hd, hirr⟩ := H _ hiso α hne
  obtain ⟨X0, hX0⟩ : ∃ X, F0 X ≠ 0 := by
    by_contra hne'
    push_neg at hne'
    exact hyp155 (funext hne')
  have hsub1 : ∀ F ∈ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e, F ∈ (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α) := by
    intro F hF
    refine ⟨Submodule.subset_span hF.1, fun x hx => ?_⟩
    obtain ⟨c, hc⟩ := heig (lift x) (hliftW x hx)
    have h1 := hF.2 (lift x) (hliftW x hx) c hc
    have h2 := htrF0 (lift x) c (hWT _ (hliftW x hx)) hc
    have h3 := hα x hx
    rw [lsmul_eq] at h3
    have h4 : ((α x : L) : Ω) = c ^ (e ^ 2) := by
      have h5 : ((α x : L) : Ω) • F0 = c ^ (e ^ 2) • F0 := h3.symm.trans h2
      have := congrFun h5 X0
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ hX0 this
    show trL L (e ^ 2 * l ^ (2 * m)) (lift x) F = α x • F
    rw [lsmul_eq, h4]
    exact h1
  have hsub2 : ∀ v ∈ (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α), v ∈ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e := by
    intro v hv
    have hvS : v ∈ T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β) := sec_closed hS0d hp hU hT hLc hN2 hAN hv.1
    refine ⟨hvS, fun w hw c hc => ?_⟩
    have hxW := hmemN w hw
    have hsub := mk_eq_sub (hlT _) (hWTN w hw)
      (hlmk (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)))))
    have hy : lift (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)))) - w ∈ T.Λ := by
      have := T.Λ.neg_mem hsub; rwa [neg_sub] at this
    have e0 : lift (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)))) =
        w + 0 + (lift (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)))) - w) := by abel
    have h0Λ : (e ^ 2 * l ^ (2 * m)) • (0 : T.M) ∈ T.Λ := by rw [smul_zero]; exact T.Λ.zero_mem
    obtain ⟨κ, k1, k2⟩ : ∃ κ : Ω,
        T.Tr (e ^ 2 * l ^ (2 * m)) (lift (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m))))) v = κ • T.Tr (e ^ 2 * l ^ (2 * m)) w v ∧
        T.Tr (e ^ 2 * l ^ (2 * m)) (lift (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m))))) F0 =
          κ • T.Tr (e ^ 2 * l ^ (2 * m)) w F0 := by
      have k1 := tr_add_sec hS0c hp hU hT hLc hN2 hAN (hWTN w hw) h0Λ hy hvS
      have k2 := tr_add_sec hS0c hp hU hT hLc hN2 hAN (hWTN w hw) h0Λ hy hF0
      rw [← e0, tr_zero_pt] at k1 k2
      exact ⟨_, k1, k2⟩
    have hA1 : T.Tr (e ^ 2 * l ^ (2 * m)) (lift (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m))))) F0 =
        ((α (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)))) : L) : Ω) • F0 := by
      have := hα _ hxW; rwa [lsmul_eq] at this
    have hA2 : T.Tr (e ^ 2 * l ^ (2 * m)) (lift (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m))))) v =
        ((α (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)))) : L) : Ω) • v := by
      have := hv.2 _ hxW; rwa [lsmul_eq] at this
    have hα0 := eig_ne hyp155 hA1
    have hw0 := htrF0 w c (hWT w hw) hc
    rw [k2, hw0, smul_smul] at hA1
    have hακ : κ * c ^ (e ^ 2) = ((α (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)))) : L) : Ω) := by
      have := congrFun hA1 X0
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ hX0 this
    have hκ0 : κ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hακ; exact hα0 hακ.symm
    rw [k1, ← hακ, ← smul_smul] at hA2
    funext X
    have := congrFun hA2 X
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    exact mul_left_cancel₀ hκ0 this
  have hspan : Submodule.span L (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e) = (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α) :=
    le_antisymm (Submodule.span_le.2 hsub1) (fun v hv => Submodule.subset_span (hsub2 v hv))
  have hB : ∀ b ∈ T.TorsionPreimageSubgroup (e ^ 2), T.IsFixedOverSubfield (k0 K k Ω) b → ∀ F ∈ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e,
      T.Tr (e ^ 2 * l ^ (2 * m)) b F ∈ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e := by
    intro b hb hbk F hF
    have hbN : b ∈ T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)) := mem_Tn_mul_of_mem hb (l ^ (2 * m))
    refine ⟨tr_sec hS0c hp hU hT hLc hN2 hAN (fxL hbk) hbN hF.1, fun w hw c hc => ?_⟩
    have h1 := hεN w b F (hWTN w hw) hbN
    rw [heeE b hb w hw, one_zpow, one_smul, hF.2 w hw c hc, tr_smul] at h1
    exact h1
  refine ⟨?_, hB, ?_⟩
  · rw [hspan]
    rw [hcardN, mul_pow] at hd
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hd
  · intro U hUle hst
    rw [hspan] at hUle ⊢
    refine hirr U hUle fun b' hb' v hv => ?_
    have hBN := hlT b'
    have hBW : ∀ w ∈ W, T.ee (e ^ 2 * l ^ (2 * m)) (lift b') w = 1 := by
      intro w hw
      have hsub := mk_eq_sub (hlT _) (hWTN w hw)
        (hlmk (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m)))))
      have k1 := weilPairing_add_mem_Lambda_right hS2 hp hU hT hpN hBN
        (hlT (QuotientAddGroup.mk (⟨w, hWTN w hw⟩ : T.TorsionPreimageSubgroup (e ^ 2 * l ^ (2 * m))))) hsub
      rw [add_sub_cancel] at k1
      rw [k1]; exact hb' _ (hmemN w hw)
    have hg := Nat.gcd_eq_gcd_ab (l ^ (2 * m)) (e ^ 2)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    obtain ⟨b₂, hb₂d⟩ : ∃ b₂ : T.M, b₂ = (((l ^ (2 * m) : ℕ) : ℤ) * Nat.gcdA (l ^ (2 * m)) (e ^ 2)) • lift b' := ⟨_, rfl⟩
    obtain ⟨w₁, hw₁d⟩ : ∃ w₁ : T.M,
      w₁ = (((e ^ 2 : ℕ) : ℤ) * Nat.gcdB (l ^ (2 * m)) (e ^ 2)) • lift b' := ⟨_, rfl⟩
    have hsplit : lift b' = b₂ + w₁ := by
      rw [hb₂d, hw₁d, ← add_zsmul, ← hg, one_zsmul]
    have hBz : ∀ z : ℤ, z • ((e ^ 2 * l ^ (2 * m)) • lift b') ∈ T.Λ := fun z => T.Λ.zsmul_mem hBN z
    have hb₂ : b₂ ∈ T.TorsionPreimageSubgroup (e ^ 2) := by
      show (e ^ 2) • b₂ ∈ T.Λ
      have : (e ^ 2) • b₂ = Nat.gcdA (l ^ (2 * m)) (e ^ 2) • ((e ^ 2 * l ^ (2 * m)) • lift b') := by
        rw [hb₂d, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul]
        congr 1
        push_cast; ring
      rw [this]; exact hBz _
    have hw₁ : w₁ ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)) := by
      show (l ^ (2 * m)) • w₁ ∈ T.Λ
      have : (l ^ (2 * m)) • w₁ = Nat.gcdB (l ^ (2 * m)) (e ^ 2) • ((e ^ 2 * l ^ (2 * m)) • lift b') := by
        rw [hw₁d, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul]
        congr 1
        push_cast; ring
      rw [this]; exact hBz _
    have hw₁W : w₁ ∈ W := by
      refine (hMi.1 w₁).2 ⟨hw₁, fun w hw => ?_⟩
      have h1 : T.ee (e ^ 2 * l ^ (2 * m)) w₁ w = 1 := by
        have h2 := (hbilN b₂ w₁ w (mem_Tn_mul_of_mem hb₂ (l ^ (2 * m))) (mem_torsion_mul_left hw₁ (e ^ 2)) (hWTN w hw)).1
        rw [← hsplit, hBW w hw, heeE b₂ hb₂ w hw, one_mul] at h2
        exact h2.symm
      rw [hmulν (e ^ 2) w₁ w (mem_torsion_mul_left hw₁ (e ^ 2)) (hWT w hw),
        weilPairing_nsmul_left_of_not_dvd hS2 hp hU hT hν hw₁ (hWT w hw)] at h1
      have h3 := hpowν w₁ w hw₁ (hWT w hw)
      exact (pow_eq_one_iff_of_coprime hcop.symm).1 ⟨h1, h3⟩
    have hfl := (hDv p K k Ω hp hU h T hT (e ^ 2) hpe2).2.2 b₂ hb₂
    obtain ⟨y, hy, hyF⟩ := hT.o6b (k0 K k Ω) hk0 b₂ hfl
    have hb₃ : b₂ + y ∈ T.TorsionPreimageSubgroup (e ^ 2) := by
      show (e ^ 2) • (b₂ + y) ∈ T.Λ
      rw [smul_add]; exact T.Λ.add_mem hb₂ (T.Λ.nsmul_mem hy _)
    have hw₀ : w₁ - y ∈ W := W.sub_mem hw₁W (hΛW y hy)
    have hsplit2 : lift b' = (w₁ - y) + (b₂ + y) + 0 := by rw [hsplit]; abel
    obtain ⟨c₀, hc₀⟩ := heig (w₁ - y) hw₀
    haveI : FiniteDimensional L (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α) := Submodule.finiteDimensional_of_le (fun u hu => hu.1)
    have h0Λ : y - y ∈ T.Λ := by rw [sub_self]; exact T.Λ.zero_mem
    have hbst : ∀ u ∈ (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α), trL L (e ^ 2 * l ^ (2 * m)) (b₂ + y) u ∈ (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α) := fun u hu =>
      hsub1 _ (hB _ hb₃ hyF u (hsub2 u hu))
    obtain ⟨κ, hκ⟩ : ∃ κ : Ω, ∀ u ∈ (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α),
        trL L (e ^ 2 * l ^ (2 * m)) (lift b') u = κ • trL L (e ^ 2 * l ^ (2 * m)) (b₂ + y) u := by
      refine ⟨(T.cx (0 : T.M) ^ (e ^ 2 * l ^ (2 * m)) * T.χx (0 : T.M) ((e ^ 2 * l ^ (2 * m)) • (w₁ - y + (b₂ + y)) + (e ^ 2 * l ^ (2 * m)) • β) * T.χx ((e ^ 2 * l ^ (2 * m)) • (b₂ + y)) (w₁ - y) * c₀ ^ (e ^ 2)), fun u hu => ?_⟩
      have k1 := tr_add_span hS0c hp hU hT hLc hN2 hAN (hWTN (w₁ - y) hw₀) (mem_Tn_mul_of_mem hb₃ (l ^ (2 * m)))
        T.Λ.zero_mem hu.1
      rw [← hsplit2] at k1
      rw [k1]
      have h2 := (hsub2 _ (hbst u hu)).2 (w₁ - y) hw₀ c₀ hc₀
      show _ • T.Tr (e ^ 2 * l ^ (2 * m)) (w₁ - y) (trL L (e ^ 2 * l ^ (2 * m)) (b₂ + y) u) = _
      rw [h2, smul_smul]
    have hκL := scal_of_rel L (EgS L (Submodule.span L (T.Sec L (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β))) (fun x => trL L (e ^ 2 * l ^ (2 * m)) (lift x)) (((W.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (l ^ (2 * m)))))).map φ) α) hne (trL L (e ^ 2 * l ^ (2 * m)) (lift b')) (trL L (e ^ 2 * l ^ (2 * m)) (b₂ + y))
      (fun u hu => by
        refine ⟨hstabV _ (fxL (hl2 b')) hBN u hu.1, fun x hx => ?_⟩
        have h1 := hεN (lift x) (lift b') u (hlT x) hBN
        rw [hb' x hx, one_zpow, one_smul] at h1
        show T.Tr (e ^ 2 * l ^ (2 * m)) (lift x) (T.Tr (e ^ 2 * l ^ (2 * m)) (lift b') u) = α x • T.Tr (e ^ 2 * l ^ (2 * m)) (lift b') u
        rw [h1]
        show trL L (e ^ 2 * l ^ (2 * m)) (lift b') (trL L (e ^ 2 * l ^ (2 * m)) (lift x) u) = _
        rw [hu.2 x hx, map_smul]
        all_goals rfl)
      hbst (fun u h0 => tr_eq_zero h0) κ hκ
    have := hκ v (hUle hv)
    show trL L (e ^ 2 * l ^ (2 * m)) (lift b') v ∈ U
    rw [this, show κ = ((⟨κ, hκL⟩ : L) : Ω) from rfl, ← lsmul_eq]
    exact U.smul_mem _ (hst _ hb₃ hyF v hv)

end PadicSections.G.EigenspaceIrreducibleCore

end
