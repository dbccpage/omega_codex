import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.SectionsSubspace

noncomputable section

namespace PadicSections.G.IsotropicSubgroupOrder

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.SimilarTranslates PadicSections.G.Uniqueness₄ PadicSections.G.TranslationLinearMap PadicSections.G.EigenvectorScalar
  PadicSections.G.TranslationOfSum PadicSections.G.TorsionLifts PadicSections.G.JointEigenspace₂ PadicSections.G.HeisenbergData PadicSections.G.SectionProductClosure₂

theorem exists_torsion_inclusion_hom {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (n j : ℕ) :
    ∃ φ : T.TorsionQuotient n →+ T.TorsionQuotient (j * n), Function.Injective φ ∧ ∀ (B : T.M) (hB : B ∈ T.TorsionPreimageSubgroup n),
      φ (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup n)) = QuotientAddGroup.mk (⟨B, mem_torsion_mul_left hB j⟩ : T.TorsionPreimageSubgroup (j * n)) := by
  refine ⟨QuotientAddGroup.map (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup n)) (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (j * n)))
    (AddSubgroup.inclusion (fun A hA => mem_torsion_mul_left hA j)) (fun x hx => by
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
      exact (AddSubgroup.mem_addSubgroupOf).1 hx), ?_, fun B hB => rfl⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hx
    exact (QuotientAddGroup.eq_zero_iff _).2 ((AddSubgroup.mem_addSubgroupOf).2 hx)

theorem card_W (hS0c : S0c) (hS2 : S2) (hS3 : S3) (hDv : Dv) (hCn : ThetaFunctionFifthStatement) {p : ℕ} {K k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {l a : ℕ}
    (ha2 : 2 ≤ a) (hpa : ¬ p ∣ a) {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω}
    (hSy : IsSymmetricEigenSection k T l (a ^ 2) W β f) (hMi : IsStableMaximalIsotropic T (a ^ 2) W) :
    Nat.card ((W.addSubgroupOf (T.TorsionPreimageSubgroup (a ^ 2))).map
      (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (a ^ 2))))) = a ^ (2 * h) := by
  obtain ⟨hβ, -, hf, hf0, heig, -⟩ := hSy
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  haveI : IsAlgClosed (k0 K k Ω) := hL.1
  have hnu : ¬ p ∣ a ^ 2 := fun hd => hpa (hp.dvd_of_dvd_pow hd)
  have hnu2 : 2 ≤ a ^ 2 := le_trans ha2 (Nat.le_self_pow (by norm_num) a)
  obtain ⟨lift, hl1, hl2, H⟩ := setup hS0c hS2 hS3 hDv hCn hp hU hT hL ha2 hpa hβ
  set L := k0 K k Ω with hLd
  have hlT : ∀ x, lift x ∈ T.TorsionPreimageSubgroup (a ^ 2) := fun x => (hl1 x).1
  have hlmk : ∀ x, (QuotientAddGroup.mk (⟨lift x, hlT x⟩ : T.TorsionPreimageSubgroup (a ^ 2)) : T.TorsionQuotient (a ^ 2)) = x :=
    fun x => (hl1 x).2
  have hAnu : T.IsFixedOverSubfield L ((a ^ 2) • β) := galoisFixed_nsmul₂ _ hβ _
  set V := Submodule.span L (T.Sec L (a ^ 2) ((a ^ 2) • β)) with hV
  haveI : FiniteDimensional L V := by
    obtain ⟨C, hC⟩ := hT.o13
    exact (hC L (a ^ 2) ((a ^ 2) • β) hL hAnu hnu2).1
  have hstab : ∀ x, ∀ v ∈ V, trL L (a ^ 2) (lift x) v ∈ V := by
    intro x v hv
    have hle : V ≤ V.comap (trL L (a ^ 2) (lift x)) := Submodule.span_le.2 fun g hg =>
      Submodule.subset_span (tr_sec hS0c hp hU hT hL hnu2 hAnu (hl2 x) (hlT x) hg)
    exact hle hv
  obtain ⟨-, hlam, -⟩ := hS2 p K k Ω hp hU h T hT (a ^ 2) hnu
  have hΛW : ∀ y ∈ T.Λ, y ∈ W := fun y hy =>
    (hMi.1 y).2 ⟨T.Λ.nsmul_mem hy (a ^ 2), fun B hB => (hlam B y ((hMi.1 B).1 hB).1 hy).2⟩
  set W' := (W.addSubgroupOf (T.TorsionPreimageSubgroup (a ^ 2))).map (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (a ^ 2))))
    with hW'd
  have hW'W : ∀ x ∈ W', lift x ∈ W := by
    intro x hx
    obtain ⟨⟨w, hwT⟩, hwW, rfl⟩ := AddSubgroup.mem_map.1 hx
    have hsub := mk_eq_sub (hlT _) hwT (hlmk _)
    have e1 : lift (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (a ^ 2))) ⟨w, hwT⟩) =
        w - (w - lift (QuotientAddGroup.mk' (T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (a ^ 2))) ⟨w, hwT⟩)) := by abel
    rw [e1]
    exact W.sub_mem ((AddSubgroup.mem_addSubgroupOf).1 hwW) (hΛW _ hsub)
  have hiso : ∀ x ∈ W', ∀ y ∈ W', T.ee (a ^ 2) (lift y) (lift x) = 1 := fun x hx y hy =>
    ((hMi.1 (lift y)).1 (hW'W y hy)).2 (lift x) (hW'W x hx)
  have hfV : f ∈ V := Submodule.subset_span hf
  have heigL : ∀ x, lift x ∈ W → ∃ c : L, trL L (a ^ 2) (lift x) f = c • f := by
    intro x hx
    obtain ⟨c, hc⟩ := heig (lift x) hx
    have hcL := eig_mem L V (trL L (a ^ 2) (lift x)) (hstab x) (fun c v => tr_smul _ _ c v) hfV hf0 hc
    exact ⟨⟨c, hcL⟩, by rw [lsmul_eq]; exact hc⟩
  have hμex : ∀ x, ∃ c : L, x ∈ W' → trL L (a ^ 2) (lift x) f = c • f := fun x => by
    by_cases hx : x ∈ W'
    · obtain ⟨c, hc⟩ := heigL x (hW'W x hx); exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' hx⟩
  choose α hα using hμex
  have hfE : f ∈ EgS L V (fun x => trL L (a ^ 2) (lift x)) W' α := ⟨hfV, fun x hx => hα x hx⟩
  have hne : EgS L V (fun x => trL L (a ^ 2) (lift x)) W' α ≠ ⊥ := by
    intro h0; rw [h0, Submodule.mem_bot] at hfE; exact hf0 hfE
  obtain ⟨hd, hirr⟩ := H W' hiso α hne
  have hsp : (L ∙ f) = EgS L V (fun x => trL L (a ^ 2) (lift x)) W' α := by
    rcases hirr (L ∙ f) ((Submodule.span_singleton_le_iff_mem _ _).2 hfE) (fun b hb v hv => by
      have hbW : lift b ∈ W := by
        refine (hMi.1 (lift b)).2 ⟨hlT b, fun B hBW => ?_⟩
        have hBT : B ∈ T.TorsionPreimageSubgroup (a ^ 2) := ((hMi.1 B).1 hBW).1
        have hsub := mk_eq_sub (hlT _) hBT (hlmk (QuotientAddGroup.mk (⟨B, hBT⟩ : T.TorsionPreimageSubgroup (a ^ 2))))
        have k1 := weilPairing_add_mem_Lambda_right hS2 hp hU hT hnu (hlT b)
          (hlT (QuotientAddGroup.mk (⟨B, hBT⟩ : T.TorsionPreimageSubgroup (a ^ 2)))) hsub
        rw [add_sub_cancel] at k1
        rw [k1]
        exact hb _ (AddSubgroup.mem_map.2 ⟨⟨B, hBT⟩, (AddSubgroup.mem_addSubgroupOf).2 hBW, rfl⟩)
      obtain ⟨c, hc⟩ := heigL b hbW
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv
      show trL L (a ^ 2) (lift b) (r • f) ∈ _
      rw [map_smul, hc, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)) with h0 | h0
    · exfalso; exact hf0 (Submodule.span_singleton_eq_bot.1 h0)
    · exact h0
  rw [← hsp, finrank_span_singleton hf0, one_mul] at hd
  exact hd

end PadicSections.G.IsotropicSubgroupOrder

end
