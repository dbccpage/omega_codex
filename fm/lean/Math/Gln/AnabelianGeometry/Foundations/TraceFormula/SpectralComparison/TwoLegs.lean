import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.BiInvariance
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part03
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om] {X : Ce ka K}

theorem finite_coset_support_fj [Finite ka] [CharZero Om] (hE : TwoPlaceOperatorRelation) (hF : B.IsFunField ka K) (V : P ka K) (j : ℤ) :
    {c : GL (Fin k) K ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite := by
  obtain ⟨gen, K0, om, ψ, F⟩ := exists_isGlobalCharacterFrame₂ (Om := AlgebraicClosure Om) hF
  have e : ∀ j (c : GL (Fin k) K), algebraMap Om (AlgebraicClosure Om) (fp V j c) = fp V j c := fun j c => by
    unfold fp; split_ifs <;> simp
  refine (finite_cosets_fj_ne_zero hE F k V j).subset fun c h z => h ((map_eq_zero (algebraMap Om (AlgebraicClosure Om))).1 ?_)
  rw [← z]; unfold fj; split_ifs <;> exact e _ _

theorem tensor_heckeKernel_update (h : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N T} {Φ : ExtendedMatrixFamily X k → Om} {Φx x V j} (H : IsProductOfLocalFunctions X N T Φ Φx) (hV : liesOverPlace₄ X x V) (hx : x ∈ T) (hN : N x = 0)
    (hf : {c : G X k ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite) (e : ExtendedMatrixFamily X k → G X k) (he : ∀ u W, liesOverPlace₄ X x W → (e u)⁻¹ * u W ∈ Kx k W) :
    IsProductOfLocalFunctions X N T (kr [(V, j)] Φ) (update Φx x fun δ => ∑ᶠ c : G X k ⧸ Kx k V, fj V j c.out * Φx x (e ((Pi.mulSingle V c.out)⁻¹ * cst δ))) := by
  obtain ⟨b, hb, bf⟩ := exists_place_map_ov_iff_finite_fibers h hX
  obtain ⟨b1, S, b2⟩ := hN ▸ H.2.2.1 x hx
  have e1 : ∀ (u : ExtendedMatrixFamily X k) c, (∀ W, liesOverPlace₄ X x W → c⁻¹ * u W ∈ Kx k W) → Φx x (e u) = Φx x c := fun u c a => by
    rw [← (b1 c (c⁻¹ * e u) (mem_level_zero_iff_forall_over.2 fun W hW => by simpa [mul_assoc] using mul_mem (a W hW) (inv_mem (he u W hW)))).2, mul_inv_cancel_left]
  have he' : ∀ (a : ExtendedMatrixFamily X k) δ W, liesOverPlace₄ X x W → (e (a * cst δ))⁻¹ * (a W * δ) ∈ Kx k W := fun a δ => he _
  let F : ExtendedMatrixFamily X k → Om := fun u => if ∀ W, ¬ liesOverPlace₄ X x W → u W ∈ Kx k W then Φx x (e u) else 0
  have hF : IsProductOfLocalFunctions X 0 {x} F Φx := ⟨le_rfl, fun _ _ => rfl, fun y hy => by rw [Finset.mem_singleton.1 hy]; exact ⟨b1, S, b2⟩, fun u c _ a => by
    refine if_congr ⟨fun d y hy => mem_level_zero_iff_forall_over.2 fun W hW => ?_, fun d W hW => ?_⟩ (by rw [Finset.prod_singleton, e1 u _ fun W hW => (a x W hW).1]) rfl
    · simpa using mul_mem (d W fun z => hy (by simp [← (hb _ _).1 z, ← (hb _ _).1 hW])) (inv_mem (a y W hW).1)
    · simpa using mul_mem (mem_level_zero_iff_forall_over.1 (d _ (by simpa [hb] using hW)) W ((hb _ _).2 rfl)) (a _ W ((hb _ _).2 rfl)).1⟩
  have k1 : IsInPrincipalCongruenceLevel 0 (1 : ExtendedMatrixFamily X k) := fun _ => cong_one _ _
  have bF : IsBiinvariant₂ 0 (kr [(V, j)] F) := biinvariant_kernel (fun u a hu ha => ⟨by simpa using productOfLocalFunctions_level_biinvariant h hB hX hk (N' := 0) (fun _ _ _ => rfl) hF hu ha k1,
    by simpa using productOfLocalFunctions_level_biinvariant h hB hX hk (N' := 0) (fun _ _ _ => rfl) hF hu k1 ha⟩) rfl
  let i : G X k → ExtendedMatrixFamily X k := fun δ W => if liesOverPlace₄ X x W then δ else 1
  have im : ∀ a c, i (a * c) = i a * i c := fun a c => funext fun W => by simp only [i, Pi.mul_apply]; split_ifs <;> simp
  have e2 : ∀ δ, ∑ᶠ c : G X k ⧸ Kx k V, fj V j c.out * Φx x (e ((Pi.mulSingle V c.out)⁻¹ * cst δ)) = kr [(V, j)] F (i δ) := fun δ => by
    rw [kr_cons_eq_finsum]
    refine finsum_congr fun c => congrArg _ ((e1 _ (e ((Pi.mulSingle V c.out)⁻¹ * i δ)) fun W hW => ?_).trans (if_pos fun W hW => ?_).symm)
    · have := he ((Pi.mulSingle V c.out)⁻¹ * i δ) W hW
      rwa [Pi.mul_apply, show i δ W = δ from if_pos hW] at this
    · simp [i, hW, show W ≠ V by rintro rfl; exact hW hV]
  refine ⟨H.1, H.2.1, fun y hy => ?_, fun u c hu hc => ?_⟩
  · by_cases a : y = x
    swap
    · rw [update_of_ne a]; exact H.2.2.1 y hy
    rw [a, update_self, hN]
    refine ⟨fun δ a ha => ?_, Finset.image₂ (fun c t => e (Pi.mulSingle V c.out * cst t)) hf.toFinset S, fun δ z => ?_⟩
    · simp only [e2, im]
      refine bF _ _ ((bf x).subset fun W hW => by_contra fun z => hW ?_) fun W => ?_
      · rw [show i δ W = 1 from if_neg (mt (hb _ _).1 z)]; exact one_mem _
      · simp only [i]; split_ifs with z
        exacts [mem_kb_iff_cong.1 ha W z, cong_one _ _]
    · obtain ⟨c, z⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero z)
      obtain ⟨t, p, q⟩ := b2 _ (right_ne_zero_of_mul z)
      refine ⟨_, Finset.mem_image₂_of_mem (hf.mem_toFinset.2 (left_ne_zero_of_mul z)) p, mem_level_zero_iff_forall_over.2 fun W hW => ?_⟩
      have := mul_mem (mul_mem (he' (Pi.mulSingle V c.out) t W hW) (mem_level_zero_iff_forall_over.1 q W hW)) (he' (Pi.mulSingle V c.out)⁻¹ δ W hW)
      rw [Pi.inv_apply] at this
      simpa only [mul_assoc, mul_inv_cancel_left] using this
  · have : ∀ a : G X k, Φ ((Pi.mulSingle V a)⁻¹ * u) = if ∀ y ∉ T, c y ∈ Kb X y 0 then
        Φx x (e ((Pi.mulSingle V a)⁻¹ * cst (c x))) * ∏ y ∈ T.erase x, Φx y (c y) else 0 := fun a => by
      rw [H.2.2.2 _ (update c x (e ((Pi.mulSingle V a)⁻¹ * cst (c x)))) (isAdelicFamily_mulSingle_inv_mul hu _ _) fun y W hW => ?_, ← Finset.mul_prod_erase _ _ hx, update_self]
      · exact if_congr (forall₂_congr fun y hy => by rw [update_of_ne (by rintro rfl; exact hy hx)])
          (congrArg _ (Finset.prod_congr rfl fun y hy => by rw [update_of_ne (Finset.ne_of_mem_erase hy)])) rfl
      · by_cases z : y = x
        · subst z
          rw [hN, update_self]
          refine cong_zero_of_mem_Kx₂ ?_
          rw [Pi.mul_apply]
          simpa only [mul_assoc, mul_inv_cancel_left] using mul_mem (he' (Pi.mulSingle V a)⁻¹ (c y) W hW) (hc y W hW).1
        · simpa [z, show W ≠ V by rintro rfl; exact z (((hb _ _).1 hW).symm.trans ((hb _ _).1 hV))] using hc y W hW
    rw [kr_cons_eq_finsum, ← Finset.mul_prod_erase _ _ hx, update_self, Finset.prod_congr rfl fun y hy => by rw [update_of_ne (Finset.ne_of_mem_erase hy)]]
    simp only [kr, this]
    split_ifs
    · simp only [finsum_mul, mul_assoc]
    · simp

theorem spectralTwoLegs_of_premises : E0 → ClosureApproximationDescent → TwoPlaceOperatorRelation → DistinctLegsProduct := by
  intro h hB hE ka K _ _ _ X Om _ _ k hX hk N T Φ Φx x V j H hV
  have := hX.1
  have hf := finite_coset_support_fj (Om := Om) (k := k) hE hX.2.2.1 V j
  choose e he using (hB ka K X ℚ k hX hk x 0 le_rfl).2.1
  refine ⟨fun hx => ?_, fun hx hN => ⟨_, tensor_heckeKernel_update h hB hX hk H hV hx hN hf e fun u W a => (he u W a).1⟩⟩
  have ne : ∀ y ∈ T, y ≠ x := fun y hy a => hx (a ▸ hy)
  have H' : IsProductOfLocalFunctions X N (insert x T) Φ (update Φx x (un X x)) := by
    refine ⟨H.1, fun y hy => H.2.1 y fun a => hy (by simp [a]), fun y hy => ?_, fun u c hu hc => ?_⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [update_self, H.2.1 y hx]
        exact ⟨fun u a ha => ⟨if_congr (mul_mem_cancel_left ha) rfl rfl, if_congr (mul_mem_cancel_right ha) rfl rfl⟩, {1},
          fun u z => ⟨1, by simp, by simpa using (ite_ne_right_iff.1 z).1⟩⟩
      · rw [update_of_ne (ne y hy)]; exact H.2.2.1 y hy
    · rw [H.2.2.2 u c hu hc, Finset.prod_insert hx, update_self, un, boole_mul, ← ite_and]
      refine if_congr ⟨fun a => ⟨fun y hy => a y fun z => hy (by simp [z]), a x hx⟩, fun a y hy => ?_⟩
        (Finset.prod_congr rfl fun y hy => by rw [update_of_ne (ne y hy)]) rfl
      by_cases z : y = x
      exacts [z ▸ a.2, a.1 y (by simp [z, hy])]
  have := tensor_heckeKernel_update h hB hX hk H' hV (by simp) (H.2.1 x hx) hf e fun u W a => (he u W a).1
  rw [update_idem, update_self] at this
  convert this using 2
  funext δ
  have e1 : ∀ u : ExtendedMatrixFamily X k, e u ∈ Kb X x 0 ↔ ∀ W, liesOverPlace₄ X x W → u W ∈ Kx k W := fun u => mem_level_zero_iff_forall_over.trans (forall₂_congr fun W hW => by
    rw [← mul_mem_cancel_right (he u W hW).1, mul_inv_cancel_left])
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) δ
  rw [finsum_eq_single _ (δ : G X k ⧸ Kx k V) fun c z => by_contra fun p => z ?_, ha, un, mul_boole, lg]
  · refine if_congr (Iff.trans (forall₂_congr fun W hW => ?_) (e1 _).symm) (by simpa using (fj_biinvariant (one_mem _) a.2).symm) rfl
    by_cases z : W = V
    · subst z; simp [cst]
    · simp [cst, z]
  · rw [← c.out_eq', QuotientGroup.eq]
    simpa [cst] using (e1 _).1 (ite_ne_right_iff.1 (right_ne_zero_of_mul p)).1 V hV
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
