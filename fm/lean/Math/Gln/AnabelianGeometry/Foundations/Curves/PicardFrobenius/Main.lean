import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.PushforwardCommutes

noncomputable section
open Classical Polynomial

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem picard_frobenius_of_hypotheses (hE2 : E2) (hE3 : E3) (hX1 : X1) (hIz : H.PointMapFibreStatement) (hPG : H.DegreeParallelogramLaw) (hB2 : B2) (hTB : ArtinSchreierPicard.PicardTorsionBasisExists) (hLF2 : H.FrobeniusPolynomialAllPrimes)
    (hZ1 : Z1) (hX0 : X0) : B3 := by
  intro l κ F K L _ _ _ _ _ _ _ _ hXt a ε f n N u u' s hS hf hDb hFo hRt
  obtain ⟨hl, hch, hacκ, hFb, action_eq_on_level, hF, hL, hE, hc⟩ := id hXt
  have := hch
  have := hacκ
  have := action_eq_on_level
  have ha : IsLegendreParameter a := hS.1
  have hb : IsLegendreParameter (algebraMap κ K a) := PadicSections.G.LtL_T0_A.admissible_parameter_algebraMap ha
  obtain ⟨s0, hs0, hFo0⟩ := exists_restrict_automorphism hXt s hFo
  choose u0 hu0 using fun i => ConstantExtensionPoints.exists_eq_image_of_hasCoordsIn_range (algebraMap F L) (hc a) (u i) (hDb.2.1 i).1
  choose u0' hu0' using fun i => ConstantExtensionPoints.exists_eq_image_of_hasCoordsIn_range (algebraMap F L) (hc a) (u' i) (hDb.2.1 i).2.1
  have hu := funext hu0
  have hu' := funext hu0'
  subst hu hu'
  obtain ⟨hNc0, hcl2, hcl3⟩ := dualBasis_descends hE2 hE3 hX1 hXt a ha u0 u0' hDb
  have hu0f : ∀ i, HasCoordsIn₂ {z | s0.σ z = z} (u0 i) ∧ HasCoordsIn₂ {z | s0.σ z = z} (u0' i) := fun i =>
    ⟨hasCoordsIn_fixed_of_im hc s s0 hs0 _ (hRt i).1, hasCoordsIn_fixed_of_im hc s s0 hs0 _ (hRt i).2⟩
  have hXk := Xt_base_of_Xt hXt
  obtain ⟨μ, hμm, hμ⟩ := hLF2 l (2 * f) κ F s0 hXk (by omega) hFo0
  set ka : ℤ := ((ε : ℤ) * l) ^ f with hka
  obtain ⟨c, hμc, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd μ hμm.ne_zero ka
  have hcka : c.eval ka ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.2 h)
  refine ⟨c, hcka, ?_⟩
  have hkill := LtL_B3_S3j hB2 hTB hE2 hE3 hXk u0 u0' s0 hS hf hDb.1 hFo0 hu0f hNc0 hcl3 μ c _ hμ hμc
  have hs0κ : ∀ d, s0.σ (algebraMap κ F d) = algebraMap κ F (d ^ l ^ (2 * f)) := hFo0.1
  have hsK : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (d ^ l ^ (2 * f)) := hFo.1
  have hplP0 : ∀ i P, pl a (u0 i) P ∈ P0 κ F := fun i P => by
    obtain ⟨-, -, ⟨d, -, hd⟩, -⟩ := hE3 κ F a hF ha _ (hNc0 i)
    exact (hd P).1
  let e0 : Pic κ F →+ Pic κ F := N • AddMonoidHom.id _ - ∑ i, (pl a (u0 i)).comp (pu a (u0' i))
  have he0 : ∀ x, e0 x = N • x - ∑ i, pl a (u0 i) (pu a (u0' i) x) := fun x => by simp [e0]
  have hcomm : ∀ x, e0 (Pic.push s0 x) = Pic.push s0 (e0 x) := by
    intro x
    rw [he0, he0, map_sub, map_nsmul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hpu : pu a (u0' i) (Pic.push s0 x) = ka • pu a (u0' i) x :=
      pu_push_eq_frobenius_smul (κ := κ) (K := κ) (L := F) hE2 hF hS f s0 hs0κ (u0' i) (hu0f i).2 x
    have hpl : ∀ P, Pic.push s0 (pl a (u0 i) P) = pl a (u0 i) (ka • P) := fun P =>
      push_pl_eq_pl_smul (κ := κ) (K := κ) (L := F) hE3 hF hl hS f s0 hs0κ (u0 i) (hu0f i).1 (hNc0 i) P
    rw [hpu, hpl]
  let φ0 : AddMonoid.End (Pic κ F) :=
    (aeval ((Pic.push s0).toIntLinearMap : Module.End ℤ (Pic κ F)) c).toAddMonoidHom.comp e0
  have hφ0 : ∀ x, φ0 x = aeval ((Pic.push s0).toIntLinearMap : Module.End ℤ (Pic κ F)) c (e0 x) := fun x => rfl
  have hZh : ∀ x ∈ P0 κ F, φ0 x ∈ P0 κ F ∧ φ0 (Pic.push s0 x) = Pic.push s0 (φ0 x) ∧
      ∀ M : ℕ, ¬ l ∣ M → M • x = 0 → φ0 x = 0 := by
    intro x hx
    refine ⟨?_, ?_, fun M hM hMx => ?_⟩
    · rw [hφ0]
      apply aeval_push_mem_p0
      rw [he0]
      exact (P0 κ F).sub_mem ((P0 κ F).nsmul_mem hx _) ((P0 κ F).sum_mem fun i _ => hplP0 i _)
    · rw [hφ0, hφ0, hcomm, aeval_push_comm_push]
    · rw [hφ0, he0]; exact hkill x M hM hMx
  obtain ⟨Qs, hQsinf⟩ := hZ1 l (2 * f) κ F s0 φ0 hXk (by omega) hFo0 hZh
  have hNc0' : ∀ i, IsNonconstantPoint a (u0' i) := by
    intro i hi
    obtain ⟨P, hP⟩ := supersingular_exists_nsmul_ne_zero hl hS N hDb.1
    apply hP
    have h2 := hcl2 i i P
    rw [if_pos rfl] at h2
    rw [← h2]
    exact ((hE2 κ F a hF ha (u0' i)).2.2.1 (fun h => h hi)) _ (hplP0 i P)
  let Pb : Fin n → Pt a := fun i => vp a (u0' i) Qs
  let w0 : Fin n → PtL a F := fun i => c.eval ka • (u0' i - ct a (Pb i))
  have hNcw : ∀ i, IsNonconstantPoint a (w0 i) := by
    intro i
    apply isNonconstantPoint_zsmul (K := κ) (L := F) hPG hF a ha _ ?_ _ hcka
    rintro ⟨Q, hQ⟩
    apply hNc0' i
    refine ⟨Q + Pb i, ?_⟩
    rw [ct_add₂, hQ, sub_add_cancel]
  have hvw : ∀ i, vp a (w0 i) Qs = 0 := by
    intro i
    obtain ⟨g, hg⟩ := PadicSections.G.LtL_TR_A.exists_addMonoidHom_valueAtPlace hE2 a hF ha Qs
    show vp a (c.eval ka • (u0' i - ct a (Pb i))) Qs = 0
    rw [← hg, map_zsmul, map_sub, hg, hg, PadicSections.G.LtL_T0_A.valueAtPlace_constantPoint, sub_self, smul_zero]
  have hdat : ∀ i, IsNonconstantPoint a (u0 i) ∧ IsNonconstantPoint a (w0 i) ∧ vp a (w0 i) Qs = 0 := fun i => ⟨hNc0 i, hNcw i, hvw i⟩
  have hψ0 : ∀ x ∈ P0 κ F, φ0 x = FrobeniusCorrespondenceMap a N c s0 u0 w0 x := fun x hx => by
    rw [hφ0, he0]
    exact aeval_push_eq_frobeniusCorrespondenceMap (κ := κ) (K := κ) (L := F) hE2 hE3 hF hl hS f s0 hs0κ N c u0 u0' (fun i => (hu0f i).1) hNc0
      Pb x hx
  have hZ : {W | FrobeniusCorrespondenceMap a N c s0 u0 w0 (df W Qs) = 0}.Infinite :=
    hQsinf.mono fun W hW => by
      show _ = 0
      rw [← hψ0 _ (AddSubgroup.subset_closure ⟨W, Qs, rfl⟩)]
      exact hW
  have hS5 := frobeniusCorrespondenceMap_eq_zero_on_p0 hE2 hE3 hX1 hIz hX0 hl hch hacκ hFb hF a f n N c u0 w0 s0 Qs ha hs0κ hdat hZ
  intro x hx
  rw [aeval_push_eq_frobeniusCorrespondenceMap hE2 hE3 hL hl hS f s hsK N c _ _ (fun i => (hRt i).1) (fun i => (hDb.2.1 i).2.2.1)
    (fun i => (ct a (Pb i) : PtL a K)) x hx]
  let Φh : PtL a F →+ PtL (algebraMap κ K a) L :=
    AddMonoidHom.mk' (fun v => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v)) (LtL_existsEquivariantCorrespondence_im_add (algebraMap F L) (hc a))
  have hw : (fun i => c.eval ka • ((im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0' i) : PtL (algebraMap κ K a) L) -
      ct _ (ct a (Pb i) : PtL a K))) = fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (w0 i) : PtL (algebraMap κ K a) L) := by
    funext i
    show _ = Φh (c.eval ka • (u0' i - ct a (Pb i)))
    rw [map_zsmul, map_sub]
    show _ = c.eval ka • ((im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0' i)) - (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (ct a (Pb i) : PtL a F)))
    rw [ConstantExtensionPoints.image_constPoint hc a (Pb i)]
  rw [hw]
  obtain ⟨ψh, hψh⟩ := exists_addHom_eq_frobeniusCorrespondenceMap _ N c s (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) : PtL (algebraMap κ K a) L))
    (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (w0 i) : PtL (algebraMap κ K a) L))
  rw [← hψh]
  obtain ⟨ψΦ, Wp, hWp, hsurj, hU, hψ⟩ := ConstantExtensionPoints.exists_placeMap_classMap hX1 hXt
  obtain ⟨⟨φ1, -, hW1⟩, -, -⟩ := hX1 l κ F K L hXt
  have huniq : ∀ (W : HPlace κ F) (W1 W2 : HPlace K L), W1.1.comap (algebraMap F L) = W.1 →
      W2.1.comap (algebraMap F L) = W.1 → W1 = W2 := fun W W1 W2 h1 h2 => (hW1 W).1.unique h1 h2
  have hQ : ∀ Q : HPlace K L, ψh (df Q (Wp Qs)) = 0 := by
    intro Q
    by_cases h : Q.1.comap (algebraMap F L) = ⊤
    · obtain ⟨ι, hι⟩ := exists_embedding_of_place_trivial hL hc Q h
      rw [hψh]
      exact frobeniusCorrespondenceMap_generic_vanishing hE2 hE3 hX1 hIz hXt a f n N c u0 w0 s s0 Qs (Wp Qs) ι Q ha hs0 hsK hs0κ hdat (hWp Qs) hι hZ
    · obtain ⟨W, rfl⟩ := hsurj Q h
      have e : df (Wp W) (Wp Qs) = ψΦ (df W Qs) := by
        unfold df
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, map_sub, hψ, hψ]
      rw [hψh, e, ← frobeniusCorrespondenceMap_baseChange hE2 hE3 hF hL hE hc a ha ψΦ Wp hWp hsurj hU hψ huniq s s0 hs0 N c u0 w0 hNc0,
        hS5 _ (AddSubgroup.subset_closure ⟨W, Qs, rfl⟩), map_zero]
  have hle : P0 K L ≤ ψh.ker := by
    rw [P0, AddSubgroup.closure_le]
    rintro _ ⟨Q, Q', rfl⟩
    show ψh (df Q Q') = 0
    rw [placeDifference_eq_sub_placeDifference Q Q' (Wp Qs), map_sub, hQ, hQ, sub_self]
  exact hle hx

end PadicSections.G.LocalCurveModels
