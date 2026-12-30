import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.OrdinaryFontaineMazur
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder IsOpenKernelHom du md)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open IsobaricTensorProduct TensorInfinitesimalCharacters LatticeRepresentationDictionary
theorem exact_tensor_product_holds : T.MTc := by
  intro p l n n' n'' _ ι w w' k _ r r' r'' hk h h' h'' hW hT hU ⟨S', u', k', ⟨t', ht'⟩, B', m'⟩ ⟨S'', u'', k'', ⟨t'', ht''⟩, B'', m''⟩
  choose T hr hu hs hi using fun q : Fin S'.r × Fin S''.r =>
    tens' hk (S'.f q.1) (S''.f q.2) (temp hW u'' (fun P hP o => m'' P hP (Or.inl o)) q.2)
  have hn : n = n' * n'' := by
    have := congrArg ι (hT 1 (one_mem _))
    rw [hom_one h, hom_one h', hom_one h''] at this
    simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin, map_natCast, map_mul] at this
    exact_mod_cast this
  refine ⟨uni T, fun _ => rfl, ?_, ⟨fun τ => multisetOfSums (t' τ) (t'' τ), fun τ => ⟨?_, ?_, fun z hz => ?_⟩⟩, B' ∪ B'', fun P hP o φ hφ => ?_⟩
  · rw [uni_rank, hn, ← k', ← k'']
    simp only [hr]
    rw [Fintype.sum_prod_type]
    simp only [RamanujanSelberg.RealIsobaricSum.rank]
    rw [Finset.sum_mul_sum]
  · obtain ⟨b', hb', e'⟩ := (inf_iff u' _ _).1 (ht' τ).1
    obtain ⟨b'', hb'', e''⟩ := (inf_iff u'' _ _).1 (ht'' τ).1
    beta_reduce
    rw [e', e'', tenA_sum_sum_eq_sum_prod]
    exact uni_inf hu _ _ fun q => hi q _ _ _ (hb' q.1) (hb'' q.2)
  · beta_reduce
    rw [(ht' τ).2.1, (ht'' τ).2.1, tenA_map_neg_map_neg]
  · obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨a, ha, rfl⟩ := (ht' τ).2.2 x hx
    obtain ⟨a', ha', rfl⟩ := (ht'' τ).2.2 y hy
    exact ⟨a + a', by omega, by push_cast; ring⟩
  · have o' : (Off B' P ∨ LiesOverPrimeNe l p P ∧ Uni k P r') ∧ (Off B'' P ∨ LiesOverPrimeNe l p P ∧ Uni k P r'') := by
      rcases o with o | ⟨v, u⟩
      · exact ⟨Or.inl fun p m => o p (Finset.mem_union_left _ m), Or.inl fun p m => o p (Finset.mem_union_right _ m)⟩
      · exact ⟨Or.inr ⟨v, (hU P hP v u).1⟩, Or.inr ⟨v, (hU P hP v u).2⟩⟩
    obtain ⟨a', s', e'⟩ := m' P hP o'.1 φ hφ
    obtain ⟨a'', s'', e''⟩ := m'' P hP o'.2 φ hφ
    obtain ⟨b', hb', rfl⟩ := (sat_iff u' _ _).1 s'
    obtain ⟨b'', hb'', rfl⟩ := (sat_iff u'' _ _).1 s''
    refine ⟨productMultiset (∑ i, b' i) (∑ j, b'' j), ?_, ?_⟩
    · rw [productMultiset_sum_sum]
      exact uni_sat hu _ _ fun p => hs p _ _ _ (hb' p.1) (hb'' p.2)
    · have c := productMultiset_map_mul (∑ i, b' i) (∑ j, b'' j) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w')
      rw [e', e'', ← pow_add, roots_charpoly_map_complex, roots_charpoly_map_complex] at c
      rw [← c, roots_charpoly_map_complex]
      refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
      rw [sum_pow_ten_eq_mul, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, tr_cm ι h hφ.1, tr_cm ι h' hφ.1, tr_cm ι h'' hφ.1,
        hT _ (pow_mem hφ.1 m), map_mul]
theorem mac : T.MAc := by
  intro p l n _ ι k _ r hk hn hz hI hs
  obtain ⟨F, _, _, _, _, t⟩ := tw hk
  obtain ⟨-, -, hA⟩ := SolubleTowers.towers F k t
  obtain ⟨⟨f, fn, fs, fi⟩, -⟩ := hA n (rh ι hz.1) (continuous_complexRep_of_openKernel ι hz) (isIrreducible_rep_rh ι hz.1 hn hI) (isSolvable_range_rh ι hz.1 hs)
  have hz' := hz
  obtain ⟨h, N, fN, hN⟩ := hz
  obtain ⟨B, hB⟩ := SolubleTowers.FrobeniusMatching.unram N fN
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, fn], ⟨fun _ => Multiset.replicate n 0, fun τ =>
    ⟨(inf_iff (fun _ => rfl) _ _).2 ⟨fun _ => Multiset.replicate n 0, fun _ => fi τ,
      (Fin.sum_univ_one (M := Multiset ℂ) fun _ => Multiset.replicate n 0).symm⟩, by simp, fun z hz => ⟨0, le_rfl, ?_⟩⟩⟩,
    B, fun P hP o φ hφ => ?_⟩
  · rw [Multiset.eq_of_mem_replicate hz]; simp
  have eσ : (gE k ((gE k).symm ⟨φ, hφ.1⟩) : G) = φ := by rw [MulEquiv.apply_symm_apply]
  have ov : (TotallyRealModularity.pl k P hP).asIdeal = P.under (𝓞 k) := (PolarisedDeformation.pt k P hP).ov
  have hp : (pP k P).IsPrime := Ideal.comap_isPrime _ _ (H := hP.isPrime)
  have hsat := fs (TotallyRealModularity.pl k P hP) (pP k P) ((gE k).symm ⟨φ, hφ.1⟩) hp ((under_primeTransport k P).trans ov.symm)
    (fun s hs => ?_) (fun x => ?_)
  · refine ⟨(rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots, (sat_iff (fun _ => rfl) _ _).2
      ⟨fun _ => (rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots, fun _ => hsat,
      (Fin.sum_univ_one (M := Multiset ℂ) fun _ => (rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots).symm⟩, ?_⟩
    rw [roots_charpoly_map_complex, rh_val_eq_cm_gE, eσ]
    simp
  · have hi : (gE k s : G) ∈ Ine P := AddSubgroup.mem_inertia.2 fun x => by
      have := hs (th k x)
      rw [← th_smul, ← map_sub, map_mem_primeTransport_iff] at this
      exact this
    have h1 : r (gE k s : G) = 1 := by
      rcases o with o | ⟨-, u⟩
      · exact hN _ ⟨(gE k s).2, hB P hP o hi⟩
      · exact one_of_uni hz' (gE k s).2 (u _ ⟨hi, (gE k s).2⟩)
    show Matrix.GeneralLinearGroup.map ι.toRingHom (r (gE k s : G)) = 1
    rw [h1, map_one]
  · obtain ⟨y, rfl⟩ := (th k).surjective x
    have e : Ideal.absNorm (TotallyRealModularity.pl k P hP).asIdeal = normOfPlaceUnder k P := by
      rw [ov, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
    rw [e, ← th_smul, ← map_pow, ← map_sub, map_mem_primeTransport_iff, eσ]
    exact hφ.2 y
theorem exact_tensor_product_third_claim : T.MWc := by
  intro p l _ k _ ι s tk hs _ m
  obtain ⟨π, w, B, h⟩ := m
  have := tk.2
  obtain ⟨f, n, hf, hi⟩ := RamanujanSelberg.up k ⟨⟨2, π⟩, two_pos, w.1⟩
  have hI := (TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds k π w.1).1 w
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, n], ⟨fun _ => {1 / 2, -1 / 2}, fun τ =>
    ⟨(inf_iff (fun _ => rfl) _ _).2 ⟨fun _ => {1 / 2, -1 / 2}, fun _ => hI τ ▸ hi τ,
      (Fin.sum_univ_one (M := Multiset ℂ) fun _ => {1 / 2, -1 / 2}).symm⟩, ?_, fun z hz => ?_⟩⟩, B, fun P hP o φ hφ => ?_⟩
  · have a : (-(1 / 2) : ℂ) = -1 / 2 := by ring
    have b : (-(-1 / 2) : ℂ) = 1 / 2 := by ring
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, a, b]
    exact Multiset.pair_comm _ _
  · rcases (by simpa using hz : z = 1 / 2 ∨ z = -1 / 2) with rfl | rfl
    · exact ⟨0, by omega, by norm_num⟩
    · exact ⟨1, le_rfl, by norm_num⟩
  obtain ⟨⟨hP', sp⟩, -, fr⟩ := h P hP (o.imp_right And.left)
  have e := fr φ hφ
  have cp : (gen (du s) φ⁻¹).val.charpoly = (up s φ).val.charpoly := by
    rw [gen_inv hs (inv_mem hφ.1), inv_inv, Matrix.charpoly_transpose]
  rw [cp] at e
  refine ⟨RamanujanSelberg.satR π (TotallyRealModularity.pl k P hP), ⟨fun _ => RamanujanSelberg.satR π (TotallyRealModularity.pl k P hP), fun _ => hf _ sp, by simp⟩, ?_⟩
  show _ = ((up s φ).val.charpoly.map ι.toRingHom).roots
  rw [e, TotallyRealModularity.hp2]
  have : (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt k P hP).v)).map (fun α : ℂ => X - C (((√(GaloisComparison.qq k P) : ℝ) : ℂ) * α)) =
      ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt k P hP).v)).map fun α : ℂ => ((√(GaloisComparison.qq k P) : ℝ) : ℂ) * α).map fun x => X - C x := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  simp [EllipticTateModule.normOfPlaceUnder, GaloisComparison.qq]
  rfl
end AbelianSurfaceModularity
