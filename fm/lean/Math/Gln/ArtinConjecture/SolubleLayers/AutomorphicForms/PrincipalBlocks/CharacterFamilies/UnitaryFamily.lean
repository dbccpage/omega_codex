import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.CharacterFamilies.ConjugateFamilies
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.Subquotient
noncomputable section
namespace ArtinSoluble.X.PrincipalBernsteinBlock.Blk
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac Matrix

set_option backward.isDefEq.respectTransparency false
variable {x : LocalCorrespondence.LF} {n : ℕ}
structure UnitaryCharacter (x : LocalCorrespondence.LF) where
  c : x.Kˣ →* ℂˣ
  cont : Continuous c
  norm : ∀ t, ‖(c t : ℂ)‖ = 1

def UnitaryCharacter.sq (χ : UnitaryCharacter x) (ι : Type) [Fintype ι] [DecidableEq ι] (u : Unique ι) : SqInt x.v ι where
  V := ℂ
  π := (AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.triv _) (χ.c.comp GeneralLinearGroup.det)).π
  smooth := by
    refine smooth_iff.2 fun y => ?_
    filter_upwards [AutomorphicRepresentationsGL.Loc.char_open (χ.c.comp (GeneralLinearGroup.det (n := ι))) (χ.cont.comp GeneralLinearGroup.continuous_det)] with g b
    show (χ.c.comp GeneralLinearGroup.det g).1 * y = y
    rw [b, one_mul]
  irr := ⟨inferInstance, fun W _ => eq_bot_or_eq_top W⟩
  ip := innerₛₗ ℂ
  ip_pos := (TemperedForms.trivSq x.v ι).ip_pos
  ip_symm := (TemperedForms.trivSq x.v ι).ip_symm
  ip_inv g a b := by
    show χ.c _ * b * starRingEnd ℂ (χ.c _ * a) = b * starRingEnd ℂ a
    rw [map_mul, mul_mul_mul_comm, Complex.mul_conj', χ.norm]; simp
  sq a b := lt_of_eq_of_lt (MeasureTheory.lintegral_congr fun g => by
    show ‖χ.c _ * b * starRingEnd ℂ a‖ₑ ^ 2 = ‖b * starRingEnd ℂ a‖ₑ ^ 2
    simp only [← ofReal_norm, norm_mul, χ.norm, one_mul]) ((TemperedForms.trivSq x.v ι).sq a b)

abbrev borel₂ (n : ℕ) : Blocks n := ⟨n, id, monotone_id, Function.surjective_id⟩
def fam (χ : Fin n → UnitaryCharacter x) : Fam n x.v := ⟨borel₂ n, fun i => (χ i).sq _ ⟨⟨i, rfl⟩, fun a => Subtype.ext a.2⟩⟩

theorem det_eq {i : Fin n} (M : Matrix ((borel₂ n).B i) ((borel₂ n).B i) x.K) (a b) : M.det = M a b :=
  have : Subsingleton ((borel₂ n).B i) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  Subsingleton.elim a b ▸ det_eq_elem_of_subsingleton M a

variable (χ : Fin n → UnitaryCharacter x)
theorem fam_sc : (fam χ).IsSupercuspidalFamily₂ := fun i _ _ => ⟨_, integralGLSubgroup_compact, fun g h _ => Subgroup.subset_closure
  ⟨fun a b => ((congrArg norm (det_eq (x := x) g.1 a b)).symm.trans h).le, fun a b => ((congrArg norm (det_eq (x := x) g⁻¹.1 a b)).symm.trans (by simpa using h)).le⟩⟩

theorem extendedCharacter_val (c : x.Kˣ →* ℂˣ) (t : x.Kˣ) : ArtinGalois.PrincipalSeriesJacquet.cK c t.1 = c t := by simp [ArtinGalois.PrincipalSeriesJacquet.cK]

theorem dl_fam_eq_prod_smul (l y) : G4.dl (fam χ) l y = (∏ i : Fin n, ((χ i).c (GeneralLinearGroup.det (l i)) : ℂ)) • y :=
  LinearMap.congr_fun (ArtinGaloisProofs.PrincipalSeriesLanglandsParameter.map_smul_pi (Y := fun _ : Fin n => ℂ) _) y

theorem sz_fam (z) {m} (h : m ∈ (StandardLeviDatum (fam χ)).G0) (y) : sz (fam χ) z m y = (∏ i, ArtinGalois.PrincipalSeriesJacquet.cK (χ i).c (m.1.1 i i)) • y := by
  simp only [sz_apply, norm_det_eE_symm_eq_one _ h, Complex.ofReal_one, Complex.one_cpow, Finset.prod_const_one, one_smul, dl_fam_eq_prod_smul]
  exact congrArg (· • y) (Finset.prod_congr rfl fun i _ => (extendedCharacter_val ..).symm.trans (congrArg _ ((det_eq (x := x) _ ⟨i, rfl⟩ ⟨i, rfl⟩).trans (val_eE_symm_apply (fam χ) m i _ _))))

theorem inFam_perm (e : Equiv.Perm (Fin n)) {σ : LocalCorrespondence.Irr x n} (g : σ.rp.Good) : InFam (fam (χ ∘ e)) σ.π → InFam (fam χ) σ.π := by
  rintro ⟨z, q⟩
  have gd : LocalHarmonicAnalysis.Jac.Gd (m0 (fam χ)) (m0 (fam χ)) e := fun a b => by simp [m0, fam, Fin.val_inj]
  refine inFam_of (fam χ) (fam_sc χ) g.1 g.2 (sz (fam (χ ∘ e)) z) (sz_smooth (fam (χ ∘ e)) z) (sz_cusp _ (fam_sc (χ ∘ e)) z) e gd (fun m h y => ?_) q
  refine (sz_fam χ 0 (cw_mem_G0 _ _ gd h) y).trans (.trans (congrArg (· • y) ?_) (sz_fam (χ ∘ e) z h y).symm)
  rw [← e.prod_comp _ _ (by simp)]
  exact Finset.prod_congr rfl fun i _ => congrArg _ (weylConjugation_val (L0 (fam χ)).gm (L0 (fam χ)).gm gd m i i)

theorem con_iff {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (x.G n) V) {C} {σ : LocalCorrespondence.Irr x n} (η : V →ₗ[ℂ] x.G n → ℂ)
    (inj : Function.Injective η) (eq : ∀ g y, η (π g y) = ArtinGalois.PrincipalSeriesJacquet.rr g (η y)) (rg : LinearMap.range η = ArtinGalois.PrincipalSeriesJacquet.PS C) : LocalHarmonicAnalysis.Jac.SubQ π σ.π ↔ ArtinGalois.PrincipalSeriesJacquet.Con C σ := by
  constructor
  · rintro ⟨A, T, a, b, c⟩
    obtain ⟨r, hr⟩ := η.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
    replace hr : ∀ y, r (η y) = y := LinearMap.congr_fun hr
    have st : ArtinGalois.PrincipalSeriesJacquet.Stab (A.map η) := by rintro g _ ⟨y, m, rfl⟩; exact ⟨_, a g y m, eq ..⟩
    have E : ∀ g, ∀ f ∈ A.map η, (T ∘ₗ r) (ArtinGalois.PrincipalSeriesJacquet.rr g f) = σ.π g ((T ∘ₗ r) f) := by
      rintro g _ ⟨y, m, rfl⟩; simp only [LinearMap.comp_apply, ← eq, hr, c g y m]
    refine ⟨A.map η ⊓ LinearMap.ker (T ∘ₗ r), A.map η, rg ▸ LinearMap.map_le_range, inf_le_left,
      fun g f m => ⟨st g f m.1, (E g f m.1).trans ((congrArg _ m.2).trans (map_zero _))⟩, st, T ∘ₗ r, Set.eq_univ_of_forall fun w => ?_, fun f m => ⟨(⟨m, ·⟩), (·.2)⟩, E⟩
    obtain ⟨y, m, rfl⟩ := b.ge (Submodule.mem_top (x := w))
    exact ⟨_, ⟨y, m, rfl⟩, congrArg T (hr y)⟩
  · rintro ⟨_, W, le, -, -, st, T, su, -, E⟩
    refine ⟨W.comap η, T ∘ₗ η, fun g y m => by rw [Submodule.mem_comap, eq]; exact st g _ m, Submodule.eq_top_iff'.2 fun w => ?_, fun g y m => (congrArg T (eq g y)).trans (E g _ m)⟩
    obtain ⟨f, m, rfl⟩ := su.ge (Set.mem_univ w)
    obtain ⟨y, rfl⟩ := rg.ge (le m)
    exact ⟨y, m, rfl⟩

variable {χ} {C : Fin n → x.Kˣ →* ℂˣ} {z : Fin n → ℂ} (hC : ∀ i t, (C i t : ℂ) = (‖t.1‖ : ℂ) ^ z i * (χ i).c t)
include hC

theorem map_pi (E : (fam χ).Y ≃ₗ[ℂ] ℂ) : ((fam χ).InducedFamilySpace z).map (E.toLinearMap.compLeft _) = ArtinGalois.PrincipalSeriesJacquet.PS C := by
  have key (l) (p : x.G n) (q : (borel₂ n).HasLeviComponent l p) (y) : E ((∏ i, (‖(l i).1.det‖ : ℂ) ^ (z i + (borel₂ n).rho i)) • G4.dl (fam χ) l y) =
      (∏ k : Fin n, ArtinGalois.PrincipalSeriesJacquet.cK (C k) (p.1 k k) * (‖p.1 k k‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.1 : ℂ)) / 2)) * E y := by
    rw [dl_fam_eq_prod_smul, smul_smul, map_smul, ← Finset.prod_mul_distrib]
    refine congrArg (· * E y) (Finset.prod_congr rfl fun i _ => ?_)
    rw [show p.1 i i = (GeneralLinearGroup.det (l i)).1 from (q.2 i ⟨i, rfl⟩ ⟨i, rfl⟩).trans (det_eq ..).symm, extendedCharacter_val, hC,
      Complex.cpow_add _ _ (by simpa using (l i).det_ne_zero), ← ArtinGaloisProofs.PrincipalSeriesLanglandsParameter.borel_rho]
    exact mul_right_comm ..
  rw [Fam.InducedFamilySpace, Submodule.map_span]
  refine congrArg _ ((Set.eq_preimage_iff_image_eq (f := E.toLinearMap.compLeft _) E.bijective.comp_left).1 (Set.ext fun f => and_congr ?_ ⟨fun h p g t => ?_, fun h l p g q => ?_⟩))
  · exact iff_of_eq (congrArg IsOpen (Set.ext fun k => funext_iff.trans (forall_congr' fun g => E.injective.eq_iff.symm)))
  · have ne i : p.1 i i ≠ 0 := (Finset.prod_ne_zero_iff (s := .univ) (f := fun i => p.1 i i)).1 (det_of_upperTriangular t ▸ p.det_ne_zero) i (by simp)
    have q : (borel₂ n).HasLeviComponent (fun i => .mkOfDetNeZero (of fun a b => p.1 a.1 b.1) ((det_eq _ ⟨i, rfl⟩ ⟨i, rfl⟩).trans_ne (ne i))) p := ⟨fun a b l => t l, fun _ _ _ => rfl⟩
    exact (congrArg E (h _ p g q)).trans (key _ p q _)
  · exact E.injective ((h p g q.1).trans (key l p q _).symm)

theorem subquotient_iff_constituent (σ : LocalCorrespondence.Irr x n) : LocalHarmonicAnalysis.Jac.SubQ ((L0 (fam χ)).X (sz (fam χ) z)) σ.π ↔ ArtinGalois.PrincipalSeriesJacquet.Con C σ := by
  have E : (fam χ).Y ≃ₗ[ℂ] ℂ := (PiTensorProduct.constantBaseRingEquiv (Fin n) ℂ).toLinearEquiv
  refine con_iff _ (E.toLinearMap.compLeft _ ∘ₗ Submodule.subtype _) (E.injective.comp_left.comp Subtype.val_injective) (fun _ _ => rfl) ?_
  rw [LinearMap.range_comp, Submodule.range_subtype, ← map_pi hC E, LocalHarmonicAnalysis.Jac.Pi_eq]
end ArtinSoluble.X.PrincipalBernsteinBlock.Blk
