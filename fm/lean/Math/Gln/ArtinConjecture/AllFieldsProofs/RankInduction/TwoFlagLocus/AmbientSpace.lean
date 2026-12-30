import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Blocks02
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Classical ArtinAllFields.EF.Smo

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ} {R B : Type} [CommRing R] [CommRing B] [Algebra O B]

theorem offDiagonalBlocks_mem {P : Loc D.K (k + k + 1) R} {I : Ideal R} (h : ∀ a, P.co a ∈ I) (v g i l) : offDiagonalBlocks P v g i l ∈ I := by
  obtain ⟨a, b, e, -, d⟩ := entry' v.1 (.inl i) (.inr l)
  have := h (.c v.1 g (.y a b))
  rw [offDiagonalBlocks, ← full_X, e]
  simpa [Loc.co, ElementCoordinate.val, Matrix.one_apply_ne (fun x => by simpa using d.1 x)] using this
theorem offDiagonalBlocks_map {R' : Type} [CommRing R'] (f : R →+* R') (P : Loc D.K (k + k + 1) R) (v g) : offDiagonalBlocks (P.map f) v g = (offDiagonalBlocks P v g).map f :=
  upperRightBlock_map f v.1 _

variable (O D k) in
def AmbientLocalData : Loc D.K (k + k + 1) (Ser O (LocusLocalCoord D k)) := replaceLocalBlocks (bW O k) (tautologicalLocalData O k)
variable (O D k) in
def ιM : 𝕃 O D.K (k + k + 1) →ₐ[O] Ser O (LocusLocalCoord D k) := (AmbientLocalData O D k).hom O
variable (O D k) in
abbrev βL : Ser O (LocusLocalCoord D k) := Ser.X O (.inr .beta)
variable (O D k) in
abbrev τL : Ser O (LocusLocalCoord D k) := Ser.X O (.inr .tau)

theorem tautologicalLocalData_coord (a) : (tautologicalLocalData O (D := D) k).co a = Ser.X O (.inl a) := Rep.loc_co_of _ a
theorem map_ιM : (uL O D.K (k + k + 1)).map (ιM O D k) = AmbientLocalData O D k :=
  Loc.map_hom (replaceLocalBlocks_co_mem _ _ (fun a => tautologicalLocalData_coord (O := O) a ▸ Ser.X_mem _) fun _ _ _ _ => Ser.X_mem _)
theorem map_comp (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) : (uL O D.K (k + k + 1)).map (f.comp (ιM O D k)) = (AmbientLocalData O D k).map f := by
  rw [← map_ιM]; rfl
theorem map_MW_eq_replaceLocalBlocks (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) : (AmbientLocalData O D k).map f = replaceLocalBlocks (fun v g => (bW O k v g).map f) ((tautologicalLocalData O k).map f) := replaceLocalBlocks_map ..

def OffDiagonalBlockEqSmul (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) : Prop := offDiagonalBlocks ((tautologicalLocalData O k).map f) = fun v g => f (βL O D k) • (bW O k v g).map f

theorem OffDiagonalBlockEqSmul.loc {f : Ser O (LocusLocalCoord D k) →ₐ[O] B} (h : OffDiagonalBlockEqSmul f) :
    (tautologicalLocalData O k).map f = replaceLocalBlocks (fun v g => f (βL O D k) • offDiagonalBlocks ((AmbientLocalData O D k).map f) v g) ((AmbientLocalData O D k).map f) := by
  rw [map_MW_eq_replaceLocalBlocks, replaceLocalBlocks_replaceLocalBlocks, getX_replaceLocalBlocks, ← h, replaceLocalBlocks_self]

theorem pt_ext [IsCNL B] {f f' : Ser O (LocusLocalCoord D k) →ₐ[O] B} [IsLocalHom f] (h : OffDiagonalBlockEqSmul f) (h' : OffDiagonalBlockEqSmul f') (e : f.comp (ιM O D k) = f'.comp (ιM O D k))
    (eβ : f (βL O D k) = f' (βL O D k)) (eτ : f (τL O D k) = f' (τL O D k)) : f = f' := by
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have m : (AmbientLocalData O D k).map f = (AmbientLocalData O D k).map f' := by rw [← map_comp, ← map_comp, e]
  have l : (tautologicalLocalData O k).map f = (tautologicalLocalData O k).map f' := by rw [h.loc, h'.loc, m, eβ]
  have b := congrArg offDiagonalBlocks m
  rw [map_MW_eq_replaceLocalBlocks, map_MW_eq_replaceLocalBlocks, getX_replaceLocalBlocks, getX_replaceLocalBlocks] at b
  refine Ser.hom_ext f f' ?_
  rintro (a | _ | _ | ⟨v, g, i, j⟩)
  · simpa only [Rep.loc_co_map, tautologicalLocalData_coord] using congrArg (·.co a) l
  · exact eβ
  · exact eτ
  · exact congrFun₂ (congrFun₂ b v g) i j

theorem exists_pt [IsCNL B] (g : 𝕃 O D.K (k + k + 1) →ₐ[O] B) [IsLocalHom g] {x y : B} (hx : x ∈ maximalIdeal B) (hy : y ∈ maximalIdeal B) :
    ∃ f : Ser O (LocusLocalCoord D k) →ₐ[O] B, IsLocalHom f ∧ OffDiagonalBlockEqSmul f ∧ f.comp (ιM O D k) = g ∧ f (βL O D k) = x ∧ f (τL O D k) = y := by
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom g
  let P := (uL O D.K (k + k + 1)).map g
  have mP (a) : P.co a ∈ maximalIdeal B := by rw [FlaggedLoci.co_map]; exact Rep.X_mem g a
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := O) (σ := LocusLocalCoord D k) (Sum.elim (replaceLocalBlocks (fun v g => x • offDiagonalBlocks P v g) P).co
      fun | .beta => x | .tau => y | .b v g i l => offDiagonalBlocks P v g i l) (by
    rintro (a | _ | _ | ⟨v, g, i, j⟩)
    exacts [replaceLocalBlocks_co_mem _ _ mP (fun _ _ _ _ => Ideal.mul_mem_right _ _ hx) a, hx, hy, offDiagonalBlocks_mem mP v g i j])
  have lf : IsLocalHom f := (Ser.isLocalHom_iff f).2 (by
    rintro (a | _ | _ | ⟨v, g, i, j⟩) <;> rw [hf]
    exacts [replaceLocalBlocks_co_mem _ _ mP (fun _ _ _ _ => Ideal.mul_mem_right _ _ hx) a, hx, hy, offDiagonalBlocks_mem mP v g i j])
  have l : (tautologicalLocalData O k).map f = replaceLocalBlocks (fun v g => x • offDiagonalBlocks P v g) P := by
    simp only [tautologicalLocalData, Rep.loc_map_of, hf, Sum.elim_inl, Rep.loc_of_co]
  have b : (fun v g => (bW O k v g).map f) = offDiagonalBlocks P := by
    funext v g; ext i j; exact hf _
  refine ⟨f, lf, ?_, ?_, hf _, hf _⟩
  · rw [OffDiagonalBlockEqSmul, l, getX_replaceLocalBlocks, ← b, βL, hf]; rfl
  · have := Rep.local_comp f (ιM O D k)
    rw [← Loc.hom_map (f.comp _), map_comp, map_MW_eq_replaceLocalBlocks, b, l, replaceLocalBlocks_replaceLocalBlocks, replaceLocalBlocks_self, Loc.hom_map]

variable (I : Ideal (𝕃 O D.K (k + k + 1))) [IsCNL (𝕃 O D.K (k + k + 1) ⧸ I)]

def jQ : 𝕃 O D.K (k + k + 1) →ₐ[O] Smo.PS 2 (𝕃 O D.K (k + k + 1) ⧸ I) :=
  (IsScalarTower.toAlgHom O (𝕃 O D.K (k + k + 1) ⧸ I) _).comp (Ideal.Quotient.mkₐ O I)
theorem quotientToPowerSeries_apply (x) : jQ I x = MvPowerSeries.C (Ideal.Quotient.mk I x) := rfl
instance : IsLocalHom (jQ I) := ⟨fun x u => (IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).1 x
  (by simpa [quotientToPowerSeries_apply] using u.map MvPowerSeries.constantCoeff)⟩
theorem X_max (i) : (MvPowerSeries.X i : Smo.PS 2 (𝕃 O D.K (k + k + 1) ⧸ I)) ∈ maximalIdeal _ := fun u => by simpa using u.map MvPowerSeries.constantCoeff

def ρQ : Ser O (LocusLocalCoord D k) →ₐ[O] Smo.PS 2 (𝕃 O D.K (k + k + 1) ⧸ I) := (exists_pt (jQ I) (X_max I 0) (X_max I 1)).choose
theorem ρQ_spec : IsLocalHom (ρQ I) ∧ OffDiagonalBlockEqSmul (ρQ I) ∧ (ρQ I).comp (ιM O D k) = jQ I ∧ ρQ I (βL O D k) = .X 0 ∧ ρQ I (τL O D k) = .X 1 :=
  (exists_pt (jQ I) (X_max I 0) (X_max I 1)).choose_spec
theorem ρQ_ι (x) : ρQ I (ιM O D k x) = MvPowerSeries.C (Ideal.Quotient.mk I x) := AlgHom.congr_fun (ρQ_spec I).2.2.1 x

theorem ρQ_surj : Function.Surjective (ρQ I) := by
  have := (ρQ_spec I).1
  refine surj_of_res (ρQ I) fun q => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (MvPowerSeries.constantCoeff q)
  refine ⟨Ser.const O y, ?_⟩
  have a : q - .C (MvPowerSeries.constantCoeff q) ∈ (maximalIdeal _).map (ρQ I) := by
    refine Ideal.span_le.2 ?_ (ArtinSoluble.Iwasawa.Adic.sub_C_mem q)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (ρQ_spec I).2.2.2.1 ▸ Ideal.mem_map_of_mem _ (Ser.X_mem _)
    · exact (ρQ_spec I).2.2.2.2 ▸ Ideal.mem_map_of_mem _ (Ser.X_mem _)
  have b : ρQ I (ιM O D k _) ∈ _ := Ideal.mem_map_of_mem (ρQ I) (I := maximalIdeal _) fun u => Ser.sub_const_mem_max y (u.of_map (ιM O D k) _)
  rw [map_sub, map_sub, ρQ_ι, hy, AlgHom.commutes, AlgHom.commutes] at b
  simpa using add_mem a b

def AmbientSpaceIdeal : Ideal (Ser O (LocusLocalCoord D k)) := RingHom.ker (ρQ I)

theorem OffDiagonalBlockEqSmul.comp {B' : Type} [CommRing B'] [Algebra O B'] {f : Ser O (LocusLocalCoord D k) →ₐ[O] B} (h : OffDiagonalBlockEqSmul f) (g : B →ₐ[O] B') : OffDiagonalBlockEqSmul (g.comp f) := by
  funext v x
  have := congrArg (Matrix.map · g) (congrFun₂ h v x)
  refine ((offDiagonalBlocks_map g.toRingHom _ v x).trans this).trans ?_
  ext; simp

theorem IA_le_ker_of_HX [IsCNL B] (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) [IsLocalHom f] (h : OffDiagonalBlockEqSmul f) (l : I ≤ RingHom.ker (f.comp (ιM O D k))) :
    AmbientSpaceIdeal I ≤ RingHom.ker f := by
  obtain ⟨π, c, x⟩ := Smo.ev (Ideal.Quotient.lift I (f.comp (ιM O D k)).toRingHom l) (maximalIdeal B) ![f (βL O D k), f (τL O D k)]
    (fun i => by fin_cases i <;> exact Rep.X_mem f _)
  let π' : Smo.PS 2 (𝕃 O D.K (k + k + 1) ⧸ I) →ₐ[O] B := ⟨π, fun a => by
    have := (c (Ideal.Quotient.mk I (algebraMap O _ a))).trans ((f.comp (ιM O D k)).commutes a)
    rwa [← quotientToPowerSeries_apply, AlgHom.commutes] at this⟩
  have : f = π'.comp (ρQ I) := pt_ext h ((ρQ_spec I).2.1.comp π') (AlgHom.ext fun r => by
      change _ = π (ρQ I (ιM O D k r)); rw [ρQ_ι, c]; rfl)
    (by change _ = π (ρQ I _); rw [(ρQ_spec I).2.2.2.1, x]; rfl) (by change _ = π (ρQ I _); rw [(ρQ_spec I).2.2.2.2, x]; rfl)
  intro r hr
  rw [RingHom.mem_ker, this, AlgHom.comp_apply, show ρQ I r = 0 from hr, map_zero]

theorem le_comap_ambientSpaceIdeal : I ≤ (AmbientSpaceIdeal I).comap (ιM O D k) := fun x m => by
  change ρQ I _ = 0; rw [ρQ_ι, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero]

theorem HX_of_IA_le_ker {f : Ser O (LocusLocalCoord D k) →ₐ[O] B} (l : AmbientSpaceIdeal I ≤ RingHom.ker f) : OffDiagonalBlockEqSmul f := by
  funext v x
  ext i j
  have := congrFun₂ (congrFun₂ (ρQ_spec I).2.1 v x) i j
  rw [show offDiagonalBlocks ((tautologicalLocalData O k).map (ρQ I)) v x = _ from offDiagonalBlocks_map (ρQ I).toRingHom _ v x] at this
  rw [show offDiagonalBlocks ((tautologicalLocalData O k).map f) v x = _ from offDiagonalBlocks_map f.toRingHom _ v x]
  have m : offDiagonalBlocks (tautologicalLocalData O k) v x i j - βL O D k * bW O k v x i j ∈ AmbientSpaceIdeal I := by
    change ρQ I _ = 0; rw [map_sub, map_mul]; exact sub_eq_zero.2 this
  have := l m
  rw [RingHom.mem_ker, map_sub, map_mul] at this
  exact sub_eq_zero.1 this

instance isCNL_quotient_IA : IsCNL (Ser O (LocusLocalCoord D k) ⧸ AmbientSpaceIdeal I) :=
  have : Nontrivial (Ser O (LocusLocalCoord D k) ⧸ AmbientSpaceIdeal I) := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top _)
  isCNL_of_surjective_of_nontrivial (RingHom.quotientKerEquivOfSurjective (f := (ρQ I).toRingHom) (ρQ_surj I)).symm.toRingHom (RingEquiv.surjective _)

theorem smoothAt_ambientSpaceIdeal {𝔮 : Ideal (Ser O (LocusLocalCoord D k))} (q : 𝔮.IsPrime) (l : AmbientSpaceIdeal I ≤ 𝔮) : SmoothAt (ιM O D k) I (AmbientSpaceIdeal I) 𝔮 := by
  let e := RingHom.quotientKerEquivOfSurjective (f := (ρQ I).toRingHom) (ρQ_surj I)
  refine Smo.of_pres q l (le_comap_ambientSpaceIdeal I) e.symm.toRingHom e.symm.surjective (fun a => ?_) fun t ht => ⟨1, fun z => ?_, fun _ => 0, Smo.Der.zero, fun _ => rfl, fun x hx => ?_⟩
  · exact e.symm_apply_eq.2 (ρQ_ι I a).symm
  · exact q.ne_top (Ideal.Quotient.zero_eq_one_iff.1 z.symm)
  · obtain rfl : x = 0 := e.symm.injective (hx.trans (map_zero _).symm)
    rw [fn_zero ht, mul_zero]

theorem exists_tangent_ambientSpaceIdeal [IsCNL B] (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) [IsLocalHom f] (l : AmbientSpaceIdeal I ≤ RingHom.ker f) {d} (hd : d ∈ Tan (f.comp (ιM O D k)) I)
    (x y : B) : ∃ d' : Ser O (LocusLocalCoord D k) → B, Smo.Der f.toRingHom d' ∧ (∀ r ∈ AmbientSpaceIdeal I, d' r = 0) ∧ (∀ a : O, d' (algebraMap O _ a) = 0) ∧
      (∀ r, d' (ιM O D k r) = d r) ∧ d' (βL O D k) = x ∧ d' (τL O D k) = y := by
  have := Rep.local_comp f (ιM O D k)
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  obtain ⟨g, _, g1, g2⟩ := FlaggedLoci.exists_dual hd
  have m {a b : B} (h : a ∈ maximalIdeal B) : (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber B) ∈ maximalIdeal (DualNumber B) :=
    fun u => h (by simpa using TrivSqZeroExt.isUnit_iff_isUnit_fst.1 u)
  obtain ⟨F, _, hF, e, eβ, eτ⟩ := exists_pt g (m (b := x) (Rep.X_mem f (.inr .beta))) (m (b := y) (Rep.X_mem f (.inr .tau)))
  have e' (r) : F (ιM O D k r) = g r := AlgHom.congr_fun e r
  have k1 : f = (TrivSqZeroExt.fstHom O B B).comp F := pt_ext (HX_of_IA_le_ker I l) (hF.comp _) (AlgHom.ext fun r => by
      change _ = (F (ιM O D k r)).fst; rw [e', g1]) (by change _ = (F _).fst; rw [eβ]; simp) (by change _ = (F _).fst; rw [eτ]; simp)
  have k2 (r) : (F r).fst = f r := (AlgHom.congr_fun k1 r).symm
  have k3 := IA_le_ker_of_HX I F hF fun r hr => by
    rw [RingHom.mem_ker, e]; exact TrivSqZeroExt.ext ((g1 r).trans (l (le_comap_ambientSpaceIdeal I hr))) ((g2 r).trans (hd.2 r hr))
  refine ⟨fun r => (F r).snd, ⟨fun a b => by simp, fun a b => by simp [k2, mul_comm]⟩, fun r hr => ?_, fun a => ?_, fun r => ?_, ?_, ?_⟩ <;> beta_reduce
  · rw [show F r = 0 from k3 hr]; rfl
  · rw [F.commutes]; simp [TrivSqZeroExt.algebraMap_eq_inl']
  · rw [e', g2]
  · rw [eβ]; simp
  · rw [eτ]; simp

end ArtinAllFieldsProofs.TwoFlagLocus.L
