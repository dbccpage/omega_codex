import Gln.ArtinConjecture.AllFields.EveryField.Operators.KatzKernel.FaceCoordinates
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KatzKernel.RadicalPeriods
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.CupProduct
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.EF.Op.KatzKernel
open Ch ArtinAllFields.Cx KernelFaceDefs KernelFaces Bd.Loc
open Kron (IsTest IsDist sumVec aff)
open Zeta (homSpaceRep homVertex kernel)
variable {K R I : Type} {p a b g : ℕ} [Fact p.Prime] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [Fintype I] [DecidableEq I] {X : Side p K} (κ : X.KroneckerData R)

variable (R X) in
abbrev epsP : Kˣ →* R := (Units.coeHom R).comp ((eps p X.P R).comp princ)

theorem epsP_det_homGL_eq_orientationOfPair (γ : GeneralLinearOver K a × GeneralLinearOver K a) : epsP R X (homSpaceRep γ).det = orientationOfPair R X γ := by simp [orientationOfPair, Side.orientationGenerator, Zeta.RankOneMeasure.det_homSpaceRep, X.cls_emb]

def midKer : LeviKernel₂ K a b R := fun s W => κ.c _ (s.map (middleLeviVertex ·, 0)) (leviVector '' W)

variable (a b R X) in
def midSite : Kron.Site (Kx a a K × Kx b b K) (LeviMatrix₄ K a b) R := ⟨fun _ => True, .univ, fun s => leviVector ⁻¹' Kron.stable X.P (s.map fun v => (middleLeviVertex v).2),
  Set.range fun γ => (Prod.map (translatePairVertex (lv₁ γ)) (translatePairVertex (lv₂ γ)), mvL X γ, orientationOfPair R X (lv₁ γ) * orientationOfPair R X (lv₂ γ))⟩

theorem coh_midKer : Kron.AffineCocycles.Coh (midSite R a b X) (midKer κ) (prodKer (kernel κ a a) (kernel κ b b)) := by
  obtain ⟨u, h, co, e⟩ := κ.prod _ _ (Mid a b) (.refl _)
  let F (v : Kx a a K × Kx b b K) : Kron.Vx K _ × Kron.Vx K _ := ((homVertex v.1, 0), homVertex v.2, 0)
  have ok {J V : Type} [Fintype J] [DecidableEq J] (f : V → Kron.LVx K J) (s : List V) : (aff J X.P (epsP R X)).allowed (s.map (f ·, 0)) := by
    simp only [aff, List.forall_mem_map]; simp [Kron.along]
  have al (s) : ((aff _ X.P (epsP R X)).prod (aff _ X.P (epsP R X))).allowed (List.map F s) := by constructor <;> rw [List.map_map] <;> exact ok _ s
  have te {W : Set (LeviMatrix₄ K a b)} (t : IsTest .univ W) : IsTest (.univ ×ˢ .univ) (Prod.map toVec toVec '' W) :=
    t.image (toVec.prodCongr toVec) fun _ _ => ⟨trivial, trivial⟩
  have di (s) : IsDist .univ fun W : Set (LeviMatrix₄ K a b) => h (List.map F s) (Prod.map toVec toVec '' W) :=
    (co.dist _ (al s)).image (toVec.prodCongr toVec) fun _ _ => ⟨trivial, trivial⟩
  refine ⟨u, fun s W => h (s.map F) (Prod.map toVec toVec '' W), ⟨funext fun _ => congrFun co.nil _, fun s _ => di s, fun s W _ t j => ?_, ?_⟩, fun s W _ t => ?_⟩
  · obtain rfl | ne := eq_or_ne s []
    · exact congrFun co.nil _
    obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil s ne
    refine co.supp _ _ (al s) (te t) (Set.disjoint_left.2 (Set.forall_mem_image.2 fun y k n => Set.disjoint_left.1 j k ?_))
    refine sum_stable (s := s) (.refl _) (F := fun v => (homVertex v.1).2) (G := fun v => (homVertex v.2).2) ?_ ?_
    · simpa [F, comp_def] using n.1 _ (List.mem_map_of_mem (List.mem_map_of_mem m))
    · simpa [F, comp_def] using n.2 _ (List.mem_map_of_mem (List.mem_map_of_mem m))
  · rintro _ ⟨γ, rfl⟩ s W - t
    have x := co.sym _ (.inl ⟨_, .inl ⟨homSpaceRep (lv₁ γ), rfl⟩, rfl⟩) _ _ (al s) (te t)
    have y := co.sym _ (.inr ⟨_, .inl ⟨homSpaceRep (lv₂ γ), rfl⟩, rfl⟩) _ _ (al (s.map (Prod.map (translatePairVertex (lv₁ γ)) id)))
      (te (test_image (e := Prod.map (X.mvMat (lv₁ γ)) id) ((Tr.mvHomeo X _).isHomeomorph.prodMap .id) t))
    simp only [epsP_det_homGL_eq_orientationOfPair, List.map_map, Set.image_image, comp_def, F, mvL, Prod.map, id, Zeta.RankOneMeasure.homVertex_map, toVec_mv, Kron.actRat_zero] at x y ⊢
    rw [← x, ← y, mul_assoc]
  · have k (N) : X.IsKernel (kernel κ N N) := Zeta.RankOneMeasure.kernel_cocycle X κ
    have k' {N} (s U) : kernel κ N N s U = κ.c _ (s.map (homVertex ·, 0)) (toVec '' U) := by rw [Homeomorph.image_eq_preimage_symm]; rfl
    refine fibrewiseCupProduct_of_rect (dimX K b) (s := s) (n := Fintype.card (Fin a × Fin a) * deg K) (c := fun s => kernel κ a a (s.map Prod.fst))
      (c' := fun s => kernel κ b b (s.map Prod.snd)) (m := midKer κ s) _ (fun _ => (k a).dist _ trivial) (fun _ => (k b).dist _ trivial)
      (fun s l => funext fun _ => congrFun ((κ.cocycle _).deg _ (by simpa only [List.length_map])) _) (fun s l => (k b).deg _ (by rwa [List.length_map]))
      (dist_image isHomeomorph_leviVector ((κ.cocycle _).dist _ (ok _ s))) di (fun U U' t t' => ?_) t
    unfold midKer leviVector
    simpa only [ArtinSoluble.Z.K.cob_map, middleLeviVertex, k', List.map_take, List.map_drop, List.map_map, comp_def, F, Kron.AffineCocycles.sumVertex_eq, Kron.AffineCocycles.sumRat_zero,
      Set.prod_image_image_eq, Set.image_image, Prod.map] using e _ _ _ (al s) (test_image toVec.isHomeomorph t) (test_image toVec.isHomeomorph t')

theorem parSite_dom : (parSite a b X ∅ (1 : Kˣ →* R)).dom = .univ := Set.eq_univ_of_forall fun _ _ => False.elim

theorem test_block {U} (t : IsTest .univ U) (y : LeviMatrix₄ K a b) : IsTest .univ (blockMat X y ⁻¹' U) := test_slice (test_pre (isClosedEmbedding_blockMat X) t) y

section
variable {T : _ → LeviMatrix₄ K a b → _ → R} (h : IsPreTrace X T)
include h

theorem IsPreTrace.isSchwartz_alongRad (s) {U} (t : IsTest .univ U) : Lc.IsSch .univ (alongRad X T s U) :=
  isSchwartz_measure_fibre (fun y => (h.dist s y).empty) (h.smooth s) (test_pre (isClosedEmbedding_blockMat X) t)

theorem IsPreTrace.cochain {c} (k : (midSite R a b X).IsCochain c) : (parSite a b X ∅ 1).IsCochain (inflKer X T c) := by
  refine fibrewiseCupProduct_cochain (S := parSite a b X ∅ 1) (c := fun s => c (s.map faceLeviKernelPair)) (k := fun s => alongRad X T (s.map Vx.g)) _ parSite_dom (fun s t a le v m => a v (le m))
    k.nil (fun _ => k.dist _ trivial) (fun _ _ => h.isSchwartz_alongRad _) (fun s y U U' t t' j => h.dist _ y _ _ (test_block t y) (test_block t' y) (j.preimage _))
    (fun s al t le ne u U W _ j w sub => k.supp _ W trivial w (Set.disjoint_left.2 fun y m n => sub m ?_)) ?_
  · refine (congrArg (T _ y) (Set.eq_empty_of_forall_notMem (s := blockMat X y ⁻¹' U) fun z hz => Set.disjoint_left.1 j hz ?_)).trans (h.dist _ y).empty
    refine mem_supp X (.refl _) al (y := toVec (blockMat X y z)) (Kron.stable_mono _ (List.map_subset _ le) ?_)
    rw [← sumVec_idx X (.refl _)]
    exact sum_stable _ (by simpa only [midSite, List.map_map, comp_def, Set.mem_preimage] using n) (fibre_stable ne ((isEmbedding_radicalVector_and_range X _).2.le ⟨z, rfl⟩))
  · rintro _ ⟨γ, m, rfl⟩
    refine ⟨(Tr.mvHomeo X γ).isHomeomorph, mvL X γ, orientationOfPair R X (lv₁ γ) * orientationOfPair R X (lv₂ γ), ((Tr.mvHomeo X _).prodCongr (Tr.mvHomeo X _)).isHomeomorph,
      fun s W t => ?_, fun s U y _ t => ?_⟩
    · simpa only [List.map_map, comp_def, leviKx_mvx_eq_map m] using k.sym _ ⟨γ, rfl⟩ (s.map faceLeviKernelPair) W trivial t
    · simp only [← h.eqv γ m _ y U t, List.map_map, MonoidHom.one_apply, mul_one]; rfl

theorem IsPreTrace.coh (e : (parSite a b X ∅ 1).IsExact (kernel κ _ _ - inflKer X T (midKer κ))) :
    Kron.AffineCocycles.Coh (parSite a b X ∅ 1) (kernel κ _ _) (inflKer X T (prodKer (kernel κ a a) (kernel κ b b))) := by
  obtain ⟨u, c, co, k⟩ := coh_midKer (a := a) (b := b) κ
  obtain ⟨c', co', e⟩ := e
  have z {N} (s) : kernel κ N N s ∅ = 0 := ((Zeta.RankOneMeasure.kernel_cocycle X κ).dist s trivial).empty
  refine ⟨u, _, Kron.AffineCocycles.cochain_comb (h.cochain co) co' 1 1, fun s U al t => ?_⟩
  have : inflKer X T (midKer κ) s U = (u : ℤ) * inflKer X T (prodKer (kernel κ a a) (kernel κ b b)) s U + cob (inflKer X T c · U) s :=
    fibrewiseCupProduct_left (c := fun s => midKer κ (s.map faceLeviKernelPair)) (c' := fun s => prodKer (kernel κ a a) (kernel κ b b) (s.map faceLeviKernelPair)) (h := fun s => c (s.map faceLeviKernelPair))
      (k := fun s => alongRad X T (s.map Vx.g)) _ _ co.nil (fun _ => co.dist _ trivial) (fun s => by simp [prodKer, cup, z, Lc.integ_zero (z _)])
      (fun _ => h.isSchwartz_alongRad _ t.univ) (fun s y => (ArtinSoluble.Z.K.cob_map _ (T · y _) s).symm.trans (h.closed _ y _ (test_block t.univ y)))
      fun s W t => by rw [k _ W trivial t, ArtinSoluble.Z.K.cob_map]
  simp only [one_mul, ArtinSoluble.Z.K.cob_add, ← e s U al t, Pi.sub_apply, this]; ring
end

def retr (γ : GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) : GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b) := toParabolicPair γ * (toParabolicPair 1)⁻¹
theorem retr_mem (γ) : retr γ ∈ PP K a b := mul_mem (toPP_mem_PP _) (inv_mem (toPP_mem_PP _))
theorem retr_mul {γ} (h : γ ∈ PP K a b) (δ) : retr (γ * δ) = γ * retr δ := by rw [retr, toPP_mul_eq_mul_toPP h, mul_assoc, retr]
theorem retr_rad (m : Matrix (Fin a) (Fin b) K) : retr (Op.rad m, 1) = (Op.rad m, 1) := by
  simpa [retr] using retr_mul (γ := (Op.rad m, 1)) ⟨KernelFaces.rad_mem m, one_mem _⟩ 1

variable {f : I ≃ Fin a × Fin b} (T : List (GL (Fin (a + b) × Fin (a + b)) K) → (Mid a b → Af K) → Set (Rad K a b) → R)

def radTr (s : List (GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b))) (y : LeviMatrix₄ K a b) : Set (Rad K a b) → R := T (s.map fun γ => homSpaceRep (retr γ)) (leviVector y)

variable (f) in
theorem alongRad_eq (s U) : alongRad X (radTr T) s U = fun y => alongFib (idx f) (radicalVector X f).toAddMonoidHom T (s.map fun γ => homSpaceRep (retr γ)) (toVec '' U) (leviVector y) := by
  simp only [alongFib, LinearMap.toAddMonoidHom_coe, sumVec_idx, toVec.injective.mem_set_image]; rfl

variable {T} (hg : g = 2 * (deg K * a * b))
include hg

theorem isPreTrace (h : IsFibTrace p X.P (epsP R X) (idx f) (low I) g (radicalVector X f).toAddMonoidHom T) : IsPreTrace X (radTr T) where
  deg s l := funext fun y => congrFun (h.deg _ (by rwa [List.length_map, hg])) _
  dist _ _ := h.dist _ _
  smooth _ V t := (h.smooth _ V t).comp_continuous isHomeomorph_leviVector.continuous
  closed s y V t := (ArtinSoluble.Z.K.cob_map _ (T · _ V) s).symm.trans (h.closed _ _ V t)
  tame s y V z t e := by rw [radTr, radTr, leviVector_smul, h.tame _ _ V z t (by rw [LinearMap.toAddMonoidHom_coe, ← map_smul, e, map_zero])]
  eqv γ m s y U t := by
    simpa only [alongRad_eq f, ← act_leviVector, middleLeviGL, Kron.AffineCocycles.det_sum, map_mul, epsP_det_homGL_eq_orientationOfPair, List.map_map, comp_def, retr_mul m, Set.image_image, toVec_mv] using
      h.eqv _ _ (isTri f m) (s.map fun γ => homSpaceRep (retr γ)) (leviVector y) _ (List.forall_mem_map.2 fun δ _ => (isTri f (retr_mem δ)).tri) (test_image toVec.isHomeomorph t)

theorem exact_radTr (e : (triSite X.P (epsP R X) (idx f) (low I)).IsExact (defect (idx f) (low I) g (radicalVector X f).toAddMonoidHom T (κ.c _) (κ.c _))) :
    (parSite a b X ∅ 1).IsExact (kernel κ _ _ - inflKer X (radTr T) (midKer κ)) := by
  have m : Kron.AffineCocycles.Mor (parSite a b X ∅ 1) (triSite X.P (epsP R X) (idx f) (low I)) (fun v => (homSpaceRep v.g, homSpaceRep (retr v.g), middleLeviVertex (faceLeviKernelPair v))) toVec.symm := by
    refine ⟨toVec.symm.isHomeomorph, Set.subset_univ _, fun _ => List.forall_mem_map.2 fun v _ => (isTri f (retr_mem v.g)).tri,
      fun al _ z m => mem_supp X f al (y := z) (by simpa only [triSite, List.map_map, comp_def] using m), ?_⟩
    rintro _ ⟨γ, m, rfl⟩
    exact ⟨_, ⟨_, _, isTri f m, rfl⟩, (mul_one _).trans (epsP_det_homGL_eq_orientationOfPair γ).symm, Zeta.RankOneMeasure.toMat_act X γ, fun v => by simp only [middleLeviVertex_mvx_eq_actVx m, Vx.map_g, retr_mul m, map_mul]⟩
  obtain ⟨c, co, e⟩ := exact_pull m e
  refine ⟨c, co, fun s U al t => .trans ?_ (e s U al t)⟩
  simp only [Kron.AffineCocycles.pull, defect, inflKer, cup, Pi.sub_apply, alongRad_eq f, List.map_take, List.map_drop, List.map_map, List.length_map, comp_def, hg,
    Homeomorph.image_eq_preimage_symm]
  refine congrArg₂ (· - ·) (congrArg (κ.c _ · _) (List.map_congr_left fun v m => by rw [infl_middleLeviVertex f (al v m)]; rfl)) ?_
  refine (Lc.integ_image isHomeomorph_leviVector.surjective (κ.c _ _) _).trans ?_
  simp only [List.map_take, List.map_map, comp_def]

end ArtinAllFields.EF.Op.KatzKernel
