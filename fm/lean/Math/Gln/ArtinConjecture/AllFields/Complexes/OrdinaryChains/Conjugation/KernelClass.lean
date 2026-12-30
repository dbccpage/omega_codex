import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.AdelicCoordinates
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars.Pullback
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Cochains
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KroneckerKernel
noncomputable section
namespace ArtinAllFields.Cx.StageConjugation
open Matrix hiding comp_apply
open Function Kron Kron.RestrictionOfScalars SphereSpectrum.BrauerQuotient.K Zeta Zeta.RankOneMeasure
open Ch (GeneralLinearOver)
open ArtinSoluble.Z.K (prism cob_prism prism_mem map_prism)
variable {p N d : ℕ} [Fact p.Prime] {E K A R G : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [CommRing R] [Algebra ℤ_[p] R] [CommRing A]
  [Group G] [MulSemiringAction G K] (X : Side p K) (σ : G)

def kx : Kx N N K → Kx N N K := Ch.Vx.map (Prod.map (generalLinearEmbeddingMap (gal K σ)) (generalLinearEmbeddingMap (gal K σ))) ((subspaceBaseChange (gal K σ)).prodMap (subspaceBaseChange (gal K σ)))

def kerGal (c : Ker N N K R) : Ker N N K R := fun s U => c (s.map (kx σ)) ((·.map (finiteAdeleEmbeddingMap (gal K σ))) '' U)

def KeepsKer (c : Ker N N K R) (w : R) : Prop := X.IsKernel (kerGal σ c) ∧ (X.site N N R).IsExact ((-w : R) • kerGal σ c + c)

variable [SMulCommClass G E K] (b : Module.Basis (Fin d) E K) {P : Set (Pl E)} {X}

def vx (M : GL ((Fin N × Fin N) × Fin d) E) (v : Kx N N K) : Vx E ((Fin N × Fin N) × Fin d) := ((restrictScalarsGL₂ b (homSpaceRep v.g) * M, resSub b (homVertex v).2), 0)

theorem vx_one_kx_eq_map_galGL (v : Kx N N K) : vx b 1 (kx σ v) = (vx b (SphereSpectrum.galoisMatrix b _ σ)⁻¹ v).map (actVx (SphereSpectrum.galoisMatrix b _ σ)) (actRat (SphereSpectrum.galoisMatrix b _ σ)) := by
  refine Prod.ext (Prod.ext ?_ (Submodule.ext ((co b).surjective.forall.2 ((MulAction.surjective σ).forall.2 fun l => ?_)))) (by simp [vx])
  · simp [vx, kx, actVx, homGeneralLinear_map, restrictScalars_map_eq_galoisMatrix_conj, mul_assoc]
  simp only [vx, Prod.map_apply, actVx, mem_map_gl, ← map_inv, galoisMatrix_mulVec_coordinates, inv_smul_smul, mem_resSub, mem_homVertex]
  refine Set.forall_mem_image.trans (forall₂_congr fun F _ => (MulAction.surjective σ).forall.trans (forall_congr' fun x => ?_))
  rw [show toMat (σ • l) *ᵥ σ • x = gal K σ ∘ (toMat l *ᵥ x) from funext fun j => ((gal K σ).map_mulVec (toMat l) x j).symm]
  exact imp_congr (FieldEmbedding.comp_mem_subspaceBaseChange (gal K σ)) (FieldEmbedding.comp_mem_subspaceBaseChange (gal K σ))

theorem prism_map {I V : Type} {f g : V → I} {h : V → V} {k : I → I} (a : ∀ x, f (h x) = k (f x)) (b : ∀ x, g (h x) = k (g x))
    (c : List I → R) (s : List V) : prism f g c (s.map h) = prism f g (fun t => c (t.map k)) s := by
  induction s generalizing c <;> simp [prism, comp_def, *]

theorem keepsKer {χ : Eˣ →* R} {n κ} (H : (aff ((Fin N × Fin N) × Fin d) P χ).IsCocycle n κ) (side : X.P = above K P)
    (ε : ∀ a : Kˣ, χ (a.map (Algebra.norm E)) = eps p X.P R (princ a)) {c : Ker N N K R} (dim : n = deg K * N * N)
    (hc : ∀ s U, c s U = κ ((s.map (homVertex ·, 0)).map (restrictScalarsVertex b)) (resSet b P {y | of (curry y) ∈ U})) :
    KeepsKer X σ c (χ (SphereSpectrum.galoisMatrix b (Fin N × Fin N) σ).det) := by
  subst dim
  have al {t : List (Vx E ((Fin N × Fin N) × Fin d))} (z : ∀ v ∈ t, v.2 = 0) : (aff _ P χ).allowed t := fun u a v b => by simp [z u a, z v b, along]
  have am M (s : List (Kx N N K)) := al (t := s.map (vx b M)) (List.forall_mem_map.2 fun _ _ => rfl)
  have car {s : List (Kx N N K)} {t : List _} (o : ∀ i ∈ t, ∃ v ∈ s, ∃ M, i = vx b M v) :
      (aff _ P χ).allowed t ∧ (t ≠ [] → (aff _ P χ).supp t ⊆ (chart b P).symm ⁻¹' (X.site N N R).supp s) := by
    have z i (m : i ∈ t) : i.2 = 0 := by obtain ⟨_, _, _, rfl⟩ := o i m; rfl
    refine ⟨al z, fun ne => (chart b P).surjective.forall.2 fun y m => ?_⟩
    obtain ⟨i, mi⟩ := List.exists_mem_of_ne_nil t ne
    have k := m i mi
    rw [z i mi, show pt P (0 : Rat E ((Fin N × Fin N) × Fin d)) = 0 by simp, sub_zero, chart_apply] at k
    have le : t.map (·.1.2) ⊆ (s.map fun v => (homVertex v).2).map (resSub b) := List.forall_mem_map.2 fun i m => by
      obtain ⟨_, m, _, rfl⟩ := o i m; exact List.mem_map_of_mem (List.mem_map_of_mem ‹_›)
    rw [Set.mem_preimage, Homeomorph.symm_apply_apply]
    exact fun F => stable_of X (y := flat y) (by rw [side]; exact stable_of_hom b P ⟨fun f a => k.1 f fun F m => a F (le m), fun f a => k.2 f fun F m => a F (le m)⟩)
  have sym : ∀ g ∈ (X.site N N R).sym, ∃ g' ∈ (aff _ P χ).sym, g.2.2 = g'.2.2 ∧ (∀ z, (chart b P).symm (g'.2.1 z) = g.2.1 ((chart b P).symm z)) ∧
      ∀ M v, vx b M (g.1 v) = g'.1 (vx b M v) := by
    rintro _ ⟨γ, rfl⟩
    refine ⟨_, .inl ⟨restrictScalarsGL₂ b (homSpaceRep γ), rfl⟩, ?_, (chart b P).surjective.forall.2 fun y => by simp only [← chart_mvMat b side, Homeomorph.symm_apply_apply], fun M v =>
      Prod.ext (Prod.ext (by simp [vx, actVx, mul_assoc]) (Submodule.ext ((co b).surjective.forall.2 fun l => ?_))) (by simp [vx])⟩
    · simp only [det_restrictScalarsGL, ε]; simp [Side.orientationGenerator, det_homSpaceRep, X.cls_emb]
    · simp only [vx, homVertex_map, Prod.map_apply, actVx, mem_map_gl, ← map_inv, restrictScalarsGL_mulVec_coord, mem_resSub]
  have e₁ s {U} (t : IsTest .univ U) : c s U = κ (s.map (vx b 1)) (chart b P '' U) := by
    rw [hc, resSet_chart b P t, List.map_map]
    exact congrArg (κ · _) (List.map_congr_left fun v _ => by simp only [comp_apply, restrictScalarsVertex_eq, resRat_coe, map_zero, vx, mul_one]; rfl)
  obtain ⟨M, w, hw, e₂⟩ : ∃ (M : _) (w : Rˣ), χ (SphereSpectrum.galoisMatrix b (Fin N × Fin N) σ).det = w ∧
      ∀ s {U}, IsTest .univ U → w * kerGal σ c s U = κ (s.map (vx b M)) (chart b P '' U) := by
    refine ⟨(SphereSpectrum.galoisMatrix b _ σ)⁻¹, χ.toHomUnits (SphereSpectrum.galoisMatrix b (Fin N × Fin N) σ).det, rfl, fun s U t => ?_⟩
    have m : _ ∈ (aff _ P χ).sym := Or.inl ⟨SphereSpectrum.galoisMatrix b (Fin N × Fin N) σ, rfl⟩
    have t' := test_image (chart b P).symm (aff_test P χ _ m _ (test_image (chart b P) t))
    simp only [Set.image_image, ← chart_gal, Homeomorph.symm_apply_apply] at t'
    rw [← H.sym _ m _ _ (am _ s) (test_image _ t), kerGal, e₁ _ t']
    simp only [List.map_map, comp_def, vx_one_kx_eq_map_galGL, Set.image_image, chart_gal]; rfl
  have form Φ := AffineCocycles.cochain_formula (S := X.site N N R) H.1 Φ (chart b P).symm.isHomeomorph (Set.subset_univ _)
  simp only [← Homeomorph.image_eq_preimage_symm (chart b P)] at form car
  have C : (X.site N N R).IsCochain fun s U => κ (s.map (vx b M)) (chart b P '' U) := form (fun s => LinearMap.proj (s.map (vx b M))) (fun _ => id)
    (fun s _ x o => (car (List.forall_mem_map.2 fun v m => ⟨v, m, M, rfl⟩)).elim (o _))
    fun g m => (sym g m).imp fun g' k => ⟨k.1, k.2.1, k.2.2.1, fun s x => congrArg x (by simp [k.2.2.2])⟩
  have cp {s : List (Kx N N K)} {t : List _} (o : ∀ i ∈ t, ∃ v ∈ s, i = vx b M v ∨ i = vx b 1 v) :=
    car (s := s) (t := t) fun i m => (o i m).imp fun _ => .imp_right fun k => k.elim (⟨_, ·⟩) (⟨_, ·⟩)
  have B : (X.site N N R).IsCochain fun s U => prism (vx b M) (vx b 1) (κ · (chart b P '' U)) s :=
    form (fun s => ⟨⟨(prism (vx b M) (vx b 1) · s), fun x y => by rw [← sub_eq_iff_eq_add, ← ArtinSoluble.Z.K.prism_sub]; simp⟩,
      fun r x => (map_prism (AddMonoidHom.mulLeft r) ..).symm⟩) (fun _ _ => rfl) (fun s _ x o => prism_mem (S := (⊥ : AddSubgroup R)) fun t k _ => (cp k).elim (o t))
      fun g m => (sym g m).imp fun g' k => ⟨k.1, k.2.1, k.2.2.1, fun s x => prism_map (k.2.2.2 M) (k.2.2.2 1) x s⟩
  refine ⟨cocycle_congr ⟨AffineCocycles.cochain_comb C C ↑w⁻¹ 0, fun s l => funext fun U => ?_, fun s U _ t => ?_⟩ (fun s l => funext fun U => ?_)
    (fun U t s => by simp [← e₂ s t]) fun g m U t => ?_, _, B, fun s U _ t => ?_⟩
  · simp [H.deg (s.map (vx b M)) (by simpa)]
  · simp only [zero_mul, add_zero, ArtinSoluble.Z.K.cob_mul, ← RestrictionOfScalars.cob_map (vx b M) (κ · (chart b P '' U)), H.closed _ _ (am M s) (test_image _ t), mul_zero]
  · rw [kerGal, hc, H.deg _ (by simpa)]; rfl
  · obtain ⟨g', m, -, k, -⟩ := sym g m
    change IsTest .univ _
    simpa only [Set.image_image, k, Homeomorph.symm_apply_apply] using test_image (chart b P).symm (aff_test P χ _ m _ (test_image (chart b P) t))
  · rw [cob_prism, show prism (vx b M) (vx b 1) (ArtinSoluble.Z.K.cob (κ · (chart b P '' U))) s = 0 from prism_mem (S := (⊥ : AddSubgroup R)) fun r k _ => H.closed r _ (cp k).1 (test_image _ t), ← e₁ s t, ← e₂ s t]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw]; ring

end ArtinAllFields.Cx.StageConjugation
