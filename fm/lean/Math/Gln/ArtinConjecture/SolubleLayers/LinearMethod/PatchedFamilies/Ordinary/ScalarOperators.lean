import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.Transfer
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.Coefficients
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies.OrdinaryEulerFactors
open CategoryTheory ArtinGalois.Fam Matrix Filter ArtinGaloisProofs.F8_blocks
open DworkFamily.St (Ql)
variable [CanP] {J : ArtinGalois.Fam.Base} {D : Datum J} {n m cc : ℕ} {c : ArtinGalois.Fam.Coef J} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0))

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

def Adm (g : LevelWeightDiamondAlgebra D c n →+* Ql J.p) : Prop := ∃ (χ : Arith D) (e : Sbr D c n →+* _), χ.Lev n ∧ IsEvalByCharacter χ n e ∧ EvS χ n g

theorem finite_adm (hS : WeightRingProperties) : {g : LevelWeightDiamondAlgebra D c n →+* Ql J.p | Adm g}.Finite := by
  obtain ⟨⟨_, ⟨b⟩⟩, -, ev, -, ex, -⟩ := hS J D c
  have := b.symm.toHomeomorph.compactSpace
  have : Finite (WeightDiamondModPow D n) := Subgroup.quotient_finite_of_isOpen _ (ker_open c hS n)
  have := (linearIndependent_monoidHom (WeightDiamondModPow D n) ℂ_[J.p]).finite
  choose χ e lev br hg using fun g : {g : LevelWeightDiamondAlgebra D c n →+* Ql J.p | Adm g} => g.2
  refine Finite.of_injective (fun g => (e g).toMonoidHom.comp (Iwasawa.of c.Br)) fun g g' h => ?_
  have k (x) := (algebraMap (Ql J.p) ℂ_[J.p]).injective (((br g).2 x).symm.trans ((DFunLike.congr_fun h (QuotientGroup.mk x)).trans ((br g').2 x)))
  have : χ g' = χ g := ex _ _ (MonoidHom.ext fun x => Units.ext (by simpa using (k (x, 1)).symm)) (MonoidHom.ext fun x => Units.ext (by simpa using (k (1, x)).symm))
  exact Subtype.ext (((ev _).2 n (lev g)).1.unique (hg g) (this ▸ hg g'))

variable (m) in
def EigensystemOccurs (f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p) : Prop := ∃ x, Eig C m f x ∧ ¬ ∃ y, x = (C.d n m).map (chS f) *ᵥ y

theorem finite_setOf_chS_eq_and_Occ (g : LevelWeightDiamondAlgebra D c n →+* Ql J.p) : {f | chS f = g ∧ EigensystemOccurs m C f}.Finite := by
  have : Module.Finite (Ql J.p) ((C.base n g).X (m + 1)) := .of_basis (Pi.basisFun _ (Fin _))
  have := finite_homology (X' := C.base n g) (m + 1)
  refine ((WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep.iInf _ fun t => Module.End.independent_maxGenEigenspace (H (opB C g t) (m + 1)))).preimage
    DFunLike.coe_injective.injOn).subset ?_
  rintro f ⟨rfl, x, h, ne⟩ z
  obtain ⟨ξ, cl, gen⟩ := h.cls
  exact ne (((cls_zero cl).1 (z.le ((Submodule.mem_iInf _).2 gen))).imp fun _ e => e.trans (base_d ..))

theorem uniform (hS : WeightRingProperties) (u : ℕ → Matrix _ _ (LevelWeightDiamondAlgebra D c n)) :
    ∀ᶠ cc in atTop, ∀ f z, Adm (chS f) → EigensystemOccurs m C f → (∀ᶠ k in atTop, Acts C m f (u k) z) → Acts C m f (u cc) z := by
  have one (f) (h : EigensystemOccurs m C f) : {z | ∀ᶠ k in atTop, Acts C m f (u k) z}.Subsingleton := fun z a z' b => by
    obtain ⟨x, h, ne⟩ := h
    obtain ⟨k, a, b⟩ := (Eventually.and a b).exists
    obtain ⟨y, a⟩ := a x h
    obtain ⟨y', b⟩ := b x h
    exact by_contra fun e => ne ⟨(z - z')⁻¹ • (y' - y), by
      rw [mulVec_smul, mulVec_sub, ← a, ← b, sub_sub_sub_cancel_left, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 e)]⟩
  filter_upwards [(finite_adm hS).eventually_all.2 fun g _ => (finite_setOf_chS_eq_and_Occ C g).eventually_all.2 fun f h =>
    (one f h.2).finite.eventually_all.2 fun _ h => h] with cc h f z ad o using h _ ad f ⟨rfl, o⟩ z

theorem iwasawaAlgebraMap_of {O G G' : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G'] (φ : G →* G') (h g) :
    iwasawaAlgebraMap (.id O) φ h (Iwasawa.of O g) = Iwasawa.of O (φ g) := by
  rw [iwasawaAlgebraMap, RingHom.comp_apply, Iwasawa.mapCoeff_of]; exact Iwasawa.push_of ..

theorem exists_ringHom_factor_freeQuotient : ∃ β : LevelWeightDiamondAlgebra D c n ⧸ aFree D c n n →+* Sbr D c n, toBreveLevelRing D c n = β ∘ Ideal.Quotient.mk _ := by
  obtain ⟨β, e, k⟩ : ∃ β : LevelWeightDiamondAlgebra D c n →+* Sbr D c n, toBreveLevelRing D c n = β ∧ ∀ a, β (algebraMap (WeightIwasawaAlgebra D c) _ a) = iwasawaMapToLevel c D n (inW D c a) * ofD c n 1 :=
    ⟨brH c n, funext (toCompletedUnramified_eq_hom c n), fun a => liftNCRingHom_single₂ _ _ _ 1 a⟩
  refine ⟨Ideal.Quotient.lift _ β (Ideal.span_le (I := RingHom.ker β).2 ?_), e⟩
  rintro _ (⟨g, rfl⟩ | ⟨d, rfl⟩)
  · have i (g) : inW D c (Iwasawa.of c.O g) = Iwasawa.of c.O (g, 1) := iwasawaAlgebraMap_of (MonoidHom.inl (WeightGroup D) (Dg D)) _ g
    have o : (QuotientGroup.mk (g ^ J.p ^ n, 1) : WeightDiamondModPow D n) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨(g, 1), Prod.ext rfl (one_pow _)⟩
    refine (RingHom.sub_mem_ker_iff β).2 ?_
    rw [k, i, iwasawaMapToLevel_of, o, β.map_one, MonoidHom.map_one, MonoidHom.map_one, mul_one]
  · have : d ^ J.p ^ n = 1 := Multiplicative.toAdd.injective (funext fun i => by
      rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)
    rw [this, show LevelWeightDiamondAlgebra.of D c (1 : DiamondGroupModPow D n) = 1 from rfl, sub_self]
    exact zero_mem _

theorem exists_mat {𝔞} (t : C.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞)) : ∃ u : ∀ k, Matrix _ _ (LevelWeightDiamondAlgebra D c n),
    (∀ k x, (u k).map (Ideal.Quotient.mk 𝔞) *ᵥ x = t.f k x) ∧ ∀ k, (u (k + 1) * C.d n k).map (Ideal.Quotient.mk 𝔞) = (C.d n k * u k).map (Ideal.Quotient.mk 𝔞) := by
  have ex {a} (f : Module.End (_ ⧸ 𝔞) (Fin a → _ ⧸ 𝔞)) : ∃ u : Matrix _ _ (LevelWeightDiamondAlgebra D c n), ∀ x, u.map (Ideal.Quotient.mk 𝔞) *ᵥ x = f x :=
    ⟨(LinearMap.toMatrix' f).map Quotient.out, fun x => .trans (congrArg (· *ᵥ x) (Matrix.ext fun _ _ => Ideal.Quotient.mk_out _)) (LinearMap.toMatrix'_mulVec f x)⟩
  choose u e using fun k => ex (a := C.rk n k) (t.f k).hom
  refine ⟨u, e, fun k => mulVec_injective (funext fun x => ?_)⟩
  rw [Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, e, e]
  exact (congrArg (t.f (k + 1)) (base_d C _ k x)).symm.trans (.trans (ConcreteCategory.congr_hom (t.comm k (k + 1)).symm x) (base_d C _ k _))

variable {w : RamanujanSelberg.Pl D.K} {ϖ : w.adicCompletion D.K}

theorem exists_op (hS : WeightRingProperties) (neat : D.Neat) (sm : ∀ᶠ cc in atTop, Nonempty (Summand C n (aFree D c n n) cc)) (hw : D.LiesAbovePlaceSet₂ D.P w) (hp) (hϖ : IsUnif ϖ) (m i) :
    ∃ u : Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (LevelWeightDiamondAlgebra D c n), ArtinGalois.FA.IsMid (extendedDifferential C.loci n m) (extendedDifferential C.loci n (m + 1)) (u.map (toBreveLevelRing D c n)) ∧ ∀ (χ : Arith D) φ z, χ.Lev n → IsOfFinOrder χ.μ →
      (∀ f : AbstractLevelHeckeAlgebra D c n →+* _, EvF n χ φ f → ∀ᶠ cc in atTop, OrdVal cc f W0 (m + 1) w hp ϖ i z) →
      ActsBy C.loci m n (u.map (toBreveLevelRing D c n)) χ φ (algebraMap (Ql J.p) _ z) := by
  have ex : ∀ᶠ cc in atTop, ∃ u : ∀ k, Matrix (Fin (C.rk n k)) (Fin (C.rk n k)) (LevelWeightDiamondAlgebra D c n),
      (∀ k, (u (k + 1) * C.d n k).map (Ideal.Quotient.mk (aFree D c n n)) = (C.d n k * u k).map (Ideal.Quotient.mk _)) ∧
      ∀ f z, OrdVal cc f W0 (m + 1) w hp ϖ i z → aFree D c n n ≤ RingHom.ker (chS f) → (∀ s, ‖chS f s‖ ≤ 1) →
        (∀ o : c.O, chS f (algebraMap _ _ o) = o) → Acts C m f (u _) z := sm.mono fun cc ⟨S⟩ => by
    obtain ⟨ψ, -, hψ, -⟩ := exists_ops (q := LinearMap.id) (ρ' := coefficientModuleRep D c W0 n (aFree D c n n) cc) (A' := normalisedDiagonalAction D c W0 n _ w i ϖ) (by intros; rfl)
      ⟨_, ArtinGaloisProofs.CochainModelStabilisers.bA W0 _, ArtinGaloisProofs.CochainModelStabilisers.bA W0 _, fun _ _ => rfl⟩ (by intros; rfl) (ArtinGaloisProofs.PartialUOperatorExistence.comm_normalisedDiagonalAction_partialOperatorDiagonal c W0 n _ cc S.tw w i ϖ (ArtinGaloisProofs.PartialUOperatorExistence.unif_ne hϖ))
    exact (exists_mat C (S.i ≫ cochainMapOfHom D ψ ≫ S.r)).imp fun u h => ⟨h.2, fun f z v a b c => transfer S neat hw v ⟨hϖ, hψ⟩ a b c (h.1 _)⟩
  obtain ⟨u, hu⟩ := ex.choice
  obtain ⟨cc, ⟨ch, -⟩, un⟩ := (hu.and (uniform C hS (u · (m + 1)))).exists
  obtain ⟨β, hβ⟩ := exists_ringHom_factor_freeQuotient (D := D) (c := c) (n := n)
  replace ch (k) : (u cc (k + 1) * C.d n k).map (toBreveLevelRing D c n) = (C.d n k * u cc k).map (toBreveLevelRing D c n) := by rw [hβ, ← Matrix.map_map, ch, Matrix.map_map]
  have ch' (k) := (matrix_map_toBr_mul c n _ _).symm.trans ((ch k).trans (matrix_map_toBr_mul c n _ _))
  refine ⟨u cc _, ⟨⟨_, ch' m⟩, _, (ch' _).symm⟩, fun χ φ z lev fin val e f he hf => ?_⟩
  have hm {a b} (M : Matrix (Fin a) (Fin b) (LevelWeightDiamondAlgebra D c n)) : (M.map (toBreveLevelRing D c n)).map e = (M.map (chS f)).map (algebraMap (Ql J.p) ℂ_[J.p]) :=
    Matrix.ext fun _ _ => eval_toCompletedUnramified_of_form c hS lev he hf _
  have act : Acts C m f (u cc _) z := by
    by_cases o : EigensystemOccurs m C f
    · refine un f z ⟨χ, e, lev, he, hf.1⟩ o ((hu.and (val f hf)).mono fun k h => h.1.2 f z h.2 (fun s a => ?_) (ArtinGaloisProofs.F8E_7a.norm_levelEvaluation_le_one hf.1 fin) hf.1.1.1)
      refine (map_eq_zero (algebraMap (Ql J.p) ℂ_[J.p])).1 ((eval_toCompletedUnramified_of_form c hS lev he hf s).symm.trans ?_)
      rw [hβ, Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 a, β.map_zero, e.map_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := not_not.1 fun h => o ⟨x, hx, h⟩
    have := Matrix.map_injective (algebraMap (Ql J.p) ℂ_[J.p]).injective ((hm _).symm.trans ((congrArg (·.map e) (ch m)).trans (hm _)))
    exact ⟨(u cc m).map (chS f) *ᵥ y - z • y, by rw [mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, this, Matrix.map_mul]⟩
  have sub {a} (M : Matrix (Fin a) (Fin a) (Ql J.p)) (s : Ql J.p) : M.map (algebraMap _ ℂ_[J.p]) - algebraMap _ ℂ_[J.p] s • 1 = (M - s • 1).map (algebraMap _ _) := by
    generalize algebraMap (Ql J.p) ℂ_[J.p] = g
    ext i j; by_cases h : i = j <;> simp [h]
  have := descend (K := ℂ_[J.p]) ((C.d n m).map (chS f)) ((C.d n (m + 1)).map (chS f)) (fun t => (C.opT n t (m + 1)).map (chS f) - f t • 1)
    _ z fun y a b => act y ⟨a, b⟩
  simp only [← sub, ← hm] at this
  exact this

theorem exists_unit (hp) (z : Ql J.p) : ∃ z', ‖z'‖ = 1 ∧ ∀ cc k (f : AbstractLevelHeckeAlgebra D c n →+* _), OrdVal cc f W0 k w hp ϖ (D.N - 1) z → OrdVal cc f W0 k w hp ϖ (D.N - 1) z' ∨ cc = 0 := by
  by_cases h : ‖z‖ = 1
  · exact ⟨z, h, fun _ _ _ => .inl⟩
  refine ⟨1, norm_one, fun cc k f val => cc.eq_zero_or_pos.symm.imp_left fun one U hU x hx T ψ hψ => ?_⟩
  have e := val U hU x hx T ψ hψ
  have top {α : Type} (j : Fin D.N) (a b : α) : (if j.1 < D.N - 1 then a else b) = if j = lastIndex₂ D then b else a := by
    simp only [Fin.ext_iff, lastIndex₂]; split_ifs <;> first | rfl | omega
  rw [show IsPartialUniformiserDiagonal ⟨w, hp⟩ (D.N - 1) ϖ = IsUniformiserDiagonalElement (D := D) ⟨w, hp⟩ ϖ by unfold IsPartialUniformiserDiagonal IsUniformiserDiagonalElement; simp only [top],
    show lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ (D.N - 1) ϖ = lowestWeightEigenvalue (basic D) ⟨w, hp⟩ ϖ by simp only [lowestWeightEigenvalueAt, lowestWeightEigenvalue, top]] at hψ
  rw [zF, dif_pos hp] at hU
  obtain rfl : ψ = U := by
    obtain ⟨t, ht⟩ := ArtinGaloisProofs.LevelConjugateDecomposition.exists_loc (D := D) w (.mkOfDetNeZero (diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w ϖ))
      (by simpa [Finset.prod_eq_zero_iff] using ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.PartialUOperatorExistence.unif_ne hU.1)))
    obtain ⟨Rs, a, b, -⟩ := ArtinGaloisProofs.OperatorSupportExpansion.loc_reps (n := n) one (fun _ => True) (t := t) fun _ h => (h trivial).elim
    exact Rep.hom_ext (DFunLike.ext _ _ fun F => Subtype.ext (funext fun g =>
      (hψ.2 t (by simp only [top]; exact ht) Rs a b F g).trans (hU.2 t ht Rs a b F g).symm))
  generalize cohomologyEndomorphism k (cochainMapOfHom D ψ) = S at *
  obtain rfl : x = 0 := Submodule.disjoint_def.1 ((S.independent_maxGenEigenspace z).mono_right (iSup_le fun a : {a : Ql J.p // ‖a‖ = 1} =>
    le_iSup₂_of_le a.1 (fun e : a.1 = z => h (e ▸ a.2)) le_rfl)) x (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 e)) hx
  simp

end ArtinSoluble.L.PatchedFamilies.OrdinaryEulerFactors
