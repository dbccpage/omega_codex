import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.PatchedForm
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.LevelEvaluation
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.LevelCharacters
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringPointIntegrality
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.LimitPoint
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open Filter NumberField Matrix
namespace ArtinSoluble.L.PatchedFamilies.PatchedComplexes
open ArtinGalois.Fam (Datum Arith IsForm LevelWeightDiamondAlgebra Sbr toBreveLevelRing extendedDifferential ActsBy)
open ArtinGalois.Z (Geo Lev Under)
open ArtinGalois.ZZ (complexGeometryAtModulus)
open Main.LayerFamilies (AuxiliaryFamilyStatements Arch)

theorem exists_matrix {p : ℕ} [Fact p.Prime] {B : Z.Base p} {star Mx} {G : Geo B star Mx} (Lv : Lev G) {O : Subring ℂ_[p]} (le : ArtinGalois.Z.WittExtendedSubring G.O ≤ O)
    {H : Type} [CommGroup H] [TopologicalSpace H] (ι : Lv.R →+* Iwasawa O H)
    (hι : ∀ o : G.O, ∃ b : O, b.1 = o ∧ ι (algebraMap _ _ o) = algebraMap _ _ b) : ∃ u : Lv.GradedEndomorphismCoordinates ℂ_[p] → ArtinGalois.Z.GradedMatrixEnd G.rk (Iwasawa O H),
    (∀ e, Lv.Scal e → Lv.C.Chain ι (u e)) ∧ ∀ g : Iwasawa O H →+* ℂ_[p], (∀ o : O, g (algebraMap _ _ o) = o) →
      Lv.IsCoefficientAlgebraMap (.id _) (g.comp ι) ∧ ∀ e, Lv.Scal e → ∀ i, (u e i).map g = Lv.push e (g.comp ι) i := by
  choose! b hb using fun z (m : z ∈ O) => (⟨⟨z, m⟩, rfl⟩ : ∃ b : O, b.1 = z)
  let u (e : Lv.GradedEndomorphismCoordinates ℂ_[p]) : ArtinGalois.Z.GradedMatrixEnd G.rk (Iwasawa O H) := fun i => .of fun a a' => ∑ β, algebraMap O _ (b (e i a a' β)) * ι (Lv.b β)
  have {A : Type} [CommRing A] [Algebra ℂ_[p] A] (g : Iwasawa O H →+* A) (h : ∀ o : O, g (algebraMap _ _ o) = algebraMap _ A o.1) :
      Lv.IsCoefficientAlgebraMap (.id _) (g.comp ι) ∧ ∀ e, Lv.Scal e → ∀ i, (u e i).map g = Lv.push e (g.comp ι) i :=
    ⟨fun o => by obtain ⟨b, e, k⟩ := hι o; rw [g.comp_apply, k, h, e]; rfl,
      fun e s i => by ext; simp [u, Lev.push, h, hb _ (le (s.1 _ _ _ _)), Algebra.smul_def]⟩
  refine ⟨u, fun e s i => Matrix.map_injective (f := Iwasawa.mapCoeff H O.subtype) (Iwasawa.mapCoeff_injective Subtype.val_injective) ?_, this⟩
  obtain ⟨pt, k⟩ := this (Iwasawa.mapCoeff H O.subtype) (by simp)
  simp only [Matrix.map_mul, k e s]; exact s.2.1 _ _ pt i

theorem extend {K T : Type} (L : Type) [Field K] [Field L] [Algebra K L] {a b c : ℕ} {d : Matrix (Fin b) (Fin a) K} {d' : Matrix (Fin c) (Fin b) K}
    {M : T → Matrix (Fin b) (Fin b) K} {f : T → K}
    (h : ∃ x, d' *ᵥ x = 0 ∧ x ∉ LinearMap.range d.mulVecLin ∧ ∀ t, ∃ k : ℕ, (M t - f t • 1) ^ k *ᵥ x ∈ LinearMap.range d.mulVecLin) :
    ∃ x, d'.map (algebraMap K L) *ᵥ x = 0 ∧ x ∉ LinearMap.range (d.map (algebraMap K L)).mulVecLin ∧
      ∀ t, ∃ (k : ℕ) (y : _), ((M t).map (algebraMap K L) - algebraMap K L (f t) • 1) ^ k *ᵥ x = d.map (algebraMap K L) *ᵥ y := by
  obtain ⟨x, z, n, e⟩ := h
  have mv {a b : ℕ} (d : Matrix (Fin b) (Fin a) K) (x) : d.map (algebraMap K L) *ᵥ (algebraMap K L ∘ x) = algebraMap K L ∘ (d *ᵥ x) :=
    funext fun _ => (RingHom.map_mulVec ..).symm
  obtain ⟨l, hl⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  replace hl : ∀ a, l (algebraMap K L a) = a := LinearMap.congr_fun hl
  refine ⟨algebraMap K L ∘ x, by simp [mv, z], fun ⟨y, e⟩ => n ⟨l ∘ y, funext fun i => ?_⟩, fun t => (e t).imp fun k ⟨y, (e : d *ᵥ y = _)⟩ => ⟨algebraMap K L ∘ y, ?_⟩⟩
  · simpa [mulVec, dotProduct, hl, ← Algebra.smul_def] using congrArg l (congrFun e i)
  · rw [mv, e, ← mv, Matrix.map_pow]; congr 2; ext i j; by_cases h : i = j <;> simp [h, Algebra.algebraMap_eq_smul_one, sub_smul]

variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {B : Z.Base J.p}

theorem lift_alg {O O' G H M : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] [Monoid M]
    (f : O →+* O') (q : ℕ) (g h) {b : MonoidAlgebra (Iwasawa O G) M →+* Iwasawa O' ((G × H) ⧸ (powMonoidHom q : G × H →* G × H).range)}
    (e : b = MonoidAlgebra.liftNCRingHom ((ArtinGalois.Fam.iwasawaAlgebraMap f (QuotientGroup.mk' _) QuotientGroup.continuous_mk).comp
      (ArtinGalois.Fam.iwasawaAlgebraMap (.id O) (.inl G H) (Continuous.prodMk_left 1))) g h) : (∀ o : O, b (algebraMap _ _ o) = algebraMap _ _ (f o)) ∧
    ((∀ d : M, d ^ q = 1) → Ideal.span ({x | ∃ g : G, x = algebraMap (Iwasawa O G) _ (Iwasawa.of O (g ^ q)) - 1} ∪
      {x | ∃ d : M, x = MonoidAlgebra.of (Iwasawa O G) M (d ^ q) - 1}) ≤ RingHom.ker b) := by
  refine ⟨by simp [e, ArtinGalois.Fam.iwasawaAlgebraMap], fun k => Ideal.span_le.2 ?_⟩
  rintro _ (⟨a, rfl⟩ | ⟨d, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  · have : QuotientGroup.mk' (powMonoidHom q : G × H →* G × H).range (a ^ q, 1) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨(a, 1), by simp⟩
    generalize a ^ q = a at this
    refine Eq.trans ?_ ((congrArg (Iwasawa.of O') this).trans (map_one _))
    simp [e, ArtinGalois.Fam.iwasawaAlgebraMap] <;> rfl
  · rw [k, map_one, map_one]

open ArtinGaloisProofs.F8_blocks in
variable (D c) in
theorem exists_ringHom_extending_completedUnramified (n : ℕ) : ∃ b : LevelWeightDiamondAlgebra D c n →+* Sbr D c n, toBreveLevelRing D c n = b ∧ ArtinGalois.Fam.aFree D c n n ≤ RingHom.ker b ∧
    ∀ o : c.O, b (algebraMap _ _ o) = algebraMap c.Br _ (ArtinGalois.Fam.integersToCompletedUnramified c o) := by
  obtain ⟨a, b⟩ := lift_alg (G := ArtinGalois.Fam.WeightGroup D) (H := ArtinGalois.Fam.Dg D) (ArtinGalois.Fam.integersToCompletedUnramified c) (J.p ^ n) (ofD (D := D) c n) (fun _ _ => .all _ _) (b := brH (D := D) c n)
    (by delta brH iwasawaMapToLevel ArtinGalois.Fam.inW; rfl)
  exact ⟨brH (D := D) c n, funext (toCompletedUnramified_eq_hom c n), b fun g => Multiplicative.toAdd.injective
    (funext fun i => (nsmul_eq_mul _ (g.toAdd i)).trans (by rw [ZMod.natCast_self, zero_mul]; rfl)), a⟩

theorem P_sub : D.P ⊆ D.S0 := fun v h => D.hS0 v <| by
  unfold Datum.P at h
  split_ifs at h; swap; exact h.elim
  have {A A' : DworkFamily.St.Fld} {w : RamanujanSelberg.Pl A} {v : RamanujanSelberg.Pl A'} : ArtinGalois.Fam.PlaceLiesAbove w v → (↑J.p ∈ w.asIdeal ↔ ↑J.p ∈ v.asIdeal) := fun ⟨_, _, a, b⟩ => by
    simp only [← a, ← b, Ideal.mem_comap, map_natCast]
  obtain ⟨w, a, -, b⟩ := h
  exact (this a).1 ((this b).2 D.hvv)

theorem notMem_placeSet_of_under {S v w} (h : Z.IsFinitePlaceSet D.K.fixingSubgroup S) (n : v ∉ S) (u : Under D.K v w) : w ∉ ArtinGalois.Z.auxiliaryObject₂ D.K S := fun ⟨v', m, u'⟩ => by
  obtain ⟨g, k, rfl⟩ := (Main.LayerFamilies.Pol.place_eq_iff_exists_smul₂ (k := D.K) (v := v) (v' := v')).1 (IsDedekindDomain.HeightOneSpectrum.ext (u.symm.trans u'))
  exact n (h.1 g k _ m)

end ArtinSoluble.L.PatchedFamilies.PatchedComplexes
