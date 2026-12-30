import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.Continuity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckePointsOverArithmetic
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate ArtinGalois.Fam.HeckePointsOverArithmetic
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

variable {B : Base}

def arith1 (D : Datum B) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1) (χ : Arith D) : Arith (D.noR K1 h) where
  μ := χ.μ
  δ := 1
  cμ := χ.cμ
  cδ := by simpa using continuous_const
  fδ := IsOfFinOrder.one
  χ := χ.χ
  fχ := χ.fχ
  m := χ.m
  m0 := χ.m0
  eq := χ.eq

theorem iwasawaAlgebraMap_algebraMap (c : Coef B) {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
    (φ : G →* H) (hφ : Continuous φ) (o : c.O) :
    iwasawaAlgebraMap (RingHom.id c.O) φ hφ (algebraMap c.O _ o) = algebraMap c.O _ o := by
  unfold iwasawaAlgebraMap
  rw [RingHom.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_algebraMap, RingHom.id_apply]
  exact (ArtinSoluble.Iwasawa.push c.O _).commutes o

theorem iwasawaAlgebraMap_of₂ (c : Coef B) {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
    (φ : G →* H) (hφ : Continuous φ) (g : G) :
    iwasawaAlgebraMap (RingHom.id c.O) φ hφ (ArtinSoluble.Iwasawa.of c.O g) = ArtinSoluble.Iwasawa.of c.O (φ g) := by
  unfold iwasawaAlgebraMap
  rw [RingHom.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_of]
  exact ArtinSoluble.Iwasawa.push_of _ _

theorem iso_point [CanP] (hUp : Up) (hF : FamilyThroughAnchorTheorems) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (h10 : AxisWeightMapUnique)
    (D : Datum B) (A : F0 D) (c : Coef B) (hS0 : D.S0p) (hconj : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)
    (K2 : Fld) [NumberField K2] (h2 : D.kF ≤ K2) (L : DatumLiesOver (D.noR D.K (kF_le D)) (D.noR K2 h2)) (hsm : ∀ s, L.sm c s = s)
    (𝔊1 : Loci (D.noR D.K (kF_le D)) c) (φ1 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕1 : FamilyThroughAnchor 𝔊1 φ1)
    (𝔊2 : Loci (D.noR K2 h2) c) (φ2 : RamanujanSelberg.G K2 D.N → ℂ) (𝓕2 : FamilyThroughAnchor 𝔊2 φ2)
    (f : 𝓕2.TT →+* 𝓕1.TT) (α : 𝓕2.TT →+* A.AxisIwasawaAlgebra c) (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) (hBC : IsFamilyBaseChangeMap 𝓕2 𝓕1 L f)
    (hαS : ∀ s : WeightDiamondIwasawaAlgebra (D.noR K2 h2) c, α (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕2) s) =
      iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst (WeightGroup D) (Dg (D.noR K2 h2)))) (hj.1.comp continuous_fst) s)
    (η : A.Wax →* (Ql B.p)ˣ) (e : A.AxisIwasawaAlgebra c →+* Ql B.p) (y : 𝓕1.TT →+* Ql B.p)
    (hη : A.Ari η) (he : A.EvI η e) (hy : y.comp f = e.comp α) :
    ∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ ∀ w : RamanujanSelberg.Pl D.K, (B.p : 𝓞 D.K) ∉ w.asIdeal →
      ∃ a, S.HasIsobaricSatakeParameters w a ∧ (𝓕1.FamilyHeckePolynomial fun _ => w).map y = hp B a := by
  obtain ⟨H, C, hloci, hC0, hC9⟩ := hUp.spec B (D.noR D.K (kF_le D)) c 𝔊1 𝓕1.ok.1 𝓕1.can
  subst hloci
  have hX : 𝓕1.toCmp.LiesInOccurrenceLocus C.loci := ((hF B _ c H C 𝓕1.can hC0).2 φ1 𝓕1).2.2.1.1
  obtain ⟨hηc, j', χ, hj', hχ⟩ := hη
  have hjj : j' = j := ((h10 B D A).1.unique hj' hj)
  subst hjj
  set χ1 := arith1 D D.K (kF_le D) χ
  set x : 𝓕1.toCmp.A →+* Ql B.p := y.comp (algebraMap 𝓕1.A 𝓕1.TT)
  set fS : WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c →+* Ql B.p := x.comp (@algebraMap _ _ _ _ 𝓕1.toCmp.alg)
  have hfS : ∀ s, fS s = e (iwasawaAlgebraMap (RingHom.id _) (j'.comp (MonoidHom.fst (WeightGroup D) (Dg (D.noR K2 h2))))
      (hj'.1.comp continuous_fst) s) := by
    intro s
    have h1 := (hBC.1.1 s).trans (congrArg _ (hsm s))
    have h2' := congrArg y h1
    have h3 := DFunLike.congr_fun hy (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕2) s)
    simp only [RingHom.comp_apply] at h3
    rw [← hαS s, ← h3, h2']
    rfl
  have hG := (ArtinGaloisProofs.AnchorFamilyExistence.grp (D := D.noR D.K (kF_le D)) c hS).1
  have h1 : ∀ o : c.O, fS (algebraMap c.O _ o) = o := by
    intro o; rw [hfS]; exact (congrArg e (iwasawaAlgebraMap_algebraMap c _ _ o)).trans (he.1 o)
  have hg : ∀ g, fS (ArtinSoluble.Iwasawa.of c.O g) = (((η.comp j').comp (MonoidHom.fst _ _)) g : Ql B.p) := by
    intro g; rw [hfS]; exact (congrArg e (iwasawaAlgebraMap_of₂ c _ _ g)).trans (he.2 _)
  have hEv : EvSr χ1 fS := by
    have hμc : Continuous fun g : WeightGroup (D.noR D.K (kF_le D)) × Dg (D.noR D.K (kF_le D)) =>
        (((η.comp j').comp (MonoidHom.fst _ _)) g : Ql B.p) := hηc.comp (hj'.1.comp continuous_fst)
    refine ⟨h1, fun g => ?_, cont_of c hO fS h1 _ hμc hg⟩
    rw [show (gl g : WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) = ArtinSoluble.Iwasawa.of c.O g from rfl, hg]
    simp [χ1, arith1, hχ]
    try rfl
  have hover : LiesOverCharacter χ1 (x.comp 𝓕1.π) := ⟨fS, hEv, fun s z hz => by
    simp only [RingHom.comp_apply, 𝓕1.compat s z hz]; rfl⟩
  have hocc : C.OccursInDegree (D.noR D.K (kF_le D)).β (x.comp 𝓕1.π) := by
    refine ArtinGaloisProofs.F8F_rec.occ_of_mem_closure C hUp.occurringPointsClosed₂ hC0 _ _ (κ := Unit) (fun _ => FractionRing 𝓕1.toCmp.A)
      (fun _ => 𝓕1.toCmp.gen) (fun _ => hX) fun t ht => ?_
    have h0 : 𝓕1.π t = 0 := IsFractionRing.injective 𝓕1.toCmp.A (FractionRing 𝓕1.toCmp.A) ((ht ()).trans (map_zero _).symm)
    show x (𝓕1.π t) = 0
    rw [h0, map_zero]
  obtain ⟨S, hr, hsat⟩ := hC9.iso χ1 (x.comp 𝓕1.π) rfl (Or.inr ⟨rfl, hconj⟩) hover hocc
  refine ⟨S, hr, fun w hw => ?_⟩
  have hout : ¬ (D.noR D.K (kF_le D)).LiesAbovePlaceSet₂ (D.noR D.K (kF_le D)).S0 w := by
    rintro ⟨v, hv, P, -, h1, h2⟩
    have := (hS0 v).1 hv
    rw [← h2, Ideal.mem_comap, map_natCast] at this
    exact hw (by rw [← h1, Ideal.mem_comap, map_natCast]; exact this)
  obtain ⟨a, ha, hhe⟩ := hsat w hout
  exact ⟨a, ha, (Polynomial.map_map _ _ _).trans hhe⟩

end ArtinGaloisProofs.HeckePointsOverArithmetic
