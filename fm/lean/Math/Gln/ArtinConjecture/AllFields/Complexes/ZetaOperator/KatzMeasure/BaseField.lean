import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.WittVectors
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.Places
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Cochains
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipExists
noncomputable section
open scoped Classical
open NumberField Filter Topology
namespace ArtinAllFields.Zeta.ZetaKatzMeasure
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C ArtinSoluble.C.Zeta
open ArtinSoluble.Z.K (Witt CMTypeData Induces)
open ArtinSoluble.Z.K.Ad (existsUnique_induces)
variable {p : ℕ} [hp : Fact p.Prime] {E₀ : Type} [Field E₀] [NumberField E₀] {B : Base p} {star : Bool} {ι : E₀ →+* Qb} {X : CMTypeData E₀ p} {E : ImagQuad p}

theorem witt_coef : IsCoef p (Witt p) := by
  have i := witt_irr (p := p)
  have : IsAdicComplete (IsLocalRing.maximalIdeal (Witt p)) (Witt p) := by
    refine @IsAdicComplete.mk _ _ _ _ _ _ inferInstance ⟨fun f hf => ?_⟩
    simp only [SModEq.sub_mem, i.maximalIdeal_eq, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf ⊢
    refine (K.Witt.spherical (.range fun n => ((p : Witt p) ^ n, f n)) ?_).imp fun w h n => h _ ⟨n, rfl⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    dsimp only at h ⊢; rw [pow_dvd_pow_iff i.ne_zero i.1] at h; exact hf h
  have : IsAlgClosed (IsLocalRing.ResidueField (Witt p)) := inferInstanceAs (IsAlgClosed (IsLocalRing.ResidueField (WittSubring p)))
  exact { maximalIdeal_eq := i.maximalIdeal_eq }

variable (E) in
theorem exists_base (odd : p ≠ 2) (j : ℂ ≃+* PadicAlgCl p) :
    ∃ B : Base p, B.IsStd ∧ (algebraMap (PadicAlgCl p) _).comp j.toRingHom = B.ι ∧ ∀ g, g ∈ E.E ↔ toAbsoluteGalois p g ∈ B.E := by
  obtain ⟨G, e⟩ : ∃ G : OpenSubgroup GQ, ∀ g, g ∈ E.E ↔ toAbsoluteGalois p g ∈ G :=
    ⟨⟨MulAction.stabilizer GQ (Cx.root E).1, stabilizer_isOpen_of_isIntegral _⟩, (StageFunctoriality.root_spec E).1⟩
  have index : G.toSubgroup.index = 2 :=
    (G.toSubgroup.index_comap_of_surjective (f := (toAbsoluteGalois p : 𝔾 p →* GQ)) fun g => ⟨ofAbsGaloisRat p g, by simp⟩).symm.trans
      ((congrArg Subgroup.index (Subgroup.ext fun g => (e g).symm)).trans E.index_eq)
  have split (v : QPlace) (h : v.char = p) : v.D ≤ G.toSubgroup := fun d m => by
    obtain ⟨u, c, k⟩ := StageFunctoriality.exists_base E
    obtain ⟨g, rfl⟩ := QPlace.exists_smul_eq (c.trans h.symm)
    have := k (ofAbsGaloisRat p (d * g))
    rw [← StageFunctoriality.ofQ_smul, mul_smul, QPlace.mem_D.1 m, StageFunctoriality.ofQ_smul, k] at this
    have : g ∈ G.toSubgroup ↔ d * g ∈ G.toSubgroup := by simpa [e] using this
    rw [Subgroup.mul_mem_iff_of_index_two index] at this
    clear * - this; tauto
  let A : Base p := ⟨odd, (algebraMap (PadicAlgCl p) _).comp j.toRingHom, G, index, by simpa [e, complexConjugation] using StageFunctoriality.conj_not_mem E, split, 1, one_ne_zero⟩
  exact ⟨{ A with Ω := _, Ω_ne := (Z.Std.isType_base A).periodOf_ne (ι := A.ι) odd j.symm (fun a => congrArg (algebraMap _ ℂ_[p]) (j.apply_symm_apply a)) 1 },
    ⟨j.surjective.range_comp (algebraMap (PadicAlgCl p) ℂ_[p]), rfl⟩, rfl, e⟩

variable (ι) in
def em (g : GQ) : E₀ →+* ℂ := Qb.toC.comp ((g : Qb →+* Qb).comp ι)

variable (B star ι X) in
structure IsBase : Prop where
  iota : X.ι = B.ι
  mem : ∀ g, em ι g ∈ X.Φ ↔ g ∈ B.type star
  Ω : ∀ g m, X.Ω ⟨em ι g, m⟩ = B.Ω

theorem exists_star (std : B.IsStd) (j : X.ι = B.ι) (e : ∀ g, g ∈ B.E ↔ ∀ a, g (ι a) = ι a) : ∃ star, IsBase B star ι X := by
  have one {g} (m : g ∈ B.E) : em ι g = em ι 1 := RingHom.ext fun a => congrArg Qb.toC ((e g).1 m a)
  obtain ⟨star, mem⟩ : ∃ star, ∀ g, em ι g ∈ X.Φ ↔ g ∈ B.type star := ⟨decide (em ι 1 ∉ X.Φ), fun g => by
    by_cases m : g ∈ B.E
    · simp [Base.type, m, one m]
    rw [← one ((Subgroup.mul_mem_iff_of_index_two B.index).2 (iff_of_false B.imaginary m)),
      show em ι (Qb.conj * g) = ComplexEmbedding.conjugate (em ι g) from RingHom.ext fun _ => Qb.toComplex_conj _]
    simp [Base.type, m, X.type]⟩
  refine ⟨star, j, mem, fun g m => ?_⟩
  obtain ⟨k, _, hk⟩ := Zeta.exists_field (G := B.E.toSubgroup) B.E.isOpen
  obtain ⟨X', c⟩ := MixedLevelCochains.exists_cm std (Typ.good_katz B star) hk
  let i : E₀ →+* k := ι.codRestrict k fun a => (InfiniteGalois.fixedField_fixingSubgroup k).le fun g => (e g).1 (hk.le g.2) a
  exact (X.Ω_comp X' i (RingEquiv.ext fun z => (algebraMap _ ℂ_[p]).injective (RingHom.congr_fun (c.ι.trans j.symm) z))
    ((emb_onto k).forall.2 fun g => (c.mem g).trans (mem g).symm) ⟨_, (c.mem g).2 ((mem g).1 m)⟩).symm.trans
    ((c.Ω _ _).trans (Typ.isStd_katz std star g ((mem g).1 m)).symm)

variable {k : IntermediateField ℚ Qb} [NumberField k]

theorem induces_iff {g w} : Induces B.ι (emb k g) w ↔ pl k (B.inducedPlace g) = w := by
  have : Induces B.ι (emb k g) (pl k (B.inducedPlace g)) := fun x => ((norm_emb_lt_one (B := B) k g x).trans (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ x)).symm
  exact ⟨(existsUnique_induces _ _).unique this, (· ▸ this)⟩

theorem exists_cm (std : B.IsStd) (star) (hk : grp k = B.E) : ∃ (X : CMTypeData k p) (χ : _), Kron.IsQuad X χ ∧ IsBase B star (algebraMap k Qb) X := by
  obtain ⟨X, c⟩ := MixedLevelCochains.exists_cm std (Typ.good_katz B star) hk
  refine ⟨{ X with b := 1 }, (Kron.KroneckerKatzMeasure.exists_quad (X := { X with b := 1 }) ?_ (show X.mixed = ∅ from ?_) rfl).imp fun _ q =>
    ⟨q, c.ι, c.mem, fun g m => (c.Ω g m).trans (Typ.isStd_katz std star g ((c.mem g).1 m)).symm⟩⟩
  · exact (k.finrank_eq_fixingSubgroup_index).trans ((congrArg Subgroup.index hk).trans B.index)
  refine Set.eq_empty_of_forall_notMem fun w ⟨⟨σ, a, i⟩, τ, b, j⟩ => ?_
  obtain ⟨g, rfl⟩ := emb_onto k σ
  obtain ⟨h, rfl⟩ := emb_onto k τ
  rw [c.ι, induces_iff] at i j
  obtain ⟨x, m, e⟩ := (place_eq_iff_exists_smul k).1 (i.trans j.symm)
  exact (Typ.mixed_katz B star).le ⟨(B.placesOf_eq _).ge ⟨g * x⁻¹, (c.mem _).1 (by rwa [(emb_eq_iff k (h := g)).2 (by simpa using m)]),
    by rw [B.inducedPlace_mul, inv_inv, e]⟩, (B.placesOf_eq _).ge ⟨h, (c.mem h).not.1 b, rfl⟩⟩

theorem emb_comp [Algebra E₀ k] (h : ∀ a, (algebraMap E₀ k a : Qb) = ι a) (g) : (emb k g).comp (algebraMap E₀ k) = em ι g :=
  RingHom.ext fun a => congrArg (fun z => Qb.toC (g z)) (h a)

theorem IsBase.above_eq (b : IsBase B star ι X) (split : X.mixed = ∅) [Algebra E₀ k] (h : ∀ a, (algebraMap E₀ k a : Qb) = ι a) :
    Kron.above k X.conn = pl k '' B.P star := by
  have un (g) : Induces X.ι (em ι g) ((pl k (B.inducedPlace g)).under (𝓞 E₀)) := by
    rw [b.iota, ← emb_comp h]; exact fun x => induces_iff.2 rfl (algebraMap _ (𝓞 k) x)
  ext v
  rw [Kron.KroneckerKatzMeasure.mem_above_iff, Base.P, B.placesOf_eq, Set.image_image]
  refine ⟨fun m => ?_, fun ⟨g, m, e⟩ => e ▸ ⟨_, (b.mem g).2 m, un g⟩⟩
  obtain ⟨g, i⟩ := (emb_onto k).exists.1 ((K.Ad.exists_induces B.ι v).2
    (map_natCast (algebraMap (𝓞 E₀) (𝓞 k)) p ▸ (K.Ad.exists_induces X.ι (v.under (𝓞 E₀))).1 (m.imp fun _ => And.right)))
  obtain rfl := induces_iff.1 i
  exact ⟨g, (b.mem g).1 (by_contra fun n => split.subset ⟨m, _, n, un g⟩), rfl⟩

theorem under_side (F : Fld E) (m u) : F.under m u ∈ (F.side m).P ↔ Place.ofQ p u ∈ E.P := by
  obtain ⟨z, e, h⟩ := StageFunctoriality.mem_P E F.odd
  refine .trans ?_ ((h fun _ => u).trans eventually_const).symm
  obtain rfl : z = algebraMap (𝓞 (F.field m)) AlgebraicIntegers₃ ((F.exists_root m).choose - 1 : 𝓞 (F.StageField m)) :=
    Subtype.ext (e.trans (congrArg (· - 1) (F.exists_root m).choose_spec.1.symm))
  exact and_congr_left' (StageFunctoriality.place_mem_wild_iff (F.field m) u)

variable (hE : ∀ g, g ∈ E.E ↔ toAbsoluteGalois p g ∈ B.E)
include hE

theorem grp_le (F : Fld E) (m) : grp (F.field m) ≤ B.E := fun g h => by
  have := (hE (ofAbsGaloisRat p g)).symm.trans ((StageFunctoriality.root_spec E).1 _)
  rw [toAbsGaloisRat_ofAbsGaloisRat] at this
  exact this.2 (h ⟨_, IntermediateField.subset_adjoin _ _ (.inl rfl)⟩)

theorem exists_side : ∃ star, ∀ u, Place.ofQ p u ∈ E.P ↔ u ∈ B.P star := by
  obtain ⟨v, c, k⟩ := StageFunctoriality.exists_base E
  obtain ⟨a, rfl⟩ := B.exists_inducedPlace c
  have this (g : GQ) : Place.ofQ p (B.inducedPlace g) ∈ E.P ↔ g ∈ B.type (decide (a ∉ B.E)) := by
    rw [show B.inducedPlace g = (a⁻¹ * g)⁻¹ • B.inducedPlace a by rw [← B.inducedPlace_mul, mul_inv_cancel_left], StageFunctoriality.ofQ_smul, k, hE]
    simpa [Base.type] using Subgroup.mul_mem_iff_of_index_two B.index (a := g⁻¹) (b := a)
  refine ⟨decide (a ∉ B.E), fun u => ?_⟩
  rw [Base.P, B.placesOf_eq]
  refine ⟨fun m => ?_, fun ⟨g, m, e⟩ => e ▸ (this g).2 m⟩
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace (StageFunctoriality.ofQ_wild.1 (E.P_subset m))
  exact ⟨g, (this g).1 m, rfl⟩

theorem fits (h : ∀ u, Place.ofQ p u ∈ E.P → u ∈ B.P star) : C.Fits B star E := by
  obtain ⟨v, -, k⟩ := StageFunctoriality.exists_base E
  obtain ⟨g, m, e⟩ := (k 1).2 (one_mem _)
  refine ⟨hE, (toAbsoluteGalois p g)⁻¹ • v, h _ (by rw [StageFunctoriality.ofQ_smul, k, hE]; simpa using (hE g).1 m), g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g), by simp, ?_⟩
  rw [one_smul] at e
  simp [StageFunctoriality.ofQ_smul, mul_smul, ← e]

end ArtinAllFields.Zeta.ZetaKatzMeasure
