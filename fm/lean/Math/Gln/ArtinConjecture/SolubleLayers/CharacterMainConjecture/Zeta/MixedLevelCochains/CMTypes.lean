import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Level
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardTypes

namespace ArtinSoluble.C.Zeta.MixedLevelCochains
open Z NumberField
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {k F : IntermediateField ℚ Qb} [NumberField k] [NumberField F] {X X' : K.CMTypeData k p}

structure IsCM (t : Typ B) (X : K.CMTypeData k p) : Prop where
  fix : grp k = t.k
  ι : X.ι = B.ι
  mem : ∀ g, emb k g ∈ X.Φ ↔ g ∈ t.Φ
  Ω : ∀ g m, X.Ω ⟨emb k g, m⟩ = periodOf B.ι t.k t.Φ g

theorem exists_cm (hB : B.IsStd) (h : t.Good) (e : grp k = t.k) : ∃ X : K.CMTypeData k p, IsCM t X := by
  have T : Std.IsType p t.k t.Φ := ⟨h.cm, h.unr, h.mul_mem, h.conj_mem⟩
  rw [← e] at T
  let a := algebraMap (PadicAlgCl p) ℂ_[p]
  obtain ⟨j, hj⟩ : ∃ j : ℂ ≃+* PadicAlgCl p, ∀ z, a (j z) = B.ι z :=
    ⟨(B.ι.rangeRestrictFieldEquiv.trans (.subfieldCongr (SetLike.ext' hB.range))).trans a.rangeRestrictFieldEquiv.symm,
      fun z => a.rangeRestrictFieldEquiv_apply_symm_apply _⟩
  have ι : (T.toCM B.odd j).ι = B.ι := RingHom.ext hj
  refine ⟨T.toCM B.odd j, e, ι, fun g => T.mem_typeOf, fun g m => ?_⟩
  obtain rfl : IntermediateField.fixedField t.k.toSubgroup = k := e ▸ InfiniteGalois.fixedField_fixingSubgroup k
  rw [← ι]
  exact Eq.symm ((dif_pos ‹NumberField (IntermediateField.fixedField t.k.toSubgroup)›).trans (dif_pos m))

theorem exists_ω (X : K.CMTypeData k p) (s) : ∃ ω, ‖X.Ω s / X.ι ω‖ = 1 := by
  have d : DenseRange X.ι := (X.j.surjective.range_comp ((↑) : PadicAlgCl p → ℂ_[p])).symm.subst (motive := Dense) UniformSpace.Completion.denseRange_coe
  refine (d.exists_dist_lt (X.Ω s) (norm_pos_iff.2 (X.Ω_ne_zero s))).imp fun ω h => ?_
  rw [dist_eq_norm'] at h
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rw [sub_add_cancel, max_eq_right h.le] at this
  simp [this, X.Ω_ne_zero]

theorem IsCM.exists_setup (h : IsCM t X) (good : t.Good) (std : ∀ g ∈ t.Φ, t.Ω g = periodOf B.ι t.k t.Φ g) (le : grp F ≤ t.k)
    {r : ℕ} {σ : Fin (r + 1) → GQ} (en : t.IsEnum (grp F) σ) : ∃ (_ : Algebra k F) (S : Setup X r (pl F '' t.conn) (pl F '' t.mixed)),
    S.σ = emb F ∘ σ ∧ ∀ φ, heckeSeq F t σ φ = fun j => S.val φ j.factorial := by
  have kF : k ≤ F := ((IntermediateField.le_iff_le _ _).2 (le.trans h.fix.ge)).trans (InfiniteGalois.fixedField_fixingSubgroup F).le
  let A : Algebra k F := (IntermediateField.inclusion kF).toRingHom.toAlgebra
  have res (g) : (emb F g).comp (algebraMap k F) = emb k g := rfl
  have mv {L : IntermediateField ℚ Qb} [NumberField L] {g v} : pl L (B.inducedPlace g) = pl L v ↔ ∃ g', emb L g = emb L g' ∧ B.inducedPlace g' = v := by
    rw [place_eq_iff_exists_smul, ((Group.mulLeft_bijective g).2.comp inv_surjective).exists (p := fun g' => emb L g = emb L g' ∧ _)]
    simp only [emb_eq_iff, Function.comp_apply, inv_mul_cancel_left, inv_mem_iff, B.inducedPlace_mul, inv_inv]
  obtain ⟨P, hP⟩ : ∃ P : (F →+* ℂ) → Pl F, ∀ g, P (emb F g) = pl F (B.inducedPlace g) :=
    ⟨fun τ => pl F (B.inducedPlace (emb_onto F τ).choose), fun g => mv.2 ⟨g, (emb_onto F _).choose_spec, rfl⟩⟩
  refine ⟨A, ⟨emb F ∘ σ, fun i => (h.mem _).2 (en.mem i), good.bijective F le en, P, (emb_onto F).forall.2 fun g => ?_, fun v => ?_,
    (emb_onto F).forall.2 fun g => ?_, (emb_onto F).forall.2 fun g => (place_surjective_of_field F).forall.2 fun v => ?_⟩, rfl, fun φ => funext fun j => ?_⟩
  · rw [hP, h.ι]; exact norm_emb_le_iff F g
  · rw [Typ.conn, B.placesOf_eq, Set.image_image, (emb_onto F).exists]
    simp only [res, h.mem, hP]; rfl
  · rw [res, h.mem, hP]
    rintro n ⟨v, m, e⟩
    obtain ⟨g', a, b⟩ := mv.1 e.symm
    exact ⟨v, ⟨m, (B.placesOf_eq _).ge ⟨g', by rwa [Set.mem_compl_iff, ← h.mem, ← res, ← a, res, h.mem], b⟩⟩, e⟩
  · rw [hP]
    intro e
    obtain ⟨g', a, rfl⟩ := (mv (L := k) (g := g) (v := v)).1 (IsDedekindDomain.HeightOneSpectrum.ext e.symm)
    exact ⟨emb F g', a.symm, hP _⟩
  · exact congrArg₂ (· / · ^ j.factorial) (RingHom.congr_fun h.ι.symm _)
      (Finset.prod_congr rfl fun i _ => (std _ (en.mem i)).trans (h.Ω _ _).symm)

theorem periodOf_bar (hB : B.IsStd) (h : t.Good) {g} (hg : g ∉ t.Φ) : periodOf B.ι t.k t.Φ (Qb.conj * g) = periodOf B.ι t.k t.Φᶜ g := by
  obtain ⟨k, _, e⟩ := exists_field (G := t.k.toSubgroup) t.k.isOpen
  obtain ⟨X, a⟩ := exists_cm hB h e
  obtain ⟨X', b⟩ := exists_cm hB h.bar e
  have := X.isCM
  obtain ⟨c, hc⟩ : ∃ c : k →+* k, ∀ g, (emb k g).comp c = emb k (Qb.conj * g) := ⟨(IsCMField.complexConj k).toRingEquiv.toRingHom, fun g =>
    RingHom.ext fun x => (IsCMField.complexEmbedding_complexConj k (emb k g) x).trans (Qb.toComplex_conj _).symm⟩
  have := X.Ω_comp X' c (RingEquiv.ext fun z => (algebraMap _ ℂ_[p]).injective (RingHom.congr_fun (b.ι.trans a.ι.symm) z))
    ((emb_onto k).forall.2 fun g => by rw [hc, a.mem, b.mem, h.conj_mem]; rfl) ⟨_, (b.mem g).2 hg⟩
  simp only [hc, a.Ω, b.Ω] at this
  exact this.symm

theorem periodOf_katz (hB : B.IsStd) (g) (hg : g ∈ B.type false) : B.Ω = periodOf B.ι B.E (B.type false) g := by
  have : K.embOf (IntermediateField.fixedField B.E.toSubgroup) g = K.embOf _ 1 := RingHom.ext fun x => congrArg Qb.toC (x.2 ⟨g, hg.2 rfl⟩)
  rw [periodOf, this, hB.period, periodOf]

end ArtinSoluble.C.Zeta.MixedLevelCochains
