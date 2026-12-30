import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.SpecialisationOverTrait
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleLocal
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ProjectiveLine
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightsAndTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q
namespace QuadricGenericFibrePushout

theorem kills_span {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : A) (h : f p = 0) :
    ∀ a ∈ Ideal.span {p}, f a = 0 := by
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  simp [h]

abbrev coord (R : Type) [CommRing R] (m : ℕ) (c : R) (i : Fin (2 * m)) : affineQuadricFamilyRing R m c :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem coord_rel (R : Type) [CommRing R] (m : ℕ) (c : R) :
    ∑ i, coord R m c i ^ 2 = algebraMap R (affineQuadricFamilyRing R m c) c := by
  have h : (Ideal.Quotient.mk (Ideal.span {∑ i : Fin (2 * m), (MvPolynomial.X i : MvPolynomial _ R) ^ 2
      - MvPolynomial.C c})) (∑ i : Fin (2 * m), (MvPolynomial.X i : MvPolynomial _ R) ^ 2 - MvPolynomial.C c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_sub, sub_eq_zero, map_sum] at h
  simp only [map_pow] at h
  exact h

variable (O K : Type) [CommRing O] [Field K] [Algebra O K] (π : O) (m : ℕ)

def baseMap : affineQuadricFamilyRing O m π →+* affineQuadricFamilyRing K m (algebraMap O K π) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap O K))) (kills_span _ _ (by
    have e : MvPolynomial.map (algebraMap O K) (∑ i : Fin (2 * m), (MvPolynomial.X i : MvPolynomial _ O) ^ 2
        - MvPolynomial.C π) = ∑ i : Fin (2 * m), (MvPolynomial.X i : MvPolynomial _ K) ^ 2
        - MvPolynomial.C (algebraMap O K π) := by simp
    rw [RingHom.comp_apply, e]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)))

theorem baseMap_coord (i : Fin (2 * m)) :
    baseMap O K π m (coord O m π i) = coord K m (algebraMap O K π) i := by
  simp [baseMap, coord]

theorem baseMap_algebraMap (x : O) : baseMap O K π m (algebraMap O _ x) =
    algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π)) (algebraMap O K x) := by
  have e : algebraMap O (affineQuadricFamilyRing O m π) x = Ideal.Quotient.mk _ (MvPolynomial.C x) := rfl
  have e' : algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π)) (algebraMap O K x) =
      Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap O K x)) := rfl
  rw [e, e']
  simp [baseMap]

variable {O K π m} in
def descMap {T : Type} [CommRing T] (a : affineQuadricFamilyRing O m π →+* T) (b : K →+* T)
    (h : ∀ x : O, a (algebraMap O _ x) = b (algebraMap O K x)) : affineQuadricFamilyRing K m (algebraMap O K π) →+* T :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom b (fun i => a (coord O m π i))) (kills_span _ _ (by
    have r := congrArg a (coord_rel O m π)
    simp only [map_sum, map_pow] at r
    rw [h] at r
    simp [r]))

section
variable {O K π m} {T : Type} [CommRing T] (a : affineQuadricFamilyRing O m π →+* T) (b : K →+* T)
  (h : ∀ x : O, a (algebraMap O _ x) = b (algebraMap O K x))
include h

theorem descMap_coord (i : Fin (2 * m)) :
    descMap a b h (coord K m (algebraMap O K π) i) = a (coord O m π i) := by
  simp [descMap, coord]

theorem descMap_algebraMap (k : K) :
    descMap a b h (algebraMap K _ k) = b k := by
  have e : algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π)) k = Ideal.Quotient.mk _ (MvPolynomial.C k) := rfl
  rw [e]
  simp [descMap]

theorem descMap_comp_base : (descMap a b h).comp (baseMap O K π m) = a := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_))
  · have e := baseMap_algebraMap O K π m x
    have e' := descMap_algebraMap a b h (algebraMap O K x)
    have e2 : (Ideal.Quotient.mk _) (MvPolynomial.C x) = algebraMap O (affineQuadricFamilyRing O m π) x := rfl
    simp only [RingHom.comp_apply]
    rw [e2, e, e', h]
  · have e := baseMap_coord O K π m i
    have e' := descMap_coord a b h i
    simp only [RingHom.comp_apply]
    exact (congrArg _ e).trans e'

theorem descMap_unique (t : affineQuadricFamilyRing K m (algebraMap O K π) →+* T) (h1 : t.comp (baseMap O K π m) = a)
    (h2 : t.comp (algebraMap K _) = b) : t = descMap a b h := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun k => ?_) (fun i => ?_))
  · have e : (Ideal.Quotient.mk _) (MvPolynomial.C k) = algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π)) k := rfl
    simp only [RingHom.comp_apply]
    rw [e, descMap_algebraMap a b h]
    exact congrArg (fun f : K →+* T => f k) h2
  · simp only [RingHom.comp_apply]
    have e := descMap_coord a b h i
    have e2 : t (coord K m (algebraMap O K π) i) = a (coord O m π i) := by
      rw [← h1, RingHom.comp_apply, baseMap_coord]
    exact e2.trans e.symm
end

theorem pushout_square : IsPushout (CommRingCat.ofHom (algebraMap O (affineQuadricFamilyRing O m π)))
    (CommRingCat.ofHom (algebraMap O K)) (CommRingCat.ofHom (baseMap O K π m))
    (CommRingCat.ofHom (algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π)))) := by
  have w : CommRingCat.ofHom (algebraMap O (affineQuadricFamilyRing O m π)) ≫ CommRingCat.ofHom (baseMap O K π m) =
      CommRingCat.ofHom (algebraMap O K) ≫ CommRingCat.ofHom (algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π))) := by
    ext x
    exact baseMap_algebraMap O K π m x
  have hs : ∀ (s : PushoutCocone (CommRingCat.ofHom (algebraMap O (affineQuadricFamilyRing O m π))) (CommRingCat.ofHom (algebraMap O K)))
      (x : O), s.inl.hom (algebraMap O _ x) = s.inr.hom (algebraMap O K x) :=
    fun s x => congrArg (fun f => f.hom x) s.condition
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (descMap s.inl.hom s.inr.hom (hs s))) (fun s => ?_) (fun s => ?_) (fun s t h1 h2 => ?_)⟩⟩
  · exact CommRingCat.hom_ext (descMap_comp_base s.inl.hom s.inr.hom (hs s))
  · refine CommRingCat.hom_ext (RingHom.ext fun k => ?_)
    exact descMap_algebraMap s.inl.hom s.inr.hom (hs s) k
  · refine CommRingCat.hom_ext ?_
    exact descMap_unique s.inl.hom s.inr.hom (hs s) t.hom (congrArg CommRingCat.Hom.hom h1)
      (congrArg CommRingCat.Hom.hom h2)

variable {O K π m} in
theorem range_subset (hc : algebraMap O K π ≠ 0) :
    Set.range (specMapOfRingHom₂ (baseMap O K π m)) ⊆ Set.range (puncturedQuadricFamily O m π).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  by_contra hx
  let p : PrimeSpectrum (affineQuadricFamilyRing K m (algebraMap O K π)) := x
  have hall : ∀ i, coord K m (algebraMap O K π) i ∈ p.asIdeal := by
    intro i
    by_contra hi
    apply hx
    refine (TopologicalSpace.Opens.mem_iSup).2 ⟨i, ?_⟩
    rw [basicOpen_eq_of_affine (R := CommRingCat.of (affineQuadricFamilyRing O m π))]
    refine (PrimeSpectrum.mem_basicOpen _ _).2 ?_
    intro hm
    apply hi
    have e : baseMap O K π m (coord O m π i) ∈ p.asIdeal := hm
    rwa [baseMap_coord] at e
  have hmem : algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π)) (algebraMap O K π) ∈ p.asIdeal := by
    rw [← coord_rel]
    exact Ideal.sum_mem _ fun i _ => Ideal.pow_mem_of_mem _ (hall i) 2 (by norm_num)
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem ((Ne.isUnit hc).map _))

end QuadricGenericFibrePushout

open QuadricGenericFibrePushout in
theorem puncturedQuadricGenericFibre_holds : PuncturedQuadricGenericFibre := by
  intro O K _ _ _ π m _ hc
  have P := isPullback_SpecMap_of_isPushout _ _ _ _ (pushout_square O K π m)
  let g := IsOpenImmersion.lift (puncturedQuadricFamily O m π).ι (specMapOfRingHom₂ (baseMap O K π m)) (range_subset hc)
  have hg : g ≫ (puncturedQuadricFamily O m π).ι = specMapOfRingHom₂ (baseMap O K π m) := IsOpenImmersion.lift_fac _ _ _
  refine ⟨g, specMapOfRingHom₂ (algebraMap K _), ?_⟩
  have w : g ≫ (puncturedQuadricFamily O m π).ι ≫ qStructMap O m π = specMapOfRingHom₂ (algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π))) ≫ specMapOfRingHom₂ (algebraMap O K) := by
    rw [← Category.assoc, hg]
    exact P.w
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => P.lift (s.fst ≫ (puncturedQuadricFamily O m π).ι) s.snd (by simpa using s.condition)) (fun s => ?_) (fun s => ?_)
    (fun s t h1 h2 => ?_)⟩⟩
  · rw [← cancel_mono (puncturedQuadricFamily O m π).ι, Category.assoc, hg]
    exact P.lift_fst _ _ _
  · exact P.lift_snd _ _ _
  · refine P.hom_ext ?_ ?_
    · rw [P.lift_fst, ← h1, Category.assoc, hg]
    · rw [P.lift_snd, ← h2]

end DworkFamily.DworkPicardLefschetz.Q

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

open DworkFamily.DworkPicardLefschetz.Q.LocalCohomologyCyclic in
theorem affine_quadric_middle_cyclic_succ (hg : SmoothFunctionGysin) (hs : QuadricCoordinateSmooth) (hG : QuadricOpenPartVanishing) (h0 : QuadricZeroSetCyclic) {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k]
    {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) {c : κ} (hc : c ≠ 0) {ι : κ}
    (hι : ι * ι = -1) {m : ℕ} (hm : 1 ≤ m)
    (ih : ∃ a : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing κ m c))) (2 * m - 1 : ℤ), Submodule.span Λ {a} = ⊤) :
    ∃ a : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing κ (m + 1) c))) (2 * ((m + 1 : ℕ) : ℤ) - 1 : ℤ), Submodule.span Λ {a} = ⊤ := by
  have hsm := hs κ h2 c hc ι hι m
  obtain ⟨g, hgk⟩ := hg Λ l k κ hl (affineQuadricFamilyRing κ (m + 1) c) (uφ κ m c ι) hsm (2 * ((m + 1 : ℕ) : ℤ) - 1)
  have hz := hG Λ l k κ hl h2 c hc ι hι m (2 * ((m + 1 : ℕ) : ℤ) - 1) (by push_cast; omega)
  have hker : LinearMap.ker (puL Λ (specMapOfRingHom₂ (algebraMap (affineQuadricFamilyRing κ (m + 1) c)
      (Localization.Away (uφ κ m c ι Polynomial.X)))) (2 * ((m + 1 : ℕ) : ℤ) - 1)) = ⊤ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _
  have hr : LinearMap.range g = ⊤ := top_le_iff.1 (hker ▸ hgk)
  have e : (2 * ((m + 1 : ℕ) : ℤ) - 1 - 2 : ℤ) = (2 * m - 1 : ℤ) := by push_cast; ring
  have ih' : ∃ a : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing κ m c))) (2 * ((m + 1 : ℕ) : ℤ) - 1 - 2 : ℤ),
      Submodule.span Λ {a} = ⊤ := by rw [e]; exact ih
  obtain ⟨a, ha⟩ := h0 Λ l k κ hl h2 c hc ι hι m _ ih'
  exact ⟨g a, cyc_of_surj g hr ha⟩

theorem affineQuadricMiddleCyclic_of_purity (hg : SmoothFunctionGysin) (hs : QuadricCoordinateSmooth) (hG : QuadricOpenPartVanishing) (h0 : QuadricZeroSetCyclic) (hb : ConicFirstCohomologyCyclic) : DworkFamily.DworkPicardLefschetz.Q.AffineQuadricMiddleCyclic := by
  intro Λ _ l k _ K _ _ hl h2 c hc m hm
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)
  induction m, hm using Nat.le_induction with
  | base =>
    have e : (2 * ((1 : ℕ) : ℤ) - 1 : ℤ) = 1 := by norm_num
    rw [e]
    exact hb Λ l k K hl h2 c hc
  | succ m hm ih => exact affine_quadric_middle_cyclic_succ hg hs hG h0 hl h2 hc hι.symm hm ih

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.AffineLinePullbackSquares

section rings
variable {κ B : Type} [Field κ] [CommRing B] (φ : Polynomial κ →+* B)

abbrev uM : Localization.Away (Polynomial.X : Polynomial κ) →+* Localization.Away (φ Polynomial.X) :=
  IsLocalization.Away.map _ _ φ Polynomial.X

abbrev fieldToZeroFibreRing : κ →+* B ⧸ Ideal.span {φ Polynomial.X} :=
  (Ideal.Quotient.mk _).comp (φ.comp Polynomial.C)

theorem uM_comp_algebraMap : (uM φ).comp (algebraMap _ _) = (algebraMap B (Localization.Away (φ Polynomial.X))).comp φ :=
  IsLocalization.map_comp _

theorem dM_eval_zero_eq_mk (p : Polynomial κ) : fieldToZeroFibreRing φ (Polynomial.evalRingHom 0 p) = Ideal.Quotient.mk _ (φ p) := by
  have h : Polynomial.X ∣ p - Polynomial.C (p.eval 0) := by
    simpa using Polynomial.X_sub_C_dvd_sub_C_eval (a := (0 : κ)) (p := p)
  obtain ⟨q, hq⟩ := h
  change Ideal.Quotient.mk _ (φ (Polynomial.C (p.eval 0))) = _
  rw [eq_comm, Ideal.Quotient.eq, ← map_sub, hq, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem isPushout_localizationAway_polynomial : IsPushout (CommRingCat.ofHom (algebraMap (Polynomial κ) (Localization.Away (Polynomial.X : Polynomial κ))))
    (CommRingCat.ofHom φ) (CommRingCat.ofHom (uM φ))
    (CommRingCat.ofHom (algebraMap B (Localization.Away (φ Polynomial.X)))) := by
  have w : CommRingCat.ofHom (algebraMap (Polynomial κ) (Localization.Away (Polynomial.X : Polynomial κ))) ≫
      CommRingCat.ofHom (uM φ) = CommRingCat.ofHom φ ≫
      CommRingCat.ofHom (algebraMap B (Localization.Away (φ Polynomial.X))) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, uM_comp_algebraMap]
  have hu : ∀ s : PushoutCocone (CommRingCat.ofHom (algebraMap (Polynomial κ) (Localization.Away (Polynomial.X : Polynomial κ))))
      (CommRingCat.ofHom φ), IsUnit (s.inr.hom (φ Polynomial.X)) := by
    intro s
    have h := congrArg (fun m => m.hom Polynomial.X) s.condition
    have h' : s.inl.hom (algebraMap _ _ Polynomial.X) = s.inr.hom (φ Polynomial.X) := h
    rw [← h']
    exact (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial κ)).map s.inl.hom
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away (φ Polynomial.X)) (φ Polynomial.X) (hu s)))
    (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_)⟩⟩
  · ext1
    refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial κ)) ?_
    have h := congrArg CommRingCat.Hom.hom s.condition
    change (IsLocalization.Away.lift _ (hu s)).comp ((uM φ).comp (algebraMap _ _)) = s.inl.hom.comp _
    rw [uM_comp_algebraMap, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp]
    exact h.symm
  · ext1
    exact IsLocalization.Away.lift_comp (φ Polynomial.X) (hu s)
  · ext1
    refine IsLocalization.ringHom_ext (Submonoid.powers (φ Polynomial.X)) ?_
    have h := congrArg CommRingCat.Hom.hom h2
    change (m.hom).comp _ = (IsLocalization.Away.lift _ (hu s)).comp _ at *
    rw [IsLocalization.Away.lift_comp]
    exact h

theorem isPushout_quotient_span_polynomial : IsPushout (CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ))) (CommRingCat.ofHom φ)
    (CommRingCat.ofHom (fieldToZeroFibreRing φ)) (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {φ Polynomial.X}))) := by
  have w : CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ)) ≫ CommRingCat.ofHom (fieldToZeroFibreRing φ) =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {φ Polynomial.X})) := by
    ext1; exact RingHom.ext (dM_eval_zero_eq_mk φ)
  have hc : ∀ (s : PushoutCocone (CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ))) (CommRingCat.ofHom φ)) (p : Polynomial κ),
      s.inl.hom (p.eval 0) = s.inr.hom (φ p) := fun s p =>
    congrArg (fun m => m.hom p) s.condition
  have hz : ∀ s : PushoutCocone (CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ))) (CommRingCat.ofHom φ),
      ∀ a ∈ Ideal.span {φ Polynomial.X}, s.inr.hom a = 0 := by
    intro s a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, ← hc s Polynomial.X]
    simp
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift _ s.inr.hom (hz s)))
    (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_)⟩⟩
  · ext c
    have := hc s (Polynomial.C c)
    simpa using this.symm
  · ext1
    exact Ideal.Quotient.lift_comp_mk _ _ _
  · ext1
    refine Ideal.Quotient.ringHom_ext ?_
    have h := congrArg CommRingCat.Hom.hom h2
    exact h.trans (Ideal.Quotient.lift_comp_mk _ _ _).symm
end rings

variable {κ B : Type} [Field κ] [CommRing B] (φ : Polynomial κ →+* B)

theorem sq_loc : IsPullback (specMapOfRingHom₂ (uM φ)) (specMapOfRingHom₂ (algebraMap B (Localization.Away (φ Polynomial.X)))) (jG κ) (specMapOfRingHom₂ φ) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_localizationAway_polynomial φ)

theorem sq_quo : IsPullback (specMapOfRingHom₂ (fieldToZeroFibreRing φ)) (specMapOfRingHom₂ (Ideal.Quotient.mk (Ideal.span {φ Polynomial.X}))) (z0 κ) (specMapOfRingHom₂ φ) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_quotient_span_polynomial φ)

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.AffineLinePullbackSquares
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

open AffineLinePullbackSquares in
theorem smoothFunctionGysin_of_affineLineGysin : AffineLineGysin → SmoothFunctionGysin := by
  intro H Λ _ l k _ κ _ _ hl B _ φ hsm n
  haveI := hsm
  obtain ⟨L, C, φL, T, ψ, hP, hc, hψP, -⟩ := H Λ l k κ hl
  have hi : Inv l (A1 κ) := by
    have h1 : IsUnit ((l : Polynomial κ)) := by
      have := (IsUnit.mk0 (l : κ) hl).map (Polynomial.C : κ →+* Polynomial κ)
      rwa [map_natCast] at this
    have := h1.map (Scheme.ΓSpecIso (.of (Polynomial κ))).inv.hom
    rwa [map_natCast] at this
  haveI : IsQuasiCompactSeparated (A1 κ) := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated (MultiplicativeGroupScheme κ) := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated (Sp κ) := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated (Sp B) := ⟨inferInstance, inferInstance⟩
  have sqU := sq_loc φ
  obtain ⟨φ', bU⟩ := exists_isBC sqU φL (DerivedArrowOver.u (specMapOfRingHom₂ (uM φ))) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ φ) L) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pU : φ'.IsPush := smooth_baseChange_along hi (jG κ) (specMapOfRingHom₂ φ) φ' φL _ _ bU (bounded_single₂ _) hP
  obtain ⟨TU, hTU⟩ := exists_pullback_comparison_triangle T (DerivedArrowOver.u (jG κ)) φL hc (specMapOfRingHom₂ φ) (specMapOfRingHom₂ (uM φ))
    (specMapOfRingHom₂ (algebraMap B (Localization.Away (φ Polynomial.X)))) sqU.w.symm (DerivedArrowOver.u (specMapOfRingHom₂ (uM φ))) (DerivedArrowOver.u (specMapOfRingHom₂ φ))
    (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.u _) φ' (by rw [DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]) bU.w
  obtain ⟨θ, bD⟩ := exists_isBC (sq_quo φ) ψ (DerivedArrowOver.u (specMapOfRingHom₂ (fieldToZeroFibreRing φ))) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ φ) C) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pD : θ.IsPush := smooth_baseChange_along hi (z0 κ) (specMapOfRingHom₂ φ) θ ψ _ _ bD (bounded_single₂ _) hψP
  refine ⟨TU.c.actLinearMap (n - 1) n (by omega) ∘ₗ (LinearEquiv.ofBijective (θ.actLinearMap (n - 1) (n - 2) (by omega))
    (pD.acyc (n - 1) (n - 2) (by omega))).symm.toLinearMap, fun x hx => ?_⟩
  have h1 : (DerivedArrowOver.u (specMapOfRingHom₂ (algebraMap B (Localization.Away (φ Polynomial.X))))).act x n = 0 := hx
  rw [← hTU, ← DerivedArrowOver.act_act φ' TU.a x (ef := specMapOfRingHom₂ (algebraMap B (Localization.Away (φ Polynomial.X)))) (a := n) (by simp)
    (by omega) (by omega) (by omega), ] at h1
  have h3 : TU.a.act x n = 0 :=
    (pU.acyc n n (zero_add n)).1 (h1.trans (DerivedArrowOver.act_zero φ' (zero_add n)).symm)
  obtain ⟨y, hy⟩ := TU.ex₁ (n - 1) n (by omega) _ x (by rw [← DerivedArrowOver.act_id_map _ _ (zero_add n)]; exact h3)
  refine ⟨θ.actLinearMap (n - 1) (n - 2) (by omega) y, ?_⟩
  have e : (LinearEquiv.ofBijective (θ.actLinearMap (n - 1) (n - 2) (by omega)) (pD.acyc (n - 1) (n - 2) (by omega))).symm
      (θ.actLinearMap (n - 1) (n - 2) (by omega) y) = y :=
    (LinearEquiv.ofBijective (θ.actLinearMap (n - 1) (n - 2) (by omega)) (pD.acyc (n - 1) (n - 2) (by omega))).symm_apply_apply y
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e, ← hy]
  exact DerivedArrowOver.act_id_map _ _ (by omega)

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.AffineLineGysinTriangle

variable {Λ : Type} [CommRing Λ] {X Y G S : SmallScheme₂}

theorem isCartesianOfDegree_of_push_open (j : G ⟶ S) [IsOpenImmersion j] {K : D Λ G} {L : D Λ S} {φ : DerivedArrowOver j 0 K L}
    (hK : Bdd K) (h : φ.IsPush) : φ.IsCartesianOfDegree := by
  have sq : IsPullback (𝟙 G) (𝟙 G) j j := IsKernelPair.id_of_mono j
  obtain ⟨φ', hb⟩ := exists_isBC sq φ (DerivedArrowOver.id K) (DerivedArrowOver.cartesianArrow j L) (DerivedArrowOver.id_isCartesianOfDegree K) (DerivedArrowOver.cart_isCartesianOfDegree j L)
  have h1 : φ'.IsPush := baseChangeAlong_etale j j φ' φ _ _ hb hK h
  have h2 : φ'.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ').1 h1
  have h3 := h2.comp (DerivedArrowOver.cart_isCartesianOfDegree j L) (fg := 𝟙 G ≫ j) (k := 0) hb.sq.w.symm (by omega)
  rw [hb.w] at h3
  have key : ∀ (e : G ⟶ S) (he : 𝟙 G ≫ j = e), ((DerivedArrowOver.id K).comp φ e 0 he).IsCartesianOfDegree → φ.IsCartesianOfDegree := by
    intro e he hc
    obtain rfl : j = e := by simpa using he
    simpa using hc
  exact key _ _ h3

theorem isZero_pull_cone (j : G ⟶ S) {L C : D Λ S} (φ : DerivedArrowOver j 0 (done Λ G) L) (T : Tri (done Λ S) L C)
    (hφ : φ.IsCartesianOfDegree) (ha : φ.comp T.a j 0 = DerivedArrowOver.u j) : IsZero ((derivedEtalePullback Λ j).obj C) := by
  obtain ⟨T₀, hA⟩ := T.exists_pull j (DerivedArrowOver.u j) φ (DerivedArrowOver.cartesianArrow j C) (DerivedArrowOver.cst_isCartesianOfDegree _) hφ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 : T₀.a.comp (DerivedArrowOver.u j) j 0 = DerivedArrowOver.u j := hA.a.trans ha
  have h3 : (T₀.a.comp (DerivedArrowOver.u j) j 0).IsCartesianOfDegree := by rw [h1]; exact DerivedArrowOver.cst_isCartesianOfDegree _
  exact T₀.isCartesianOfDegree_a_iff.1 (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h3 (DerivedArrowOver.cst_isCartesianOfDegree _))

theorem vanOn_of_pull (j : G ⟶ S) [IsOpenImmersion j] (C : D Λ S) (h : IsZero ((derivedEtalePullback Λ j).obj C)) :
    VanOn C (Set.range j) := by
  intro x hx
  have hr : Set.range x.x ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    obtain rfl : p = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
    exact hx
  have e := IsOpenImmersion.lift_fac j x.x hr
  exact ((derivedEtalePullback Λ _).map_isZero h).of_iso ((derivedPullbackCompIso Λ (IsOpenImmersion.lift j x.x hr) j x.x e).app C).symm

variable (Λ) in
def Gen {A : Type*} [AddCommGroup A] [Module Λ A] (a : A) : Prop := Function.Bijective fun r : Λ => r • a

theorem Gen.map {A B : Type*} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] (e : A →ₗ[Λ] B)
    (he : Function.Bijective e) {a : A} (h : Gen Λ a) : Gen Λ (e a) := by
  have : (fun r : Λ => r • e a) = e ∘ fun r => r • a := by ext r; simp
  unfold Gen; rw [this]; exact he.comp h

theorem gen_id (X : SmallScheme₂) [ConnectedSpace X] : Gen Λ (DerivedArrowOver.id (done Λ X) : EtaleHypercohomology (done Λ X) 0) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hx : ∀ x : X, lcEquiv X (ModuleCat.of Λ Λ) (DerivedArrowOver.id (done Λ X)) x = (1 : Λ) := fun x => lcEquiv_id x
  constructor
  · intro r s h
    have := congrArg (fun c : EtaleHypercohomology (done Λ X) 0 => lcEquiv X (ModuleCat.of Λ Λ) c x) h
    simpa [map_smul, hx] using this
  · intro c
    refine ⟨lcEquiv X (ModuleCat.of Λ Λ) c x, (lcEquiv X (ModuleCat.of Λ Λ)).injective ?_⟩
    ext y
    have := (lcEquiv X (ModuleCat.of Λ Λ) c).isLocallyConstant.apply_eq_of_preconnectedSpace x y
    simpa [map_smul, hx] using this

theorem u_act_id (f : X ⟶ Y) :
    (DerivedArrowOver.u f).act (DerivedArrowOver.id (done Λ Y) : EtaleHypercohomology (done Λ Y) 0) 0 = (DerivedArrowOver.id (done Λ X) : EtaleHypercohomology (done Λ X) 0) := by
  apply (lcEquiv X (ModuleCat.of Λ Λ)).injective
  ext x
  rw [lcEquiv_act, lcEquiv_id, lcEquiv_id]

theorem u_bij (f : X ⟶ Y) [ConnectedSpace X] [ConnectedSpace Y] :
    Function.Bijective fun c : EtaleHypercohomology (done Λ Y) 0 => (DerivedArrowOver.u f).act c 0 := by
  have h : (fun r : Λ => r • (DerivedArrowOver.id (done Λ X) : EtaleHypercohomology (done Λ X) 0)) =
      (fun c : EtaleHypercohomology (done Λ Y) 0 => (DerivedArrowOver.u f).act c 0) ∘ fun r : Λ => r • (DerivedArrowOver.id (done Λ Y) : EtaleHypercohomology (done Λ Y) 0) := by
    ext1 r
    simp only [Function.comp]
    rw [DerivedArrowOver.act_smul _ _ _ (by omega), u_act_id]
  have h1 : Gen Λ (DerivedArrowOver.id (done Λ X) : EtaleHypercohomology (done Λ X) 0) := gen_id X
  unfold Gen at h1
  rw [h] at h1
  exact (Function.Bijective.of_comp_iff _ (gen_id Y)).1 h1

theorem subsingleton_cohomology_of_neg (X : SmallScheme₂) (m : ℤ) (hm : m < 0) : Subsingleton (EtaleHypercohomology (done Λ X) m) :=
  ⟨fun a b => (DerivedArrowOver.eq_zero_of_le a 0 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le b 0 0 (by omega)).symm⟩

theorem cone_cohomology_concentrated_degree_one {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (h1 : ∀ m, m ≠ 0 → Subsingleton (EtaleHypercohomology K₁ m))
    (h2 : ∀ m, m ≠ 0 → m ≠ 1 → Subsingleton (EtaleHypercohomology K₂ m))
    (h0 : Function.Bijective fun c : EtaleHypercohomology K₁ 0 => T.a.comp c (𝟙 X) 0) :
    (∀ m, m ≠ 1 → Subsingleton (EtaleHypercohomology K₃ m)) ∧ Function.Bijective fun y : EtaleHypercohomology K₂ 1 => T.b.comp y (𝟙 X) 1 := by
  have exact_aL_bL := fun m => Tri.exact_aL_bL T (𝟙 X) (done Λ X) m
  have exBC := fun m k hk => Tri.exact_bL_cL T (𝟙 X) (done Λ X) m k hk
  have exact_connecting_first := fun m k hk => Tri.exact_connecting_first T (𝟙 X) (done Λ X) m k hk
  refine ⟨fun m hm => ?_, ?_, ?_⟩
  · have key : ∀ x : EtaleHypercohomology K₃ m, x = 0 := by
      intro x
      have hc : ∀ (k : ℤ) (hk : 1 + m = k), Tri.cL T (𝟙 X) (done Λ X) m k hk x = 0 := by
        intro k hk
        rcases eq_or_ne k 0 with rfl | h
        · have e1 := (exact_connecting_first m 0 hk).apply_apply_eq_zero x
          refine h0.1 (e1.trans ?_)
          exact (map_zero (Tri.aL T (𝟙 X) (done Λ X) 0)).symm
        · exact (h1 k h).elim _ _
      obtain ⟨y, rfl⟩ := (exBC m _ rfl x).1 (hc _ rfl)
      rcases eq_or_ne m 0 with rfl | h
      · obtain ⟨w, rfl⟩ := h0.2 y
        exact (exact_aL_bL 0).apply_apply_eq_zero w
      · rw [(h2 m h hm).elim y 0, map_zero]
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  · show Function.Injective (Tri.bL T (𝟙 X) (done Λ X) 1)
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨w, rfl⟩ := (exact_aL_bL 1 y).1 hy
    rw [(h1 1 (by omega)).elim w 0, map_zero]
  · intro x
    exact (exBC 1 2 (by omega) x).1 ((h1 2 (by omega)).elim _ _)

theorem isCartesianOfDegree_of_generator {κ : Type} [Field κ] [IsAlgClosed κ] {M : D Λ (Sp κ)} (e : EtaleHypercohomology M 1) (hg : Gen Λ e)
    (hM : ∀ m, m ≠ 1 → Subsingleton (EtaleHypercohomology M m)) : DerivedArrowOver.IsCartesianOfDegree e := by
  rw [DerivedArrowOver.isCartesianOfDegree_iff_acyc]
  intro n k h
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : k = 1 := by omega
    have hh : (fun r : Λ => r • e) = (fun c : EtaleHypercohomology (done Λ (Sp κ)) 0 => e.act c 1) ∘
        fun r : Λ => r • (DerivedArrowOver.id (done Λ (Sp κ)) : EtaleHypercohomology (done Λ (Sp κ)) 0) := by
      ext1 r
      simp only [Function.comp]
      rw [DerivedArrowOver.act_smul _ _ _ (by omega), DerivedArrowOver.act_id_map e _ (by omega), DerivedArrowOver.comp_id]
    unfold Gen at hg
    rw [hh] at hg
    exact (Function.Bijective.of_comp_iff _ (gen_id _)).1 hg
  · have s1 := hM k (by omega)
    have s2 : Subsingleton (EtaleHypercohomology (done Λ (Sp κ)) n) := by
      rcases lt_or_gt_of_ne hn with h' | h'
      · exact subsingleton_cohomology_of_neg _ _ h'
      · exact ⟨fun a b => (sheaf_cohomology_pos_eq_zero_strictlyHenselian (B := κ) _ n h' a).trans (sheaf_cohomology_pos_eq_zero_strictlyHenselian (B := κ) _ n h' b).symm⟩
    exact ⟨fun a b _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.AffineLineGysinTriangle
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.AffineLineGysinTriangle

section geo
variable (κ : Type) [Field κ]

abbrev tt : Γ(A1 κ, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial κ))).inv Polynomial.X

instance isOpenImmersion_affineLineOpenOverField : IsOpenImmersion (jG κ) := IsOpenImmersion.of_isLocalization Polynomial.X

theorem ev_surj : Function.Surjective (Polynomial.evalRingHom (0 : κ)) :=
  fun c => ⟨Polynomial.C c, by simp⟩

instance z0_closed : IsClosedImmersion (z0 κ) := IsClosedImmersion.spec_of_surjective _ (ev_surj κ)

theorem range_j : Set.range (jG κ) = (A1 κ).basicOpen (tt κ) := by
  have e1 := PrimeSpectrum.localization_away_comap_range (Localization.Away (Polynomial.X : Polynomial κ))
    (Polynomial.X : Polynomial κ)
  rw [basicOpen_eq_of_affine]
  exact e1

theorem compl_range_z : (Set.range (z0 κ))ᶜ = Set.range (jG κ) := by
  have e1 := PrimeSpectrum.localization_away_comap_range (Localization.Away (Polynomial.X : Polynomial κ))
    (Polynomial.X : Polynomial κ)
  have e2 := range_comap_of_surjective _ _ (ev_surj κ)
  rw [Polynomial.ker_evalRingHom, map_zero, sub_zero, PrimeSpectrum.zeroLocus_span] at e2
  refine (congrArg compl e2).trans (.trans ?_ e1.symm)
  exact (PrimeSpectrum.basicOpen_eq_zeroLocus_compl _).symm

theorem unit_t : IsUnit (fn (jG κ) (tt κ)) := by
  have e : fn (jG κ) (tt κ) = (Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : Polynomial κ)))).inv
      (algebraMap _ _ (Polynomial.X : Polynomial κ)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap (Polynomial κ) (Localization.Away (Polynomial.X : Polynomial κ))))) _).symm
  rw [e]
  exact (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial κ)).map
    (Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : Polynomial κ)))).inv.hom

theorem exists_prim [IsAlgClosed κ] (n : ℕ) (hn : (n : κ) ≠ 0) : ∃ ζ : κ, Prim n ζ := by
  have : NeZero (n : κ) := ⟨hn⟩
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ n
  refine ⟨ζ, hζ.pow_eq_one, fun i hi hin => ?_⟩
  exact (sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt hi.ne' hin)).isUnit

theorem conn_G : ConnectedSpace (MultiplicativeGroupScheme κ) := h1b_conn (isA1_spec κ) (jG κ) (range_j κ)

instance conn_A : ConnectedSpace (A1 κ) := inferInstance

instance conn_P : ConnectedSpace (Sp κ) := inferInstance
end geo

section coh
variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)
include hΛ hl

theorem hS_van (m : ℤ) (hm : m ≠ 0) : Subsingleton (EtaleHypercohomology (done Λ (A1 κ)) m) := by
  rcases lt_or_gt_of_ne hm with h | h
  · exact subsingleton_cohomology_of_neg _ _ h
  · exact subsingleton_cohomology_const_affineLine hl (isA1_spec κ) (ModuleCat.of Λ Λ) m h

theorem hG_van (m : ℤ) (h0 : m ≠ 0) (h1 : m ≠ 1) : Subsingleton (EtaleHypercohomology (done Λ (MultiplicativeGroupScheme κ)) m) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · exact subsingleton_cohomology_of_neg _ _ h
  · exact subsingleton_cohomology_const_Gm hl (isA1_spec κ) (ModuleCat.of Λ Λ) (jG κ) (range_j κ) m (by omega)

theorem gen_H1 : ∃ e : EtaleHypercohomology (done Λ (MultiplicativeGroupScheme κ)) 1, Gen Λ e := by
  have hn : ((l ^ k : ℕ) : κ) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hl
  obtain ⟨ζ₀, h⟩ := exists_prim κ (l ^ k) hn
  have hζ := h.map ((Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : Polynomial κ)))).inv.hom.comp
    (algebraMap κ (Localization.Away (Polynomial.X : Polynomial κ))))
  have hb := bijective_kap_act_const_Gm hl (isA1_spec κ) (ModuleCat.of Λ Λ) (jG κ) (range_j κ) hζ (unit_t κ)
  have := conn_G κ
  exact ⟨_, Gen.map ((kap (l ^ k) hζ (unit_t κ) _).actLinearMap 0 1) hb (gen_id _)⟩
end coh

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.AffineLineGysinTriangle
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

open AffineLineGysinTriangle in
theorem affineLineGysin_holds : AffineLineGysin := by
  intro Λ _ l k _ κ _ _ hl
  have hG := conn_G κ
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push (jG κ) (done Λ (MultiplicativeGroupScheme κ)) 0
  obtain ⟨a, ha⟩ := (hφ 0 0 (by omega) (done Λ (A1 κ))).2 (DerivedArrowOver.u (jG κ))
  obtain ⟨C, T, rfl⟩ := Tri.exists_cone a
  replace ha : φ.comp T.a (jG κ) 0 = DerivedArrowOver.u (jG κ) := ha
  have hφc : φ.IsCartesianOfDegree := isCartesianOfDegree_of_push_open (jG κ) (bounded_single₂ _) hφ
  have hz := isZero_pull_cone (jG κ) φ T hφc ha
  have hv : VanOn C (Set.range (z0 κ))ᶜ := by
    rw [compl_range_z]; exact vanOn_of_pull _ C hz
  have hp₀ : (DerivedArrowOver.cartesianArrow (z0 κ) C).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree _ _).isPush_closed hv
  have hact : ∀ c : EtaleHypercohomology (done Λ (A1 κ)) 0, φ.act (T.a.comp c (𝟙 _) 0) 0 = (DerivedArrowOver.u (jG κ)).act c 0 := by
    intro c
    have h1 := DerivedArrowOver.act_act φ T.a c (Category.comp_id (jG κ)) (a := 0) (b := 0) (d := 0)
      (by omega) (by omega) (by omega)
    rw [ha, DerivedArrowOver.act_id_map _ _ (by omega)] at h1
    exact h1
  have h0 : Function.Bijective fun c : EtaleHypercohomology (done Λ (A1 κ)) 0 => T.a.comp c (𝟙 _) 0 := by
    have hb := u_bij (Λ := Λ) (jG κ)
    have e : (fun c : EtaleHypercohomology (done Λ (A1 κ)) 0 => (DerivedArrowOver.u (jG κ)).act c 0) =
        (fun y : EtaleHypercohomology L 0 => φ.act y 0) ∘ fun c : EtaleHypercohomology (done Λ (A1 κ)) 0 => T.a.comp c (𝟙 _) 0 := by
      ext1 c; exact (hact c).symm
    rw [e] at hb
    exact (Function.Bijective.of_comp_iff' (hφ.acyc 0 0 (by omega)) _).1 hb
  have hL : ∀ m, m ≠ 0 → m ≠ 1 → Subsingleton (EtaleHypercohomology L m) := fun m h0 h1 =>
    have := hG_van (Λ := Λ) hl m h0 h1
    (hφ.acyc m m (by omega)).1.subsingleton
  obtain ⟨hC, hb⟩ := cone_cohomology_concentrated_degree_one T (hS_van hl) hL h0
  obtain ⟨e₀, g0⟩ := gen_H1 (Λ := Λ) hl
  have hbL : Function.Bijective (T.b.actLinearMap 1 1) := by
    have : ⇑(T.b.actLinearMap 1 1) = fun y : EtaleHypercohomology L 1 => T.b.comp y (𝟙 _) 1 := by
      ext1 y; exact DerivedArrowOver.act_id_map _ _ (by omega)
    rw [this]; exact hb
  let eφ := LinearEquiv.ofBijective (φ.actLinearMap 1 1) (hφ.acyc 1 1 (by omega))
  have g2 := g0.map eφ.symm.toLinearMap eφ.symm.bijective
  have g3 := g2.map (T.b.actLinearMap 1 1) hbL
  have g4 := g3.map ((DerivedArrowOver.cartesianArrow (z0 κ) C).actLinearMap 1 1) (hp₀.acyc 1 1 (by omega))
  have hM : ∀ m, m ≠ 1 → Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (z0 κ)).obj C) m) := fun m hm =>
    have := hC m hm
    (hp₀.acyc m m (by omega)).2.subsingleton
  have he := isCartesianOfDegree_of_generator _ g4 hM
  obtain ⟨d, hd, -, -⟩ := DerivedArrowOver.IsCartesianOfDegree.exists_inv he (-1) (by omega)
  have hψ := hd.comp (DerivedArrowOver.cart_isCartesianOfDegree (z0 κ) C) (fg := z0 κ) (k := -1) (by simp) (by omega)
  exact ⟨L, C, φ, T, _, hφ, ha, hψ.isPush_closed hv, hψ⟩

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricFibrationCoordinates

variable {κ : Type} [Field κ]

def yq (n : ℕ) (c : κ) (i : Fin (2 * n)) : affineQuadricFamilyRing κ n c := Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem sum_sq_yq_eq_algebraMap (n : ℕ) (c : κ) : ∑ i, yq n c i ^ 2 = algebraMap κ (affineQuadricFamilyRing κ n c) c := by
  have h : Ideal.Quotient.mk (Ideal.span {∑ i, (MvPolynomial.X i : MvPolynomial (Fin (2 * n)) κ) ^ 2 - MvPolynomial.C c})
      (∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_sub, sub_eq_zero, map_sum] at h
  simp only [map_pow] at h
  exact h

section lift
variable {R : Type} [CommRing R] [Algebra κ R] {n : ℕ} {c : κ}

def qL (y : Fin (2 * n) → R) (h : ∑ i, y i ^ 2 = algebraMap κ R c) : affineQuadricFamilyRing κ n c →ₐ[κ] R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval y) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [map_mul, map_sub, map_sum, h, MvPolynomial.aeval_C])

theorem qL_apply_yq (y : Fin (2 * n) → R) (h : ∑ i, y i ^ 2 = algebraMap κ R c) (i : Fin (2 * n)) :
    qL y h (yq n c i) = y i := by
  exact MvPolynomial.aeval_X y i

end lift

theorem q_ext {R : Type} [Semiring R] [Algebra κ R] {n : ℕ} {c : κ} {f g : affineQuadricFamilyRing κ n c →ₐ[κ] R}
    (h : ∀ i, f (yq n c i) = g (yq n c i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

section idx
variable (m : ℕ)
def i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
def i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
variable {m}
def sh (j : Fin (2 * m)) : Fin (2 * (m + 1)) := ⟨j.1 + 2, by omega⟩

theorem sum_split {M : Type*} [AddCommMonoid M] (f : Fin (2 * (m + 1)) → M) :
    ∑ i, f i = f (i0 m) + f (i1 m) + ∑ j : Fin (2 * m), f (sh j) := by
  show ∑ i : Fin (2 * m + 1 + 1), f i = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact (add_assoc _ _ _).symm

theorem idx_cases (i : Fin (2 * (m + 1))) : i = i0 m ∨ i = i1 m ∨ ∃ j : Fin (2 * m), i = sh j := by
  obtain ⟨i, hi⟩ := i
  rcases i with _ | _ | i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨⟨i, by omega⟩, rfl⟩)

def yv {R : Type} (a b : R) (w : Fin (2 * m) → R) (i : Fin (2 * (m + 1))) : R :=
  if h0 : i.1 = 0 then a else if h1 : i.1 = 1 then b else w ⟨i.1 - 2, by have := i.2; omega⟩

variable {R : Type} (a b : R) (w : Fin (2 * m) → R)
theorem yv_apply_i0 : yv a b w (i0 m) = a := by simp [yv, i0]
theorem yv_apply_i1 : yv a b w (i1 m) = b := by
  unfold yv
  split_ifs with h0 h1
  · exact absurd h0 (by show (1 : ℕ) ≠ 0; omega)
  · rfl
  · exact absurd rfl h1
theorem yv_apply_sh (j : Fin (2 * m)) : yv a b w (sh j) = w j := by simp [yv, sh]
end idx

section lift2
variable {R : Type} [CommRing R] [Algebra κ R] {m : ℕ} {c : κ}

def quadricRingLift (a b : R) (w : Fin (2 * m) → R) (h : a ^ 2 + b ^ 2 + ∑ j, w j ^ 2 = algebraMap κ R c) : affineQuadricFamilyRing κ (m + 1) c →ₐ[κ] R :=
  qL (yv a b w) (by
    rw [sum_split, yv_apply_i0, yv_apply_i1]
    simp only [yv_apply_sh]
    exact h)

variable (a b : R) (w : Fin (2 * m) → R) (h : a ^ 2 + b ^ 2 + ∑ j, w j ^ 2 = algebraMap κ R c)
theorem qM_yq_i0 : quadricRingLift a b w h (yq (m + 1) c (i0 m)) = a := by rw [quadricRingLift, qL_apply_yq, yv_apply_i0]
theorem qM_yq_i1 : quadricRingLift a b w h (yq (m + 1) c (i1 m)) = b := by rw [quadricRingLift, qL_apply_yq, yv_apply_i1]
theorem qM_yq_shift (j : Fin (2 * m)) : quadricRingLift a b w h (yq (m + 1) c (sh j)) = w j := by rw [quadricRingLift, qL_apply_yq, yv_apply_sh]

theorem q_ext' {R : Type} [Semiring R] [Algebra κ R] {f g : affineQuadricFamilyRing κ (m + 1) c →ₐ[κ] R} (h0 : f (yq _ c (i0 m)) = g (yq _ c (i0 m)))
    (h1 : f (yq _ c (i1 m)) = g (yq _ c (i1 m))) (hs : ∀ j, f (yq _ c (sh j)) = g (yq _ c (sh j))) : f = g :=
  q_ext fun i => by
    rcases idx_cases i with rfl | rfl | ⟨j, rfl⟩
    · exact h0
    · exact h1
    · exact hs j
end lift2

theorem rel (m : ℕ) (c : κ) : yq (m + 1) c (i0 m) ^ 2 + yq (m + 1) c (i1 m) ^ 2 + ∑ j, yq (m + 1) c (sh j) ^ 2 =
    algebraMap κ _ c := by
  rw [← sum_sq_yq_eq_algebraMap, sum_split (fun i => yq (m + 1) c i ^ 2)]

theorem u_eq (m : ℕ) (c ι : κ) :
    uφ κ m c ι Polynomial.X = yq (m + 1) c (i0 m) + algebraMap κ _ ι * yq (m + 1) c (i1 m) := by
  show Polynomial.eval₂ _ _ _ = _
  rw [Polynomial.eval₂_X]
  rfl

section zero
variable (m : ℕ) (c ι : κ)

abbrev B0 : Type := affineQuadricFamilyRing κ (m + 1) c ⧸ Ideal.span {uφ κ m c ι Polynomial.X}

abbrev aB : κ →+* B0 m c ι := @algebraMap κ (B0 m c ι) _ (Ideal.Quotient.semiring _) (Ideal.instAlgebraQuotient κ _)

abbrev yb (i : Fin (2 * (m + 1))) : B0 m c ι := Ideal.Quotient.mk _ (yq (m + 1) c i)

theorem yb_i0_add_mul_yb_i1_eq_zero : yb m c ι (i0 m) + aB m c ι ι * yb m c ι (i1 m) = 0 := by
  have h : Ideal.Quotient.mk (Ideal.span {uφ κ m c ι Polynomial.X}) (uφ κ m c ι Polynomial.X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have e : yb m c ι (i0 m) + aB m c ι ι * yb m c ι (i1 m) =
      Ideal.Quotient.mk (Ideal.span {uφ κ m c ι Polynomial.X})
        (yq (m + 1) c (i0 m) + algebraMap κ _ ι * yq (m + 1) c (i1 m)) := by
    rw [map_add, map_mul]
    rfl
  rw [e, ← u_eq]
  exact h

variable (hι : ι * ι = -1)
include hι

def F0 : affineQuadricFamilyRing κ (m + 1) c →ₐ[κ] Polynomial (affineQuadricFamilyRing κ m c) :=
  quadricRingLift (-(algebraMap κ _ ι * Polynomial.X)) Polynomial.X (fun j => Polynomial.C (yq m c j)) (by
    have e : algebraMap κ (Polynomial (affineQuadricFamilyRing κ m c)) ι * algebraMap κ _ ι = -1 := by
      rw [← map_mul, hι, map_neg, map_one]
    have e2 : ∑ j, (Polynomial.C (yq m c j)) ^ 2 = algebraMap κ (Polynomial (affineQuadricFamilyRing κ m c)) c := by
      simp only [← map_pow, ← map_sum, sum_sq_yq_eq_algebraMap]
      rw [Polynomial.algebraMap_apply]
    rw [e2]
    linear_combination (Polynomial.X ^ 2) * e)

theorem F0_u (x) (hx : x ∈ Ideal.span {uφ κ m c ι Polynomial.X}) : F0 m c ι hι x = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul, u_eq, map_add, map_mul, AlgHom.commutes, F0, qM_yq_i0, qM_yq_i1]
  ring

def F0b : B0 m c ι →ₐ[κ] Polynomial (affineQuadricFamilyRing κ m c) := Ideal.Quotient.liftₐ _ (F0 m c ι hι) (F0_u m c ι hι)

theorem sum_yb_sh : ∑ j, yb m c ι (sh (m := m) j) ^ 2 = aB m c ι c := by
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {uφ κ m c ι Polynomial.X})) (rel m c)
  simp only [map_add, map_pow, map_sum] at h
  have h' : Ideal.Quotient.mk (Ideal.span {uφ κ m c ι Polynomial.X}) (algebraMap κ _ c) = aB m c ι c := rfl
  rw [h'] at h
  have e : aB m c ι ι * aB m c ι ι = -1 := by
    rw [← map_mul, hι, map_neg, map_one]
  have u := yb_i0_add_mul_yb_i1_eq_zero m c ι
  rw [← h]
  linear_combination (-(yb m c ι (i0 m) - aB m c ι ι * yb m c ι (i1 m))) * u - (yb m c ι (i1 m)) ^ 2 * e

def G0q : affineQuadricFamilyRing κ m c →ₐ[κ] B0 m c ι := qL (fun j => yb m c ι (sh j)) (sum_yb_sh m c ι hι)

def G0 : Polynomial (affineQuadricFamilyRing κ m c) →ₐ[κ] B0 m c ι :=
  Polynomial.eval₂AlgHom (G0q m c ι hι) (yb m c ι (i1 m)) fun x => by
    show _ * _ = _ * _
    exact mul_comm (G0q m c ι hι x) (yb m c ι (i1 m))

theorem G0_X : G0 m c ι hι Polynomial.X = yb m c ι (i1 m) := Polynomial.eval₂_X _ _
theorem G0_C (x) : G0 m c ι hι (Polynomial.C x) = G0q m c ι hι x := Polynomial.eval₂_C _ _
theorem F0b_yb_eq_F0_yq (i) : F0b m c ι hι (yb m c ι i) = F0 m c ι hι (yq (m + 1) c i) := rfl

theorem zeroLocus_inv_comp_hom : (G0 m c ι hι).comp (F0b m c ι hι) = AlgHom.id κ _ := by
  refine Ideal.Quotient.algHom_ext _ (q_ext' ?_ ?_ fun j => ?_)
  · show G0 m c ι hι (F0b m c ι hι (yb m c ι (i0 m))) = yb m c ι (i0 m)
    rw [F0b_yb_eq_F0_yq, F0, qM_yq_i0, map_neg, map_mul, AlgHom.commutes, G0_X]
    linear_combination -(yb_i0_add_mul_yb_i1_eq_zero m c ι)
  · show G0 m c ι hι (F0b m c ι hι (yb m c ι (i1 m))) = yb m c ι (i1 m)
    rw [F0b_yb_eq_F0_yq, F0, qM_yq_i1, G0_X]
  · show G0 m c ι hι (F0b m c ι hι (yb m c ι (sh j))) = yb m c ι (sh j)
    rw [F0b_yb_eq_F0_yq, F0, qM_yq_shift, G0_C, G0q, qL_apply_yq]

theorem zeroLocus_hom_comp_inv : (F0b m c ι hι).comp (G0 m c ι hι) = AlgHom.id κ _ := by
  refine Polynomial.algHom_ext' (q_ext fun j => ?_) ?_
  · show F0b m c ι hι (G0 m c ι hι (Polynomial.C (yq m c j))) = Polynomial.C (yq m c j)
    rw [G0_C, G0q, qL_apply_yq, F0b_yb_eq_F0_yq, F0, qM_yq_shift]
  · show F0b m c ι hι (G0 m c ι hι Polynomial.X) = Polynomial.X
    rw [G0_X, F0b_yb_eq_F0_yq, F0, qM_yq_i1]

def E0 : Polynomial (affineQuadricFamilyRing κ m c) ≃+* B0 m c ι :=
  (AlgEquiv.ofAlgHom (G0 m c ι hι) (F0b m c ι hι) (zeroLocus_inv_comp_hom m c ι hι) (zeroLocus_hom_comp_inv m c ι hι)).toRingEquiv

end zero
end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricFibrationCoordinates
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricFibrationCoordinates

section ids
variable {R : Type} [CommRing R] (T g S c h i y0 y1 : R)

theorem quadric_parametrisation_sum_sq_eq (hi : i * i = -1) (h2 : 2 * h = 1) (hg : g * T = 1) :
    (h * (T + (c - S) * g)) ^ 2 + (-(i * h) * (T - (c - S) * g)) ^ 2 + S = c := by
  linear_combination (h ^ 2 * (T - (c - S) * g) ^ 2) * hi + ((2 * h + 1) * T * ((c - S) * g)) * h2 + (c - S) * hg

theorem quadric_parametrisation_add_mul_eq (hi : i * i = -1) (h2 : 2 * h = 1) :
    h * (T + (c - S) * g) + i * (-(i * h) * (T - (c - S) * g)) = T := by
  linear_combination (-(h * (T - (c - S) * g))) * hi + T * h2

theorem idA (hi : i * i = -1) (h2 : 2 * h = 1) (hR : y0 ^ 2 + y1 ^ 2 + S = c) (hg : g * (y0 + i * y1) = 1) :
    h * ((y0 + i * y1) + (c - S) * g) = y0 := by
  linear_combination (-(h * g)) * hR + (h * g * y1 ^ 2) * hi + (h * (y0 - i * y1)) * hg + y0 * h2

theorem idB (hi : i * i = -1) (h2 : 2 * h = 1) (hR : y0 ^ 2 + y1 ^ 2 + S = c) (hg : g * (y0 + i * y1) = 1) :
    -(i * h) * ((y0 + i * y1) - (c - S) * g) = y1 := by
  linear_combination (-(i * h * g)) * hR + (i * h * g * y1 ^ 2 - 2 * h * y1) * hi + (i * h * (y0 - i * y1)) * hg + y1 * h2
end ids

section open_
variable {κ : Type} [Field κ] (m : ℕ) (c ι : κ)

abbrev LaurentAwayRing (κ : Type) [Field κ] : Type := Localization.Away (Polynomial.X : Polynomial κ)
abbrev Pt (κ : Type) [Field κ] (m : ℕ) : Type := MvPolynomial (Fin (2 * m)) (LaurentAwayRing κ)
abbrev QuadricLocalization : Type := Localization.Away (uφ κ m c ι Polynomial.X)

def tT : Pt κ m := MvPolynomial.C (algebraMap (Polynomial κ) (LaurentAwayRing κ) Polynomial.X)
def tI : Pt κ m := MvPolynomial.C (IsLocalization.Away.invSelf (Polynomial.X : Polynomial κ))

theorem laurent_inverse_mul : tI (κ := κ) m * tT m = 1 := by
  rw [tI, tT, ← map_mul, mul_comm (IsLocalization.Away.invSelf (Polynomial.X : Polynomial κ) : LaurentAwayRing κ),
    IsLocalization.Away.mul_invSelf, map_one]

def sS : Pt κ m := ∑ j, MvPolynomial.X j ^ 2

def aP : Pt κ m :=
  algebraMap κ _ (2⁻¹ : κ) * (tT m + (algebraMap κ _ c - sS m) * tI m)
def bP : Pt κ m :=
  -(algebraMap κ _ ι * algebraMap κ _ (2⁻¹ : κ)) * (tT m - (algebraMap κ _ c - sS m) * tI m)

theorem two_h (R : Type) [CommRing R] [Algebra κ R] (h2 : (2 : κ) ≠ 0) : 2 * algebraMap κ R (2⁻¹ : κ) = 1 := by
  rw [← map_ofNat (algebraMap κ R) 2, ← map_mul, mul_inv_cancel₀ h2, map_one]

variable {ι} in
theorem iota_R (R : Type) [CommRing R] [Algebra κ R] (hι : ι * ι = -1) : algebraMap κ R ι * algebraMap κ R ι = -1 := by
  rw [← map_mul, hι, map_neg, map_one]

variable (hι : ι * ι = -1) (h2 : (2 : κ) ≠ 0)

def QuadricToLaurentPoly : affineQuadricFamilyRing κ (m + 1) c →ₐ[κ] Pt κ m :=
  quadricRingLift (aP m c) (bP m c ι) (fun j => MvPolynomial.X j) (by
    show aP m c ^ 2 + bP m c ι ^ 2 + sS m = _
    rw [aP, bP]
    exact quadric_parametrisation_sum_sq_eq (tT m) (tI m) (sS m) (algebraMap κ _ c) (algebraMap κ _ (2⁻¹ : κ)) (algebraMap κ _ ι)
      (iota_R _ hι) (two_h _ h2) (laurent_inverse_mul m))

theorem Fp_u : QuadricToLaurentPoly m c ι hι h2 (uφ κ m c ι Polynomial.X) = tT m := by
  rw [u_eq, map_add, map_mul, AlgHom.commutes, QuadricToLaurentPoly, qM_yq_i0, qM_yq_i1, aP, bP]
  exact quadric_parametrisation_add_mul_eq (tT m) (tI m) (sS m) _ _ _ (iota_R _ hι) (two_h _ h2)

include hι h2 in
def QuadricLocalizationToLaurentPoly : QuadricLocalization m c ι →+* Pt κ m :=
  IsLocalization.Away.lift (uφ κ m c ι Polynomial.X) (g := (QuadricToLaurentPoly m c ι hι h2).toRingHom) (by
    show IsUnit (QuadricToLaurentPoly m c ι hι h2 (uφ κ m c ι Polynomial.X))
    rw [Fp_u]
    exact isUnit_iff_exists_inv.2 ⟨tI m, (mul_comm _ _).trans (laurent_inverse_mul m)⟩)

theorem Fb_algebraMap (x : affineQuadricFamilyRing κ (m + 1) c) : QuadricLocalizationToLaurentPoly m c ι hι h2 (algebraMap _ _ x) = QuadricToLaurentPoly m c ι hι h2 x :=
  IsLocalization.Away.lift_eq _ _ x

abbrev uU : QuadricLocalization m c ι := algebraMap _ _ (uφ κ m c ι Polynomial.X)
abbrev yU (i : Fin (2 * (m + 1))) : QuadricLocalization m c ι := algebraMap _ _ (yq (m + 1) c i)

theorem uU_eq_yU_add_mul_yU : uU m c ι = yU m c ι (i0 m) + algebraMap κ _ ι * yU m c ι (i1 m) := by
  have h := congrArg (algebraMap (affineQuadricFamilyRing κ (m + 1) c) (QuadricLocalization m c ι)) (u_eq m c ι)
  rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply] at h
  exact h

theorem sum_sq_yU_eq_algebraMap : yU m c ι (i0 m) ^ 2 + yU m c ι (i1 m) ^ 2 + ∑ j, yU m c ι (sh j) ^ 2 = algebraMap κ _ c := by
  have h := congrArg (algebraMap (affineQuadricFamilyRing κ (m + 1) c) (QuadricLocalization m c ι)) (rel m c)
  simp only [map_add, map_pow, map_sum] at h
  rw [h, ← IsScalarTower.algebraMap_apply]

def LaurentToQuadricLocalization : LaurentAwayRing κ →+* QuadricLocalization m c ι :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial κ) (g := (Polynomial.aeval (uU m c ι)).toRingHom) (by
    show IsUnit (Polynomial.aeval (uU m c ι) Polynomial.X)
    rw [Polynomial.aeval_X]
    exact IsLocalization.Away.algebraMap_isUnit _)

theorem Gc_alg (p : Polynomial κ) : LaurentToQuadricLocalization m c ι (algebraMap _ _ p) = Polynomial.aeval (uU m c ι) p :=
  IsLocalization.Away.lift_eq _ _ p

def PolyToQuadricLocalization : Pt κ m →ₐ[κ] QuadricLocalization m c ι :=
  { MvPolynomial.eval₂Hom (LaurentToQuadricLocalization m c ι) (fun j => yU m c ι (sh j)) with
    commutes' := fun x => by
      show MvPolynomial.eval₂Hom (LaurentToQuadricLocalization m c ι) (fun j => yU m c ι (sh j))
        (MvPolynomial.C (algebraMap (Polynomial κ) (LaurentAwayRing κ) (Polynomial.C x))) = _
      rw [MvPolynomial.eval₂Hom_C, Gc_alg, Polynomial.aeval_C] }

theorem Gk_apply_C (r : LaurentAwayRing κ) : PolyToQuadricLocalization m c ι (MvPolynomial.C r) = LaurentToQuadricLocalization m c ι r :=
  MvPolynomial.eval₂Hom_C _ _ r
theorem Gk_apply_X (j) : PolyToQuadricLocalization m c ι (MvPolynomial.X j) = yU m c ι (sh j) :=
  MvPolynomial.eval₂Hom_X' _ _ j
theorem Gk_tT_eq_uU : PolyToQuadricLocalization m c ι (tT m) = uU m c ι := by
  rw [tT, Gk_apply_C, Gc_alg, Polynomial.aeval_X]
theorem Gk_tI_mul_uU_eq_one : PolyToQuadricLocalization m c ι (tI m) * uU m c ι = 1 := by
  rw [← Gk_tT_eq_uU, ← map_mul, laurent_inverse_mul, map_one]
theorem Gk_sS_eq_sum_sq : PolyToQuadricLocalization m c ι (sS m) = ∑ j, yU m c ι (sh j) ^ 2 := by
  simp only [sS, map_sum, map_pow, Gk_apply_X]

theorem polyToQuadricLocalization_comp : (PolyToQuadricLocalization m c ι).comp (QuadricToLaurentPoly m c ι hι h2) = IsScalarTower.toAlgHom κ (affineQuadricFamilyRing κ (m + 1) c) (QuadricLocalization m c ι) := by
  have hg : PolyToQuadricLocalization m c ι (tI m) * (yU m c ι (i0 m) + algebraMap κ _ ι * yU m c ι (i1 m)) = 1 := by
    rw [← uU_eq_yU_add_mul_yU]
    exact Gk_tI_mul_uU_eq_one m c ι
  refine q_ext' ?_ ?_ fun j => ?_
  · rw [AlgHom.comp_apply, QuadricToLaurentPoly, qM_yq_i0, aP, map_mul, map_add, map_mul, map_sub, AlgHom.commutes, AlgHom.commutes,
      Gk_tT_eq_uU, Gk_sS_eq_sum_sq, uU_eq_yU_add_mul_yU]
    exact idA _ _ _ _ _ _ _ (iota_R _ hι) (two_h _ h2) (sum_sq_yU_eq_algebraMap m c ι) hg
  · rw [AlgHom.comp_apply, QuadricToLaurentPoly, qM_yq_i1, bP, map_mul, map_neg, map_mul, map_sub, map_mul, map_sub, AlgHom.commutes,
      AlgHom.commutes, AlgHom.commutes, Gk_tT_eq_uU, Gk_sS_eq_sum_sq, uU_eq_yU_add_mul_yU]
    exact idB _ _ _ _ _ _ _ (iota_R _ hι) (two_h _ h2) (sum_sq_yU_eq_algebraMap m c ι) hg
  · rw [AlgHom.comp_apply, QuadricToLaurentPoly, qM_yq_shift, Gk_apply_X]
    rfl

theorem comp_polyToQuadricLocalization : (QuadricLocalizationToLaurentPoly m c ι hι h2).comp (PolyToQuadricLocalization m c ι).toRingHom = RingHom.id _ := by
  have hk : ∀ x, QuadricLocalizationToLaurentPoly m c ι hι h2 (algebraMap κ _ x) = algebraMap κ (Pt κ m) x := fun x => by
    rw [IsScalarTower.algebraMap_apply κ (affineQuadricFamilyRing κ (m + 1) c) (QuadricLocalization m c ι), Fb_algebraMap, AlgHom.commutes]
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
  · have : ((QuadricLocalizationToLaurentPoly m c ι hι h2).comp (LaurentToQuadricLocalization m c ι)) = (MvPolynomial.C : LaurentAwayRing κ →+* Pt κ m) := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial κ)) ?_
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · show QuadricLocalizationToLaurentPoly m c ι hι h2 (LaurentToQuadricLocalization m c ι (algebraMap _ _ (Polynomial.C a))) = _
        rw [Gc_alg, Polynomial.aeval_C, hk]
        rfl
      · show QuadricLocalizationToLaurentPoly m c ι hι h2 (LaurentToQuadricLocalization m c ι (algebraMap _ _ Polynomial.X)) = _
        rw [Gc_alg, Polynomial.aeval_X, uU, Fb_algebraMap, Fp_u]
        rfl
    show QuadricLocalizationToLaurentPoly m c ι hι h2 (PolyToQuadricLocalization m c ι (MvPolynomial.C r)) = _
    rw [Gk_apply_C]
    exact congrArg (· r) (congrArg DFunLike.coe this)
  · show QuadricLocalizationToLaurentPoly m c ι hι h2 (PolyToQuadricLocalization m c ι (MvPolynomial.X j)) = _
    rw [Gk_apply_X, yU, Fb_algebraMap, QuadricToLaurentPoly, qM_yq_shift]
    rfl

theorem GFb : (PolyToQuadricLocalization m c ι).toRingHom.comp (QuadricLocalizationToLaurentPoly m c ι hι h2) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (uφ κ m c ι Polynomial.X)) (RingHom.ext fun x => ?_)
  show PolyToQuadricLocalization m c ι (QuadricLocalizationToLaurentPoly m c ι hι h2 (algebraMap _ _ x)) = _
  rw [Fb_algebraMap]
  exact congrArg (· x) (congrArg DFunLike.coe (polyToQuadricLocalization_comp m c ι hι h2))

def QuadricLocalizationEquiv : Pt κ m ≃+* QuadricLocalization m c ι :=
  RingEquiv.ofRingHom (PolyToQuadricLocalization m c ι).toRingHom (QuadricLocalizationToLaurentPoly m c ι hι h2) (GFb m c ι hι h2) (comp_polyToQuadricLocalization m c ι hι h2)

end open_
end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricFibrationCoordinates
end
end
section

open AlgebraicGeometry
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait
namespace QuadricFibrationSmoothness

theorem sum_id {C : Type} [CommRing C] {N : ℕ} (z : Fin N → C) (a b : Fin N) (J : C) :
    ∑ i, z i * (z i + (Pi.single a (-(J * z b)) : Fin N → C) i + (Pi.single b (J * z a) : Fin N → C) i)
      = ∑ i, z i ^ 2 := by
  have h : ∀ i, z i * (z i + (Pi.single a (-(J * z b)) : Fin N → C) i + (Pi.single b (J * z a) : Fin N → C) i)
      = z i ^ 2 + z i * (Pi.single a (-(J * z b)) : Fin N → C) i
        + z i * (Pi.single b (J * z a) : Fin N → C) i := fun i => by ring
  simp only [h, Finset.sum_add_distrib]
  simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem sum_sq {C : Type} [CommRing C] {N : ℕ} (z w : Fin N → C) (k : C) (hk : k * k = 0) :
    ∑ i, (z i + k * w i) ^ 2 = ∑ i, z i ^ 2 + 2 * k * ∑ i, z i * w i := by
  have h : ∀ i, (z i + k * w i) ^ 2 = z i ^ 2 + 2 * k * (z i * w i) := fun i => by
    linear_combination (w i ^ 2) * hk
  simp only [h, Finset.sum_add_distrib, Finset.mul_sum]

theorem lift_key (κ : Type) [Field κ] (h2 : (2 : κ) ≠ 0) (c : κ) (hc : c ≠ 0) (ι : κ) (hι : ι * ι = -1) (m : ℕ)
    {C : Type} [CommRing C] (ρ : κ →+* C) (I : Ideal C) (hI : I ^ 2 = ⊥) (t : C)
    (g : affineQuadricFamilyRing κ (m + 1) c →+* C ⧸ I)
    (hgC : ∀ a, g (Ideal.Quotient.mk _ (MvPolynomial.C a)) = Ideal.Quotient.mk I (ρ a))
    (hgu : g (uq κ m c ι) = Ideal.Quotient.mk I t) :
    ∃ φ : affineQuadricFamilyRing κ (m + 1) c →+* C, (∀ a, φ (Ideal.Quotient.mk _ (MvPolynomial.C a)) = ρ a) ∧
      φ (uq κ m c ι) = t ∧ (Ideal.Quotient.mk I).comp φ = g := by
  classical
  let a0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
  let a1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
  have hab : a1 ≠ a0 := by simp [a0, a1]
  let y : Fin (2 * (m + 1)) → affineQuadricFamilyRing κ (m + 1) c := fun i => Ideal.Quotient.mk _ (MvPolynomial.X i)
  have hw : ∀ i, ∃ w, Ideal.Quotient.mk I w = g (y i) := fun i => Ideal.Quotient.mk_surjective _
  choose w hw using hw
  let J : C := ρ ι
  have hJ : J * J = -1 := by simp only [J, ← map_mul, hι, map_neg, map_one]
  let z : Fin (2 * (m + 1)) → C := Function.update w a0 (t - J * w a1)
  have hz0 : z a0 = t - J * w a1 := by simp [z]
  have hz1 : z a1 = w a1 := by simp [z, hab]
  have hu : uq κ m c ι = y a0 + Ideal.Quotient.mk _ (MvPolynomial.C ι) * y a1 := by
    simp only [uq, y, a0, a1, map_add, map_mul]
  have hu' : Ideal.Quotient.mk I t = g (y a0) + Ideal.Quotient.mk I J * g (y a1) := by
    rw [← hgu, hu, map_add, map_mul, hgC]
  have hz : ∀ i, Ideal.Quotient.mk I (z i) = g (y i) := by
    intro i
    by_cases h : i = a0
    · subst h
      rw [hz0, map_sub, map_mul, hu', hw]; ring
    · simp only [z, Function.update_of_ne h, hw]
  let ε : C := ∑ i, z i ^ 2 - ρ c
  have hε : ε ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h0 : g (Ideal.Quotient.mk _ (∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C c)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
    simp only [map_sub, map_sum, map_pow, hgC] at h0
    simp only [ε, map_sub, map_sum, map_pow, hz]
    exact h0
  have hε2 : ε * ε = 0 := by
    have h := Ideal.mul_mem_mul hε hε
    rw [← pow_two, hI] at h
    simpa using h
  let d : C := ρ (2 * c)⁻¹
  have hd : d * (2 * ρ c) = 1 := by
    have h : (2 * c)⁻¹ * (2 * c) = 1 := inv_mul_cancel₀ (mul_ne_zero h2 hc)
    have h' := congrArg ρ h
    simpa only [map_mul, map_ofNat, map_one] using h'
  let k : C := -(ε * d)
  have hk : k * k = 0 := by
    simp only [k]; linear_combination (d * d) * hε2
  have hkI : k ∈ I := neg_mem (Ideal.mul_mem_right _ _ hε)
  let z' : Fin (2 * (m + 1)) → C := fun i =>
    z i + (Pi.single a0 (-(J * z a1)) : Fin (2 * (m + 1)) → C) i + (Pi.single a1 (J * z a0) : Fin (2 * (m + 1)) → C) i
  let W : Fin (2 * (m + 1)) → C := fun i => z i + k * z' i
  have hS : ∑ i, z i ^ 2 = ρ c + ε := by simp only [ε]; ring
  have hW : ∑ i, W i ^ 2 = ρ c := by
    simp only [W]
    rw [sum_sq z z' k hk]
    simp only [z']
    rw [sum_id z a0 a1 J, hS]
    simp only [k]
    linear_combination (-ε) * hd + (-2 * d) * hε2
  have hWt : W a0 + J * W a1 = t := by
    have e0 : z' a0 = z a0 - J * z a1 := by simp [z', hab.symm]; ring
    have e1 : z' a1 = z a1 + J * z a0 := by simp [z', hab]
    simp only [W, e0, e1, hz0, hz1]
    linear_combination (k * (t - J * w a1)) * hJ
  let φ0 : MvPolynomial (Fin (2 * (m + 1))) κ →+* C := MvPolynomial.eval₂Hom ρ W
  have hφ0 : φ0 (∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C c) = 0 := by
    simp only [φ0, map_sub, map_sum, map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_C, hW, sub_self]
  let φ : affineQuadricFamilyRing κ (m + 1) c →+* C := Ideal.Quotient.lift _ φ0 (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hφ0, mul_zero])
  have hφX : ∀ i, φ (y i) = W i := fun i => by
    simp only [φ, y, Ideal.Quotient.lift_mk, φ0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  have hφC : ∀ a, φ (Ideal.Quotient.mk _ (MvPolynomial.C a)) = ρ a := fun a => by
    simp only [φ, Ideal.Quotient.lift_mk, φ0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  refine ⟨φ, hφC, ?_, ?_⟩
  · rw [hu, map_add, map_mul, hφX, hφX, hφC]; exact hWt
  · apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply]
      rw [hφC, hgC]
    · intro i
      simp only [RingHom.comp_apply]
      change Ideal.Quotient.mk I (φ (y i)) = g (y i)
      rw [hφX, ← hz]
      simp only [W, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hkI, zero_mul, add_zero]

end QuadricFibrationSmoothness

theorem quadricCoordinateSmooth_holds : QuadricCoordinateSmooth := by
  intro κ _ _ h2 c hc ι hι m
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (uφ κ m c ι).Smooth
  let _ : Algebra (Polynomial κ) (affineQuadricFamilyRing κ (m + 1) c) := (uφ κ m c ι).toAlgebra
  have hmap : ∀ p, algebraMap (Polynomial κ) (affineQuadricFamilyRing κ (m + 1) c) p = uφ κ m c ι p := fun _ => rfl
  have hC : ∀ a : κ, uφ κ m c ι (Polynomial.C a) = Ideal.Quotient.mk _ (MvPolynomial.C a) := fun a => by
    simp only [uφ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  have hX : uφ κ m c ι Polynomial.X = uq κ m c ι := by
    simp only [uφ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have tower : IsScalarTower κ (Polynomial κ) (affineQuadricFamilyRing κ (m + 1) c) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext a
      simp only [RingHom.comp_apply, hmap, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hC]
      rfl)
  have fp0 : Algebra.FinitePresentation κ (affineQuadricFamilyRing κ (m + 1) c) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_singleton _))
  have fp : Algebra.FinitePresentation (Polynomial κ) (affineQuadricFamilyRing κ (m + 1) c) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation κ (Polynomial κ) (affineQuadricFamilyRing κ (m + 1) c)
  have fs : Algebra.FormallySmooth (Polynomial κ) (affineQuadricFamilyRing κ (m + 1) c) := by
    refine Algebra.FormallySmooth.of_comp_surjective ?_
    intro C _ _ I hI g
    let ρ : κ →+* C := (algebraMap (Polynomial κ) C).comp Polynomial.C
    obtain ⟨φ, h1, h2', h3⟩ := QuadricFibrationSmoothness.lift_key κ h2 c hc ι hι m ρ I hI (algebraMap (Polynomial κ) C Polynomial.X)
      g.toRingHom
      (fun a => by
        have := g.commutes (Polynomial.C a)
        rw [hmap, hC] at this
        exact this)
      (by
        have := g.commutes Polynomial.X
        rw [hmap, hX] at this
        exact this)
    have hφ : ∀ p, φ (algebraMap (Polynomial κ) (affineQuadricFamilyRing κ (m + 1) c) p) = algebraMap (Polynomial κ) C p := by
      have : φ.comp (algebraMap (Polynomial κ) (affineQuadricFamilyRing κ (m + 1) c)) = algebraMap (Polynomial κ) C := by
        apply Polynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, hmap, hC, h1, ρ]
        · simp only [RingHom.comp_apply, hmap, hX, h2']
      exact fun p => congrArg (fun f => f p) this
    refine ⟨{ φ with commutes' := hφ }, ?_⟩
    apply AlgHom.coe_ringHom_injective
    exact h3
  exact ⟨fs, fp⟩

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricFibrationCoordinates

variable (Λ : Type) [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ

theorem bij_iso {X Y : SmallScheme₂} (g : X ⟶ Y) [IsIso g] (n : ℤ) : Function.Bijective (puL Λ g n) :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree (f := g) _)).acyc n n (zero_add n)

theorem bij_ring {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (n : ℤ) :
    Function.Bijective (puL Λ (specMapOfRingHom₂ (e : A →+* B)) n) := by
  have : IsIso (specMapOfRingHom₂ (e : A →+* B)) := by
    show IsIso (Spec.map (e.toCommRingCatIso).hom)
    infer_instance
  exact bij_iso Λ _ n

theorem bij_A1 {R : Type} [CommRing R] (hl : IsUnit (l : R)) (n : ℤ) :
    Function.Bijective (puL Λ (specMapOfRingHom₂ (algebraMap R (Polynomial R))) n) :=
  ((isA1_spec R).isPush (inv_of_isUnit hl) (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)).acyc n n (zero_add n)

omit hΛ in
theorem sub_of_bij {M N : Type*} [AddCommGroup M] [AddCommGroup N] {f : M → N} (hf : Function.Bijective f)
    (h : Subsingleton M) : Subsingleton N :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := hf.2 a
    obtain ⟨b, rfl⟩ := hf.2 b
    rw [Subsingleton.elim a b]⟩

omit hΛ in
theorem cyc_of_bij {M N : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    (f : M →ₗ[Λ] N) (hf : Function.Bijective f) (h : ∃ a : M, Submodule.span Λ {a} = ⊤) :
    ∃ a : N, Submodule.span Λ {a} = ⊤ := by
  obtain ⟨a, ha⟩ := h
  exact ⟨f a, DworkFamily.DworkPicardLefschetz.Q.LocalCohomologyCyclic.cyc_of_surj f (LinearMap.range_eq_top.2 hf.2) ha⟩

theorem sub_mv {R : Type} [CommRing R] (hl : IsUnit (l : R)) (n : ℤ)
    (h : Subsingleton (EtaleHypercohomology (done Λ (Sp R)) n)) (d : ℕ) :
    Subsingleton (EtaleHypercohomology (done Λ (Sp (MvPolynomial (Fin d) R))) n) := by
  induction d with
  | zero => exact sub_of_bij (bij_ring Λ (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm n) h
  | succ d ih =>
    have hl' : IsUnit (l : MvPolynomial (Fin d) R) := by
      have := hl.map (algebraMap R (MvPolynomial (Fin d) R))
      rwa [map_natCast] at this
    exact sub_of_bij (bij_ring Λ (MvPolynomial.finSuccEquiv R d).toRingEquiv.symm n)
      (sub_of_bij (bij_A1 Λ hl' n) ih)

theorem h0_cyc (X : SmallScheme₂) [PreconnectedSpace X] [Nonempty X] :
    Submodule.span Λ {(DerivedArrowOver.id (done Λ X) : EtaleHypercohomology (done Λ X) 0)} = ⊤ := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  rw [eq_top_iff]
  intro c _
  refine Submodule.mem_span_singleton.2 ⟨lcEquiv X (.of Λ Λ) c x0, ?_⟩
  apply (lcEquiv X (.of Λ Λ)).injective
  ext y
  rw [map_smul, LocallyConstant.coe_smul, Pi.smul_apply, lcEquiv_id,
    LocallyConstant.apply_eq_of_preconnectedSpace (lcEquiv X (.of Λ Λ) c) y x0]
  simp

variable (κ : Type) [Field κ] [IsAlgClosed κ]

omit hΛ [IsAlgClosed κ] in
theorem range_jG_eq_basicOpen_X : Set.range (jG κ) = (A1 κ).basicOpen ((Scheme.ΓSpecIso (.of (Polynomial κ))).inv Polynomial.X) := by
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.localization_away_comap_range _ _

theorem gm_van (hl : (l : κ) ≠ 0) (n : ℤ) (hn : 2 ≤ n) : Subsingleton (EtaleHypercohomology (done Λ (MultiplicativeGroupScheme κ)) n) :=
  subsingleton_cohomology_const_Gm hl (isA1_spec κ) (.of Λ Λ) (jG κ) (range_jG_eq_basicOpen_X κ) n (by omega)

theorem gm_h1 (hl : (l : κ) ≠ 0) : ∃ a : EtaleHypercohomology (done Λ (MultiplicativeGroupScheme κ)) (1 : ℤ), Submodule.span Λ {a} = ⊤ := by
  have h := isA1_spec κ
  have hj := range_jG_eq_basicOpen_X κ
  obtain ⟨z, hz⟩ := exists_prim_pow_of_isAlgClosed (k := k) hl
  have := h1b_conn h (jG κ) hj
  have hne := h1b_nonempty h (jG κ) hj
  have hζ : Prim (l ^ k) ((Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : Polynomial κ)))).inv.hom
      (algebraMap κ _ z)) := hz.map (((Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : Polynomial κ)))).inv.hom).comp
        (algebraMap κ _))
  have hu : IsUnit (fn (jG κ) ((Scheme.ΓSpecIso (.of (Polynomial κ))).inv Polynomial.X)) := by
    rw [fn_specMap_g2]
    exact (IsLocalization.Away.algebraMap_isUnit _).map _
  have hb := bijective_kap_act_const_Gm hl h (.of Λ Λ) (jG κ) hj hζ hu
  exact ⟨_, DworkFamily.DworkPicardLefschetz.Q.LocalCohomologyCyclic.cyc_of_surj ((kap (l ^ k) hζ hu _).actLinearMap 0 1)
    (LinearMap.range_eq_top.2 hb.2) (h0_cyc Λ _)⟩

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricFibrationCoordinates
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

open QuadricFibrationCoordinates

namespace QuadricFibrationCoordinates
theorem isUnit_l {R : Type} [CommRing R] (κ : Type) [Field κ] [Algebra κ R] {l : ℕ} (hl : (l : κ) ≠ 0) :
    IsUnit (l : R) := by
  have := (IsUnit.mk0 _ hl).map (algebraMap κ R)
  rwa [map_natCast] at this

theorem cyc_poly (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] {R : Type} [CommRing R] (hl : IsUnit (l : R)) (n : ℤ)
    (h : ∃ a : EtaleHypercohomology (done Λ (Sp R)) n, Submodule.span Λ {a} = ⊤) :
    ∃ a : EtaleHypercohomology (done Λ (Sp (Polynomial R))) n, Submodule.span Λ {a} = ⊤ :=
  cyc_of_bij Λ (puL Λ (specMapOfRingHom₂ (algebraMap R (Polynomial R))) n) (bij_A1 Λ hl n) h

theorem u_unit {κ : Type} [Field κ] (c ι : κ) (hc : c ≠ 0) (hι : ι * ι = -1) : IsUnit (uφ κ 0 c ι Polynomial.X) := by
  have hR := rel 0 c
  have e : algebraMap κ (affineQuadricFamilyRing κ (0 + 1) c) ι * algebraMap κ _ ι = -1 := iota_R _ hι
  have he : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have hs : ∑ j : Fin (2 * 0), yq (0 + 1) c (sh j) ^ 2 = 0 := Fintype.sum_empty _
  have hu := (IsUnit.mk0 c hc).map (algebraMap κ (affineQuadricFamilyRing κ (0 + 1) c))
  have : algebraMap κ (affineQuadricFamilyRing κ (0 + 1) c) c = uφ κ 0 c ι Polynomial.X *
      (yq (0 + 1) c (i0 0) - algebraMap κ (affineQuadricFamilyRing κ (0 + 1) c) ι * yq (0 + 1) c (i1 0)) := by
    rw [u_eq]
    linear_combination -hR + hs + (yq (0 + 1) c (i1 0)) ^ 2 * e
  rw [this] at hu
  exact isUnit_of_mul_isUnit_left hu

end QuadricFibrationCoordinates

theorem quadricOpenPartVanishing_holds : QuadricOpenPartVanishing := by
  intro Λ _ l k _ κ _ _ hl h2 c hc ι hι m n hn
  exact sub_of_bij (bij_ring Λ (QuadricLocalizationEquiv m c ι hι h2) n)
    (sub_mv Λ (isUnit_l κ hl) n (gm_van Λ κ hl n hn) (2 * m))

theorem qu0 : QuadricZeroSetCyclic := by
  intro Λ _ l k _ κ _ _ hl h2 c hc ι hι m n h
  have hA : ∃ a : EtaleHypercohomology (done Λ (Sp (Polynomial (affineQuadricFamilyRing κ m c)))) n, Submodule.span Λ {a} = ⊤ :=
    cyc_poly Λ l k (isUnit_l κ hl) n h
  have b := bij_ring Λ (A := Polynomial (affineQuadricFamilyRing κ m c)) (B := B0 m c ι) (E0 m c ι hι) n
  exact cyc_of_bij Λ _ b hA

theorem conicFirstCohomologyCyclic_holds : ConicFirstCohomologyCyclic := by
  intro Λ _ l k _ κ _ _ hl h2 c hc
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : κ) (n := 2) (by norm_num)
  have hι' : ι * ι = -1 := by rw [← hι, sq]
  have hu := u_unit c ι hc hι'
  have he : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
  let e1 : LaurentAwayRing κ ≃+* Pt κ 0 := (MvPolynomial.isEmptyRingEquiv (LaurentAwayRing κ) (Fin (2 * 0))).symm
  let e2 : Pt κ 0 ≃+* QuadricLocalization 0 c ι := QuadricLocalizationEquiv 0 c ι hι' h2
  let e3 : QuadricLocalization 0 c ι ≃+* affineQuadricFamilyRing κ (0 + 1) c :=
    (IsLocalization.atUnits (affineQuadricFamilyRing κ (0 + 1) c) (Submonoid.powers (uφ κ 0 c ι Polynomial.X)) (S := QuadricLocalization 0 c ι)
      (Submonoid.powers_le.2 ((IsUnit.mem_submonoid_iff _).2 hu))).symm.toRingEquiv
  have b := bij_ring Λ ((e1.trans e2).trans e3) (1 : ℤ)
  exact cyc_of_bij Λ _ b (gm_h1 Λ κ hl)

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
section

namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

theorem gys : SmoothFunctionGysin := smoothFunctionGysin_of_affineLineGysin affineLineGysin_holds

theorem affineQuadricMiddleCyclic_holds : DworkFamily.DworkPicardLefschetz.Q.AffineQuadricMiddleCyclic := affineQuadricMiddleCyclic_of_purity gys quadricCoordinateSmooth_holds quadricOpenPartVanishing_holds qu0 conicFirstCohomologyCyclic_holds

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
