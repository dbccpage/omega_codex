import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Determinant
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.SelmerDeterminant
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.OfDivisibility
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Existence
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors

noncomputable section

namespace ArtinSoluble.R.HeckeFamilyGluing

open IsLocalRing Iwasawa Polynomial TensorProduct

theorem exists_cover {p : ℕ} {T G A : Type} (R : Type) [CommRing T] [IsLocalRing T] [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] [PComplete p T] [CommRing A] [CA.IsCNL A] [PComplete p A] [CommRing R] [Algebra A R]
    (f : Iwasawa T G →+* A) [IsLocalHom f] {E : Iwasawa T G} (hE : Iwasawa.IsPrimitive E) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra A R') (_ : Algebra (Iwasawa A G) R') (_ : IsScalarTower A (Iwasawa A G) R')
      (_ : R →ₐ[A] R') (π : R' →+* R), IsLeftRegular (algebraMap _ R' (mapCoeff G (f.comp (algebraMap T _)) E)) ∧
      ∀ x, π (algebraMap _ R' (mapCoeff G (f.comp (algebraMap T _)) x)) = algebraMap A R (f x) := by
  have hp := PComplete.mem_maximalIdeal p A
  have h1 (g : G) : f (of T g) - 1 ∈ maximalIdeal A := by
    rw [← f.map_one, ← map_sub]
    exact map_nonunit f _ (by rw [mem_maximalIdeal, mem_nonunits_iff, Iwasawa.isUnit_iff]; simp)
  let ev : Iwasawa A G →ₐ[A] A := ⟨Iwasawa.eval (.id A) (maximalIdeal A) ((Units.map f.toMonoidHom).comp (univChar T G))
    (.of_sub_one_mem hp h1), eval_algebraMap _ _ _ _⟩
  have h2 : f = ev.toRingHom.comp (mapCoeff G (f.comp (algebraMap T _))) :=
    Iwasawa.ringHom_ext' (maximalIdeal A) hp h1 (by simp) (by simp [ev])
  obtain ⟨q, hq⟩ := ((isPrimitive_mapCoeff (f.comp (algebraMap T _))).2 hE).exists_retraction
  refine ⟨Iwasawa A G ⊗[A] R, inferInstance, inferInstance, inferInstance, inferInstance, Algebra.TensorProduct.includeRight,
    (Algebra.TensorProduct.productMap ((Algebra.ofId A R).comp ev) (.id A R)).toRingHom,
    Function.LeftInverse.injective (g := q.rTensor R) fun x => ?_, fun x => ?_⟩
  · induction x with
    | zero => simp
    | tmul a b => simp [hq]
    | add a b ha hb => simpa only [mul_add, map_add] using congrArg₂ (· + ·) ha hb
  · rw [RingHom.congr_fun h2 x]
    simp

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Y : Family D} {ρ : Det D.GK (ZMod p) Y.𝕋} {S T : Set (Place p)}

theorem twistChar_apply (g : D.GK) : (Y.twistChar S g).1 =
    algebraMap Y.𝕋 _ (algebraMap ℤ_[p] Y.𝕋 (D.sqrtEps g)) * of Y.𝕋 (toCl D.K.toSubgroup S g) := rfl

section
variable {A R : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] {f : Iwasawa Y.𝕋 (Cl D.K.toSubgroup S) →+* A}
  {r : MatRep D.GK (ZMod p) R} {χ : D.GK →* Rˣ}

theorem isRep_twist [IsLocalHom f] (hS : IsLevel D.K S) (h : r.IsRep A S)
    (hχ : ∀ g, (χ g : R) = algebraMap A R (f (Y.twistChar S g))) : (r.twist χ).IsRep A S := by
  have := Main.zpFinite_proPClassGroup hS.toIsPrimeSet
  have hc : IsCont (Iwasawa Y.𝕋 (Cl D.K.toSubgroup S)) fun g => (Y.twistChar S g).1 :=
    (IsCont.padic (PComplete.mem_maximalIdeal p _) (algebraMap ℤ_[p] _) D.sqrtEps_spec.2.2).mul
      (Main.isCont_univChar.comp (toCl D.K.toSubgroup S).continuous)
  refine h.twist (((hc.localHom f).algebraMap R).congr fun g => (hχ g).symm) fun g ⟨w, hw, hg⟩ => Units.ext ?_
  rw [hχ, twistChar_apply, D.sqrtEps_eq_one (Place.eps_eq_one_of_mem_I (fun h => hw (hS.pPlaces_subset h)) hg), ← cl_coe,
    cl_eq_one_of_mem_ramKer (I_le_ramKer _ hw ⟨hg, g.2⟩)]
  simp

variable (ρ S) in
def twistPoly (g : D.GK) : (Iwasawa Y.𝕋 (Cl D.K.toSubgroup S))[X] :=
  ((ρ.poly g).map (algebraMap _ _)).comp (C (Y.twistChar S g).1 * X)

omit [CA.IsCNL A] in
theorem poly_twist (hr : ρ.map ((algebraMap A R).comp (f.comp (algebraMap _ _))) = .of r)
    (hχ : ∀ g, (χ g : R) = algebraMap A R (f (Y.twistChar S g))) (g) :
    (r.twist χ g).charpolyRev = (twistPoly ρ S g).map ((algebraMap A R).comp f) := by
  rw [MatRep.twist_apply, Amitsur.charpolyRev_smul, ← Det.of_poly, ← hr, twistPoly, Polynomial.map_comp, Polynomial.map_map,
    Polynomial.map_mul, map_C, map_X, hχ]
  rfl
end

variable (ρ) in
theorem exists_isSelmerDet (t : Bool) (hS : IsLevel D.K S) : ∃ Ξ, IsSelmerDet Y ρ (D.side t) S Ξ := by
  have := Main.zpFinite_proPClassGroup hS.toIsPrimeSet
  have : Finite (ResidueField (Iwasawa Y.𝕋 (Cl D.K.toSubgroup S))) :=
    .of_injective _ (ResidueField.map (aug Y.𝕋 (Cl D.K.toSubgroup S) : Iwasawa Y.𝕋 (Cl D.K.toSubgroup S) →+* Y.𝕋)).injective
  have hω : D.levelKer S ≤ D.Kω := Subgroup.topologicalClosure_minimal _ (sup_le D.N_le_Kω
    ((ramKer_le_iff hS.stable D.Kω.isClosed).2 fun w _ g hg => D.K1_le_Kω (D.K1_unram w ⟨hg.1, D.K_le_F hg.2⟩))) D.Kω.isClosed
  have hH : Net.QuotientIsVirtuallyProP p ((D.levelKer S).subgroupOf D.K.toSubgroup) := by
    refine ⟨⟨⟨(⊤ : D.Layer).sub, D.Kω.isOpen.preimage continuous_subtype_val⟩, inferInstanceAs (⊤ : D.Layer).sub.Normal⟩,
      fun x hx => hω hx, fun U hU g hg => ?_⟩
    obtain ⟨V, hV, le⟩ := exists_isGalPExt_subset (p := p) (H := D.Kω.toSubgroup) D.Kω.isOpen
      (D.K.isOpen.isOpenMap_subtype_val _ U.isOpen) fun x hx => ⟨⟨x, D.N_le_K hx⟩, hU (N_le_levelKer D hx), rfl⟩
    obtain ⟨k, hk⟩ := hV.pow_mem
    obtain ⟨y, hy, e⟩ := le (hk g hg)
    obtain rfl : y = g ^ p ^ k := Subtype.ext e
    exact ⟨k, hy⟩
  obtain ⟨Ξ, h⟩ := exists_selmerDet (n := ZMod p) (.xi (Main.side_le D t) hS) hH (fun _ => mem_levelKer D) (twistPoly ρ S)
  refine ⟨Ξ, fun A R _ _ _ _ f _ r χ h1 hN hr hχ => h A R f _ (isRep_twist hS h1 hχ)
    (fun x => eq_one_of_levelKer D (isRep_twist hS h1 hχ) hS.stable (fun x hx => ?_) x) (poly_twist hr hχ)⟩
  simp [hN x hx, hχ, twistChar_apply, D.sqrtEps_eq_one (D.eps_N hx), D.map_N (toCl D.K.toSubgroup S) hx]

instance : PComplete p Y.𝕋W := .of_mem (maximalIdeal _) (by
  simpa only [map_natCast] using map_nonunit (algebraMap Y.𝕋 Y.𝕋W) _ (PComplete.mem_maximalIdeal p _))

theorem main_large (h : IsRho Y ρ) (Z : Slices Y) {t : Bool} (hS : D.IsLarge S) (hc : D.CStable S) {Ξ}
    (hΞ : IsSelmerDet Y ρ (D.side t) S Ξ) : Associated (Y.Θ t S) (mapCoeff _ (algebraMap Y.𝕋 Y.𝕋W) Ξ) := by
  have := Main.zpFinite_proPClassGroup hS.toIsPrimeSet
  obtain ⟨s⟩ := Z.nonempty
  have hp : Iwasawa.IsPrimitive (Y.Θ t S) :=
    (isPrimitive_mapCoeff s.f).1 (s.Θ t S hS.toIsGoodModulus ▸ Main.isPrimitive_Θ s.imports.laws t false hS)
  refine hp.associated_of_forall (fun i => (Z.s i).fW) Z.injW fun i => ?_
  generalize Z.s i = s
  have h1 := s.M.main t false S hS hc
  rw [s.Θ t S hS.toIsGoodModulus, mapCoeff_mapCoeff] at h1
  let A := Iwasawa s.M.A (Cl D.K.toSubgroup S)
  have : CA.IsCNL A := {}
  let χ := (Units.map (mapCoeff _ s.φ).toMonoidHom).comp (Y.twistChar S)
  have hχ (g) : (χ g).1 = algebraMap A A (mapCoeff _ s.φ (Y.twistChar S g)) := rfl
  have hr : (s.M.ρ.base A).IsRep A S := ((s.M.isRep.mono (Set.union_subset hS.pPlaces_subset hS.R_subset)).base A).extend A
  have e : D.univ (s.M.ρ.twist (D.halfEps s.M.A)) false S = (s.M.ρ.base A).twist χ := by
    refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
    have (x : ℤ_[p]) : s.φ (algebraMap ℤ_[p] _ x) = algebraMap _ _ x :=
      RingHom.congr_fun (padicHom_unique s.M.p_mem (s.φ.comp (algebraMap _ _)) _) x
    change of _ _ * algebraMap s.M.A A (1 * (algebraMap ℤ_[p] _ (D.sqrtEps g) * s.M.ρ g i j)) =
      mapCoeff _ s.φ (Y.twistChar S g) * algebraMap s.M.A A (s.M.ρ g i j)
    rw [twistChar_apply, one_mul, map_mul, map_mul, mapCoeff_algebraMap, mapCoeff_of, this, mul_left_comm, mul_assoc]
    rfl
  refine h1.trans (Fitting.associated_of_span_eq ?_)
  rw [e, mapCoeff_mapCoeff]
  exact ((isRep_twist hS.toIsLevel hr hχ).span_selDet (.xi (Main.side_le D t) hS.toIsLevel)).trans
    (hΞ A A (mapCoeff _ s.φ) _ χ hr (fun x hx => by simp [s.M.ρ_N x hx]) (Eq.trans (by
      rw [← h.map_slice, Det.map_map]; exact congrArg _ (RingHom.ext (mapCoeff_algebraMap _)))
      (Det.map_of s.M.ρ (algebraMap _ A))) hχ)

variable (ρ S) in
def Same (x y : Iwasawa Y.𝕋 (Cl D.K.toSubgroup S)) : Prop :=
  ∀ (A R : Type) [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] (f : Iwasawa Y.𝕋 (Cl D.K.toSubgroup S) →+* A)
    [IsLocalHom f] (r : MatRep D.GK (ZMod p) R), r.IsRep A S → (∀ x : D.GK, (x : 𝔾 p) ∈ D.N → r x = 1) →
    ρ.map ((algebraMap A R).comp (f.comp (algebraMap _ _))) = .of r →
    Ideal.span {algebraMap A R (f x)} = Ideal.span {algebraMap A R (f y)}

theorem Same.cancel (hS : IsLevel D.K S) {E x y} (hE : Iwasawa.IsPrimitive E) (h : Same ρ S (E * x) (E * y)) : Same ρ S x y := by
  intro A R _ _ _ _ f _ r h1 hN hr
  have := Main.zpFinite_proPClassGroup hS.toIsPrimeSet
  have : PComplete p A := .of_mem (maximalIdeal A) h1.p_mem
  obtain ⟨R', _, _, _, _, i, π, reg, hπ⟩ := exists_cover R f hE
  have : CA.IsCNL (Iwasawa A (Cl D.K.toSubgroup S)) := {}
  have h := h _ R' (mapCoeff _ (f.comp (algebraMap Y.𝕋 _))) _ ((h1.map i).extend _) (fun x hx => by simp [hN x hx])
    (Eq.trans (by
      rw [← hr, Det.map_map]
      exact congrArg _ (RingHom.ext fun a => by simp [← IsScalarTower.algebraMap_apply])) (Det.map_of r i.toRingHom))
  simp only [le_antisymm_iff, Ideal.span_singleton_le_span_singleton, map_mul, reg.dvd_cancel_left, ← hπ] at h ⊢
  exact h.imp (_root_.map_dvd π) (_root_.map_dvd π)

theorem _root_.ArtinSoluble.R.IsRho.familyMainConjecture_of_slices (h : IsRho Y ρ) (Z : Slices Y) : FamilyMainConjecture Y ρ := by
  intro t S hS
  rw [show (if t then D.E.star else D.E) = D.side t by cases t <;> rfl]
  obtain ⟨T, le, hT, hc⟩ := hS.exists_large
  have := Main.zpFinite_proPClassGroup hS.toIsPrimeSet
  have := Main.zpFinite_proPClassGroup hT.toIsPrimeSet
  obtain ⟨ΞT, hΞT⟩ := exists_isSelmerDet ρ t hT.toIsLevel
  obtain ⟨ΞS, hΞS⟩ := exists_isSelmerDet ρ t hS.toIsLevel
  have hd : IsPrimeSet D.K (T \ S) := hT.toIsPrimeSet.diff hS.stable
  obtain ⟨n, v, hv⟩ := hd.exists_reps
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → D.GK, ∀ i, (v i).IsFrob D.K (φ i) := ⟨_, fun i => D.isFrob_someFrob D.K le_rfl (v i)⟩
  have hpR : D.pR ⊆ S := Set.union_subset hS.pPlaces_subset hS.R_subset
  have hn (i) : v i ∉ D.pR := fun h => (hv.mem i).2 (hpR h)
  have hg (i) := hT.good _ (hv.mem i).1 (hn i ∘ .inl)
  have hdeep (i) := hT.deep _ (hv.mem i).1 (hn i ∘ .inl)
  have hε (i) : D.sqrtEps (φ i) = 1 := D.sqrtEps_eq_one (((hφ i).isDeep_iff (hn i ∘ .inl)).1 (hdeep i))
  obtain ⟨E, eE⟩ : ∃ E, E = ∏ i, aeval (of Y.𝕋 (toCl D.K.toSubgroup S (φ i))) (ρ.poly (φ i)) := ⟨_, rfl⟩
  have hE : Iwasawa.IsPrimitive E := by
    rw [eE]
    refine Finset.prod_induction _ _ (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one) fun i _ =>
      isPrimitive_aeval (fun k => ?_) fun k => by simpa [ρ.coeff_zero] using congrArg (·.coeff 0) k
    exact ((D.good_iff (hn i ∘ .inl) (hφ i)).1 (hg i)).2 ((D.clToΓ hS.pPlaces_subset).toMonoidHom.isOfFinOrder k).eq_one'
  have z1 : System.lower _ _ le (Y.Θ t T) = mapCoeff _ (algebraMap Y.𝕋 Y.𝕋W) E * Y.Θ t S := by
    refine sub_eq_zero.1 (eq_zero_of_forall_mapCoeff (fun i => (Z.s i).f)
      (fun a h => Z.injW a fun i => by simp [SliceWithRep.fW, h]) fun i => ?_)
    generalize Z.s i = s
    have N := (s.imports.laws.Z1 t false).mono hS.toIsLevel hpR
    rw [map_sub, sub_eq_zero, ← push_mapCoeff, map_mul, ← s.Θ t S hS, ← s.Θ t T hT.toIsGoodModulus, mapCoeff_mapCoeff]
    refine (N.lower_meas hT.toIsLevel le).trans (congrArg (· * _) ?_)
    rw [N.eul_eq_prod hd.stable hv hφ fun i => (hv.mem i).2, eE, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [System.euler, s.X.sys_H t false (hn i ∘ .inl) (hφ i), s.H _ (hn i), h.frob _ (hn i ∘ .inr) (hg i) (hdeep i) _ (hφ i),
      map_aeval_eq_aeval_map (φ := s.f.comp (algebraMap Y.𝕋 Y.𝕋W)) (RingHom.ext fun a => (mapCoeff_algebraMap _ a).symm)]
    simp [Setting.eulerPoly, hε]
  have h1 := (main_large h Z hT hc hΞT).map (System.lower D.K.toSubgroup Y.𝕋W le)
  rw [z1, push_mapCoeff] at h1
  obtain ⟨Ξ, hΞ⟩ : E ∣ System.lower _ _ le ΞT := hE.dvd_of_mapCoeff_dvd (algebraMap Y.𝕋 Y.𝕋W) (maximalIdeal _)
    (fun a ha => Ideal.le_radical (map_nonunit _ a ha)) (FaithfulSMul.algebraMap_injective _ _) (dvd_of_mul_right_dvd h1.dvd)
  have h2 : Same ρ S ΞS Ξ := by
    refine .cancel hS.toIsLevel hE fun A R _ _ _ _ f _ r h1 hN hr => ?_
    obtain ⟨χ, hχ⟩ : ∃ χ : D.GK →* Rˣ, ∀ g, (χ g).1 = algebraMap A R (f (Y.twistChar S g)) :=
      ⟨(Units.map ((algebraMap A R).comp f).toMonoidHom).comp (Y.twistChar S), fun _ => rfl⟩
    have k := Selmer.selIdeal_level D.p_ne_two (.xi (Main.side_le D t) hS.toIsLevel) hT.toIsLevel le
      (isRep_twist hS.toIsLevel h1 hχ) hv hφ
    have hP : (D.side t).P ⊆ S := (D.side t).P_subset.trans hS.pPlaces_subset
    rw [show S \ (D.side t).P ∪ T \ S = T \ (D.side t).P by rw [Set.union_comm, Set.diff_union_diff_cancel le hP],
      hΞS A R f r χ h1 hN hr hχ, Ideal.span_singleton_mul_span_singleton,
      hΞT A R (f.comp (RingHomClass.toRingHom (System.lower D.K.toSubgroup Y.𝕋 le))) r χ (h1.mono le) hN
        (by rw [RingHom.comp_assoc, AlgHom.comp_algebraMap, hr]) fun g => by
          simp only [hχ, twistChar_apply, RingHom.comp_apply, RingHom.coe_coe, map_mul, AlgHom.commutes, ← cl_coe,
            System.lower_of]] at k
    have (i : Fin n) : (1 - r.twist χ (φ i)).det = algebraMap A R (f (aeval (of Y.𝕋 (toCl _ S (φ i))) (ρ.poly (φ i)))) := by
      rw [← one_smul R (r.twist χ _), ← Amitsur.eval_charpolyRev, poly_twist hr hχ, eval_one_map]
      simp [twistPoly, twistChar_apply, hε]
    simp only [this, ← map_prod, ← eE, ← map_mul] at k
    rw [← hΞ]
    exact k.symm
  refine ⟨Ξ, fun A R _ _ _ _ f _ r χ h1 hN hr hχ => (hΞS A R f r χ h1 hN hr hχ).trans (h2 A R f r h1 hN hr), ?_⟩
  obtain ⟨u, hu⟩ := h1
  rw [hΞ, map_mul, mul_assoc] at hu
  exact ⟨u, (mul_cancel_left_mem_nonZeroDivisors ((isPrimitive_mapCoeff _).2 hE).mem_nonZeroDivisors).1 hu⟩

end ArtinSoluble.R.HeckeFamilyGluing
