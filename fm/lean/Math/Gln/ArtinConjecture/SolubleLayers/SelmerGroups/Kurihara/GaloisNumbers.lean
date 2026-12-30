import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
noncomputable section
namespace ArtinSoluble.System
open Iwasawa Expansion IsLocalRing Lines Matrix MatRep
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {A A' B ι ν σ : Type} [CommRing A] [CommRing A']
  [CommRing B] [Fintype ν] [DecidableEq ν] {S T : Set (Place p)}

abbrev univRep (V : MatRep K.toSubgroup ν A) (T : Set (Place p)) : MatRep K.toSubgroup ν (Iwasawa A (Cl K.toSubgroup T)) :=
  (V.map (algebraMap A _)).twist ((univChar A _).comp (toCl K.toSubgroup T).toMonoidHom)

omit [Fact p.Prime] in
theorem univRep_map_apply (V : MatRep K.toSubgroup ν A) (F : Iwasawa A (Cl K.toSubgroup T) →+* B) (g : K.toSubgroup)
    (a b : ν) : (univRep V T).map F g a b = F (Iwasawa.of A (cl K T g)) * F (algebraMap A _ (V g a b)) := by
  rw [cl_coe, ← map_mul]; rfl

theorem eval₂_charpolyRev (M : Matrix ν ν A) (j : A →+* B) (x : B) :
    M.charpolyRev.eval₂ j x = (1 - x • M.map j).det := by
  rw [charpolyRev, ← Polynomial.coe_eval₂RingHom, RingHom.map_det, map_sub, map_one]
  congr 2; ext a b
  change Polynomial.eval₂ j x (.X * .C (M a b)) = x * j (M a b)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]

omit [Fact p.Prime] in
theorem euler_eq_det {θ : System K.toSubgroup A} {V : MatRep K.toSubgroup ν A} {w : Place p} {φ : K.toSubgroup}
    (h : θ.H w = (V φ).charpolyRev) (f : Iwasawa A (Cl K.toSubgroup S) →+* B) :
    f (θ.euler S w φ) = (1 - (univRep V S).map f φ).det := by
  rw [apply_euler, Polynomial.eval_map, h, eval₂_charpolyRev]
  congr 2; ext a b; rw [univRep_map_apply]; rfl

open MvPowerSeries in
theorem isLineMat_deform {φ : Matrix ν ν B} {ℓ : ν → B} (h : IsLineMat 1 φ ℓ 0 0) (x y : σ) :
    IsLineMat ((1 + X x : MvPowerSeries σ B) • 1) ((1 - X y : MvPowerSeries σ B) • φ.map (C (σ := σ)))
      (C ∘ ℓ) (X x) (X y) := by
  obtain ⟨e, he, hu⟩ := h.exists_unit
  refine ⟨by rw [vecMul_smul, vecMul_one], by rw [vecMul_smul, (h.map (C (σ := σ))).vecMul_φ]; simp, C ∘ e,
    by rw [← RingHom.map_dotProduct, he, map_one], ?_⟩
  rw [isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det]
  convert hu using 1
  ext a b; simp [vecMulVec_apply, Matrix.one_apply]

variable [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] {V : MatRep K.toSubgroup ν A}

theorem isRep_univRep (hV : V.IsRep A T) (hT : IsLevel K T) : (univRep V T).IsRep (Iwasawa A (Cl K.toSubgroup T)) T := by
  have : PComplete p A := .of_mem (maximalIdeal A) hV.p_mem
  have := zpFinite hT
  refine (hV.localHom (algebraMap A (Iwasawa A (Cl K.toSubgroup T)))).twist_cl (isCont_char_iff.2 fun n => ?_)
  obtain ⟨U, hU⟩ := adicCont_univChar (Cl K.toSubgroup T) (maximalIdeal A) hV.p_mem n
  rw [Iwasawa.maximalIdeal_eq]
  exact Filter.mem_of_superset U.mem_nhds_one hU

variable [IsLocalRing A'] [IsNoetherianRing A'] [IsAdicComplete (maximalIdeal A') A'] [IsLocalRing B] [Algebra A' B]
  [Fintype ι] [DecidableEq ι] {θ : System K.toSubgroup A} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν B}
  {ℓ : ι → ν → B}

open MvPowerSeries in
theorem hasExpansion_selDet {Z : Set (Place p)} (hl : W.Lined A' E S Z Q ℓ) (hV : V.IsRep A (S ∪ primes K Q))
    (F : A →+* MvPowerSeries (ι ⊕ ι) B) (j : A →+* A') [IsLocalHom j]
    (hF : ∀ r, constantCoeff (F r) = algebraMap A' B (j r)) (hW : (V.map F).map constantCoeff = W)
    (hτ : ∀ i, V.map F (inK K (Q i).τ) = (1 + X (.inl i) : MvPowerSeries (ι ⊕ ι) B) • (W (inK K (Q i).τ)).map C)
    (hφ : ∀ i, V.map F (inK K (Q i).φ) = (1 - X (.inr i) : MvPowerSeries (ι ⊕ ι) B) • (W (inK K (Q i).φ)).map C)
    {r : MvPowerSeries (ι ⊕ ι) B} (hr : Associated r (F (V.selmerDetGenerator A (S ∪ primes K Q) (Z ∪ primes K Q)))) :
    ∃ u : Bˣ, HasExpansion constantCoeff r (fun i => X (.inl i)) (fun i => X (.inr i))
      fun J => u * W.galVec A' S Z Q ℓ (Charts.sel J) := by
  letI := F.toAlgebra
  have hρ : (V.map F).IsRep A (S ∪ primes K Q) := hV.map (Algebra.ofId A (MvPowerSeries (ι ⊕ ι) B))
  have hℓ : ∀ i, IsLineMat (V.map F (inK K (Q i).τ)) (V.map F (inK K (Q i).φ)) (C ∘ ℓ i) (X (.inl i)) (X (.inr i)) :=
    fun i => by
    rw [hτ, hφ, hl.rep.unr _ ⟨_, hl.new.not_mem i, by rw [inK_of_mem (hl.new.deep i).isTau.1.2]; exact (hl.new.deep i).isTau.1.1⟩,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact isLineMat_deform (hl.line i) _ _
  have hP : IsPrimeSet K (primes K Q) := isPrimeSet_iUnion _
  have bal : IsBalanced E K (S ∪ primes K Q) (Z ∪ primes K Q) := ⟨hl.bal.le, hl.bal.level.union hP,
    fun g hg w hw => hw.imp (hl.bal.stable g hg w) (hP.stable g hg w), hl.bal.lower.trans Set.subset_union_left,
    Set.union_subset (hl.bal.upper.trans (Set.diff_subset_diff_left Set.subset_union_left))
      (Set.subset_diff.2 ⟨Set.subset_union_right, Set.disjoint_iUnion_left.2 fun i =>
        ((disjoint_prime hl.bal.level.stable (hl.new.not_mem i)).mono_left (E.P_subset.trans hl.bal.level.pPlaces_subset)).symm⟩)⟩
  obtain ⟨M, hM⟩ := exists_isGalMat hl.odd hl.bal hρ hl.new hℓ
  have e := hM.selIdeal_eq hl.bal hρ hl.new hℓ
  rw [hV.selmerDetIdeal_map bal (.id A) F fun _ => rfl, ← hV.span_selDet bal, Ideal.map_span, Set.image_singleton] at e
  obtain ⟨v, rfl⟩ := (hr.trans (Fitting.associated_of_span_eq e)).symm
  have hM' := hM.map hl.bal hρ constantCoeff j hF
  simp only [hW, Function.comp_def, constantCoeff_C, constantCoeff_X] at hM'
  obtain ⟨u, hu⟩ := hl.galVec_eq hM'
  refine ⟨Units.map (constantCoeff (σ := ι ⊕ ι) (R := B)).toMonoidHom v * u⁻¹, ?_⟩
  rw [mul_comm]
  convert (HasExpansion.of_eq constantCoeff (c := fun J => M.vec (Charts.sel J)) (M.form_eq _ _)).mul_left v using 2
  rw [hu, GalMat.vec_map]; simp [mul_assoc]

variable {f : Iwasawa A (Cl K.toSubgroup S) →+* B}

open MvPowerSeries in
variable (Q f) in
structure IsChart (k : S ⊆ T) (F : Iwasawa A (Cl K.toSubgroup T) →+* MvPowerSeries (ι ⊕ ι) B) : Prop where
  const : ∀ r, constantCoeff (F r) = f (lower K.toSubgroup A k r)
  alg : ∀ a, F (algebraMap A _ a) = C (f (algebraMap A _ a))
  tau : ∀ i, F (Iwasawa.of A (cl K.toSubgroup T (Q i).τ)) = C (f (Iwasawa.of A (cl K.toSubgroup S (Q i).τ))) * (1 + X (.inl i))
  phi : ∀ i, F (Iwasawa.of A (cl K.toSubgroup T (Q i).φ)) = C (f (Iwasawa.of A (cl K.toSubgroup S (Q i).φ))) * (1 - X (.inr i))

variable (f) in
theorem IsFree.exists_chart [PComplete p A] (free : IsFree K T Q) (hT : IsLevel K T) (k : S ⊆ T) :
    ∃ F, IsChart Q f k F := by
  have := zpFinite hT
  obtain ⟨F, F1, F2, F3⟩ := exists_deformation free (f.comp (lower K.toSubgroup A k).toRingHom)
    (Sum.elim (fun i => MvPowerSeries.X (.inl i : ι ⊕ ι)) fun i => -MvPowerSeries.X (.inr i)) (by simp)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, lower_of, ← sub_eq_add_neg] at F1 F2 F3
  exact ⟨F, F1, F2, F3.1, F3.2⟩

theorem exists_ray (x y : ι → B) : ∃ s : MvPowerSeries (ι ⊕ ι) B →+* PowerSeries B,
    (∀ r, PowerSeries.constantCoeff (s r) = MvPowerSeries.constantCoeff r) ∧
    (∀ a, s (MvPowerSeries.C a) = PowerSeries.C a) ∧
    (∀ i, s (MvPowerSeries.X i) = PowerSeries.X * PowerSeries.C (Sum.elim x y i)) ∧
    ∀ r D, HasExpansion MvPowerSeries.constantCoeff r (fun i => MvPowerSeries.X (.inl i))
      (fun i => MvPowerSeries.X (.inr i)) D → Lead (Fintype.card ι) (s r) (form D x y) := by
  obtain ⟨s, s1, s2, s3⟩ := exists_subst _ fun i =>
    (by simp : PowerSeries.constantCoeff (PowerSeries.X * PowerSeries.C (Sum.elim x y i)) = 0)
  have l : ∀ i, Lead 1 (s (MvPowerSeries.X i)) (Sum.elim x y i) := fun i =>
    ⟨_, by rw [s3, pow_one], PowerSeries.constantCoeff_C _⟩
  exact ⟨s, s1, s2, s3, fun r D ex => ex.lead s s1 (fun i => l (.inl i)) fun i => l (.inr i)⟩

theorem IsChart.hasExpansion {k : S ⊆ T} {F} (hF : IsChart Q f k F) (hT : IsLevel K T) (k0 : S ∪ primes K Q ⊆ T)
    (hV : V.IsRep A S) (hW : (univRep V S).map f = W) (j : Iwasawa A (Cl K.toSubgroup S) →+* A') [IsLocalHom j]
    (hf : ∀ r, f r = algebraMap A' B (j r)) (hl : W.Lined A' E S (S \ E.P) Q ℓ)
    (un : ∀ w ∈ T \ (S ∪ primes K Q), ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ IsUnit (1 - W φ).det) {r}
    (hr : Associated r (F ((univRep V T).SelmerDeterminant (Iwasawa A (Cl K.toSubgroup T)) E T))) :
    ∃ u : Bˣ, HasExpansion MvPowerSeries.constantCoeff r (fun i => MvPowerSeries.X (.inl i))
      (fun i => MvPowerSeries.X (.inr i)) fun J => u * W.galVec A' S (S \ E.P) Q ℓ (Charts.sel J) := by
  have : PComplete p A := .of_mem (maximalIdeal A) hV.p_mem
  have := zpFinite hT
  have hS := hl.bal.level
  have t := hl.new
  have h0 : IsLevel K (S ∪ primes K Q) := hS.union (isPrimeSet_iUnion _)
  have hY := hT.toIsPrimeSet.diff h0.stable
  have hPS := E.P_subset.trans hS.pPlaces_subset
  have dj : Disjoint S (primes K Q) := Set.disjoint_iUnion_right.2 fun i => disjoint_prime hS.stable (t.not_mem i)
  obtain ⟨e1, e2, e3⟩ : S ∪ T \ (S ∪ primes K Q) ∪ primes K Q = T ∧
      S \ E.P ∪ T \ (S ∪ primes K Q) ∪ primes K Q = T \ E.P ∧
      (S ∪ T \ (S ∪ primes K Q)) \ E.P = S \ E.P ∪ T \ (S ∪ primes K Q) := by
    clear * - k0 hPS dj
    generalize primes K Q = Y at *; generalize E.P = P at *
    rw [Set.disjoint_left] at dj
    refine ⟨?_, ?_, ?_⟩ <;> grind
  have hl' : W.Lined A' E (S ∪ T \ (S ∪ primes K Q)) (S \ E.P ∪ T \ (S ∪ primes K Q)) Q ℓ :=
    ⟨hl.odd, e3 ▸ Selmer.balanced_xi hl.bal.le (hS.union hY), hl.rep.mono Set.subset_union_left,
      ⟨t.deep, fun i h => h.elim (t.not_mem i) fun h => h.2 (mem_add i), t.inj⟩, hl.line⟩
  obtain ⟨n, v, hv⟩ := hY.exists_reps
  choose φ hφ uφ using fun i => un _ (hv.mem i)
  obtain ⟨u2, hu2⟩ := hl.galVec_union hY.stable hv (fun i => (hv.mem i).2) hφ
  obtain ⟨u3, hu3⟩ := IsUnit.prod_univ_iff.2 uφ
  have key : ∀ g ∈ K.toSubgroup, ∀ b, F (Iwasawa.of A (cl K.toSubgroup T g)) =
      MvPowerSeries.C (f (Iwasawa.of A (cl K.toSubgroup S g))) * b →
      (univRep V T).map F (inK K g) = b • (W (inK K g)).map MvPowerSeries.C := fun g hg b hb => by
    refine Matrix.ext fun x y => ?_
    rw [Matrix.smul_apply, Matrix.map_apply, ← hW, univRep_map_apply, univRep_map_apply, inK_of_mem hg, hb, hF.alg,
      map_mul, smul_eq_mul]
    ring
  have : IsLocalHom (j.comp (lower K.toSubgroup A k).toRingHom) :=
    ⟨fun r h => (isLocalHom_push (A := A) (Cl.map (le_refl K.toSubgroup) k)).1 r (IsLocalHom.map_nonunit (f := j) _ h)⟩
  obtain ⟨u4, ex⟩ := hasExpansion_selDet (V := univRep V T) (r := r) hl'
    ((isRep_univRep (hV.mono k) hT).mono e1.ge) F (j.comp (lower K.toSubgroup A k).toRingHom)
    (fun r => (hF.const r).trans (hf _))
    (MonoidHom.ext fun g => Matrix.ext fun x y => by
      rw [MatRep.map_apply, Matrix.map_apply, ← hW, univRep_map_apply, univRep_map_apply, map_mul, hF.const, hF.const,
        lower_of, AlgHom.commutes])
    (fun i => key _ (t.deep i).isTau.1.2 _ (hF.tau i)) (fun i => key _ (t.deep i).isFrob.1 _ (hF.phi i))
    (by rw [e1, e2]; exact hr)
  exact ⟨u4 * (u2 * u3), by simpa only [hu2, hu3, Units.val_mul, mul_assoc] using ex⟩

theorem IsFree.galVec_eq_galVec {ν' : Type} [Fintype ν'] [DecidableEq ν'] {V' : MatRep K.toSubgroup ν' A}
    {W' : MatRep K.toSubgroup ν' B} {ℓ' : ι → ν' → B} (free : IsFree K T Q) (hT : IsLevel K T)
    (k0 : S ∪ primes K Q ⊆ T) (hV : V.IsRep A S) (hV' : V'.IsRep A S) (hW : (univRep V S).map f = W)
    (hW' : (univRep V' S).map f = W') (j : Iwasawa A (Cl K.toSubgroup S) →+* A') [IsLocalHom j]
    (hf : ∀ r, f r = algebraMap A' B (j r)) (hl : W.Lined A' E S (S \ E.P) Q ℓ) (hl' : W'.Lined A' E S (S \ E.P) Q ℓ')
    (un : ∀ w ∈ T \ (S ∪ primes K Q), ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ IsUnit (1 - W φ).det ∧ IsUnit (1 - W' φ).det)
    (h : Associated ((univRep V T).SelmerDeterminant (Iwasawa A (Cl K.toSubgroup T)) E T)
      ((univRep V' T).SelmerDeterminant (Iwasawa A (Cl K.toSubgroup T)) E T)) :
    ∃ u : Bˣ, ∀ J, W.galVec A' S (S \ E.P) Q ℓ (Charts.sel J) = u * W'.galVec A' S (S \ E.P) Q ℓ' (Charts.sel J) := by
  have : PComplete p A := .of_mem (maximalIdeal A) hV.p_mem
  obtain ⟨F, hF⟩ := free.exists_chart f hT (Set.subset_union_left.trans k0)
  obtain ⟨u, a⟩ := hF.hasExpansion hT k0 hV hW j hf hl (fun w hw => (un w hw).imp fun _ h => ⟨h.1, h.2.1⟩) (.refl _)
  obtain ⟨v, b⟩ := hF.hasExpansion hT k0 hV' hW' j hf hl' (fun w hw => (un w hw).imp fun _ h => ⟨h.1, h.2.2⟩) (h.map F)
  have := form_injective fun x y : ι → B => (exists_ray x y).elim fun _ h => (h.2.2.2 _ _ a).unique (h.2.2.2 _ _ b)
  exact ⟨u⁻¹ * v, fun J => by rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq]; exact congrFun this J⟩

theorem Through.kurihara_eq_galVec_of_class (t : θ.Through S Q f) (hV : V.IsRep A S) (hW : (univRep V S).map f = W)
    (j : Iwasawa A (Cl K.toSubgroup S) →+* A') [IsLocalHom j] (hf : ∀ r, f r = algebraMap A' B (j r))
    (hl : W.Lined A' E S (S \ E.P) Q ℓ) (Z : Set (Place p))
    (rich : IsRichPrimeClass K fun q => q.w.prime K ⊆ Z ∧ IsUnit (f (θ.euler S q.w q.φ)) ∧ IsUnit (1 - W (inK K q.φ)).det)
    (hθ : ∀ T (k : S ⊆ T), IsLevel K T → T ⊆ S ∪ primes K Q ∪ Z → ∃ a b, IsUnit (f (lower K.toSubgroup A k a)) ∧
      IsUnit (f (lower K.toSubgroup A k b)) ∧ a * θ.meas T = b * (univRep V T).SelmerDeterminant (Iwasawa A (Cl K.toSubgroup T)) E T) :
    ∃ u : Bˣ, ∀ J, θ.kurihara S Q f J = u * W.galVec A' S (S \ E.P) Q ℓ (Charts.sel J) := by
  have : PComplete p A := .of_mem (maximalIdeal A) hV.p_mem
  have h0 : IsLevel K (S ∪ primes K Q) := t.normRel.level.union (isPrimeSet_iUnion _)
  obtain ⟨T, hT, k0, aux, free⟩ := rich.exists_free t.odd t.complex h0
  have k : S ⊆ T := Set.subset_union_left.trans k0
  obtain ⟨u, hu⟩ := (IsUnit.prod_univ_iff.2 t.simple).mul (θ.isUnit_eul f fun w hw φ hφ => by
    obtain ⟨q, q1, q2, q3, -, q4, -⟩ := aux w hw
    rwa [t.normRel.euler_eq (q2 ∘ .inl) q1.isFrob q3 hφ] : IsUnit (f (θ.eul S (T \ (S ∪ primes K Q)))))
  obtain ⟨F, hF⟩ := (free Q t.deep mem_add t.inj).exists_chart f hT k
  obtain ⟨v, ex⟩ := hF.hasExpansion (r := F (θ.meas T)) hT k0 hV hW j hf hl (fun w hw => by
    obtain ⟨q, q1, -, ⟨g, hg, e⟩, -, -, q4⟩ := aux w hw
    refine ⟨⟨g, hg⟩ * inK K q.φ * ⟨g, hg⟩⁻¹, by rw [← e, inK_of_mem q1.isFrob.1]; exact q1.isFrob.smul hg, ?_⟩
    rwa [map_mul, det_one_sub_mul_comm, ← map_mul, inv_mul_cancel_left]) (by
      obtain ⟨a, b, ha, hb, e⟩ := hθ T k hT fun w hw => or_iff_not_imp_left.2 fun h => by
        obtain ⟨q, -, -, q3, q4, -⟩ := aux w ⟨hw, h⟩; exact q4 q3
      rw [← hF.const, ← MvPowerSeries.isUnit_iff_constantCoeff] at ha hb
      refine (associated_unit_mul_right _ _ ha).trans ?_
      rw [← map_mul, e, map_mul]
      exact associated_unit_mul_left _ _ hb)
  have : (fun J => u * θ.kurihara S Q f J) = fun J => v * W.galVec A' S (S \ E.P) Q ℓ (Charts.sel J) := by
    refine form_injective fun x y => ?_
    obtain ⟨s, s1, s2, s3, s4⟩ := exists_ray x y
    have a := t.isKurihara.lead t hT (fun i => k0 (mem_add i)) (k := k) (F := s.comp F) (x := x) (y := y)
      ⟨fun r => (s1 _).trans (hF.const r), fun a => by simp [hF.alg, s2], fun i => by simp [hF.tau, s2, s3],
        fun i => by simp [hF.phi, s2, s3]⟩
    rw [← mul_form, hu]
    exact a.unique (s4 _ _ ex)
  exact ⟨u⁻¹ * v, fun J => by rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq]; exact congrFun this J⟩

theorem Through.kurihara_eq_galVec (t : θ.Through S Q f) (hV : V.IsRep A S) (hW : (univRep V S).map f = W)
    (j : Iwasawa A (Cl K.toSubgroup S) →+* A') [IsLocalHom j] (hf : ∀ r, f r = algebraMap A' B (j r))
    (hl : W.Lined A' E S (S \ E.P) Q ℓ)
    (hH : ∀ w ∉ S, w.IsDeep K → ∀ φ : K.toSubgroup, w.IsFrob K φ → θ.H w = (V φ).charpolyRev)
    (hθ : ∀ T, IsLevel K T → S ⊆ T → Associated (θ.meas T) ((univRep V T).SelmerDeterminant (Iwasawa A (Cl K.toSubgroup T)) E T)) :
    ∃ u : Bˣ, ∀ J, θ.kurihara S Q f J = u * W.galVec A' S (S \ E.P) Q ℓ (Charts.sel J) := by
  refine t.kurihara_eq_galVec_of_class hV hW j hf hl .univ
    (t.rich.mono t.normRel.level fun q hq _ hS h => ⟨Set.subset_univ _, h, ?_⟩) fun T k hT _ => ?_
  · rwa [← hW, inK_of_mem hq.isFrob.1, ← euler_eq_det (hH _ hS hq.deep ⟨_, hq.isFrob.1⟩ hq.isFrob)]
  · obtain ⟨u, hu⟩ := hθ T hT k
    exact ⟨u, 1, (u.isUnit.map _).map f, by simp, by rw [← hu, one_mul, mul_comm]⟩

end ArtinSoluble.System
