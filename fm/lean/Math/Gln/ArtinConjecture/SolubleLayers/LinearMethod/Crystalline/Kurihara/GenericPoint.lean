import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.Chart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.OverconvergentExpansions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.QuotientTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Polarisation.Conjugation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
noncomputable section
namespace ArtinSoluble.L.Crys.Root.KuriharaTheta
open IsLocalRing
open Lines Filter
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D : Setting p} (Z : R.Zeta D) (L : R.Level D) {Q : n → Marked p} {T : Lev D.K}

variable (F : Type) [CommRing F] [Algebra (L.E.𝔸 R.Λ) F] [IsFractionRing (L.E.𝔸 R.Λ) F]

scoped instance : Fact (IsLevel D.K.toSubgroup L.T) := ⟨L.level⟩

theorem unit_of {θ : L.E.𝔸 R.Λ} (h : ¬ IsNilpotent θ) : IsUnit (algebraMap _ F θ) :=
  IsLocalization.map_units (M := nonZeroDivisors (L.E.𝔸 R.Λ)) F ⟨θ, (PositionCondition.nilpotent_or L.geo θ).resolve_left h⟩

include L in
theorem isLocalRing : IsLocalRing F := by
  have : Nontrivial F := ((IsFractionRing.injective (L.E.𝔸 R.Λ) F).comp (L.E.algebraMap_injective (Λ := R.Λ))).nontrivial
  refine .of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨⟨x, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (L.E.𝔸 R.Λ)) a
  refine (em' (IsNilpotent x)).imp (fun h => isUnit_of_mul_isUnit_left (e ▸ unit_of L F h)) fun h => IsNilpotent.isUnit_one_sub ?_
  exact ((IsLocalization.map_units F s).isNilpotent_mul_unit_of_commute_iff (.all _ _)).1 (e ▸ h.map _)

variable {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] (j : Λ →+* R.Λ) [IsLocalHom j]

def pt : Fix.𝔸 D.B Λ (lev L) →+* F := (algebraMap _ F).comp (Edge.map (isHom L (T := lev L) subset_rfl) j)

theorem pt_lower (h : (lev L).S ⊆ T.S) (r) : pt L F j (Fix.lower D.B h r) = algebraMap _ F (Edge.map (isHom L h) j r) := by
  have this (φ) (k : (T.edge D.B).IsHom L.E φ) (e : (L.proj (lev L)).comp (Torus.map (Cl.map le_rfl h)) = φ) :
      pt L F j (Fix.lower D.B h r) = algebraMap _ F (Edge.map k j r) := by
    subst e; exact congrArg (algebraMap _ F) (Edge.map_map _ _ _ _ k r)
  refine this _ _ (DFunLike.ext _ _ (toTorus_surjective.forall.2 fun g => ?_))
  exact (congrArg (L.proj _) (Fix.torus_map le_rfl h g)).trans ((proj_apply L subset_rfl g).trans (proj_apply L h g).symm)

variable [Algebra (Iwasawa R.Λ L.G) F] [IsScalarTower (Iwasawa R.Λ L.G) (L.E.𝔸 R.Λ) F] [Algebra R.Λ F] [IsScalarTower R.Λ (Iwasawa R.Λ L.G) F]

theorem pt_meas (a) : pt L F j (algebraMap _ _ a) = algebraMap _ F (Iwasawa.push R.Λ (L.proj (lev L)) (Iwasawa.mapCoeff _ j a)) := by
  rw [pt, RingHom.comp_apply, Edge.map_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem pt_coef (a : Λ) : pt L F j (algebraMap _ _ a) = algebraMap _ F (j a) := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ (Torus D.K.toSubgroup (lev L).S)), pt_meas]; simp [← IsScalarTower.algebraMap_apply]

theorem pt_chi (g) : Fix.chi (pt L F j) g = algebraMap _ F (Iwasawa.of R.Λ (L.tor g)) :=
  (pt_meas L F j (.of _ (toTorus _ _ g))).trans (by rw [Iwasawa.mapCoeff_of, Iwasawa.push_of, proj_apply L (T := lev L) subset_rfl])

theorem chi_one {g} (h : L.tor g = 1) : Fix.chi (pt L F j) g = 1 := Units.ext (by rw [pt_chi, h, map_one, map_one]; rfl)

theorem unit_meas {e : Iwasawa R.Λ L.G} (h : ¬ IsNilpotent e) : IsUnit (algebraMap _ F e) := by
  rw [IsScalarTower.algebraMap_apply _ (L.E.𝔸 R.Λ)]; exact unit_of L F (mt (IsNilpotent.map_iff (L.E.algebraMap_injective (Λ := R.Λ))).1 h)

include L in
theorem unit_coef {a} (h : IsUnit (R.ι a)) : IsUnit (algebraMap _ F a) := by
  rw [IsScalarTower.algebraMap_apply _ (Iwasawa R.Λ L.G)]
  exact unit_meas L F fun n => h.not_isNilpotent (ev_algebraMap R.ι a (1 : Chars L.G C) ▸ n.map (R.point.evHom _))

theorem unit_aeval {g : L.G} (h : g ≠ 1) {P : Polynomial R.Λ} (one : P.eval 0 = 1) : IsUnit (P.aeval (algebraMap _ F (Iwasawa.of R.Λ g))) := by
  rw [Polynomial.aeval_algebraMap_apply]
  refine unit_meas L F fun n => not_isNilpotent_one (R := R.Λ) (one ▸ ((IsNilpotent.map_iff ?_).1 n).map (Polynomial.evalRingHom 0))
  refine LinearMap.injective_of_linearIndependent (f := (Polynomial.aeval (Iwasawa.of R.Λ g)).toLinearMap) (Polynomial.basisMonomials R.Λ).span_eq ?_
  simpa [Function.comp_def] using (Rep.WideToriPoints.linearIndependent_of (p := p) R.Λ).comp _ (injective_pow_iff_not_isOfFinOrder.2 fun f => h f.eq_one')

def der (q : Marked p) : F := algebraMap _ F (Z.f (-(Z.H q.w).derivative.eval 1))

theorem eul_eq (θ : Rep.Sys D Λ) (hb : θ.b = false) (hH : ∀ w, (Z.H w).map Z.f = (θ.H w).map j) :
    algebraMap _ F (Z.eul L Q T) = pt L F j (θ.eul (lev L) (T.S \ (L.T ∪ primes D.K Q))) * ∏ i, der Z F (Q i) := by
  have fin : {v : MulAction.orbitRel.Quotient D.K.toSubgroup (Place p) | v.out ∈ T.S \ (L.T ∪ primes D.K Q)}.Finite :=
    System.finite_out (Lead.ps T (Lead.plus (lev L) Q))
  rw [Zeta.eul, map_mul, mul_comm, ← IsScalarTower.algebraMap_apply, map_prod]
  refine congrArg (· * _) (((algebraMap (Iwasawa R.Λ L.G) F).toMonoidHom.map_finprod_mem _ fin).trans
    (.trans (finprod_mem_congr rfl fun v _ => ?_) ((pt L F j).toMonoidHom.map_finprod_mem _ fin).symm))
  show algebraMap (Iwasawa R.Λ L.G) F _ = pt L F j _
  simp only [hb, hH, ArtinSoluble.R.Setting.branch, MonoidHom.one_apply, Units.val_one, Polynomial.C_1, one_mul, Polynomial.comp_X]
  rw [← Polynomial.aeval_algebraMap_apply, Fix.at', Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  exact (congrArg₂ (Polynomial.eval₂ · · _) (RingHom.ext (pt_coef L F j)) (pt_chi L F j _)).symm

theorem jet_eq (t) : Z.jetΘ T t = Edge.spec _ Z.f ((Z.θ t).Θ T) := by rw [Z.Θ_eq, Edge.spec_map, Zeta.jetΘ]

theorem spec_univ (g) : Edge.spec _ j (Fix.univ D.B Λ T g).1 = Fix.univ D.B R.Λ T g :=
  ((Edge.extends_spec _ j).eq _).trans (congrArg _ (Iwasawa.mapCoeff_of ..))

def jet (t : Bool) : Rep.Sys D R.Λ where
  Θ T := Z.jetΘ T t
  H w := (Z.H w).map Z.f
  b := false
  H_smul w o g m := by rw [← Z.H_eq t, (Z.θ t).H_smul w o g m]
  normRel := by
    have N := (Z.θ t).normRel
    rw [Z.H_eq, Z.b_eq] at N
    refine ⟨fun w a b c => by rw [Polynomial.coeff_map, N.1 w a b c, map_one], fun S T h a b w o e φ fr => ?_⟩
    rw [jet_eq, jet_eq]
    refine (Edge.spec_map Z.f _ _).symm.trans ((congrArg _ (N.2 S T h a b w o e φ fr)).trans ?_)
    simp only [ArtinSoluble.R.Setting.branch, MonoidHom.one_apply, Units.val_one, Polynomial.C_1, one_mul, Polynomial.comp_X]
    rw [map_mul, Fix.at', Fix.at', Polynomial.map_aeval_eq_aeval_map (φ := Z.f) (RingHom.ext fun a => (Edge.spec_algebraMap _ Z.f a).symm), spec_univ]

variable {L} in
theorem through_jet (h : L.geo.AreLines Q) (t) : (jet Z t).Through (pt L F (.id _)) Q :=
  ⟨h.toIsNew, L.modulus, fun i => (line Z h i).1, fun i => (Polynomial.eval_one_map ..).trans (by rw [(line Z h i).2.1, map_zero]), fun _ => rfl,
    fun i => chi_one L F _ (h.frob i).1⟩

variable {L} in
theorem unit_der (h : L.geo.AreLines Q) : IsUnit (∏ i, der Z F (Q i)) := IsUnit.prod_univ_iff.2 fun i => unit_coef L F (line Z h i).2.2

variable {L} in
theorem through (h : L.geo.AreLines Q) (t) : (Z.θ t).Through (pt L F Z.f) Q :=
  ⟨h.toIsNew, L.modulus, fun i => (line Z h i).1, fun i => Z.H_eq t ▸ (line Z h i).2.1, fun _ => by rw [Z.b_eq]; rfl, fun i => chi_one L F Z.f (h.frob i).1⟩

variable {F} in
def Gen (t : Bool) (Q : n → Marked p) (κ : Finset n → F) : Prop :=
  ∀ T (h : L.Covers Q T), ∃ c : Finset n → Fix.𝔸 D.B R.Λ T, (∀ J, (c J).IsOver) ∧
    Z.jetΘ T t = ∑ J, c J * algebraMap _ _ (Expansion.mono (fun i => Iwasawa.of R.Λ (toTorus D.K.toSubgroup T.S (inK _ (Q i).τ)) - 1)
      (fun i => 1 - Iwasawa.of R.Λ (toTorus _ _ (inK _ (Q i).φ))) J) ∧
    ∀ J, algebraMap _ _ (Edge.map (isHom L h.sub) (.id R.Λ) (c J)) = Z.eul L Q T • κ J

theorem form_eq {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : Finset n → S') (x y : n → S) :
    ∑ J, c J * f (Expansion.mono (fun i => x i - 1) (fun i => 1 - y i) J) = Expansion.form c (fun i => f (x i) - 1) fun i => 1 - f (y i) := by
  simp [Expansion.form, Expansion.mono]

theorem exists_gen (h : L.geo.AreLines Q) (t) : ∃ κ : Finset n → F, Gen Z L t Q κ := by
  obtain ⟨u, hu⟩ := unit_der Z F h
  refine ⟨fun J => u⁻¹.1 * (jet Z t).toLead.lead (S := lev L) (pt L F (.id _)) Q J, fun T k => ?_⟩
  have ov (U : Lev D.K) (le : L.T ⊆ U.S) : ((jet Z t).Θ U).IsOver := Edge.isOver_map _ _ (Z.mv.isOver _ (wide Z L le).sub t)
  obtain ⟨c, o, e, v⟩ := (through_jet Z F h t).thru.exists_over ov (Lead.plus_le k.sub k.mem) (((jet Z t).toLead_Ω (S := lev L) L.modulus k.sub).2 k.good)
  simp only [← Rep.univ_inK_eq_u] at e
  rw [Rep.Sys.toLead_eul _ (Lead.ps _ _)] at v
  refine ⟨c, o, e.trans (form_eq ..).symm, fun J => ?_⟩
  rw [Algebra.smul_def, eul_eq Z L F (.id _) (jet Z t) rfl fun _ => Polynomial.map_id.symm, ← hu, mul_assoc, u.mul_inv_cancel_left]
  exact (pt_lower L F (.id _) k.sub _).symm.trans (v J)

theorem tw_eq : Rep.tw (pt L F Z.f) false (L.geo.ρ.base F) = L.geo.univ.base F := by
  ext g i j
  show (1 * (Fix.chi (pt L F Z.f) g).1) * algebraMap R.Λ F _ = algebraMap (Iwasawa R.Λ L.G) F (Iwasawa.of R.Λ (L.tor g) * algebraMap R.Λ _ _)
  rw [one_mul, pt_chi, map_mul, ← IsScalarTower.algebraMap_apply]

theorem regular (k : Type) [Field k] [Algebra F k] [Algebra (Iwasawa R.Λ L.G) k] [IsScalarTower (Iwasawa R.Λ L.G) F k] :
    Rep.Regular (K := D.K) (Iwasawa R.Λ L.G) ((L.geo.univ.base F).base k) L.T := by
  obtain ⟨v, hv, -⟩ := L.τ_mem
  let f := (algebraMap F k).comp (algebraMap R.Λ F)
  let χ (g : L.G) : k := algebraMap F k (algebraMap _ F (Iwasawa.of R.Λ g))
  have val (g) : (L.geo.univ.base F).base k g = χ (L.tor g) • (L.geo.ρ g).map f := by
    ext i j
    show algebraMap F k (algebraMap (Iwasawa R.Λ L.G) F (Iwasawa.of R.Λ (L.tor g) * algebraMap R.Λ _ _)) = _
    rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply R.Λ]; rfl
  have rep : L.geo.univ.IsRep (Iwasawa R.Λ L.G) L.T := ((L.geo.rep.mono (pR_subset_level L)).localHom (algebraMap _ (Iwasawa R.Λ L.G))).twist
    ((ArtinSoluble.R.Main.isCont_univChar (p := p)).comp L.tor.continuous) fun g m => (congrArg (Iwasawa.univChar _ _) (L.tor_unr g m)).trans (map_one _)
  refine ⟨L.site.odd, L.geo.complex, L.level, ⟨v, hv.1, hv.2 ∘ .inl⟩, (rep.base F).base k, ?_, fun w hw => ?_⟩
  · have this (M : Matrix (ZMod p) (ZMod p) A) : (IsJet.r (C := C)).mapMatrix M ∈ Submodule.span C (.range (L.geo.ρ.map L.geo.ι₀)) := by
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b) (fun a _ _ b => ?_) (L.geo.spans.ge (x := M) trivial)
      · rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g, rfl⟩
      · convert Submodule.smul_mem _ (IsJet.r (C := C) a) b using 1; ext; simp
    obtain ⟨e, he⟩ := Gram.exists_det_ne_zero (L.geo.ρ.map L.geo.ι₀) (eq_top_iff.2 fun M _ => by convert this (M.map (algebraMap C A)) using 1; ext; simp)
    have gram {B : Type} [CommRing B] (f : R.Λ →+* B) : (Gram.gram fun i => (L.geo.ρ (e i)).map f).det = f ((Det.of L.geo.ρ).gram e).det := by
      rw [← Det.det_gram_map, Det.map_of, Det.gram_of]; rfl
    have := Gram.span_eq_top (e := fun i => (L.geo.ρ (e i)).map f)
      (by rw [gram]; exact (unit_coef L F (isUnit_of_red (C := C) ((gram L.geo.ι₀).symm.trans_ne he))).map (algebraMap F k))
    refine eq_top_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)) this
    exact (Submodule.smul_mem_iff_of_isUnit _ (show IsUnit (χ (L.tor (e i))) from (((Group.isUnit _).map _).map _).map _)).1 (Submodule.subset_span ⟨_, val _⟩)
  obtain ⟨g, hg, ne⟩ := L.nonsplit w hw
  have key (V : MatRep D.GK (ZMod p) k) {t} (ne : t ≠ 1) (M : Matrix (ZMod p) (ZMod p) R.Λ) (e : V g = χ t • M.map f) : localInv V.lin w = ⊥ := by
    refine eq_bot_iff.2 fun x hx => Matrix.eq_zero_of_mulVec_eq_zero (M := 1 - V g) (Eq.trans_ne ?_
      ((unit_aeval L F ne M.eval_charpolyRev).map (algebraMap F k)).ne_zero) (by rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]; exact (hx g hg).symm)
    rw [e, Matrix.charpolyRev, AlgHom.map_det, RingHom.map_det, map_sub, map_sub, map_one, map_one]
    refine congrArg (fun M => Matrix.det (1 - M)) (Matrix.ext fun i j => ?_)
    show _ = algebraMap F k (Polynomial.aeval _ (.X * Polynomial.C (M i j)))
    rw [map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
  obtain ⟨c, -⟩ := exists_padic R
  refine ⟨key _ ne _ (val g), key _ (inv_ne_one.2 ne) (c (eps p g) • (L.geo.ρ g⁻¹).transpose) ?_⟩
  rw [MatRep.tate_apply, val, map_inv, epsChar_eq rep.p_mem ((algebraMap R.Λ _).comp c), Matrix.transpose_smul, smul_comm,
    IsScalarTower.algebraMap_apply (Iwasawa R.Λ L.G) F k, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R.Λ]
  congr 1; ext; exact (f.map_mul _ _).symm

variable {Z L F} {t : Bool} {κ : Finset n → F}

theorem Gen.isKur (k : Gen Z L t Q κ) (h : L.geo.AreLines Q) : (Z.θ t).IsKurihara₂ (pt L F Z.f) Q fun J => (∏ i, der Z F (Q i)) * κ J := by
  obtain ⟨d, hd⟩ := (through Z F h t).exists_isKur
  have eul (T) := eul_eq (T := T) (Q := Q) Z L F (.id _) (jet Z t) rfl fun _ => Polynomial.map_id.symm
  refine ((through_jet Z F h t).unique (d := d) (fun T le good mem => ?_) fun T le good mem => ?_).subst hd
  · obtain ⟨s, c, u, e, v⟩ := hd T le good mem
    have this (r) : (pt L F (.id _)).comp (Fix.lower D.B le) (Edge.spec _ Z.f r) = (pt L F Z.f).comp (Fix.lower D.B le) r := by
      simp only [RingHom.comp_apply, pt_lower]; exact congrArg (algebraMap _ F) (Edge.map_map Z.f _ _ _ (isHom L le) r)
    refine ⟨Edge.spec _ Z.f s, fun J => Edge.spec _ Z.f (c J), by rwa [this], ?_, fun J => ?_⟩
    · rw [show (jet Z t).Θ T = _ from jet_eq Z t, ← map_mul, e, Expansion.map_form]; simp only [map_sub, map_one, spec_univ]
    · rw [this, this, (unit_der Z F h).mul_right_cancel ((eul T).symm.trans (eul_eq Z L F Z.f _ (Z.b_eq t) fun _ => by rw [Z.H_eq]))]
      exact v J
  · obtain ⟨c, -, e, v⟩ := k T ⟨le, good, mem⟩
    have := Expansion.HasExpansion.of_eq ((pt L F (.id _)).comp (Fix.lower D.B le)) (e.trans (form_eq ..))
    simp only [RingHom.comp_apply, pt_lower, v, Algebra.smul_def, eul, mul_assoc] at this
    exact this

theorem Gen.shrink (k : Gen Z L t Q κ) (h : L.geo.AreLines Q) {m : Type} [Fintype m] [DecidableEq m] (e : m ↪ n) :
    L.geo.AreLines (Q ∘ e) ∧ ∀ κ', Gen Z L t (Q ∘ e) κ' → ∀ J, κ' J = κ (J.map e) := by
  have h' : L.geo.AreLines (Q ∘ e) := ⟨((through Z F h t).thru.comp e).new, fun _ => h.unr _, fun _ => h.frob _⟩
  refine ⟨h', fun κ' k' J => (unit_der Z F h).mul_left_cancel ?_⟩
  rw [(through Z F h t).shrink e (k.isKur h) (k'.isKur h') J, ← mul_assoc, ← Finset.prod_compl_mul_prod (Finset.univ.map e), Finset.prod_map]
  simp only [pt_coef, Z.H_eq, der, Function.comp]

theorem Gen.theta_mem_forms_genericPoint (k : Gen Z L true Q κ) (h : L.geo.AreLines Q) {e : Iwasawa R.Λ L.G} {θ : Finset n → L.E.𝔸 R.Λ}
    (eq : ∀ J, algebraMap _ _ (θ J) = e • κ J) (ne : ∃ J, ¬ IsNilpotent (θ J)) : algebraMap _ F ∘ θ ∈
      Rep.forms (K := D.K) (Iwasawa R.Λ L.G) (L.geo.univ.base F) L.T Q (L.geo.rows (algebraMap R.Λ F) Q) := by
  have := isLocalRing L F
  have : CA.IsCNL (Iwasawa R.Λ L.G) := {}
  have good := L.good 1 (one_mem _); have root := Z.root 1 (one_mem _); have thr := L.through 1 (one_mem _)
  simp only [one_mul, inv_one, mul_one] at good root thr
  rw [inK_of_mem good.1] at root thr
  have up : IsUnit (p : F) := map_natCast (algebraMap R.Λ F) p ▸ unit_coef L F
    (by simpa using (NeZero.ne (p : PadicAlgCl p)).isUnit.map (algebraMap _ A))
  have t := through Z F h true
  obtain ⟨v, hv, hτ⟩ := L.τ_mem
  have sound : Rep.Sound (pt L F Z.f) ⟨_, good.1⟩ false (Iwasawa R.Λ L.G) (L.geo.ρ.base F) _ :=
    { good := L.modulus
      base := ⟨(Iwasawa.push R.Λ (L.proj (lev L))).toRingHom.comp (Iwasawa.mapCoeff _ Z.f), ⟨fun a u => by
        rw [Iwasawa.isUnit_iff (p := p)] at u ⊢; simpa using u⟩, pt_meas L F Z.f⟩
      rep := (L.geo.rep.base F).extend _
      regular := by rw [tw_eq]; exact regular L F _
      ram := ⟨v, hv, _, hτ, fun n pos => by
        obtain ⟨χ, c⟩ := L.nonempty
        rw [pt_chi]
        simpa using (unit_aeval L F (g := L.tor L.τ) (fun e => L.clean_τ χ c (by simp [e])) (P := 1 - .X ^ n) (by simp [pos.ne'])).neg⟩
      through := chi_one L F Z.f thr
      branch := rfl
      line := L.geo.line ⟨_, good.1⟩ ⟨thr, 1, one_mem _, by simp⟩ F (algebraMap R.Λ F) up }
  obtain ⟨d, kurihara₂, -, mem⟩ := Z.tie ⟨_, good.1⟩ ⟨good, R.eps_γ, by rw [L.B_eq]; exact R.ell_γ, root⟩ (lev L) (Iwasawa R.Λ L.G) F (pt L F Z.f) (L.geo.ρ.base F) _
    (by rw [show (pt L F Z.f).comp (algebraMap _ _) = (algebraMap _ F).comp Z.f from RingHom.ext (pt_coef L F Z.f), ← Det.map_map, Z.ρ_eq L.le, Det.map_of]; rfl)
    (by rw [Z.b_eq]; exact sound) n Q (L.geo.rows (algebraMap R.Λ F) Q)
    { t with
      unr := h.unr
      ell i := by have := L.ell (inK _ (Q i).φ); rw [(h.frob i).1, map_one, inK_of_mem (h.deep i).isFrob.1] at this; exact this.symm
      line i := L.geo.line _ (h.frob i) F (algebraMap R.Λ F) up }
  obtain rfl := t.unique (k.isKur h) kurihara₂
  obtain ⟨u, hu⟩ := unit_der Z F h
  rw [Z.b_eq, tw_eq, ← hu] at mem
  simp only [Algebra.smul_def] at eq
  convert Rep.Polar.smul_mem_forms L.geo.complex (algebraMap _ F e * u⁻¹.1)
    (mem (.inr (ne.imp fun J n => u.isUnit.mul (isUnit_of_mul_isUnit_right (eq J ▸ unit_of L F n))))) using 1
  ext J; simp [eq, mul_assoc]

end ArtinSoluble.L.Crys.Root.KuriharaTheta
