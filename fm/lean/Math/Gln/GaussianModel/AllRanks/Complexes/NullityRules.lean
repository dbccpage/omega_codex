import Gln.GaussianModel.AllRanks.Complexes.Defs

noncomputable section
namespace Grand
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Serre
open RamanujanBound.Descent (cone tri_cone ext_cone)

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'} {R : Type} [Ring R] {K L : GradedComplex 𝒜 R} {Z : Set (Form 𝒜)} {Z' : Set (Form 𝒜')}

attribute [local instance] HasDerivedCategory.standard

theorem GradedComplexes.saturated_iff_of_isoMod {u : K ⟶ L} (h : IsoMod (𝔸.torsion R) u) {a} (s : 𝔸.Saturated L a) :
    𝔸.Saturated K a ↔ ∀ j, IsIso ((PartCohomology 𝒜 R a j).map u) := forall_congr' fun j => by
  have := s j; have := 𝔸.isIso_HC h a j
  rw [← isIso_comp_right_iff _ ((𝔸.ComplexHypercohomology R a j).map u), ← NatTrans.naturality, isIso_comp_right_iff]

namespace AxesMap
variable (f : AxesMap 𝔸' 𝔸)

abbrev res (R : Type) [Ring R] := GrMod.restrictF (ModuleCat.{0} R) f.deg f.ring f.mem

abbrev restrictComplex₂ (R : Type) [Ring R] : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜' R := (f.res R).mapHomologicalComplex _

theorem exists_local (K : GradedComplex 𝒜 R) :
    ∃ (L : GradedComplex 𝒜 R) (u : K ⟶ L), IsoMod (𝔸.torsion R) u ∧ (∀ a, 𝔸.Saturated L a) ∧ ∀ a, 𝔸'.Saturated ((f.restrictComplex₂ R).obj L) a := by
  let y (p : Fin (r + 1) × Fin (r' + 1)) : Form 𝒜 :=
    ⟨_, _, SetLike.mul_mem_graded (𝔸.mem p.1) (f.mem _ _ (𝔸'.mem p.2)), fun z => (𝔸.central _ z).mul_left (f.central _ z)⟩
  let l := Finset.univ.toList.map y
  have inv {p} {M : GrMod 𝒜 (ModuleCat.{0} R)} (h : Inverts (y p).g (y p).x M) :
      Inverts 𝔸.h (𝔸.x p.1) M ∧ Inverts (f.deg 𝔸'.h) (f.ring (𝔸'.x p.2)) M := by
    rw [inverts_iff (y p).mem] at h
    rw [inverts_iff (𝔸.mem _), inverts_iff (f.mem _ _ (𝔸'.mem _))]
    have e (x : B) := Module.End.isUnit_iff (Pairing.Tot.act M x)
    exact (((𝔸.central ..).map (Pairing.Tot.act M)).isUnit_mul_iff.1 (map_mul (Pairing.Tot.act M) .. ▸ (e _).2 h)).imp (e _).1 (e _).1
  have tor {M : GrMod 𝒜 (ModuleCat.{0} R)} (h : ∀ p, nilp R (y p).x M) : 𝔸.torsion R M := fun i => by
    obtain ⟨n, m⟩ := f.noZero i
    obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    refine nilp_of_mem (Set.forall_mem_range.2 fun j => (y (i, j)).central) (Set.forall_mem_range.2 fun j => h (i, j)) (n := n + 1)
      (Ideal.mem_span_range_iff_exists_fun.2 ⟨c, ?_⟩)
    simp only [y, pow_succ, ← e, Finset.sum_mul, mul_assoc, (𝔸.central i _).eq]
  refine ⟨_, (Cech.on R l).η K, fun j => ?_, 𝔸.saturated_of_loc (Cech.induction K _ ?_), 𝔸'.saturated_of_loc ?_⟩
  · have k p := Cech.isoMod_on (l := l) (z := y p) K (List.mem_map_of_mem (by simp)) j
    exact ⟨tor fun p => (k p).1, tor fun p => (k p).2⟩
  · exact List.forall_mem_map.2 fun p _ K h => 𝔸.loc_of_inverts (𝔸.form p.1) (fun _ t => t _) fun n => (inv (h n)).1
  have e (K : GradedComplex 𝒜 R) := (𝔸'.loc R).prop_iff_of_iso ((f.res R).mapDerivedCategoryFactors.app K)
  refine (e _).1 <| Cech.induction K ((𝔸'.loc R).inverseImage (f.res R).mapDerivedCategory) <| List.forall_mem_map.2 fun p _ K h =>
    (e _).2 <| 𝔸'.loc_of_inverts (𝔸'.form p.2) (fun _ t => t _) fun n a b w => ?_
  convert (inv (h n)).2 (f.deg a) (f.deg b) (by simp [← w]) using 0
  exact iff_of_eq (congrArg IsIso ((K.X n).restrict_act _ _ f.mem (eq_sub_of_add_eq w ▸ 𝔸'.mem _)))

def Affine : Prop := ∀ j, ∃ n : ℕ, f.ring (𝔸'.x j) ^ n ∈ Ideal.span (.range 𝔸.x)

variable {f}

theorem Affine.saturated_iff (h : f.Affine) {a} : 𝔸'.Saturated ((f.restrictComplex₂ R).obj K) a ↔ 𝔸.Saturated K (f.deg a) := by
  obtain ⟨L, u, i, s, s'⟩ := f.exists_local K
  refine (GradedComplexes.saturated_iff_of_isoMod (i.map (f.res R) fun M t j a m => ?_) (s' a)).trans (GradedComplexes.saturated_iff_of_isoMod i (s _)).symm
  refine (nilp_of_mem (Set.forall_mem_range.2 𝔸.central) (Set.forall_mem_range.2 t) (h j).choose_spec _ m).imp fun n z b => ?_
  have k := SetLike.pow_mem_graded n (𝔸'.mem j)
  by_cases e : n • 𝔸'.h + a = b
  · exact congr($(M.restrict_act _ _ f.mem (eq_sub_of_add_eq e ▸ k)) m).trans (by rw [map_pow]; exact z _)
  · rw [GrMod.act_of_ne _ k e]; rfl

theorem Affine.good_iff (h : f.Affine) {M a} : 𝔸'.Good ((f.res R).obj M) a ↔ 𝔸.Good M (f.deg a) :=
  have e := (HomologicalComplex.singleMapHomologicalComplex (f.res R) (.up ℤ) 0).app M
  .trans ⟨(·.of_iso e.symm), (·.of_iso e)⟩ h.saturated_iff

end AxesMap

namespace GradedComplexes
variable [BigLength R] {E F : 𝔸.Large R} {x : Subring.center B} {g : G} {P : G → ℝ}

theorem times_eq_zero_iff (i : E ≅ (𝔸.Q R).obj K) : E.times x g = 0 ↔ (𝔸.Q R).map (((toTwistF _ _ x g).mapHomologicalComplex _).app K) = 0 := by
  rw [← cancel_mono ((Model.twist g).on i).hom, ← cancel_epi i.hom, zero_comp, comp_zero]
  exact (Strict.toTwist i).congr_left

theorem isIso_iff_of_saturated (s : ∀ a, 𝔸.Saturated K a) (t : ∀ a, 𝔸.Saturated L a) (u : K ⟶ L) :
    IsIso ((𝔸.Q R).map u) ↔ ∀ a j, elen ((PartCohomology 𝒜 R a j).obj (CochainComplex.mappingCone u)) = 0 := by
  simp only [(𝔸.isTri_cone u).isIso_left, Large.isZero_iff, cohomologyLength_of_saturated₂ ((saturated_three (Serre.isTri_cone u)).2.2 (s _) (t _))]

theorem exists_homotopy {u : K ⟶ L} (h : (𝔸.Q R).map u = 0) : ∃ (M : GradedComplex 𝒜 R) (s : L ⟶ M), IsIso ((𝔸.Q R).map s) ∧ Nonempty (Homotopy (u ≫ s) 0) := by
  obtain ⟨⟨M⟩, ⟨s : L ⟶ M⟩, w, e⟩ := ((𝔸.null R).trW.map_eq_iff_postcomp (𝔸.LargeLocalisation R) ((HomotopyCategory.quotient _ _).map u) 0).1
    (h.trans (Functor.map_zero ..).symm)
  exact ⟨M, s, Localization.inverts (𝔸.LargeLocalisation R) _ _ w, ⟨HomotopyCategory.homotopyOfEq _ _ (e.trans zero_comp)⟩⟩

theorem exists_push (f : AxesMap 𝔸' 𝔸) (E : 𝔸.Large R) : ∃ E' : 𝔸'.Large R, (∀ a, E'.hl a = E.hl (f.deg a)) ∧
    ∀ (y : Form 𝒜) (y' : Form 𝒜'), y.g = f.deg y'.g → y.x = f.ring y'.x → Nil y E → Nil y' E' := by
  have iso {K L : GradedComplex 𝒜 R} {u : K ⟶ L} (h : IsoMod (𝔸.torsion R) u) : IsIso ((𝔸.Q R).map u) :=
    (isIso_Q_iff _).2 fun j => (h j).imp negligible_of_torsion negligible_of_torsion
  obtain ⟨K, u, h, s, s'⟩ := f.exists_local E.cx
  have := iso h
  have i := E.complexIso ≪≫ asIso ((𝔸.Q R).map u)
  refine ⟨(𝔸'.Q R).obj ((f.restrictComplex₂ R).obj K), fun a => funext fun j => by rw [cohomologyLength_congr₂ i, cohomologyLength_of_saturated₂ (s _), cohomologyLength_of_saturated₂ (s' _)]; rfl, fun y y' d e => .imp fun n z => ?_⟩
  replace d : f.deg (n • y'.g) = n • y.g := by rw [map_nsmul, d]
  have c a : f.deg (a + n • y'.g) = f.deg a + n • y.g := by rw [map_add, d]
  let τ : f.res R ⋙ GrMod.twistF 𝒜' _ (n • y'.g) ≅ GrMod.twistF 𝒜 _ (n • y.g) ⋙ f.res R :=
    NatIso.ofComponents (fun M => Hom.isoMk' (fun a => castIso M (c a)) fun a b _ m => Hom.cast_comm M (c a) (c b) (M.restrict_act _ _ f.mem (by simpa))
      ((M.twist _).restrict_act _ _ f.mem m) rfl) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm
  let t := (NatIso.mapHomologicalComplex τ _).app K
  obtain ⟨M, v, _, ⟨H⟩⟩ := exists_homotopy ((times_eq_zero_iff i).1 z)
  obtain ⟨N, w, h, p, p'⟩ := f.exists_local M
  have := iso h
  have k := (isIso_iff_of_saturated (fun _ => saturated_twist.2 (s _)) p (v ≫ w)).1 (by rw [Functor.map_comp]; exact IsIso.comp_isIso' ‹_› ‹_›)
  have k := (isIso_iff_of_saturated (fun _ => (saturated_twist.2 (s' _)).of_iso t) p' ((f.restrictComplex₂ R).map (v ≫ w))).2 fun a j =>
    (objectLength_congr ((PartCohomology 𝒜' R a j).mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso (v ≫ w) (f.res R)))).symm.trans (k (f.deg a) j)
  have q : ((toTwistF _ _ (y'.cen ^ n) (n • y'.g)).mapHomologicalComplex _).app ((f.restrictComplex₂ R).obj K) ≫ t.hom =
      (f.restrictComplex₂ R).map (((toTwistF _ _ (y.cen ^ n) (n • y.g)).mapHomologicalComplex _).app K) :=
    HomologicalComplex.hom_ext _ _ fun j => GrMod.hom_ext fun a => ((K.X j).restrict_act _ _ f.mem (y'.pow_mem n (by simp)) =≫ _).trans <|
      (act_comp_one _ (c a) _).trans (congrArg ((K.X j).act _ _) (by simp [e]))
  refine (times_eq_zero_iff (.refl _)).2 (zero_of_comp_mono ((𝔸'.Q R).mapIso t).hom (((𝔸'.Q R).map_comp ..).symm.trans (((𝔸'.Q R).congr_map q).trans ?_)))
  refine @zero_of_comp_mono _ _ _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ k) (((f.restrictComplex₂ R ⋙ 𝔸'.Q R).map_comp ..).symm.trans ?_)
  rw [← Category.assoc]
  exact ((𝔸'.LargeLocalisation R).congr_map (HomotopyCategory.eq_of_homotopy _ _ ((f.res R).mapHomotopy (H.compRight w)))).trans
    (((f.restrictComplex₂ R ⋙ 𝔸'.Q R).congr_map zero_comp).trans (Functor.map_zero ..))

theorem isFin_of_homologyLength_lt_top (h : ∀ n ≤ r, finiteSupportSum (E.hl (n • 𝔸.h)) < ⊤) : isFin _ E := by
  have k : ∀ d ≤ r + 1, finiteSupportSum (E.first d) < ⊤ := fun d => by
    induction d with
    | zero => unfold first; simp
    | succ d ih =>
      intro l; unfold first; simp only [Finset.sum_range_succ]
      exact esum_add_le.trans_lt (ENNReal.add_lt_top.2 ⟨ih (by omega), h d (by omega)⟩)
  exact E.esize_eq_esum_first.trans_lt (k _ le_rfl)

@[simp] theorem chi_twist (a) : ((𝔸.twist R g).obj E).chi a = E.chi (a + g) := by simp [chi]

theorem chi_of_isZero (h : IsZero E) : E.chi = 0 := by ext; simp [chi, Large.isZero_iff.1 h]

theorem chi_congr (e : E ≅ F) : E.chi = F.chi := by ext; simp [chi, cohomologyLength_congr₂ e]

theorem fin_cone (h : isFin _ E) (f : E ⟶ (𝔸.twist R g).obj E) : isFin _ (cone f) := (ext_cone f).fin₃ h (KeepsFin.fin h)

theorem chi_cone (h : isFin _ E) (f : E ⟶ (𝔸.twist R g).obj E) : (cone f).chi = fwdDiff g E.chi := funext fun a => by
  have := chi_add (ext_cone f) h (fin_cone h f) a
  rw [chi_twist] at this
  simp [fwdDiff, this]

theorem nil_cone (y : Form 𝒜) (E : 𝔸.Large R) : Nil y (cone (E.times y.cen y.g)) := .cone (n := 1) (tri_cone _) (pow_one _) (one_smul ..)

theorem nil_cone' {y : Form 𝒜} (h : Nil y E) (f : E ⟶ (𝔸.twist R g).obj E) : Nil y (cone f) := .ext (ext_cone f).rot h.twist h.shift

theorem koszul_induction (h : 𝔸.NoZero (Form.x '' Z)) : ∃ n, ∀ (R : Type) [Ring R] [BigLength R] (P : ℕ → 𝔸.Large R → Prop),
    (∀ E, IsZero E → P 0 E) → (∀ k E, ∀ y ∈ Z, P k (cone (times E y.cen y.g)) → P (k + 1) E) → ∀ E, P n E := by
  classical
  choose m h using h
  choose T l h using fun i => Submodule.mem_span_finite_of_mem_span (h i)
  refine ⟨(Finset.univ.biUnion T).card, fun R _ _ P zero step E => ?_⟩
  have key (S : Finset B) (l : ↑S ⊆ Form.x '' Z) (E : 𝔸.Large R) (n : ∀ z ∈ Finset.univ.biUnion T, z ∉ S → ∃ y : Form 𝒜, y.x = z ∧ Nil y E) : P S.card E := by
    induction S using Finset.induction generalizing E with
    | empty =>
      exact zero _ (isZero_of_nil (s := Finset.univ.biUnion T) (fun i => ⟨_, Ideal.span_mono (Finset.subset_biUnion_of_mem T (by simp)) (h i)⟩)
        fun z m => n z m (by simp))
    | insert z S m ih =>
      obtain ⟨y, k, rfl⟩ := l (S.mem_insert_self z)
      rw [S.card_insert_of_notMem m]
      refine step _ _ y k (ih (fun _ m => l (S.mem_insert_of_mem m)) _ fun z a b => ?_)
      by_cases e : z = y.x
      · exact ⟨y, e.symm, nil_cone y E⟩
      · exact (n z a (by simp [e, b])).imp fun _ => .imp_right (nil_cone' · _)
  exact key _ (by simpa using l) E fun _ => absurd

theorem exists_forms (𝔸 : Axes 𝒜 r) [FineAxes 𝔸] (g : G) : ∃ n : ℕ, 𝔸.NoZero (Form.x '' {y : Form 𝒜 | y.g = g + n • 𝔸.h}) :=
  (FineAxes.central (𝔸 := 𝔸) g).imp fun _ h i => (h i).imp fun _ m => Ideal.span_mono (by exact fun z k => ⟨⟨_, z, k.1, k.2⟩, rfl, rfl⟩) m

open Hilbert in
theorem exists_unipotent (𝔸 : Axes 𝒜 r) [FineAxes 𝔸] :
    ∃ J, Unipotent J ∧ ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R), isFin _ E → J ≤ ann E.chi := by
  let J := ⨅ (R : Type) (_ : Ring R) (_ : BigLength R) (E : 𝔸.Large R) (_ : isFin _ E), ann E.chi
  have key {g} (h : 𝔸.NoZero (Form.x '' {y : Form 𝒜 | y.g = g})) : diff g ∈ J.radical := (koszul_induction h).imp fun n k => by
    simp only [J, Submodule.mem_iInf, mem_ann, ← iterate_eq]
    exact fun R _ _ => k R (fun n E => isFin _ E → (fwdDiff g)^[n] E.chi = 0) (fun _ z _ => chi_of_isZero z) fun k E y (e : y.g = g) ih f => by
      simpa only [chi_cone f, e, Function.iterate_succ_apply] using ih (fin_cone f _)
  refine ⟨J, fun g => ?_, fun R a b E f => iInf_le_of_le R (iInf₂_le_of_le a b (iInf₂_le E f))⟩
  obtain ⟨n, h⟩ := exists_forms 𝔸 g
  convert sub_mem (key h) (J.radical.mul_mem_left (.single g 1) (key (g := n • 𝔸.h) fun i =>
    ⟨n, Ideal.subset_span ⟨⟨_, _, SetLike.pow_mem_graded n (𝔸.mem i), fun z => (𝔸.central i z).pow_left n⟩, rfl, rfl⟩⟩)) using 1
  simp [diff, mul_sub, AddMonoidAlgebra.single_mul_single]

def hilbert [FineAxes 𝔸] (E : 𝔸.Mod R) : PolyFun G :=
  ⟨E.obj.chi, let ⟨_, u, l⟩ := exists_unipotent 𝔸; fun g => Ideal.radical_mono (l R _ E.property) (u g)⟩

@[simp] theorem coe_hilbert [FineAxes 𝔸] (E : 𝔸.Mod R) : ⇑(hilbert E) = E.obj.chi := rfl

theorem hilbert_additive [FineAxes 𝔸] : TriAdditive (hilbert (𝔸 := 𝔸) (R := R)) := fun _ _ _ t => PolyFun.ext fun a => chi_additive 𝔸 R a t

theorem hilbert_twist [FineAxes 𝔸] (E : 𝔸.Mod R) : hilbert ((FinPart.map (𝔸.twist R g)).obj E) = .shift g (hilbert E) := PolyFun.ext chi_twist

theorem isClass_hilbert [FineAxes 𝔸] [Algebra ℚ R] (E : 𝔸.Mod R) (h : ∀ y ∈ Z, Nil y E.obj) : IsClass 𝔸 Z (hilbert E) := ⟨R, _, ‹_›, _, _, E.2, h, rfl⟩

theorem IsClass.cone (h : IsClass 𝔸 Z P) (y : Form 𝒜) : IsClass 𝔸 (insert y Z) (fwdDiff y.g P) := by
  obtain ⟨R, _, _, _, E, f, n, rfl⟩ := h
  exact ⟨R, _, ‹_›, _, _, fin_cone f _, Set.forall_mem_insert.2 ⟨nil_cone y E, fun z m => nil_cone' (n z m) _⟩, chi_cone f _⟩

end GradedComplexes

open GradedComplexes MvPolynomial
variable {ζ : MvPolynomial G ℝ}

theorem nullOn_mono : Monotone (nullOn 𝔸) := fun _ _ l _ h P ⟨R, a, b, c, E, f, n, e⟩ => h P ⟨R, a, b, c, E, f, fun y m => n y (l m), e⟩

theorem X_add_mem_nullOn (a b : G) : X (a + b) - X a - X b ∈ nullOn 𝔸 Z := fun P _ => by rw [sub_sub, sub_smul, PolyFun.X_add_smul, sub_self]

theorem X_mul_mem_nullOn {y : Form 𝒜} (h : ζ ∈ nullOn 𝔸 (insert y Z)) : X y.g * ζ ∈ nullOn 𝔸 Z := fun P c => by
  obtain ⟨ξ, e⟩ := P.exists_X_smul_eq y.g
  rw [mul_comm, mul_smul, e, smul_comm, h _ (c.cone y), smul_zero]

theorem mem_nullOn_of_noZero (h : 𝔸.NoZero (Form.x '' Z)) : ζ ∈ nullOn 𝔸 Z := by
  rintro P ⟨R, _, _, _, E, -, n, e⟩
  rw [DFunLike.coe_injective (a₂ := (0 : PolyFun G)) (e.symm.trans (chi_of_isZero (isZero_of_nil h fun _ ⟨y, m, e⟩ => ⟨y, e, n y m⟩))), smul_zero]

theorem AxesMap.rename_mem_nullOn (f : AxesMap 𝔸' 𝔸) {ζ} (h : ζ ∈ nullOn 𝔸' Z') (l : ∀ y' ∈ Z', ∃ y ∈ Z, y.g = f.deg y'.g ∧ y.x = f.ring y'.x) :
    rename f.deg ζ ∈ nullOn 𝔸 Z := by
  rintro P ⟨R, _, _, _, E, fin, n, e⟩
  ext g
  obtain ⟨E', k, n'⟩ := exists_push f ((𝔸.twist R g).obj E)
  have := h (.comap f.deg g P) ⟨R, _, ‹_›, _, E', isFin_of_homologyLength_lt_top fun _ _ => k _ ▸ esum_cohomologyLength_lt_top (KeepsFin.fin fin) _,
    fun y' m => let ⟨y, m, a, b⟩ := l y' m; n' y y' a b (n y m).twist, by ext; simp [← e, chi, k]⟩
  simpa [PolyFun.smul_comap] using congr($this 0)

end Grand
