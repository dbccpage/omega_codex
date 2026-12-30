import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.GaloisKatzComparison
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitMap
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stage
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
open scoped Classical
open NumberField Filter Topology
namespace ArtinAllFields.Zeta.ZetaKatzMeasure
open ArtinSoluble ArtinSoluble.Z Iwasawa
open ArtinSoluble.C.Zeta (grp pl place_surjective_of_field)
open ArtinSoluble.Z.K (Witt CMTypeData Af)
open Pat (KroneckerClassFamily Qt pw)
variable {p : ℕ} [hp : Fact p.Prime] {E₀ : Type} [Field E₀] [NumberField E₀] {B : Base p} {star : Bool} {ι : E₀ →+* Qb} {X : CMTypeData E₀ p} {E : ImagQuad p}
  {F : Fld E} (S : F.Lev)

theorem side_eq (h : ∀ u, Place.ofQ p u ∈ E.P ↔ u ∈ B.P star) (m) : (F.side m).P = F.under m '' B.P star := by
  rw [← show F.under m ⁻¹' (F.side m).P = B.P star from Set.ext fun u => (under_side F m u).trans (h u)]
  exact (Set.image_preimage_eq _ (place_surjective_of_field _)).symm

variable (E) in
theorem exists_kroneckerClassFamily (odd : p ≠ 2) : ∃ κ : KroneckerClassFamily E (Witt p), Nonempty κ.Std := by
  obtain ⟨j⟩ : Nonempty (ℂ ≃+* PadicAlgCl p) := by
    have c : Cardinal.mk (PadicAlgCl p) = .continuum := by
      refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le ?_ Cardinal.aleph0_le_continuum))
        ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] _).injective))
      exact Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans (by simp))
    exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (by simp [Cardinal.aleph0_lt_continuum]) (Cardinal.eq.1 (by simp [c]))
  obtain ⟨B, std, -, hE⟩ := exists_base E odd j
  obtain ⟨star, hP⟩ := exists_side hE
  obtain ⟨k, _, hk⟩ := C.Zeta.exists_field (G := B.E.toSubgroup) B.E.isOpen
  obtain ⟨X, χ, q, b⟩ := exists_cm std star hk
  obtain ⟨μ, h⟩ := q.exists_katz
  obtain ⟨κ₀, symbol⟩ := (h.isSczech q).exists_kron q (h.hasResidue q)
  have ex (F : Fld E) (m) : ∃ _ : Algebra k (F.StageField m), ∀ a, F.toAlgebraicClosure m (algebraMap k _ a) = algebraMap k Qb a :=
    ⟨(IntermediateField.inclusion (((IntermediateField.le_iff_le _ _).2 ((grp_le hE F m).trans hk.ge)).trans
      (InfiniteGalois.fixedField_fixingSubgroup (F.field m)).le)).toRingHom.toAlgebra, fun _ => rfl⟩
  choose alg toQb using ex
  have side (F : Fld E) (m) : (F.side m).P = Kron.above _ X.conn :=
    let : Algebra k (F.field m) := alg F m
    (side_eq hP m).trans (b.above_eq (k := F.field m) q.split (toQb F m)).symm
  have basis (F : Fld E) (m) : Module.Basis (Fin (Cx.deg (F.StageField m))) k (F.StageField m) := Module.finBasisOfFinrankEq _ _ <| by
    have := (F.side m).totallyComplex
    have e := Module.finrank_mul_finrank ℚ k (F.StageField m)
    rw [q.rank, IsTotallyComplex.finrank (F.StageField m)] at e
    rw [Cx.deg, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]; omega
  have ex (F : Fld E) (m) : ∃ κ : Kron p (Cx.deg (F.StageField m)) (F.side m).P (χ.comp (Units.map (Algebra.norm k))), Kron.IsRes (basis F m) κ₀ κ := by
    rw [side]; exact κ₀.exists_res _
  choose κ' res using ex
  choose κ _ eq using fun F m => exists_isStd_kroneckerClass_eq (X := X) (κ := κ' F m) ⟨χ, μ, _, κ₀, q, h, side F m, rfl, res F m, symbol⟩
  exact ⟨κ, ⟨{
    e := .refl _, E₀ := k, ι := algebraMap k Qb, X, χ, μ, κ₀, quad := q, katz := h, symbol, alg, toQb, side, basis, κ', res, eq
    range := fun g => (hE g).trans (SetLike.ext_iff.1 hk _).symm }⟩⟩

theorem setSeq : IsSetSeq S.set fun m => F.under m ⁻¹' S.st m := fun u => by
  refine ((eventually_congr ?_).trans eventually_const).symm
  filter_upwards [(Fld.prime_ofSeq (F.prime (.ofSeq p u)) u).1 rfl, Fld.Lev.mem_st (F.prime (.ofSeq p u)) S] with m a b
  rw [Set.mem_preimage, a, b]; exact Fld.Lev.prime_mem_primes ..

theorem IsBase.hasLim (b : IsBase B star ι X) (I : Inputs B) [alg : ∀ m, Algebra E₀ (F.StageField m)] (hι : ∀ m a, F.toAlgebraicClosure m (algebraMap E₀ _ a) = ι a)
    (le : ∀ m, grp (F.field m) ≤ B.E) {κ : ∀ m, (F.side m).KroneckerData (Witt p)} (std : ∀ m, Kron.IsStd X (κ m))
    {π : ℕ → Form} (hπ : ∀ m, (π m).G = grp (F.field m)) (av : ∀ m, (π m).IsPadicAvatar B.ι 1) : ∃ u : ℕ → (Witt p)ˣ,
    ∀ (A : Type) [CommGroup A] [Finite A] (q : S.LevelClassGroup →* A), IsLocallyConstant q → ∀ c, ∃ z : ℕ → Witt p,
      (∀ m, IsVal (S.st m) (κ m) (fun x => if S.chrCl q m x = c then 1 else 0) (u m * z m)) ∧
        ∀ y, B.HasKatz star π S.set (fun g => if q (S.toCl g) = c then 1 else 0) y → Ultra.HasLim (fun m => (z m).1) y := by
  let alg' (m) : Algebra E₀ (F.field m) := alg m
  choose u H using fun m => b.katz_eq I (F.field m) (hι m) (le m) (std m) (hπ m) (av m)
  refine ⟨u, fun A _ _ q lc c => ?_⟩
  have := Fintype.ofFinite A
  have ch := S.isChrCl lc
  choose z z1 z2 using fun m => H m _ (S.isLev_st m) A (S.chrCl q m) (ch.cls m)
  clear H
  refine ⟨fun m => (u m)⁻¹.1 * z m c, fun m => by rw [Units.mul_inv_cancel_left]; exact z1 m c, fun y ⟨T, k, hT, k1, k2, k3⟩ => ?_⟩
  have fld : IsFieldSeq F.K.toSubgroup fun m => grp (F.field m) := F.ofSeq_mem
  have lev : ∀ᶠ m in NatHyperfilter, C.IsLev p (grp (F.field m)) (T m) := by
    have : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → v ∈ T m := los_eventually_forall fun v hv =>
      (hT v).1 (S.isLevel.pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 hv)))
    filter_upwards [this, hT.isFinPl fld S.isLevel.toIsPrimeSet] with m a b using ⟨b, a⟩
  have key (f : Additive A → ℂ) : ∃ k : ℕ → GQ → ℂ_[p], (∀ s (g : F.G), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, k m (s m) = B.ι (f (.ofMul (q (S.toCl g))))) ∧
      ∀ᶠ m in NatHyperfilter, IsFn (grp (F.field m)) (T m) (k m) ∧ (u m).1.1 * B.katz star (π m) (T m) (k m) = ∑ c, B.ι (f (.ofMul c)) * z m c := by
    induction (AddChar.complexBasis (Additive A)).mem_span f using Submodule.span_induction with
    | zero => exact ⟨0, by simp, .of_forall fun _ => ⟨⟨continuousOn_const, by simp, by simp⟩, by simp⟩⟩
    | add _ _ _ _ a b =>
      obtain ⟨k, a, a'⟩ := a
      obtain ⟨l, b, b'⟩ := b
      exact ⟨k + l, fun s g e => ((a s g e).and (b s g e)).mono fun _ h => by simp [h.1, h.2], (a'.and b').mono fun _ ⟨a, b⟩ =>
        ⟨a.1.comp₂ b.1 _ continuous_add, by simp [mul_add, add_mul, Finset.sum_add_distrib, a.2, b.2]⟩⟩
    | smul t _ _ a =>
      obtain ⟨k, a, a'⟩ := a
      exact ⟨B.ι t • k, fun s g e => (a s g e).mono fun _ h => by simp [h], a'.mono fun _ a =>
        ⟨a.1.comp₂ a.1 (fun x _ => B.ι t * x) (by fun_prop), by simp [mul_left_comm _ (B.ι t), mul_assoc, Finset.mul_sum, a.2]⟩⟩
    | mem f h =>
      obtain ⟨ψ, e⟩ : ∃ ψ : A →* ℂ, ∀ a, f (.ofMul a) = ψ a := h.elim fun ψ e => ⟨ψ.toMonoidHom, fun _ => by rw [← e, AddChar.complexBasis_apply]; rfl⟩
      simp only [e]
      obtain ⟨χ, c1, c2⟩ := exists_charSeq (((B.ι.toMonoidHom.comp ψ).comp q).comp S.toCl.toMonoidHom) ((lc.comp (B.ι ∘ ψ)).comp_continuous S.toCl.continuous)
        (fun w n g m => (congrArg _ (unrOut_toCl w n g m)).trans (map_one ((B.ι.toMonoidHom.comp ψ).comp q))) fld hT
      have fin : ∀ᶠ m in NatHyperfilter, ∀ g ∈ grp (F.field m), χ m g ∈ Set.range (B.ι ∘ ψ) := los_eventually_forall fun s h => (c2 s ⟨_, (fld s).2 h⟩ rfl).mono fun _ e => ⟨_, e.symm⟩
      have fr : ∀ᶠ m in NatHyperfilter, ∀ v ∉ T m, ∃ φ, Z.IsFrob (grp (F.field m)) v φ ∧ χ m φ = B.ι (ψ (S.chrCl q m (Cx.unif (F.under m v)))) := los_eventually_forall fun v n => by
        obtain ⟨φ, f1, f2⟩ := fld.exists_frob v
        have mem : ofSeq p φ ∈ F.G := f2.mem
        filter_upwards [f1, c2 φ ⟨_, mem⟩ rfl, (Fld.prime_ofSeq (F.prime (.ofSeq p v)) v).1 rfl, ch.lim fun m => Cx.unif ((F.prime (.ofSeq p v)).st m)] with m a b c d
        exact ⟨_, a, by rw [c, d, S.isRecCl.frob _ ((hT.not_mem v).2 n) ⟨_, mem⟩ f2]; exact b⟩
      refine ⟨χ, c2, ?_⟩
      filter_upwards [c1, fin, fr, lev, hT.unique (setSeq S)] with m c1 fin fr lev e
      exact ⟨c1.isFn, z2 m _ (e ▸ Set.image_preimage_eq _ (place_surjective_of_field _)) lev ψ _ c1 ((Set.finite_range _).subset (Set.image_subset_iff.2 fin)) fr⟩
  obtain ⟨l, l1, l2⟩ := key fun a => if a.toMul = c then 1 else 0
  refine .of_approx fun r pos => ⟨_, _, k3, by simp [pos.le], ?_⟩
  have near : ∀ᶠ m in NatHyperfilter, ∀ g ∈ grp (F.field m), ‖l m g - k m g‖ < r := los_eventually_forall fun s h =>
    ((IsFnSeq.of_exact l1 s ((fld s).2 h)).sub (k1 s ((fld s).2 h))).eventually_lt (by simpa [up] using pos)
  filter_upwards [near, l2, k2, lev] with m near ⟨a, e⟩ k2 lev
  rw [← hπ] at near a lev
  have := I.bound star _ _ ((hπ m).trans_le (le m)) (av m) lev (l m - k m) (a.comp₂ k2 _ continuous_sub) r fun g h => (near g h).le
  rwa [show ((u m)⁻¹.1 * z m c).1 = B.katz star (π m) (T m) (l m) by
    rw [Subring.coe_mul, ← e.trans (b := ∑ _, _) (c := (z m c).1) (by simp), ← mul_assoc, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one, one_mul], ← map_sub]

theorem xi_map (W : Type) [CommRing W] [IsCoef p W] : Associated (C.xi W E F.K S.set) (mapCoeff S.LevelClassGroup (padicIntHom p W) S.zeta) := by
  have : CA.IsCNL ℤ_[p] := {}
  have : IsLocalHom (mapCoeff S.LevelClassGroup (padicIntHom p W)) := ⟨fun a u => by
    rw [Iwasawa.isUnit_iff (p := p)] at u ⊢
    rw [aug_mapCoeff] at u
    refine by_contra fun n => PComplete.mem_maximalIdeal p W (isUnit_of_dvd_unit ?_ u)
    simpa using map_dvd (padicIntHom p W) ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 n))⟩
  obtain ⟨hr, e⟩ := C.selIdeal_eq (A := Iwasawa W S.LevelClassGroup) (R := Iwasawa W S.LevelClassGroup) F.le S.isLevel _ this (ρ := .ofChar (C.universalChar W F.G S.set)) (by simp)
  rw [← hr.span_selDet (.xi F.le S.isLevel)] at e
  exact Fitting.associated_of_span_eq e

variable {W : Type} [CommRing W] [IsCoef p W]

theorem exists_ultra (e : W ≃+* Witt p) : ∃ x : UltraRing W →+* Ultra ℂ_[p], Function.Injective x ∧ (∀ a, ¬ IsUnit a → ‖x a‖ < 1) ∧
    ∀ a : ℕ → Witt p, Ultra.HasLim (fun m => (a m).1) (x (UltraRing.mk fun m => e.symm (a m))) := by
  obtain ⟨x, hx, m⟩ := UltraRing.exists_toUltra (fun _ => (Witt p).subtype.comp e.toRingHom) (Kron.KroneckerKatzMeasure.norm_p_lt (p := p)) (fun _ _ => K.Witt.norm_le _) fun _ a h => by
    rw [IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton] at h
    simpa using (pow_dvd_iff (n := 1) (x := e a)).1 (by simpa using map_dvd e h)
  refine ⟨x, (injective_iff_map_eq_zero x).2 (UltraRing.mk_surjective.forall.2 fun a z => UltraRing.mk_eq_zero.2 fun n => ?_),
    fun a h => (m a h).trans_lt Kron.KroneckerKatzMeasure.norm_p_lt, fun a => by simpa using hx fun m => e.symm (a m)⟩
  refine ((hx a).eventually_lt (C := ‖(p : ℂ_[p])‖ ^ n) (by rw [z, norm_zero]; exact pow_pos (norm_pos_iff.2 (NeZero.ne _)) _)).mono fun m l => ?_
  rw [IsCoef.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  simpa using map_dvd e.symm ((pow_dvd_iff (x := e (a m))).2 l.le)

theorem lim_masses {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [∀ j, Fintype (Qt Γ j)] (Θ : Iwasawa (UltraRing W) Γ) (z : ∀ j, Qt Γ j → ℕ → W)
    (h : ∀ j c, UltraRing.mk (z j c) = (proj (pw Γ j) Θ).coeff c) :
    Pat.lim W Γ (fun i => ∑ c : Qt Γ i.1, (Pat.StageRing.of W c).1 * algebraMap W _ (z i.1 c i.2)) = mapCoeff Γ (algebraMap _ (Pat.OO W)) Θ := by
  obtain ⟨μ, a, b⟩ : ∃ μ : Pat.StageIndex₂ → Iwasawa W Γ, (∀ i, Pat.red W Γ i.1 (μ i) = ∑ c : Qt Γ i.1, (Pat.StageRing.of W c).1 * algebraMap W _ (z i.1 c i.2)) ∧
      ∀ j c m, (proj (pw Γ j) (μ (j, m))).coeff c = z j c m :=
    ⟨fun i => ∑ c, z i.1 c i.2 • of W c.out, by simp [Algebra.smul_def, Pat.red_of, Pat.red_algebraMap, mul_comm], by simp [Finsupp.single_apply]⟩
  simp only [← a, Pat.lim_red]
  refine ext_coeff fun U g => ?_
  rw [Pat.coeff_limitIwasawa, coeff_proj_mapCoeff]
  refine UltraRing.mk_congr (A := UltraRing W) (b := fun _ => (proj U Θ).coeff g) ((Pat.eventually_stageUltrafilter_iff.1 (Pat.eventually_powerSubgroup_le U)).mono fun j le => ?_)
  obtain ⟨_, (le : pw Γ j ≤ U)⟩ := le.exists
  obtain ⟨ν, e⟩ : ∃ ν : Iwasawa (UltraRing W) Γ, ∀ U g, (proj U ν).coeff g = UltraRing.mk fun m => (proj U (μ (j, m))).coeff g :=
    ⟨UltraRing.limMeasure (fun U _ => (proj U).toRingHom) (fun _ _ h => .of_forall fun _ x => transition_proj h x) fun m => μ (j, m),
      fun _ g => UltraRing.coeff_mkGroupRing _ g⟩
  have : proj (pw Γ j) ν = proj (pw Γ j) Θ := by ext c; simp only [e, b, h]
  exact (e U g).symm.trans (by rw [← transition_proj le, this, transition_proj])

theorem smooth_mk {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (U : OpenSubgroup Γ) : IsLocallyConstant (QuotientGroup.mk' U.toSubgroup) :=
  (IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨(·⁻¹ * x) ⁻¹' U, U.isOpen.preimage (by fun_prop), by simp [one_mem], fun _ h => QuotientGroup.eq.2 h⟩

theorem sum_val {K A R : Type} [Field K] [NumberField K] [Fintype A] [CommRing R] [Algebra ℤ_[p] R] [Algebra ℤ_[p] W] [Algebra W R] {Y : Cx.Side p K} {T}
    (lev : Cx.IsLev p T) {ρ : (Af K)ˣ → A} (h : Cx.IsClassFn T ρ) (k : Y.KroneckerData (Witt p)) (κ : Y.KroneckerData W) (κ' : Y.KroneckerData R) (f : Witt p →+* W) (nil : IsNilpotent (p : R))
    (a : ∀ s U, κ.c (Fin 1 × Fin 1) s U = f (k.c _ s U)) (b : kernel κ' 1 1 = fun s U => algebraMap W R (kernel κ 1 1 s U)) {z : A → Witt p}
    (v : ∀ c, IsVal T k (fun x => if ρ x = c then 1 else 0) (z c)) (g : A → R) : zetaOne κ' T (fun x => g (ρ x)) = ∑ c, g c * algebraMap W R (f (z c)) := by
  refine (zetaOne_sum lev h κ' nil g).trans (Fintype.sum_congr _ _ fun c => congrArg _ ?_)
  simpa [Function.comp_def, apply_ite] using v c R ((algebraMap W R).comp f) κ' nil fun s U => (congrFun₂ b s U).trans (congrArg (algebraMap W R) (a _ _))

set_option maxHeartbeats 400000 in
theorem katz_zeta (I : ∀ B : Base p, B.IsStd → Inputs B) [Algebra ℤ_[p] W] {κ : KroneckerClassFamily E W} (s : κ.Std) :
    Associated ((Pat.real κ).katz S) (mapCoeff S.LevelClassGroup (padicIntHom p (Pat.OO W)) S.zeta) := by
  obtain ⟨B, hB, j, hE⟩ := exists_base E F.odd s.X.j
  obtain ⟨star, b⟩ := exists_star (X := s.X) (ι := s.ι) hB j fun g => by simpa using (hE (ofAbsGaloisRat p g)).symm.trans (s.range _)
  have le := grp_le hE F
  have fit : C.Fits B star E := fits hE fun u m =>
    let : Algebra s.E₀ (F.field 0) := s.alg F 0
    (C.Zeta.Dist.place_mem_image_iff (C.Zeta.Dist.conn_fin (C.Typ.good_katz B star) (le 0))).1
      (((s.side F 0).trans (b.above_eq (k := F.field 0) s.quad.split (s.toQb F 0))).subset ((under_side F 0 u).2 m))
  choose π hπ av using fun m => C.exists_trivial B.ι ⟨grp (F.field m), (F.field m).fixingSubgroup_isOpen⟩
  choose k std hk using fun m => exists_isStd_kroneckerClass_eq (s.isStd F m)
  obtain ⟨x, x1, x2, x3⟩ := exists_ultra s.e.symm
  obtain ⟨Θ, meas, as⟩ := let := (padicIntHom p (UltraRing W)).toAlgebra
    (I B hB).c01 star E fit _ x x1 x2 (fun c => ⟨_, x3 c⟩) F.K F.le F.mu π (by simp only [hπ]; exact F.ofSeq_mem) (.of_forall av) _ S.isLevel 1
      (fun _ => one_pow _) fun _ _ _ _ => rfl
  replace as : Associated (M := Iwasawa _ S.LevelClassGroup) Θ _ := .trans (as.trans (.of_eq (congrArg (MatRep.SelmerDeterminant _ · E S.set) (MonoidHom.ext fun g => by simp [MatRep.twist])))) (xi_map S _)
  obtain ⟨u, H⟩ := b.hasLim S (I B hB) (s.toQb F) le std hπ av
  have lc (j) : IsLocallyConstant (QuotientGroup.mk' (pw S.LevelClassGroup j).toSubgroup) :=
    smooth_mk _
  choose z z1 z2 using fun j => H _ _ (lc j)
  have := fun j => Fintype.ofFinite (Qt S.LevelClassGroup j)
  have un : IsUnit (UltraRing.mk fun m => s.e (u m)) := (Pi.isUnit_iff.2 fun m => (u m).isUnit.map s.e).map _
  have e := lim_masses (Γ := S.LevelClassGroup) ((UltraRing.mk fun m => s.e (u m)) • Θ) (fun j c m => s.e (u m * z j c m)) fun j c => by
    have := x1 ((x3 _).unique (z2 j c (x ((proj (pw S.LevelClassGroup j) Θ).coeff c)) (by convert meas (pw S.LevelClassGroup j) c using 3 <;> simp)))
    simp only [map_mul, map_smul]
    exact (map_mul UltraRing.mk (fun m => s.e (u m)) _).trans (congrArg _ this)
  have fin := ((associated_unit_mul_left _ _ (un.map (algebraMap _ (Iwasawa _ S.LevelClassGroup)))).trans as).map (mapCoeff S.LevelClassGroup (algebraMap _ (Pat.OO W)))
  rw [← Algebra.smul_def, ← e] at fin
  refine .trans (.of_eq (congrArg (Pat.lim W S.LevelClassGroup) (funext fun i => ?_))) (fin.trans (.of_eq (ext_coeff fun U g => ?_)))
  · exact sum_val (S.isLev_st _) ((S.isChrCl (lc i.1)).cls i.2) (k i.2) (κ F i.2) (κ.kr F S.LevelClassGroup i) s.e.toRingHom Pat.StageRing.nil
      (fun t U => by rw [s.eq, hk]; rfl) (κ.zetaKernel_eq_ker i) (fun c => z1 i.1 c i.2) fun c => (Pat.StageRing.of W c).1
  · simp only [coeff_proj_mapCoeff]
    exact RingHom.congr_fun (padicIntHom_unique ((algebraMap _ (Pat.OO W)).comp (padicIntHom p (UltraRing W)))) _

end ArtinAllFields.Zeta.ZetaKatzMeasure
