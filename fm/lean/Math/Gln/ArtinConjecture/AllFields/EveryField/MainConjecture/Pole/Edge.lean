import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Chart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves.BanachBoundaryRing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Characters
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition.EdgeBoundaryRing
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology Bdry
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ G : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [PComplete p Λ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {π : K.fixingSubgroup →ₜ* G}

scoped instance instIsCNLIwasawa : IsCNL (Iwasawa Λ G) := {}

theorem ℓ_eq_one {φ : Kˣ →ₜ* G} (l : IsLocal E φ) {w : weil K} (d : deg w.1 = 0) (c : cyc w.1 = 1) : E.ℓ (φ (recip w)) = 1 := by
  have k : Continuous fun i : inertia K => (ofI i : weil K) := continuous_subtype_val.subtype_mk _
  have q : Continuous fun w : weil K => ‖(recip w : K) - 1‖ := by fun_prop
  obtain ⟨n, (lt : ‖(recip (w ^ n) : K) - 1‖ < 1), n0⟩ := (((mapClusterPt_one_atTop_pow (⟨w.1, mem_inertia.2 ⟨w.2, d⟩⟩ : inertia K)).frequently
    ((k.tendsto' 1 1 rfl).eventually ((q.tendsto 1).eventually_lt_const (u := 1) (by simp)))).and_eventually (eventually_ne_atTop 0)).exists
  simpa [n0] using congrArg Multiplicative.toAdd (l.ℓ_eq_one lt (by simp [← StrictBoundaryNorm.cyc_eq d, c]))

variable (E) in
structure IsBanachOverconvergentSubring {j : Unr p →+* Iwasawa Λ G} {T} (x : BanachPoint j T) (o : x.R →+* E.𝔸 Λ) : Prop where
  inj : Function.Injective o
  eq : ∀ a, o (x.e a) = algebraMap _ _ a
  isOver : ∀ b, (o b).IsOver
  rat : ∀ n, x.Rat ((E.𝕀 Λ ^ (n + 1)).comap o)
  point : ∃ c, ∀ {C R : Type} [NormedField C] [NormedCommRing R] [NormedAlgebra C R] [CompleteSpace R] {e : _ → R} {t : C},
    Bdry.Conv (E.I Λ) (E.T Λ) c e t → ∃ φ : x.R →+* R, Continuous φ ∧ (∀ b, Bdry.val e t (o b) = φ b) ∧ ∀ a, φ (x.e a) = e a

theorem of_ring (j : Unr p →+* Iwasawa Λ G) {T} {k : ℕ} (c : ℕ) {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B] [Nontrivial B]
    (i : Iwasawa Λ G →+* B) (o : B →+* E.𝔸 Λ) (le : ∀ a, ‖i a‖ ≤ 1) (sc : IsScale (i T)) (pr : ‖i p‖ < 1)
    (top : ∀ a ∈ nonunits _, ∃ n : ℕ, ‖i (a ^ n)‖ ≤ ‖i T‖) (inj : Function.Injective o) (eq : ∀ a, o (i a) = algebraMap _ _ a) (ov : ∀ b, (o b).IsOver)
    (rat : ∀ n, ∃ m : ℕ, ∀ b, ‖b‖ ≤ 1 → ∃ a, i T ^ m * b - i a ∈ (E.𝕀 Λ ^ (n + 1)).comap o)
    (pt : ∀ {C R : Type} [NormedField C] [NormedCommRing R] [NormedAlgebra C R] [CompleteSpace R] {e : _ → R} {t : C},
      Bdry.Conv (E.I Λ) (E.T Λ) c e t → ∃ φ : B →+* R, Continuous φ ∧ (∀ b, Bdry.val e t (o b) = φ b) ∧ ∀ a, φ (i a) = e a)
    (cl : ∀ a, algebraMap _ (E.𝔸 Λ) a ∈ nonunits _ → ‖i a‖ ≤ ‖i T‖ ^ k) : ∃ (x : BanachPoint j T) (o : _), IsBanachOverconvergentSubring E x o ∧ x.Close (algebraMap _ (E.𝔸 Λ)) k :=
  ⟨Ch.pnt j le sc pr top, o, ⟨inj, eq, ov, rat, c, pt⟩, cl⟩

theorem IsBanachOverconvergentSubring.far {j : Unr p →+* Λ} {ψ : Kˣ →ₜ* G} {x : BanachPoint ((algebraMap Λ _).comp j) (Iwasawa.of Λ (ψ (StrictBoundaryNorm.gen K)) - 1)} {o} (B : IsBanachOverconvergentSubring E x o)
    (hp : p ≠ 2) (l : IsLocal E ψ) {C R : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [NormedCommRing R]
    [Algebra (Unr p) R] [Coef p R] [NormedAlgebra C R] [NormOneClass R] (ζ : Roots p C) {e : Λ →+* R} (pt : IsPoint e) (hj : e.comp j = algebraMap _ _)
    {b} (u : IsUnit (o b)) : E.Far fun n (δ : Chars G C) => ∃ φ : x.R →+* R, Continuous φ ∧ IsPoint (φ.comp x.e) ∧
      (∀ a, φ (x.e (algebraMap Λ _ (j a))) = algebraMap _ _ a) ∧ IsScale (φ (x.e (Iwasawa.of Λ (ψ (StrictBoundaryNorm.gen K)) - 1))) ∧ IsUnit (φ b) ∧
      centre p ‖(Module.finrank ℚ_[p] K * p : ℚ_[p])‖ ‖φ (x.e (Iwasawa.of Λ (ψ (StrictBoundaryNorm.gen K)) - 1))‖ = -n ∧ (∀ b, E.val e (o b) (E.θ ζ n * δ) = φ b) ∧
      ∀ g a, φ (x.e (Iwasawa.of Λ g * algebraMap Λ _ a)) = ((E.θ ζ n * δ) g : C) • e a := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have := Coef.ultra p (R := R)
  have := Coef.complete p (R := R)
  obtain ⟨c, h⟩ := B.point
  obtain ⟨v, hv⟩ := u.exists_right_inv
  refine ((E.far_of_near ζ ((E.eventually_conv pt c).and ((E.val_one pt).and (E.val_mul pt (B.isOver b) ((B.isOver b).of_mul_eq_one hv))))).and
    (l.level hp ζ (1 : Kˣ →ₜ* Cˣ) (by simp [StrictBoundaryNorm.tOf_eq]) 0)).mono ?_
  intro n δ _
  generalize E.θ ζ n * δ = χ
  rintro ⟨⟨cv, one, mul⟩, lev⟩
  obtain ⟨-, sc, ctr⟩ := lev (χ.comp ψ) fun _ _ => (mul_one _).symm
  obtain ⟨φ, c, val, eq⟩ := h cv
  have q : φ (x.e (Iwasawa.of Λ (ψ (StrictBoundaryNorm.gen K)) - 1)) = algebraMap C R (tOf (χ.comp ψ)) := by simp only [StrictBoundaryNorm.tOf_eq, map_sub, map_one, eq]; rw [ev_of]; rfl
  rw [hv, one] at mul
  exact ⟨φ, c, (RingHom.ext eq : φ.comp x.e = pt.evHom χ) ▸ pt.isPoint_evHom χ, fun a => by rw [eq, ev_algebraMap, ← hj]; rfl,
    q ▸ StrictBoundaryNorm.scale_algebraMap R (norm_pos_iff.2 sc.unit.ne_zero) sc.lt, val b ▸ .of_mul_eq_one _ mul.symm, by rwa [q, norm_algebraMap'], val,
    fun g a => by rw [map_mul, map_mul, eq, eq, ev_of, ev_algebraMap, Algebra.smul_def]⟩

variable (hD : E.D = ⊤)
include hD

variable (Λ) in
theorem max_eq [IsLocalRing (E.𝔸 Λ)] : maximalIdeal (E.𝔸 Λ) = E.𝕀 Λ := Ideal.ext fun _ => (E.isUnit_iff hD).not_left

variable (Λ) in
theorem isCompleteNoetherianLocal_boundaryRing : IsCNL (E.𝔸 Λ) := by
  have : IsLocalRing (E.𝔸 Λ) := by apply E.isLocalRing; exact hD
  have : IsAdicComplete (maximalIdeal (E.𝔸 Λ)) (E.𝔸 Λ) := by rw [max_eq Λ hD]; infer_instance
  exact {}

theorem nonunit {a} : algebraMap _ (E.𝔸 Λ) a ∈ nonunits _ ↔ a ∈ E.I Λ :=
  (E.isUnit_iff hD).not_left.trans (by simpa using algebraMap_mem_iff (I := E.I Λ) (T := E.T Λ) (k := 1) (a := a))

theorem max_le : maximalIdeal (Iwasawa Λ G) ≤ Ideal.span {E.T Λ} ⊔ E.I Λ := by
  rw [Iwasawa.maximalIdeal_eq]
  exact sup_le (le_sup_of_le_right le_sup_left) (Iwasawa.augIdeal_le.2 fun g _ => E.of_sub_one_mem_sup Λ (hD ▸ trivial))

theorem curve {a T : Iwasawa Λ G} (u : IsUnit (algebraMap _ (E.𝔸 Λ) a)) (h : T ∈ nonunits _) : ∃ (n : ℕ) (b : _), T ^ n - a * b ∈ E.I Λ := by
  obtain ⟨v, hv⟩ := u.exists_right_inv
  obtain ⟨b, m, k⟩ := approx_one v
  obtain ⟨c, i, hi, rfl⟩ := Ideal.mem_span_singleton_sup.1 (max_le hD h)
  have : E.T Λ ^ m - a * b ∈ E.I Λ := (nonunit hD).1 ((E.isUnit_iff hD).not_left.2 (by
    refine Set.mem_of_eq_of_mem ?_ (Ideal.mul_mem_left _ (algebraMap _ _ (E.T Λ ^ m * a)) k)
    simp only [map_sub, map_mul, map_pow]
    linear_combination -algebraMap _ (E.𝔸 Λ) (E.T Λ) ^ m * hv + algebraMap _ (E.𝔸 Λ) a * algebraMap _ (E.𝔸 Λ) b * pow_mul_inv_pow (I := E.I Λ) (T := E.T Λ) m))
  refine ⟨m, c ^ m * b, Set.mem_of_eq_of_mem ?_ (Ideal.add_mem _ (Ideal.mul_mem_left _ (c ^ m) this)
    (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow (c * E.T Λ + i) (c * E.T Λ) m) (by simpa)))⟩
  ring

theorem atEdge (hp : p ≠ 2) (l : IsLocal E (onUnits π)) {V : MatRep K.fixingSubgroup ι Λ} (hV : V.Cont Λ) (one : ∀ g i k, (V g - 1) i k ∈ maximalIdeal Λ)
    {r : MatRep K.fixingSubgroup ι (Iwasawa Λ G)} (e : ∀ g i k, r g i k = Iwasawa.of Λ (π g) * algebraMap _ _ (V g i k)) :
    IsPar (algebraMap _ (E.𝔸 Λ)) r (Iwasawa.of Λ (onUnits π (StrictBoundaryNorm.gen K)) - 1) ∧ AtEdge (algebraMap _ (E.𝔸 Λ)) r := by
  have c : IsCont (Iwasawa Λ G) fun g => Iwasawa.of Λ (π g) := by
    refine ((isCont_char_iff (χ := Iwasawa.univChar Λ G)).2 fun j => ?_).comp π.continuous
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar G _ (PComplete.mem_maximalIdeal p Λ) j
    rw [Iwasawa.maximalIdeal_eq]; exact eventually_of_mem U.mem_nhds_one hU
  have m (g i k) : (r g - Iwasawa.of Λ (π g) • 1 : Matrix ι ι _) i k ∈ E.I Λ := by
    simpa [e, Matrix.one_apply, mul_sub] using Ideal.mul_mem_left _ (Iwasawa.of Λ (π g)) (E.algebraMap_mem_I (one g i k))
  obtain ⟨w, hw⟩ := recip_surjective (StrictBoundaryNorm.gen K)
  have cr : r.Cont (Iwasawa Λ G) := fun i k => by simp only [e]; exact c.mul (hV.localHom (algebraMap Λ (Iwasawa Λ G)) i k)
  refine (and_iff_left_of_imp fun P : IsPar _ r _ => ⟨cr, by simpa only [map_natCast] using (nonunit hD).2 (E.natCast_mem_I Λ), P.imp fun _ => And.right,
    .of_forall fun g => ⟨_, fun i k => (nonunit hD).2 (m g i k)⟩, fun a u T h => by simpa only [nonunit hD] using curve hD u h⟩).2
    ⟨(Iwasawa.of Λ).comp π.toMonoidHom, fun w h => ?_, c, fun g => ?_, fun g i k => (nonunit hD).2 ?_,
      fun w d c => (nonunit hD).2 (E.of_sub_one_mem_I Λ (d := π (weilToGalois w)) (hD ▸ trivial) (Blk.onUnits_recip π w ▸ ℓ_eq_one l d c)), w, ?_,
      E.isUnit_of_sub_mem (hD ▸ trivial) l.gen_ne (by rw [← hw, Blk.onUnits_recip]; simp)⟩
  · rw [← show recip w = StrictBoundaryNorm.gen K from Units.ext h, Blk.onUnits_recip]; rfl
  · rw [← mem_maximalIdeal, Iwasawa.maximalIdeal_eq]; exact Iwasawa.of_sub_one_mem_adicIdeal _ _
  · rw [← pow_sub_one_mul (Fintype.card_pos_iff.2 ⟨i⟩).ne', Matrix.mul_apply]; exact sum_mem fun _ _ => Ideal.mul_mem_left _ _ (m g _ k)
  · rw [← BlockBundleRank.ord_recip, BlockBundleRank.ord_eq_zero, hw]; exact ArtinSoluble.L.Pow.norm_of_sub_one StrictBoundaryNorm.gen_lt

set_option maxHeartbeats 600000 in
theorem exists_banachPoint_isOverconvergentSubring (j : Unr p →+* Iwasawa Λ G) {d : G} (ne : E.ℓ d ≠ 1) (k : ℕ) :
    ∃ (x : BanachPoint j (Iwasawa.of Λ d - 1)) (o : _), IsBanachOverconvergentSubring E x o ∧ x.Close (algebraMap _ (E.𝔸 Λ)) k := by
  have := isCompleteNoetherianLocal_boundaryRing Λ hD
  obtain ⟨s, s0, h⟩ := E.banach_exists_multiplicative_pseudoUniformiser Λ hD ne 1
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨c, ⟨s1, U, e, a, b, pr, -⟩, le, l2⟩ := (h.and ((lim.eventually_le_const (pow_pos s0 k)).and (lim.eventually_le_const (u := 2⁻¹) (by norm_num)))).exists
  have := NormOneClass.nontrivial (G := BoundedBanachRing (E.I Λ) (E.T Λ) c)
  have := BlockBoundary.isScale_of U.mul_inv s1 a b
  rw [e, ← map_one (BoundedBanachRing.of (E.I Λ) (E.T Λ) c), ← map_sub] at this
  obtain ⟨sc, nT⟩ := this
  have rat (n) : ∃ m : ℕ, ∀ b : BoundedBanachRing (E.I Λ) (E.T Λ) c, ‖b‖ ≤ 1 → ∃ a, BoundedBanachRing.of _ _ c (Iwasawa.of Λ d - 1) ^ m * b - BoundedBanachRing.of _ _ c a ∈ (E.𝕀 Λ ^ (n + 1)).comap BoundedBanachRing.out := by
    obtain ⟨m, lt⟩ := exists_pow_lt_of_lt_one (x := 2⁻¹ ^ (c * n)) (by positivity) sc.lt
    refine ⟨m, fun b h => (over_iff.1 (BoundedBanachRing.norm_le_pow.1 ((StrictBoundaryNorm.scale_pow_mul sc m b).trans_le ((mul_le_of_le_one_right (by positivity) h).trans lt.le))) n).imp fun a h => ?_⟩
    rw [add_zero, mul_comm (Bdry.inv _ _ ^ _), ← sub_mul, Ideal.mul_unit_mem_iff_mem _ (Bdry.isUnit_inv.pow _)] at h
    rwa [Ideal.mem_comap, map_sub BoundedBanachRing.out, BoundedBanachRing.out_of]
  have top (a) (h : a ∈ nonunits _) : ∃ n : ℕ, ‖BoundedBanachRing.of (E.I Λ) (E.T Λ) c (a ^ n)‖ ≤ s := (lim.eventually_le_const s0).exists.imp fun n l => by
    rw [map_pow]; exact (norm_pow_le _ n).trans ((pow_le_pow_left₀ (norm_nonneg _) (BoundedBanachRing.norm_of_mem_sup (max_le hD h) BoundedBanachRing.norm_T_le l2) n).trans l)
  have cl (a) (h) := (BoundedBanachRing.norm_of_mem (T := E.T Λ) (c := c) ((nonunit hD (a := a)).1 h)).trans le
  rw [← nT] at top cl
  refine of_ring j c (BoundedBanachRing.of (E.I Λ) (E.T Λ) c) BoundedBanachRing.out BoundedBanachRing.norm_of_le sc ?_ top BoundedBanachRing.out_injective BoundedBanachRing.out_of (fun b => ⟨c, BoundedBanachRing.exists_over b⟩) rat (fun cv => ?_) cl
  · rw [map_natCast]; exact pr.trans_lt ((pow_one s).trans_lt s1)
  · exact ⟨BoundedBanachRing.point cv, BoundedBanachRing.continuous_point cv, fun b => (BoundedBanachRing.point_apply cv b).symm, BoundedBanachRing.point_of cv⟩

end ArtinAllFields.EF.MC.CohomologyPosition.EdgeBoundaryRing
