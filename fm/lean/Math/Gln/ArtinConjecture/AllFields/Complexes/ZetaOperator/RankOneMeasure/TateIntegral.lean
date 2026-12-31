import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.RelativeCocycle
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.TopClass
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
noncomputable section
open scoped Classical Pointwise
open Filter Topology
namespace ArtinAllFields.Zeta.RankOneMeasure
open Matrix Ch ArtinAllFields.Cx Lc
open Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val val_eq integralFiniteAdeles₈ ev_ext ev_idem)

section
variable {A : Type} [CommRing A]
def scale₃ : Aˣ →* GL (Fin 1) A := GeneralLinearGroup.scalar _
@[simp] theorem rankOneScalar_apply (a : Aˣ) (i j) : (scale₃ a).val i j = a := by simp [scale₃, Subsingleton.elim i j]
@[simp] theorem det_scalar₂ (a : Aˣ) : (scale₃ a).det = a := Units.ext (by simp)
@[simp] theorem scalar_det₂ (a : GL (Fin 1) A) : scale₃ a.det = a := by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
theorem scl_surjective : Function.Surjective (scale₃ (A := A)) := fun a => ⟨_, scalar_det₂ a⟩
theorem scl_injective : Function.Injective (scale₃ (A := A)) := Function.LeftInverse.injective det_scalar₂
end

variable {p n : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {S A Q : Set (Pl K)} {O : Subgroup (Af K)ˣ}
  {x a : (Af K)ˣ} {y : Af K} {la F : (Af K)ˣ → R}

theorem part_scalar_comm : part S (scale₃ x) = scale₃ (part S x) := by rw [← scalar_det₂ (part S (scale₃ x)), det_part, det_scalar₂]

variable (p K) in
def ideleCongruenceSubgroup₂ : Subgroup (Af K)ˣ := (cong p K 1).comap scale₃

theorem ideleCongruenceSubgroup_le_lvl : ideleCongruenceSubgroup₂ p K ≤ lvl 0 ∅ := fun x h v => ⟨by simpa using isSUnit_det ∅ h v, by simp⟩

theorem mem_ideleCongruenceSubgroup_of_evU_eq_one (lev : IsLev p S) (h : x ∈ lvl 0 ∅) (e : ∀ v ∈ S, evU v x = 1) : x ∈ ideleCongruenceSubgroup₂ p K := by
  rw [show x = part Sᶜ x from idele_ext fun v => by by_cases m : v ∈ S <;> simp [m, e], ideleCongruenceSubgroup₂, Subgroup.mem_comap, ← part_scalar_comm]
  refine part_mem_cong_of_tame (fun v a b => a (lev.wild b)) (mem_cong_one.2 ?_)
  simp only [← map_inv, rankOneScalar_apply]
  exact ⟨fun _ _ v => (h v).1.le, fun _ _ v => (inv_mem h v).1.le⟩

theorem mem_latOne (lev : IsLev p S) : scale₃ x ∈ latOne p S ↔ IsSUnit S x := by
  rw [latOne, Subgroup.mem_comap, part_scalar_comm]
  exact ⟨fun h v m => by simpa [valuation_part, m] using (ideleCongruenceSubgroup_le_lvl h v).1,
    fun h => mem_ideleCongruenceSubgroup_of_evU_eq_one lev (fun v => by simpa [valuation_part] using h v) (by simp +contextual)⟩

theorem isSUnit_div : IsSUnit S (x / a) ↔ ∀ v ∉ S, val v x.val = val v a.val := by
  simp only [IsSUnit, div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv, mul_inv_eq_one₀ (val_ne a)]

variable (O x) in
def lat : Set (GA K 1) := {a | a.det * x ∈ O}

theorem lat_eq : lat O x = lat O a ↔ a⁻¹ * x ∈ O :=
  ⟨fun e => by simpa [lat] using Set.ext_iff.1 e (scale₃ a⁻¹),
    fun h => Set.ext fun b => Iff.trans (by simp [lat, mul_assoc]) (mul_mem_cancel_right (y := b.det * a) h)⟩

theorem lat_out {U} (le : U ≤ O) (x : (Af K)ˣ) : lat O (x : _ ⧸ U).out = lat O x := out_mk _ (fun _ _ h => lat_eq.2 (by simpa using le h)) x

theorem det_emb (γ : GeneralLinearOver K 1) : (X.emb γ).det = (io X.P γ)⁻¹ := by
  rw [io, MonoidHom.comp_apply, MonoidHom.comp_apply, ← X.cls_emb]
  generalize X.emb γ = a
  exact idele_ext fun v => by by_cases v ∈ X.P <;> simp [*]

theorem latAct_lat (γ : GeneralLinearOver K 1) : X.latAct γ (lat O x) = lat O (io X.P γ * x) := Set.ext fun a =>
  (Set.mem_smul_set_iff_inv_smul_mem (a := X.emb γ)).trans (by simp only [lat, Set.mem_setOf, smul_eq_mul, map_mul, map_inv, det_emb, inv_inv]; rw [mul_assoc, mul_left_comm])

theorem lat_good : lat O x ∈ X.good ↔ IsNeat (O.comap (io X.P)) :=
  iff_of_eq (congrArg IsNeat (Subgroup.ext fun γ => by simp [Fn.mem_stab₁, latAct_lat, lat_eq]))

variable (X) in
abbrev toIdeleQuotient (U : Subgroup (Af K)ˣ) : GeneralLinearOver K 1 →* (Af K)ˣ ⧸ U := (QuotientGroup.mk' U).comp (io X.P)

theorem translationAction_toIdeleQuotient_mk (γ) (x : (Af K)ˣ) : translationAction₂ (toIdeleQuotient X O) γ x = (io X.P γ * x : (Af K)ˣ) := rfl

theorem isCoc_ball {χ : Kˣ →* R} {e} (h : ∀ x : (Af K)ˣ, IsRel X.P χ e (x • ball n A Q)) (s : A ⊆ S) (h1 : ∀ x, ∀ u ∈ lvl n S, F (x * u) = F x)
    (h2 : ∀ γ x, F (io X.P γ * x) = F x * χ γ.det⁻¹) :
    IsCoc (fib K 1 1) (translationAction₂ (toIdeleQuotient X (lvl n S))) fun g t => F g.out * e t (g.out • ball n A Q) where
  nil g := by rw [(h _).nil, mul_zero]
  bd g t b := by rw [(h _).bd t b, mul_zero]
  closed g t := by rw [ArtinSoluble.Z.K.cob_mul, (h _).closed, mul_zero]
  inv γ := QuotientGroup.mk_surjective.forall.2 fun x t => by
    simp only [translationAction_toIdeleQuotient_mk, out_mk F h1, out_ball s, h2, mul_assoc, mul_smul]
    exact congrArg _ ((h x).inv γ t)

theorem ev_glue (h : IsUnit (idem S * y + idem Sᶜ * a.val)) (v) : ev v (glue S a y).val = if v ∈ S then ev v y else ev v a.val := by
  by_cases m : v ∈ S <;> simp [glue, h, ev_idem, m]

theorem isUnit_glue (x : (Af K)ˣ) (h : ∀ v ∈ S, val v y = val v x.val) : IsUnit (idem S * y + idem Sᶜ * a.val) :=
  isUnit_of_val (mix S (x, a)) fun v => by
    by_cases m : v ∈ S
    · simpa [val_mix, val_eq, ev_idem, m] using h v m
    · simp [val_mix, val_eq, ev_idem, m]

variable (S a F y) in
def spread : R := if IsUnit (idem S * y + idem Sᶜ * a.val) ∧ ∀ v ∉ S, val v y ≤ val v a.val then F (glue S a y) else 0

theorem integ_spread {μ : Set (Af K) → R} (h : IsDist .univ μ) (fin : S.Finite) (h1 : ∀ x, ∀ u ∈ lvl n S, F (x * u) = F x) (Z : Finset (Ray n S))
    (h2 : ∀ g ∉ Z, F g.out = 0) :
    integ μ (spread S a · F) = ∑ g ∈ Z, if IsSUnit S (g.out / a) then F g.out * μ (g.out • ball n S ∅) else 0 := by
  have key (y) (g : Ray n S) : y ∈ g.out • ball n S ∅ ∧ IsSUnit S (g.out / a) ↔
      (IsUnit (idem S * y + idem Sᶜ * a.val) ∧ ∀ v ∉ S, val v y ≤ val v a.val) ∧ g = glue S a y := by
    conv_rhs => rw [← QuotientGroup.out_eq' g, QuotientGroup.eq]
    generalize g.out = x
    rw [mem_mul_ball]
    by_cases u : IsUnit (idem S * y + idem Sᶜ * a.val)
    · simp only [u, true_and, isSUnit_div, mem_lvl, ← forall_and, Units.val_mul, map_mul, map_units_inv, inv_mul_eq_one₀ (val_ne x)]
      refine forall_congr' fun v => ?_
      rw [val_eq (glue S a y).val, ev_glue u]
      have := Near.val_eq (n := n) (v := v) (x := x) (y := y)
      by_cases m : v ∈ S <;> simp +contextual [m, ← val_eq, this]
    · exact iff_of_false (fun h => u (isUnit_glue x fun v m => ((h.1 v).2.1 m).val_eq)) (by simp [u])
  have e (y) : spread S a y F = ∑ g ∈ Z, if y ∈ g.out • ball n S ∅ then (if IsSUnit S (g.out / a) then F g.out else 0) else 0 := by
    simp only [← ite_and, key]
    rw [Finset.sum_eq_single (glue S a y : Ray n S) (by simp +contextual) fun m => by simp [h2 _ m]]
    simp [spread, out_mk F h1]
  simp only [e]
  rw [integ_sum h fun g _ => IsSch.ite (test_mul (test_ball fin Set.finite_empty) _) _]
  simp [integ_ite h.empty, mul_comm]

variable [Fact p.Prime]

theorem isOpen_ideleCongruenceSubgroup : IsOpen (ideleCongruenceSubgroup₂ p K : Set (Af K)ˣ) :=
  isOpen_cong.preimage (continuous_of_val (continuous_matrix fun _ _ => by simpa using Units.continuous_val))

variable (X) in
theorem exists_classes (o : IsOpen (O : Set (Af K)ˣ)) : ∃ T : Finset (Af K)ˣ, ∀ x, ∃ γ, ∃ u ∈ O, io X.P γ * x * u ∈ T := by
  obtain ⟨T, h⟩ := X.finite_classes (N := 1) (U := O.comap GeneralLinearGroup.det) (o.preimage (continuous_of_val Units.continuous_val.matrix_det))
  refine ⟨T.image GeneralLinearGroup.det, fun x => ?_⟩
  obtain ⟨γ, u, a, b⟩ := h (scale₃ x)
  exact ⟨γ⁻¹, _, a, Finset.mem_image.2 ⟨_, b, by simp [det_emb]⟩⟩

theorem isCocompactLabelling_ray (fin : S.Finite) (le : lvl n S ≤ O) (le' : O ≤ lvl 0 ∅) (neat : IsNeat (O.comap (io X.P))) :
    IsCocompactLabelling X.latAct X.good (translationAction₂ (toIdeleQuotient X (lvl n S))) fun g => lat O g.out where
  mem _ := lat_good.2 neat
  eqv γ := QuotientGroup.mk_surjective.forall.2 fun x => by simp only [translationAction_toIdeleQuotient_mk, lat_out le, latAct_lat]
  fib a := by
    by_contra inf
    obtain ⟨g, rfl⟩ := Set.Infinite.nonempty inf
    exact inf ((finite_ray fin ((isCompact_lvl (n := 0) Set.finite_empty).smul g.out)).subset fun g' e =>
      ⟨g'.out, Set.mem_smul_set_iff_inv_smul_mem.2 (le' (lat_eq.1 e)), g'.out_eq⟩)
  orb := by
    obtain ⟨T, h⟩ := exists_classes X (isOpen_lvl (n := n) fin)
    exact ⟨T.image (↑), QuotientGroup.mk_surjective.forall.2 fun x => (h x).imp fun γ ⟨u, a, b⟩ =>
      Finset.mem_image.2 ⟨_, b, QuotientGroup.mk_mul_of_mem _ a⟩⟩

variable (X) in
include X in
theorem eventually_inv {Y : Type} {la : (Af K)ˣ → Y} (fin : S.Finite) (h : IsClassFn S la) : ∀ᶠ n in atTop, ∀ u ∈ lvl n S, ∀ x, la (x * u) = la x := by
  let H : Subgroup (Af K)ˣ := ⟨⟨⟨{u | ∀ x, la (x * u) = la x}, fun a b x => by rw [← mul_assoc, b, a]⟩, by simp⟩,
    fun {u} a x => by simpa using (a (x * u⁻¹)).symm⟩
  refine eventually_lvl fin (H.isOpen_of_mem_nhds (g := 1) ?_) fun u a e x => ?_
  · obtain ⟨T, hT⟩ := exists_classes X (isOpen_lvl (n := 0) fin)
    refine (((T.finite_toSet.image (cl X.P)).isCompact.mul (isCompact_lvl (n := 0) fin)).eventually_forall_of_forall_eventually
      (x₀ := 1) (P := fun u x => la (x * u) = la x) fun x _ => ?_).mono fun u hu x => ?_
    · filter_upwards [(h.smooth.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, x),
        (h.smooth.comp_continuous continuous_snd).eventually_eq ((1 : (Af K)ˣ), x)] with z a b
      exact a.trans ((congrArg la (mul_one x)).trans b.symm)
    · obtain ⟨γ, w, a, b⟩ := hT (cl X.P x)
      have := hu (x * princ γ.det) ⟨_, ⟨_, b, rfl⟩, _, inv_mem (cl_mem a X.P), by simp [io, mul_comm]⟩
      rwa [mul_right_comm, h.princ, h.princ] at this
  · rw [show u = part Sᶜ u from idele_ext fun v => by by_cases m : v ∈ S <;> simp [m, e]]
    exact h.unram x u fun v _ => (a v).1

omit [Fact p.Prime] in
theorem test_ne {T : Set (Pl K)} {v} (a : A.Finite) (b : Q.Finite) (m : v ∈ T) (k : v ∈ A ∨ v ∈ Q) : IsTest {y | idem T * y ≠ 0} (x • ball n A Q) :=
  (test_mul (test_ball a b) x).of_sub fun y h e => val_ne (v := v) x <| by
    have h := (mem_mul_ball.1 h v).2
    rw [← k.elim (fun m => (h.1 m).val_eq) h.2]
    simpa [ev_idem, m, val_eq] using congrArg (ev v) e

variable (X) in
theorem side_sub (lev : IsLev p S) : X.P ⊆ S := X.nonempty.2.1.trans lev.wild

variable [Algebra ℤ_[p] R] (κ : X.KroneckerData R)

theorem eps_congr (h : ∀ v ∈ A, evU v x = evU v a) : eps p A R x = eps p A R a := by
  have : part A x = part A a := idele_ext fun v => by simp +contextual [h]
  simp only [eps, MonoidHom.comp_apply, this]

variable (n X S la) in
structure Deep : Prop where
  lev : IsLev p S
  cls : IsClassFn S la
  cong : lvl n S ≤ ideleCongruenceSubgroup₂ p K
  inv : ∀ x, ∀ u ∈ lvl n S, weight X la (x * u) = weight X la x

variable (X) in
theorem eventually_deep (lev : IsLev p S) (nil : IsNilpotent (p : R)) (h : IsClassFn S la) : ∀ᶠ n in atTop, Deep n X S la := by
  filter_upwards [eventually_inv X lev.finite h, eventually_lvl lev.finite (isOpen_ideleCongruenceSubgroup (p := p)) fun _ => mem_ideleCongruenceSubgroup_of_evU_eq_one lev,
    eventually_lvl lev.finite ((eps_smooth X.P nil).isOpen_fiber 1) fun x _ e =>
      (eps_congr (a := 1) fun v m => by simp [e v (side_sub X lev m)]).trans (map_one _)] with n a b c
  exact ⟨lev, h, b, fun x u m => by simp [weight, a _ (cl_mem m _), c u m]⟩

variable (n X S) in
abbrev tp (η : Ray n S → List (FibreVertex₂ K 1) → R) : R := top (fib K 1 1) (X.fund 1 1) (fun g => lat (ideleCongruenceSubgroup₂ p K) g.out) η

variable (X) in
theorem isFam_fund_rank_one : (fib K 1 1).IsFam (dimX K 1) X.latAct X.good (X.fund 1 1) := (X.isFund 1 1).toIsFam

theorem Deep.isLab (h : Deep n X S la) : IsCocompactLabelling X.latAct X.good (translationAction₂ (toIdeleQuotient X (lvl n S))) fun g => lat (ideleCongruenceSubgroup₂ p K) g.out :=
  isCocompactLabelling_ray h.lev.finite h.cong ideleCongruenceSubgroup_le_lvl <| (lat_good (x := 1)).1 (by simpa [lat, ideleCongruenceSubgroup₂] using X.coset_good (N := 1) isOpen_cong le_rfl 1)

theorem Deep.isCoc (h : Deep n X S la) :
    IsCoc (fib K 1 1) (translationAction₂ (toIdeleQuotient X (lvl n S))) fun g t => weight X la g.out * ek X.P (κ.c _) t (g.out • ball n S ∅) := by
  obtain ⟨v, hv⟩ := X.nonempty.1
  obtain ⟨w, a, b⟩ := Set.exists_of_ssubset X.nonempty.2
  refine isCoc_ball (fun x => isRel_eisensteinKronecker (κ.cocycle _) (test_ne h.lev.finite Set.finite_empty hv (.inl (side_sub X h.lev hv)))
    (test_ne (T := X.Pᶜ) h.lev.finite Set.finite_empty b (.inl (h.lev.wild a)))) subset_rfl h.inv fun γ x => ?_
  have e (x) : eps p X.P R (cl X.P x) = eps p X.P R x := eps_congr (by simp +contextual)
  simp [weight, io, mul_comm (princ _), h.cls.princ, e, mul_assoc]

theorem kernel_one (t : List (FibreVertex₂ K 1)) (U : Set (Af K)) : kernel κ 1 1 (t.map fun v => pairUp (v, default)) {y | y 0 0 ∈ U} = ek X.P (κ.c _) t U := by
  refine congrArg (κ.c _ · _) ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun v _ => Prod.ext (Prod.ext ?_ ?_) rfl
  · change homSpaceRep (v.g, 1) = GeneralLinearGroup.scalar _ v.g.det⁻¹
    ext i j
    simp [homSpaceRep, Subsingleton.elim i (0, 0), Subsingleton.elim j (0, 0)]
  change Submodule.span K _ = if _ then _ else _
  split_ifs with m
  · refine Submodule.span_eq_bot.2 fun l h => funext fun i => ?_
    have := congrFun ((Submodule.mem_bot K).1 (h (⊤, ⊥) (by simpa [pairUp] using m) 1 trivial)) 0
    simpa [Subsingleton.elim i (0, 0), mulVec, dotProduct] using this
  · refine eq_top_iff.2 fun l _ => Submodule.subset_span ?_
    rintro ⟨F, G⟩ ⟨h, -⟩
    obtain rfl | rfl := bot_or_top F
    · simp
    obtain rfl | rfl := bot_or_top G
    · exact (m (by simpa using h)).elim
    · simp

theorem zker_rank_one_eq_spread (lev : IsLev p S) (cls : IsClassFn S la) (f : Set (GA K 1) → ℤ) (b : GA K 1) (y : Mat K 1 1) :
    f (X.zetaLattice S (cong p K 1) default (b, y)) • X.zetaKernel S (cong p K 1) stdTest la (fun a => if a ∈ latOne p S then (1 : R) else 0) (b, y) =
      spread S b.det⁻¹ (y 0 0) fun x => f (lat (ideleCongruenceSubgroup₂ p K) x) • weight X la x := by
  obtain ⟨b, rfl⟩ := scl_surjective b
  have ie (y y' : Mat K 1 1) : idem S • y = idem S • y' ↔ ∀ v ∈ S, ev v (y 0 0) = ev v (y' 0 0) :=
    ⟨fun e v m => by simpa [ev_idem, m] using congrArg (fun y : Mat K 1 1 => ev v (y 0 0)) e,
      fun h => Matrix.ext fun i j => ev_ext fun v => by simp +contextual [ev_idem, Subsingleton.elim i 0, Subsingleton.elim j 0, h]⟩
  have mm (y y' : Mat K 1 1) : (y * y') 0 0 = y 0 0 * y' 0 0 := by simp [Matrix.mul_apply]
  rw [det_scalar₂, spread, Side.zetaKernel]
  by_cases u : IsUnit (idem S * y 0 0 + idem Sᶜ * b⁻¹.val)
  swap
  · rw [if_neg fun h => u h.1, finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun e => u ?_, smul_zero]
    rw [ie, ← scalar_det₂ x.out, rankOneScalar_apply] at e
    generalize GeneralLinearGroup.det x.out = x at e
    exact isUnit_glue (x * b⁻¹) fun v m => congrArg Valued.v (show ev v _ = ev v _ by simp [e v m, mm])
  have z1 (v) (m : v ∈ S) : ev v (y 0 0) = ev v (glue S b⁻¹ (y 0 0)).val := by rw [ev_glue u, if_pos m]
  have z2 (v) (m : v ∉ S) : evU v (glue S b⁻¹ (y 0 0)) = (evU v b)⁻¹ := Units.ext (by simp [val_evalUnits, ev_glue u, m])
  generalize glue S b⁻¹ (y 0 0) = z at z1 z2
  have ie' (x w : (Af K)ˣ) : idem S • (y * (scale₃ x).val) = idem S • (scale₃ w).val ↔ ∀ v ∈ S, evU v w = evU v x * evU v z := by
    simp +contextual [ie, mm, z1, Units.ext_iff, val_evalUnits, mul_comm, eq_comm]
  have ue (x w : (Af K)ˣ) : x = w ↔ ∀ v, evU v x = evU v w := ⟨fun e _ => by rw [e], idele_ext⟩
  have l : X.zetaLattice S (cong p K 1) default (scale₃ b, y) = lat (ideleCongruenceSubgroup₂ p K) z := Set.ext <| scl_surjective.forall.2 fun x => by
    have (w : (Af K)ˣ) : (∀ v ∈ S, evU v w = evU v x * evU v z) ∧ part Sᶜ x = part Sᶜ (b * w) ↔ w = x * z := by
      simp only [ue, ← forall_and]
      refine forall_congr' fun v => ?_
      by_cases m : v ∈ S <;> simp [m, z2, eq_mul_inv_iff_mul_eq]
      rw [mul_comm, eq_comm]
    simp only [Side.zetaLattice, show (default : SubspaceFlagVertex K 1).g = 1 from rfl, map_one, one_mul, Set.mem_setOf, scl_surjective.exists, ie', ← map_mul scale₃, part_scalar_comm,
      scl_injective.eq_iff, this, exists_eq_right, lat, det_scalar₂]
    rfl
  have k (x : (Af K)ˣ) : (scale₃ x : GA K 1 ⧸ (cong p K 1).map (part Sᶜ)) = scale₃ (b * z) ↔
      (∀ v ∈ S, evU v x = evU v b * evU v z) ∧ scale₃ x ∈ latOne p S := by
    rw [eq_comm, QuotientGroup.eq, Subgroup.mem_map, scl_surjective.exists]
    simp only [eq_inv_mul_iff_mul_eq, latOne, Subgroup.mem_comap, part_scalar_comm, ← map_mul scale₃, scl_injective.eq_iff]
    refine ⟨?_, fun h => ⟨_, h.2, idele_ext fun v => by by_cases m : v ∈ S <;> simp [m, z2, h.1]⟩⟩
    rintro ⟨w, h, rfl⟩
    rw [show part Sᶜ (b * z * part Sᶜ w) = part Sᶜ w from idele_ext fun v => by by_cases m : v ∈ S <;> simp [m, z2], ← part_scalar_comm]
    exact ⟨by simp +contextual, part_mem_cong _ h⟩
  rw [l, ← smul_ite_zero, finsum_eq_single _ (scale₃ (b * z) : GA K 1 ⧸ (cong p K 1).map (part Sᶜ))]
  · obtain ⟨x, e⟩ := scl_surjective (scale₃ (b * z) : GA K 1 ⧸ (cong p K 1).map (part Sᶜ)).out
    obtain ⟨h1, h2⟩ := (k x).1 (by rw [e, QuotientGroup.out_eq'])
    have h3 := (mem_latOne lev).1 h2
    have a1 : X.cls (scale₃ b) / X.cls (scale₃ x) * part Sᶜ x = cl X.P z := idele_ext fun v => by
      simp only [map_mul, map_div, evalUnits_cls, ← evalUnits_det, det_scalar₂]
      by_cases m : v ∈ S
      · by_cases k : v ∈ X.P <;> simp [m, k, h1]
      · simp [m, z2, Set.notMem_subset (side_sub X lev) m]
    have a2 : X.orientationGenerator R (scale₃ b) (scale₃ x) = eps p X.P R z⁻¹ := congrArg Units.val <| eps_congr fun v m => by
      simp only [pow_one, map_div, evalUnits_cls, ← evalUnits_det, det_scalar₂]; simp [m, h1 v (side_sub X lev m)]
    rw [← e, if_pos ((ie' _ _).2 h1).symm, if_pos h2, ← cls.unram _ x h3, a1, a2, stdTest, smul_eq_mul, mul_one, mul_boole]
    refine congrArg _ (if_congr ?_ rfl rfl)
    simp only [Fin.forall_fin_one, Matrix.smul_apply, mm, ← map_inv, rankOneScalar_apply, u, true_and]
    refine forall_congr' fun v => ?_
    have : val v (idem Sᶜ) = if v ∈ S then 0 else 1 := by by_cases m : v ∈ S <;> simp [val_eq, ev_idem, m]
    by_cases m : v ∈ S
    · simp [this, m]
    · simp [this, m, h3 v m, ← le_mul_inv_iff₀ (zero_lt_iff.2 (val_ne b))]
  · intro g ne
    obtain ⟨x, e⟩ := scl_surjective g.out
    rw [← QuotientGroup.out_eq' g, ← e, Ne, k, ← ie'] at ne
    rw [← e]
    exact ite_eq_right_iff.2 fun a => by rw [if_neg fun h => ne ⟨a.symm, h⟩, smul_zero]

omit [Algebra ℤ_[p] R] in
theorem ez_singleton_eq_ite {I J : Type} (c : List (I × J) → R) (t : List I) (j : J) : ez c t [j] = if t = [] then 0 else c (t.map (·, j)) := by
  induction t generalizing c with
  | nil => simp [ez]
  | cons i t ih => by_cases h : t = [] <;> simp [ez, ih, h]

theorem Deep.zetaOne (h : Deep n X S la) :
    zetaOne κ S la = tp n X S fun g t => weight X la g.out * ek X.P (κ.c _) t (g.out • ball n S ∅) := by
  simp only [Zeta.zetaOne, Side.zetaCo, Side.transfer, Fib.pull, List.length_singleton, Finset.sum_range_one, zero_add, Nat.sub_self, mul_zero, pow_zero,
    one_smul, List.drop_zero, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, ez_singleton_eq_ite, Prod.map_id, List.map_id]
  refine congrArg _ (funext fun t => ?_)
  have fin := h.isLab.finite (isFam_fund_rank_one X) t
  have key (r : List (FibreVertex₂ K 1)) : ∑ᶠ b : GA K 1 ⧸ latOne p S, push (kernel κ 1 1) (r.map (·, default))
      (fun z => X.fund 1 1 [X.zetaLattice S (Cx.cong p K 1) default z] t •
        X.zetaKernel S (Cx.cong p K 1) stdTest la (fun a => if a ∈ latOne p S then (1 : R) else 0) z) b.out =
      ∑ g ∈ fin.toFinset, X.fund 1 1 [lat (ideleCongruenceSubgroup₂ p K) g.out] t • (weight X la g.out * ek X.P (κ.c _) r (g.out • ball n S ∅)) := by
    have e (x : (Af K)ˣ) (b : GA K 1 ⧸ latOne p S) : IsSUnit S (x / b.out.det⁻¹) ↔ b = ((scale₃ x)⁻¹ : GA K 1) := by
      conv_rhs => rw [← QuotientGroup.out_eq' b, eq_comm, QuotientGroup.eq]
      simp [← mem_latOne h.lev]
    have I (b : (Af K)ˣ) := integ_spread (a := b) (n := n) (F := fun x => X.fund 1 1 [lat (ideleCongruenceSubgroup₂ p K) x] t • weight X la x)
      (isDist_univ_ek (κ.cocycle J1) r) h.lev.finite
      (fun x u m => by simp only [h.inv x u m, (lat_eq (O := ideleCongruenceSubgroup₂ p K) (x := x * u) (a := x)).2 (by simpa using h.cong m)])
      fin.toFinset (by simp +contextual)
    have J (φ : Af K → R) : (integ (kernel κ 1 1 (r.map fun v => pairUp (v, default))) fun y => φ (y 0 0)) = integ (ek X.P (κ.c _) r) φ :=
      finsum_congr fun w => congrArg (· • w) (kernel_one κ r (φ ⁻¹' {w}))
    simp only [← J] at I
    simp only [push, zker_rank_one_eq_spread h.lev h.cls fun a => X.fund 1 1 [a] t, List.map_map, Function.comp_def, I]
    · simp only [e]
      rw [finsum_sum_comm _ _ fun g _ => (Set.finite_singleton (((scale₃ g.out)⁻¹ : GA K 1) : _ ⧸ latOne p S)).subset fun b n => (ite_ne_right_iff.1 n).1]
      exact Finset.sum_congr rfl fun g _ => by rw [finsum_eq_single _ _ fun _ n => if_neg n, if_pos rfl, smul_mul_assoc]
  rw [finsum_eq_sum_of_support_subset_of_finite _ (fun y n => left_ne_zero_of_smul n) fin]
  simp only [cup, ← List.map_drop, key]
  obtain e | ⟨g, m⟩ := fin.toFinset.eq_empty_or_nonempty
  · simp only [e, Finset.sum_empty, ite_self]
  · have l := h.isLab.length (isFam_fund_rank_one X) (fin.mem_toFinset.1 m)
    simp [l, List.ne_nil_of_length_eq_add_one l]

end ArtinAllFields.Zeta.RankOneMeasure
