import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.TateIntegral
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.Pole
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KroneckerKernel
noncomputable section
open scoped Classical Pointwise
open Filter NumberField
namespace ArtinAllFields.Zeta.RankOneMeasure
open Matrix Ch ArtinAllFields.Cx Lc
open ArtinSoluble.Z.K.Ad (val)
variable {p n : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {P S A : Set (Pl K)} {v q : Pl K} {la : (Af K)ˣ → R}

def un : (𝓞 K)ˣ →* GeneralLinearOver K 1 := scale₃.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

theorem un_injective₂ : Function.Injective (un (K := K)) := scl_injective.comp (Units.map_injective RingOfIntegers.coe_injective)

theorem io_mem_lvl_iff {γ : GeneralLinearOver K 1} : io P γ ∈ lvl 0 ∅ ↔ γ ∈ un.range := by
  refine ⟨fun h => ?_, ?_⟩
  · replace h : princ γ.det ∈ lvl 0 ∅ := by simpa [io] using cl_mem h P
    obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem (x := γ.det.val) fun v => (h v).1.le
    obtain ⟨b, hb⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem (x := γ.det⁻¹.val) fun v => (inv_mem h v).1.le
    exact ⟨.mkOfMulEqOne a b (RingOfIntegers.ext ((congrArg₂ (· * ·) ha hb).trans γ.det.mul_inv)), (congrArg scale₃ (Units.ext ha)).trans (scalar_det₂ γ)⟩
  · rintro ⟨u, rfl⟩
    simp only [io, un, MonoidHom.comp_apply, det_scalar₂]
    have k (u : (𝓞 K)ˣ) : (princ (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)).val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := ArtinSoluble.Z.K.Ad.alg_mem u.val
    have := isSUnit_of_mem ∅ (k u) (by simpa only [map_inv] using k u⁻¹)
    exact cl_mem (mem_lvl.2 fun v => ⟨this v (by simp), by simp⟩) _

theorem isNeat_of_finite_index_torsion_free {Δ : Subgroup (GeneralLinearOver K 1)} (le : Δ ≤ un.range) (fi : (Δ.comap un).index ≠ 0) (tf : ∀ u : Units.torsion K, un u.1 ∈ Δ → u.1 = 1) :
    IsNeat Δ := by
  have e (u) : GeneralLinearGroup.map (algebraMap (𝓞 K) K) (scale₃ u) = un u := by ext i j; simp [un]
  have : (GeneralLinearGroup.map (algebraMap (𝓞 K) K)).range = un.range := by ext γ; simp only [MonoidHom.mem_range, scl_surjective.exists, e]
  refine ⟨⟨⟨by rwa [this, ← Subgroup.index_comap]⟩, ⟨by simp [this, Subgroup.relIndex_eq_one.2 le]⟩⟩, fun γ m n x h => ?_⟩
  obtain ⟨u, rfl⟩ := le m
  by_cases z : x 0 = 0
  · simp [show x = 0 from funext (Fin.forall_fin_one.2 z)]
  have k (u : (𝓞 K)ˣ) (h : (un u).val *ᵥ x = x) : u = 1 := by simpa [mulVec, dotProduct, un, z] using congrFun h 0
  obtain rfl : u = 1 := tf ⟨u, isOfFinOrder_iff_pow_eq_one.2 ⟨n + 1, n.succ_pos, k _ (by rwa [map_pow])⟩⟩ m
  simp

theorem eq_one_of_evU_io_eq_one {γ : GeneralLinearOver K 1} (h : evU v (io P γ) = 1) : γ = 1 := by
  have : evU v (princ γ.det) = 1 := by by_cases m : v ∈ P <;> simpa [io, m] using h
  rw [evalUnits_princ, map_eq_one_iff _ (Units.map_injective (f := (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)) (algebraMap K (v.adicCompletion K)).injective)] at this
  rw [← scalar_det₂ γ, this, map_one]

theorem eventually_isNeat_comap_lvl (P : Set (Pl K)) (q : Pl K) : ∀ᶠ n in atTop, IsNeat ((lvl n {q}).comap (io P)) := by
  have (u : Units.torsion K) : ∀ᶠ n in atTop, io P (un u.1) ∈ lvl n {q} → u.1 = 1 := by
    by_cases e : u.1 = 1
    · exact .of_forall fun _ _ => e
    refine (eventually_lvl (Set.finite_singleton q) (isOpen_ne (x := io P (un u.1))) ?_).mono fun n h m => (h _ m rfl).elim
    rintro _ - h rfl
    exact e ((map_eq_one_iff _ un_injective₂).1 (eq_one_of_evU_io_eq_one (h q rfl)))
  refine (eventually_all.2 this).mono fun n k => isNeat_of_finite_index_torsion_free (fun γ h => io_mem_lvl_iff.1 (lvl_le h)) ?_ k
  rw [Subgroup.comap_comap, ← QuotientGroup.ker_mk' (lvl n {q}), MonoidHom.comap_ker, Subgroup.index_ker]
  exact Nat.card_ne_zero.2 ⟨inferInstance, (finite_ray (n := n) (Set.finite_singleton q) (isCompact_lvl (n := 0) Set.finite_empty)).subset
    fun _ ⟨u, e⟩ => ⟨_, (io_mem_lvl_iff (P := P)).2 ⟨u, rfl⟩, e⟩⟩

theorem classFn_mul (h : IsClassFn S la) (g) : IsClassFn S fun x => la (x * g) :=
  ⟨h.smooth.comp_continuous (continuous_mul_const g), fun x u => by rw [mul_right_comm, h.princ], fun x u k => by rw [mul_right_comm, h.unram _ _ k]⟩

theorem classFn_op {Y : Type} {la' : (Af K)ˣ → R} (h : IsClassFn S la) (h' : IsClassFn S la') (f : R → R → Y) : IsClassFn S fun x => f (la x) (la' x) :=
  ⟨h.smooth.comp₂ h'.smooth f, fun x u => by rw [h.princ, h'.princ], fun x u k => by rw [h.unram _ _ k, h'.unram _ _ k]⟩

theorem classFn_insert (h : IsClassFn S la) (v) : IsClassFn (insert v S) la := ⟨h.smooth, h.princ, fun x u k => by
  rw [← h.unram x (part (insert v S)ᶜ u) fun w _ => by rw [valuation_part]; split_ifs with m; exacts [k w m, rfl], part_part,
    Set.inter_eq_right.2 (Set.compl_subset_compl.2 (Set.subset_insert _ _))]⟩

theorem lev_insert (h : IsLev p S) (v) : IsLev p (insert v S) := ⟨h.finite.insert v, h.wild.trans (Set.subset_insert _ _)⟩

variable [Fact p.Prime] [Algebra ℤ_[p] R] (κ : X.KroneckerData R)

theorem Deep.diff (h : Deep n X S la) (nm : v ∉ S) : Zeta.zetaOne κ S la - Zeta.zetaOne κ S (fun x => la (x * unif v)) =
    tp n X S fun g t => weight X la g.out * ek X.P (κ.c _) t (g.out • ball n S {v}) := by
  have u1 (w) (m : w ∈ X.P) : evU w (unif v) = 1 := by simp [unif, ne_of_mem_of_not_mem (side_sub X h.lev m) nm]
  have u2 : cl X.P (unif v) = (unif v)⁻¹ := idele_ext fun w => by simp +contextual [u1]
  have u3 : eps p X.P R (unif v) = 1 := (eps_congr (a := 1) (by simpa using u1)).trans (map_one _)
  have e (x) : weight X (fun x => la (x * unif v)) x = weight X la (x / unif v) := by simp [weight, u2, u3]
  have h' : Deep n X S fun x => la (x * unif v) := ⟨h.lev, classFn_mul h.cls _, h.cong, fun x u m => by rw [e, e, mul_div_right_comm, h.inv _ _ m]⟩
  rw [h.zetaOne, h'.zetaOne, tp, tp, ← h.isLab.top_mul (isFam_fund_rank_one X) (h'.isCoc κ) (unif v), ← h.isLab.top_sub (isFam_fund_rank_one X)]
  refine congrArg _ (funext (QuotientGroup.mk_surjective.forall.2 fun x => funext fun t => ?_))
  simp only [← QuotientGroup.mk_mul, out_mk _ h.inv, out_mk _ h'.inv, out_ball subset_rfl]
  rw [e, mul_div_cancel_right, ← mul_sub, mul_smul,
    ball_insert (dist_mul (isDist_univ_ek (κ.cocycle _) t) x) h.lev.finite Set.finite_empty nm (Set.notMem_empty v) |>.symm, insert_empty_eq]

theorem zetaOne_insert (lev : IsLev p S) (nil : IsNilpotent (p : R)) (h : IsClassFn S la) (nm : v ∉ S) :
    zetaOne κ (insert v S) la = zetaOne κ S la - zetaOne κ S fun x => la (x * unif v) := by
  obtain ⟨n, h, h'⟩ := ((eventually_deep X lev nil h).and (eventually_deep X (lev_insert lev v) nil (classFn_insert h v))).exists
  have := (lev.finite.insert v).to_subtype
  let q : Ray n (insert v S) →* Ray n S := QuotientGroup.map _ _ (.id _) (lvl_anti le_rfl (Set.subset_insert _ _))
  have q1 (x : (Af K)ˣ) : q x = x := rfl
  have q2 (g) : q g = g.out := by rw [← q1, QuotientGroup.out_eq']
  have ker (g) : g ∈ inertia n v (insert v S) ↔ q g = 1 := by
    rw [mem_inertia]
    refine ⟨?_, fun e => ?_⟩
    · rintro ⟨u, m, rfl⟩
      exact (QuotientGroup.eq_one_iff (part {v} u)).2 fun w => ⟨(part_mem m _ w).1, fun k => by simp [ev_part, ne_of_mem_of_not_mem k nm]⟩
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
      rw [q1, QuotientGroup.eq_one_iff] at e
      have := mul_mem (inv_mem (part_mem e {v})) e
      exact ⟨x, lvl_le e, QuotientGroup.eq.2 fun w => ⟨(this w).1, fun m => m.elim (by rintro rfl; simp [ev_part]) (this w).2⟩⟩
  rw [h.diff κ nm, h'.zetaOne]
  refine Eq.trans (by simp only [q2, lat_out h.cong, out_mk _ h.inv]) <| (h.isLab.top_push (isFam_fund_rank_one X) q
    (fun g => Finset.univ.image fun u : inertia n v (insert v S) => u.1 * g.out) (fun g g' => ?_)
    fun g t => weight X la (q g).out * ek X.P (κ.c _) t (g.out • ball n (insert v S) ∅)).trans (congrArg _ (funext₂ fun g t => ?_))
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, ← eq_mul_inv_iff_mul_eq, Subtype.exists, exists_prop, exists_eq_right]
    rw [ker, map_mul, map_inv, q1, QuotientGroup.out_eq', mul_inv_eq_one]
  · rw [Finset.sum_image fun _ _ _ _ e => Subtype.ext (mul_right_cancel e)]
    simp only [map_mul, fun u : inertia n v (insert v S) => (ker _).1 u.2, one_mul, q1, QuotientGroup.out_eq']
    rw [← Finset.mul_sum, sum_inertia (isDist_univ_ek (κ.cocycle _) t) subset_rfl Set.finite_empty nm, insert_empty_eq]

variable (X) in
theorem isThin_ball (a : A.Finite) (na : q ∉ A) (nw : q ∉ wild p K) (x : (Af K)ˣ) : IsThin (ZMod p) (transl X.P) (x • ball n A {q}) := by
  obtain ⟨t, inj, h⟩ := exists_residues (n := n) a na (fun m => nw (X.nonempty.2.1 m)) x
  have := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
  have := Fintype.ofFinite (𝓞 K ⧸ q.asIdeal)
  let _ := (PadicInt.toZMod (p := p)).toAlgebra
  have c : (Fintype.card (𝓞 K ⧸ q.asIdeal) : ZMod p) = 1 := by
    simpa [eps_eq_one X (ZMod.natCast_self p), Ideal.absNorm_apply, Submodule.cardQuot_apply] using eps_unif (R := ZMod p) .univ nw trivial
  refine ⟨test_mul (test_ball a (Set.finite_singleton q)) x,
    Finset.univ.map ⟨fun i => ⟨⟨1, t i⟩, rfl⟩, fun _ _ e => inj (congrArg (·.1.t) e)⟩, by rwa [Finset.card_map], fun y => ?_⟩
  obtain ⟨j, h⟩ := h y
  rw [Finset.sum_map]
  refine (Finset.sum_congr rfl fun i _ => if_congr (Iff.trans (iff_of_eq (congrArg _ ?_)) (h i)) rfl rfl).trans ?_
  · change (⟨1, t i⟩ : AffineLineMap X.P)⁻¹ • y = _
    simp [ax_smul, sub_eq_neg_add]
  · by_cases m : y ∈ x • ball n A ∅
    · simp only [m, true_and, Finset.sum_boole, Finset.filter_ne', Finset.cast_card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, c, sub_self]
    · simp [m]

theorem zetaOne_unif (lev : IsLev p S) (ch : (p : R) = 0) (h : IsClassFn S la) (k : KillsJ S la) (nv : v ∉ S) (nq : q ∉ insert v S) :
    zetaOne κ (insert v S) (fun x => la (x * unif q)) = zetaOne κ (insert v S) la := by
  obtain ⟨n, h, neat⟩ := ((eventually_deep X (lev_insert lev v) (ch ▸ .zero) (classFn_insert h v)).and (eventually_isNeat_comap_lvl X.P v)).exists
  have fin := h.lev.finite
  have := fin.to_subtype
  have one := eps_eq_one X ch X.P
  obtain ⟨e, dist, he⟩ := letI : Module (ZMod p) R := AddCommGroup.zmodModule (by simp [ch])
    exists_extension (κ.cocycle J1) (ZMod p) (by simp [one]) (by simp)
  replace he {A} (s : A ⊆ insert v S) (x : (Af K)ˣ) := he (x • ball n A {q}) (isThin_ball X (fin.subset s) (nq <| s ·) (nq <| h.lev.wild ·) x)
    (test_ne (T := X.Pᶜ) (v := q) (fin.subset s) (Set.finite_singleton q) (nq <| side_sub X h.lev ·) (.inr rfl))
  have inv (γ x) : weight X la (io X.P γ * x) = weight X la x := by simp [weight, one, io, mul_comm (princ _), h.cls.princ]
  have le : lvl n (insert v S) ≤ lvl n {v} := lvl_anti le_rfl (by simp)
  have lab := isCocompactLabelling_ray fin le lvl_le neat
  obtain ⟨w, hw⟩ := X.nonempty.1
  rw [eq_comm, ← sub_eq_zero, h.diff κ nq]
  simp only [← fun x => (he subset_rfl x).2 (test_ne fin (Set.finite_singleton q) hw (.inl (side_sub X h.lev hw))).sub]
  refine (lab.top_eq (isFam_fund_rank_one X) h.isLab (isCoc_ball (fun x => (he subset_rfl x).1) subset_rfl h.inv (by simp [inv, one]))).trans ?_
  obtain ⟨V, _, i, inj, ran⟩ : ∃ (V : Type) (_ : Fintype V) (i : V → Pl K), i.Injective ∧ Set.range i = S :=
    ⟨S, lev.finite.fintype, _, Subtype.val_injective, Subtype.range_coe⟩
  have mem (j) : i j ∈ S := ran.le ⟨j, rfl⟩
  let A (T : Finset V) := insert v S \ i '' T
  have s (T) : A T ⊆ insert v S := Set.diff_subset
  have nA {T j} (m : j ∈ T) : i j ∉ A T := fun h => h.2 ⟨j, m, rfl⟩
  refine Eq.trans (by simp only [A, Finset.coe_empty, Set.image_empty, Set.diff_empty]) <|
    pole (X.isFund 1 1) lab fib_rank_one_ok (fun j => inertia n (i j) _) (fun j => unif (i j)) (fun j => ?ind) ?lat
    (fun T g t => e t (g.out • ball n (A T) {q})) (fun T => ?co) ?h1 ?h2 (fun g => weight X la g.out) (fun γ => ?inv) fun z hz => ?kill
  case ind =>
    refine ⟨QuotientGroup.map _ _ (part {i j}) fun _ h => part_mem h _, fun l u m => ?_⟩
    obtain ⟨u, -, rfl⟩ := mem_inertia.1 m
    change QuotientGroup.mk (part {i j} (part {i l} u)) = _
    by_cases e : l = j <;> simp [part_part, e, inj.eq_iff]
  case lat =>
    refine fun j u m => QuotientGroup.mk_surjective.forall.2 fun x => ?_
    obtain ⟨u, mu, rfl⟩ := mem_inertia.1 m
    rw [← QuotientGroup.mk_mul, lat_out le, lat_out le, lat_eq, inv_mul_cancel_comm_assoc]
    exact fun w => ⟨(part_mem mu _ w).1, by rintro rfl; simp [ev_part, (ne_of_mem_of_not_mem (mem j) nv).symm]⟩
  case co => simpa only [one_mul] using isCoc_ball (F := fun _ => 1) (fun x => (he (s T) x).1) (s T) (by simp) (by simp [one])
  case h1 =>
    refine fun T j mj u m => QuotientGroup.mk_surjective.forall.2 fun x t => ?_
    obtain ⟨u, mu, rfl⟩ := mem_inertia.1 m
    rw [← QuotientGroup.mk_mul, out_ball (s T), out_ball (s T), mul_comm, mul_smul,
      mul_ball (u := part {i j} u) (n := n) (A := A T) fun w => ⟨(part_mem mu _ w).1, fun k => by simp [ev_part, ne_of_mem_of_not_mem k (nA mj)]⟩]
  case h2 =>
    refine fun T j mj => QuotientGroup.mk_surjective.forall.2 fun x t => ?_
    have a : A T = insert (i j) (A (insert j T)) := Set.ext fun w => by
      obtain rfl | ne := eq_or_ne w (i j)
      · simp [A, mem, inj.eq_iff, mj]
      · simp [A, ne, ne.symm]
    have b := nA (Finset.mem_insert_self j T)
    rw [a, sum_inertia (dist t) (a ▸ s T) (Set.finite_singleton q) b, ← QuotientGroup.mk_mul, out_ball (s _), out_ball (s _), mul_comm, mul_smul]
    exact ball_insert (dist_mul (dist t) x) (fin.subset (s _)) (Set.finite_singleton q) b (ne_of_mem_of_not_mem (Set.mem_insert_of_mem v (mem j)) nq)
  case inv => exact QuotientGroup.mk_surjective.forall.2 fun x => (out_mk _ h.inv (io X.P γ * x)).trans (by rw [inv, out_mk _ h.inv])
  case kill =>
    have (j : V) : ∃ u : (Af K)ˣ, z j = part {i j} u := (hz j).elim (fun m => (mem_inertia.1 m).imp fun _ h => h.2.symm) (⟨_, ·⟩)
    choose u hu using this
    refine QuotientGroup.mk_surjective.forall.2 fun x => ?_
    rw [← k (cl X.P x) (cl X.P (∏ j, part {i j} (u j)))⁻¹, ← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
    refine finsum_mem_eq_of_bijOn (fun T : Finset V => i '' T) ⟨fun T _ => Set.image_subset_iff.2 fun j _ => mem j,
      (inj.image_injective.comp Finset.coe_injective).injOn, fun T m => ⟨(i ⁻¹' T).toFinset, trivial, ?_⟩⟩ fun T _ => ?_
    · simp only [Set.coe_toFinset]; exact Set.image_preimage_eq_of_subset (ran ▸ m)
    have a (y) : part (i '' T) (cl X.P y) = cl X.P (part (i '' T) y) := idele_ext fun w => by
      simp only [evalUnits_part, evU_cl]; split_ifs <;> simp
    have b : part (i '' T) (∏ j, part {i j} (u j)) = ∏ j ∈ T, part {i j} (u j) := by
      rw [map_prod, ← Fintype.prod_extend_by_one T]
      exact Finset.prod_congr rfl fun j _ => by by_cases m : j ∈ T <;> simp [part_part, m, inj.eq_iff]
    simp only [hu, ← QuotientGroup.mk_prod, ← QuotientGroup.mk_div, out_mk _ h.inv]
    rw [map_inv, a, b, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, weight, one, Units.val_one, mul_one, map_div, div_eq_mul_inv]

variable (X) in
include X in
theorem classFn_translates (fin : S.Finite) (h : IsClassFn S la) (Φ : ((Af K)ˣ → R) → R) : IsClassFn S fun g => Φ fun x => la (x * g) := by
  obtain ⟨n, k⟩ := (eventually_inv X fin h).exists
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun g => ⟨_, (isOpen_lvl (n := n) fin).smul g, ⟨1, one_mem _, mul_one g⟩, ?_⟩,
    by simp [← mul_assoc, h.princ], fun g u m => by simp [← mul_assoc, h.unram _ _ m]⟩
  rintro _ ⟨u, m, rfl⟩
  simp [← mul_assoc, k u m]

variable (X) in
include X in
theorem const_of_unif (lev : IsLev p S) (h : IsClassFn S la) (k : ∀ v ∉ S, ∀ x, la (x * unif v) = la x) (x) : la x = la 1 := by
  obtain ⟨n, a⟩ := (eventually_inv X lev.finite h).exists
  let H : Subgroup (Af K)ˣ := ⟨⟨⟨{u | ∀ x, la (x * u) = la x}, fun a b x => by rw [← mul_assoc, b, a]⟩, by simp⟩,
    fun {u} a x => by simpa using (a (x * u⁻¹)).symm⟩
  simpa using mem_of_unif lev.finite (X.nonempty.1.mono (side_sub X lev)) H (fun _ _ => h.princ _ _) a k x 1

end ArtinAllFields.Zeta.RankOneMeasure
