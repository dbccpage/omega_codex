import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.DirectSum
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.Satake
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Tm
open Cx Ch Cx.Lc Cx.HeckeOperators Cx.Ind Function
open Cx.BorelIwasawa hiding dg
variable {p N : ℕ} [Fact p.Prime] {K R W σ : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup σ] [Module R σ] {X : Side p K} {S T : Set (Pl K)} {v : Pl K} {δ : Fin N → (Af K)ˣ →* Rˣ}
  {Λ Λ' : Type} [CommRing Λ] [Algebra R Λ] [CommRing Λ'] [Algebra R Λ']
open Loc (maxCompact)

instance : Fits (completionValuationRing v) := ⟨fun _ _ => by rw [valuationRing_valuation]; exact Valued.toNormedField.norm_le_iff, Loc.isTame_units_adic v⟩

variable (R) in
def jl : Lat (v.adicCompletion K) Λ N →ₗ[R] LocalGeneralLinear₃ N v → Λ := .pi fun g => Finsupp.lapply ↑g

theorem jl_apply_eq_apply (m : Lat _ Λ N) (g : LocalGeneralLinear₃ N v) : jl R m g = m g := rfl

variable (v δ) in
def diamondIdeal : Ideal R := .span {r | ∃ x i, IsSUnit ∅ x ∧ r = (δ i (part {v} x) : R) - 1}

theorem smooth_part (c : IsChar p T δ) (le : S ⊆ T) (i) : IsLocallyConstant (δ i ∘ part S) := by
  simpa only [comp_def, part_part, Set.inter_eq_right.2 le] using (c.smooth i).comp_continuous (continuous_part S)

theorem diamondIdeal_fg (c : IsChar p (insert v S) δ) : (diamondIdeal v δ).FG := by
  have k := isCompact_units (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := K))
  have fin {C : Set (Af K)ˣ} (k : IsCompact C) (i) : ((fun x => (δ i (part {v} x) : R) - 1) '' C).Finite := by
    have := isCompact_iff_compactSpace.1 k
    rw [Set.image_eq_range]
    exact (((smooth_part (S := {v}) c (by simp) i).comp (·.val - 1)).comp_continuous continuous_subtype_val).range_finite
  refine Submodule.fg_span ((Set.finite_iUnion (fin k)).subset fun _ ⟨x, i, u, e⟩ => Set.mem_iUnion.2 ⟨i, x, ⟨fun w => (u w id).le, fun w => ?_⟩, e.symm⟩)
  have := congrArg (ArtinSoluble.Z.K.Ad.val w) x.mul_inv
  rw [map_mul, u w id, one_mul, map_one] at this
  exact this.le

theorem part_unif : part {v} (unif v) = unif v := by rw [unif, part_part, Set.inter_self]

theorem unram_eq {G : Type} [CommGroup G] (χ : (Af K)ˣ →* G) (h : ∀ x, IsSUnit ∅ x → χ (part {v} x) = 1) (x) :
    (χ (part {v} x))⁻¹ = χ (unif v) ^ WithZero.log (ArtinSoluble.Z.K.Ad.val v x.val) := by
  have := h (part {v} (x * unif v ^ WithZero.log (ArtinSoluble.Z.K.Ad.val v x.val))) fun w _ => by
    rw [valuation_part, ite_eq_right_iff]
    rintro (rfl : w = v)
    have e (u : (Af K)ˣ) (n : ℤ) : ArtinSoluble.Z.K.Ad.val w (u ^ n).val = ArtinSoluble.Z.K.Ad.val w u.val ^ n := map_zpow ((ArtinSoluble.Z.K.Ad.val w).toMonoidHom.comp (Units.coeHom _)) u n
    rw [Units.val_mul, map_mul, e, valuation_unif, if_pos rfl, ← WithZero.exp_zsmul]
    simp [WithZero.exp_neg, -WithZero.inv_exp, EpsilonCharacter.val_ne]
  rwa [part_part, Set.inter_self, map_mul, map_zpow, part_unif, map_mul, map_zpow, mul_eq_one_iff_inv_eq] at this

variable (X v δ Λ) in
def yy (i : Fin N) : Λˣ := Units.map (algebraMap R Λ : R →* Λ) ((δ i * eps p X.P R ^ i.1 * eps p X.Pᶜ R ^ i.rev.1) (unif v))

variable (X v δ) in
def raise (f : GA K N → Λ) (a : GA K N) : Λ := ∑ᶠ x : LocalGeneralLinear₃ N v ⧸ maxCompact _ _, f (a * put v x.out) * pw (yy X v δ Λ) (ht (completionValuationRing v) x.out⁻¹)

variable (lev : IsLev p S) (hv : v ∉ S)
include lev hv

theorem absNorm_pow_mul_yy (i : Fin N) : (Ideal.absNorm v.asIdeal : Λ) ^ i.rev.1 * yy X v δ Λ i = algebraMap R Λ (δ i (unif v)) := by
  have a : eps p X.P R (unif v) = 1 := by
    simp only [eps, MonoidHom.comp_apply, unif, part_part, Set.inter_singleton_eq_empty.2 (notMem_P X lev hv), part_empty, map_one]
  rw [yy, Units.coe_map, MonoidHom.coe_coe, ← map_natCast (algebraMap R Λ), ← map_pow, ← map_mul, mul_comm]
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, a, one_pow, one_mul, mul_one, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc, ← mul_pow,
    eps_unif (R := R) X.Pᶜ (fun h => hv (lev.wild h)) (notMem_P X lev hv) X.totallyComplex]

variable (X δ Λ) in
theorem isAt_lat : IsAt X S δ (jl (v := v) (Λ := Λ) R) := by
  have mem {b : LocalGeneralLinear₃ N v} : put v b ∈ standardFlagStabilizer p N S ↔ b ∈ maxCompact _ _ := by
    rw [max_eq (completionValuationRing v)]
    exact ⟨fun h => by simpa [hv] using (isMax_lev lev hv).le _ ⟨_, (mem_stb_iff_part_mem.1 h).2, rfl⟩,
      fun h => let ⟨_, m, e⟩ := (isMax_lev lev hv).ge b h; e ▸ part_compl_mem_stb_of_mem_cong m⟩
  have one (b m) : chi X S δ ⟨put v b, m⟩ = 1 := (chi_eq X (t := 1) fun _ _ _ => by simp only [part_singleAt₂, if_neg hv, map_one]).trans (map_one _)
  have := QuotientGroup.discreteTopology (isOpen_max (N := N) (completionValuationRing v))
  refine ⟨fun a b h => Finsupp.ext (QuotientGroup.forall_mk.2 (congrFun h)), fun q => ⟨fun ⟨e, _, C, c, h⟩ => ?_, ?_⟩⟩
  · simp only [one, one_smul, mem] at e h
    refine ⟨.ofSupportFinite (q ·.out) ((c.image ((QuotientGroup.continuous_mk (N := maxCompact _ _)).comp (continuous_evalGL v))).finite_of_discrete.subset fun x n => ?_),
      funext fun g => ?_⟩
    · obtain ⟨b, m, k⟩ := h _ n
      exact ⟨_, k, by rw [comp_apply, evG_put_self, QuotientGroup.mk_mul_of_mem _ m, QuotientGroup.out_eq']⟩
    · obtain ⟨k, eq⟩ := QuotientGroup.mk_out_eq_mul (maxCompact _ _) g
      exact (congrArg q eq).trans (e _ k.2 _)
  rintro ⟨m, rfl⟩
  refine ⟨fun b h g => ?_, (IsLocallyConstant.of_discrete m).comp_continuous QuotientGroup.continuous_mk, _,
    (m.support.finite_toSet.image (put v ·.out)).isCompact, fun g n => ?_⟩
  · rw [one, one_smul]; exact congrArg m (QuotientGroup.mk_mul_of_mem _ (mem.1 h))
  · obtain ⟨k, eq⟩ := QuotientGroup.mk_out_eq_mul (maxCompact _ _) g
    exact ⟨k, mem.2 k.2, g, Finsupp.mem_support_iff.2 n, congrArg _ eq⟩

variable (X) in
theorem isAt_insert_prin_subtype (un : diamondIdeal v δ ≤ RingHom.ker (algebraMap R Λ)) : IsAt X (insert v S) δ ((unramifiedPrincipalSeries₃ (completionValuationRing v) (yy X v δ Λ)).subtype.restrictScalars R) := by
  have en (b : LocalGeneralLinear₃ N v) (w i j) : ev w ((put v b).val i j) = (evG w (put v b)).val i j := rfl
  have bo {b : LocalGeneralLinear₃ N v} : put v b ∈ borel₂ N K ↔ Tri b := forall₃_congr fun i j (l : j < i) =>
    ⟨fun h => by simpa [en] using congrArg (ev v) h, fun h => ArtinSoluble.Z.K.Ad.ev_ext fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*, l.ne']⟩
  have mem {b : LocalGeneralLinear₃ N v} : put v b ∈ standardFlagStabilizer p N (insert v S) ↔ Tri b := by simp [mem_stb_iff_part_mem, part_singleAt₂, bo]
  have val (b m) (z : Λ) : chi X (insert v S) δ ⟨put v b, m⟩ • z = z * pw (yy X v δ Λ) (hb (completionValuationRing v) b) := by
    obtain ⟨t, h⟩ : ∃ t, X.IsTri (put v b) t := ⟨_, isTri_tor X ⟨_, bo.2 (mem.1 m)⟩⟩
    rw [chi_eq X (t := fun i => part {v} (t i)) (by simpa [part_singleAt₂] using isTri_part X h {v}), Units.smul_def, Algebra.smul_def, mul_comm, wt_apply]
    refine congrArg (fun u : Λˣ => z * u) ((map_prod (Units.map (algebraMap R Λ : R →* Λ)) ..).trans (Finset.prod_congr rfl fun i _ => ?_))
    have e : b.val i i = ev v (t i).val := by
      have := congrArg (ev v) (((isTri_iff X).1 h).2 i)
      rwa [en, evG_put_self, ← val_evalUnits, evalUnits_mix, if_neg (notMem_P X lev hv)] at this
    rw [part_part, Set.inter_eq_right.2 (by simp), map_inv, hb, toAdd_ofAdd, e, valuationRing_valuation]
    refine unram_eq ((Units.map (algebraMap R Λ : R →* Λ)).comp (δ i * eps p X.P R ^ i.1 * eps p X.Pᶜ R ^ i.rev.1)) (fun x u => Units.ext ?_) _
    have o (T) := eps_unit (R := R) T {v}ᶜ (Set.subset_compl_singleton_iff.2 fun h => hv (lev.wild h)) (x := x) (fun w _ => u w id) X.totallyComplex
    rw [compl_compl] at o
    simpa [o, sub_eq_zero] using un (Ideal.subset_span ⟨x, i, u, rfl⟩)
  refine ⟨Subtype.val_injective, fun q => ⟨fun h => ⟨⟨q, h.2, fun b t g => (h.1 b (mem.2 t) g).trans (val ..)⟩, rfl⟩, ?_⟩⟩
  rintro ⟨q, rfl⟩
  refine ⟨fun b m g => (q.2.2 b (mem.1 m) g).trans (val ..).symm, q.2.1, _, isCompact_cong (p := 1), fun g _ => ?_⟩
  obtain ⟨b, m, k⟩ := iwasawa (put v g)
  exact ⟨evG v b, mem.2 (bo.1 (put_evG_eq_part_singleton b ▸ part_mem_borel m _)), (show part {v} (put v g * b) = put v (g * evG v b) by at_place v) ▸ part_mem_cong {v} k⟩

variable {f : GA K N → Λ} {e : GA K N → R} {A : Set (Pos K)}

theorem raise_fin (m : f ∈ X.ps Λ S δ) (a) (u : _ → Λ) : (support fun x : LocalGeneralLinear₃ N v ⧸ maxCompact _ _ => f (a * put v x.out) * u x).Finite := by
  obtain ⟨m, e⟩ := ((isAt_lat X δ Λ lev hv).2 _).1 (at_slice m a)
  refine m.support.finite_toSet.subset fun x n => Finsupp.mem_support_iff.2 ?_
  simpa only [← congrFun e, jl_apply_eq_apply, QuotientGroup.out_eq'] using left_ne_zero_of_mul n

omit lev hv in
theorem raise_tensorAt (o : Off X S v δ e) (m : Lat _ Λ N) : raise X v δ (tensorAt₂ e (jl R m)) = tensorAt₂ e (poissonTransform (completionValuationRing v) (yy X v δ Λ) m) := funext fun a => by
  rw [tensorAt₂, ← Pi.smul_apply (e a), ← LinearMap.map_smul_of_tower, pois_eq_finsum]
  simp only [raise, tensorAt₂, o.put, map_mul, evG_put_self, jl_apply_eq_apply, Finsupp.smul_apply]

theorem ten_jl_mem_ps (o : Off X S v δ e) (m : Lat (v.adicCompletion K) Λ N) : tensorAt₂ e (jl R m) ∈ X.ps Λ S δ :=
  o.tensorAt_mem_principalSeries (((isAt_lat X δ Λ lev hv).2 _).2 ⟨m, rfl⟩)

theorem heckeP_ten_jl (o : Off X S v δ e) (m : Lat _ Λ N) {i} (le : i ≤ N) :
    heckeP v i (tensorAt₂ e (jl R m)) = tensorAt₂ e (jl R (((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2 : Λ) • tt (completionValuationRing v) i m)) := funext fun a => by
  rw [heckeP, Pi.smul_apply, (sph_of lev hv (ten_jl_mem_ps lev hv o m).2.1).heckeT]
  simp [tensorAt₂, o.put, jl_apply_eq_apply, tt_apply (completionValuationRing v) le, ← Finset.smul_sum]

theorem raise_hecke (m : f ∈ X.ps Λ S δ) {w} (ne : v ≠ w) (s : Sph w f) (i) : raise X v δ (heckeP w i f) = heckeP w i (raise X v δ f) := by
  have c (a : GA K N) (g h) : a * put w g * put v h = a * put v h * put w g := by rw [mul_assoc, mul_singleAt_comm (evG_put_of_ne ne), mul_assoc]
  have s' : Sph w (raise X v δ f) := fun u h a => by simp only [raise, c, s u h]
  funext a
  simp only [s.heckeP Λ, s'.heckeP Λ, hp_apply, raise, Finset.smul_sum, smul_finsum' _ (raise_fin lev hv m _ _), ← c, Finset.sum_mul, smul_mul_assoc]
  exact finsum_sum_comm _ _ fun Z _ => (raise_fin lev hv m _ _).subset fun _ => right_ne_zero_of_smul

theorem raise_map (m : f ∈ X.ps Λ S δ) (w : Λ →ₐ[R] Λ') : w ∘ raise X v δ f = raise X v δ (w ∘ f) := funext fun a =>
  (map_finsum w (raise_fin lev hv m _ _)).trans (finsum_congr fun _ => (map_mul ..).trans (congrArg _
    (DFunLike.congr_fun (gen_ext (f := (w : Λ →* Λ').comp (pw _)) fun i => by rw [MonoidHom.comp_apply, pw_gen_eq, pw_gen_eq]; exact w.commutes _) _)))

theorem isMap_raise (c : IsChar p S δ) (hA : X.IsSupp S A) (un : diamondIdeal v δ ≤ RingHom.ker (algebraMap R Λ)) :
    (X.ord S δ A Λ).IsMap (X.ord (insert v S) δ A Λ) id id (raise X v δ) := by
  have lin : LinOn (X.ps Λ S δ) (raise X v δ) := ⟨fun f a g b => funext fun x =>
    (finsum_congr fun _ => add_mul ..).trans (finsum_add_distrib (raise_fin lev hv a x _) (raise_fin lev hv b x _)),
    fun r f a => funext fun x => (finsum_congr fun _ => smul_mul_assoc ..).trans (smul_finsum' r (raise_fin lev hv a x _)).symm⟩
  refine ⟨fun _ _ => rfl, fun _ _ => lin, fun γ _ _ f _ => funext fun a => by simp only [Side.sys, raise, mul_assoc, id], fun _ _ f m => ?_, fun s _ f _ z => ?_⟩
  · exact ((isAt_lat X δ Λ lev hv).span c m (P := fun f => f ∈ X.ps Λ S δ ∧ raise X v δ f ∈ X.ps Λ (insert v S) δ) ⟨zero_mem _, by rw [lin.zero]; exact zero_mem _⟩
      (fun f g a b => ⟨add_mem a.1 b.1, lin.add f a.1 g b.1 ▸ add_mem a.2 b.2⟩) fun e m o => ⟨ten_jl_mem_ps lev hv o m,
      raise_tensorAt o m ▸ (o.level (by simp +contextual)).tensorAt_mem_principalSeries (((isAt_insert_prin_subtype X lev hv un).2 _).2 ⟨⟨_, pois_mem_prin _ _ m⟩, rfl⟩)⟩).2
  · rw [List.map_id]
    exact fun a al => finsum_eq_zero_of_forall_eq_zero fun x => mul_eq_zero_of_left (z _ fun F sh => allows_mul_put X hv hA (al F sh) _) _

end ArtinAllFields.Tm
