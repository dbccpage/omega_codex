import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.RadicalDilations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.InducedSheaves
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
open CategoryTheory Filter Topology Function Sh _root_.ArtinAllFields.Cx Lc
open HeckeOperators (put)
open BruhatCochains (localIdele)
variable {p N M e m : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) {v : Pl K} {T : Set (Pl K)} {B : Blk N M K}

theorem conj_val {H : Type} [Group H] {𝔅 : Set (GA K N × H × R)} {V : Rep.{0} R H} {b a r} (h : (b, a, r) ∈ 𝔅) (g f) :
    (indRho 𝔅 V (g * b * g⁻¹) f).1 g = r • V.ρ a (f.1 g) := by rw [indRho_apply, ← f.2.1 _ h]; simp [mul_assoc]

variable (v) in
def fl : (v.adicCompletion K)ˣ →* (Af K)ˣ := if v ∈ X.P then (localIdele v)⁻¹ else localIdele v

theorem part_localElement (hv : v ∈ T) (x) : part T (fl X v x) = fl X v x := by unfold fl; split_ifs <;> simp [BruhatCochains.part_localIdele, hv]
theorem continuous_localElement : Continuous (fl X v) := by unfold fl; split_ifs; exacts [(BruhatCochains.continuous_localIdele₅ v).inv, BruhatCochains.continuous_localIdele₅ v]
theorem nv_fl_same (x) : Par.nv X v (fl X v x) = x := by by_cases h : v ∈ X.P <;> simp [Par.nv, fl, h]
theorem nv_fl_of_ne {w} (n : w ≠ v) (x) : Par.nv X w (fl X v x) = 1 := by by_cases h : v ∈ X.P <;> simp [Par.nv, fl, h, n]

variable (v) in
def tor (I : Finset (Fin N)) : (v.adicCompletion K)ˣ →* Fin N → (Af K)ˣ := .pi fun i => if i ∈ I then fl X v else 1

theorem tor_apply (I : Finset (Fin N)) (x i) : tor X v I x i = if i ∈ I then fl X v x else 1 := by by_cases h : i ∈ I <;> simp [tor, h]

section
variable {l : Fin N → ℕ} {I : Finset (Fin N)} {P : Matrix (Fin N) (Fin N) (v.adicCompletion K)} (k : IsProj l I P)

theorem tri_line (t : P.BlockTriangular id) (x) : X.IsTri (put v (line k.idem x)) (tor X v I x) := fun i j le => ArtinSoluble.Z.K.Ad.ev_ext fun w => by
  rw [Par.ev_nat, tor_apply]
  change (evG w _).val i j = _
  obtain rfl | n := eq_or_ne w v
  · obtain rfl | lt := le.eq_or_lt
    · by_cases h : j ∈ I <;> simp [val_line, k.diagonalEq, h, nv_fl_same]
    · simp [val_line, t lt, lt.ne']
  · by_cases h : i ∈ I <;> simp [n, nv_fl_of_ne, h, Matrix.one_apply]

theorem blk_line (hv : v ∈ B.V) (t : P.BlockTriangular (Par.lab B v)) (x : (v.adicCompletion K)ˣ) {g : GL (Fin M) (v.adicCompletion K)}
    (e : g.val = 1 + (x.1 - 1) • P.submatrix (B.idx v) (B.idx v)) : B.IsTri X (put v (line k.idem x)) (put v g) (tor X v (I.filter fun i => ¬ B.Has v i.1) x) :=
  Par.isTri_iff.2 fun w => by
    obtain rfl | n := eq_or_ne w v
    · simp only [HeckeOperators.evG_put_self, val_line, e]
      refine ⟨Matrix.blockTriangular_one.add fun i j l => by simp [t l], Matrix.ext fun i j => by simp [Par.bl, hv, Matrix.one_apply, (Par.idx_mono B w).injective.eq_iff], fun i => ?_⟩
      by_cases a : i ∈ I <;> by_cases b : B.Has w i <;> simp [tor_apply, Par.dl, k.diagonalEq, nv_fl_same, a, b]
    · simp [n, Matrix.blockTriangular_one, tor_apply, apply_ite (Par.nv X w), nv_fl_of_ne]
end

variable [Fact p.Prime] [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ)

variable (p K e m) in
structure Deep : Prop where
  ne : m ≠ 0
  dvd : p ^ e ∣ m
  eps : ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (T : Set (Pl K)) c, Ideal.Quotient.mk (.span {(p : R) ^ e}) (eps p T R c) ^ m = 1

variable (p K e) in
theorem exists_deep : ∃ m, Deep p e m K := ⟨(p ^ e).totient * p ^ e, by simp [NeZero.ne], dvd_mul_left .., fun R _ _ T c => by
  have (u : ℤ_[p]ˣ) : Ideal.Quotient.mk (.span {(p : R) ^ e}) (algebraMap ℤ_[p] R u) ^ (p ^ e).totient = 1 := by
    have : u.1 ^ (p ^ e).totient - 1 ∈ RingHom.ker (PadicInt.toZModPow e) := by
      rw [RingHom.sub_mem_ker_iff, map_pow, map_one]; exact congrArg Units.val (ZMod.pow_totient (u.map (PadicInt.toZModPow e).toMonoidHom))
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
    rw [← map_pow, Ideal.Quotient.mk_eq_one_iff_sub_mem, Ideal.mem_span_singleton]
    simpa using map_dvd (algebraMap ℤ_[p] R) this
  rw [pow_mul]; exact (congrArg (· ^ _) (this _)).trans (one_pow _)⟩

theorem Deep.wt (d : Deep p e m K) (hv : v ∈ T) (I y) : Ideal.Quotient.mk (.span {(p : R) ^ e}) (X.wt T δ (tor X v I (y ^ m)))⁻¹.val =
    ∏ i ∈ I, Ideal.Quotient.mk (.span {(p : R) ^ e}) (δ i (fl X v y)).val ^ m := by
  rw [Side.wt, MonoidHom.finsetProd_apply, ← Finset.prod_inv_distrib, Units.coe_prod, map_prod, ← Fintype.prod_ite_mem I]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, inv_inv, MonoidHom.mul_apply, MonoidHom.pow_apply, Pi.evalMonoidHom_apply, tor_apply]
  split_ifs <;> simp [part_localElement X hv, d.eps]

theorem Deep.rel (d : Deep p e m K) (fin : T.Finite) (le : B.V ⊆ T) (hv : v ∈ T) {I y b j} (t : B.IsTri X b (j ^ m) (tor X v I (y ^ m))) :
    ∃ c : R, (b, j ^ m, (∏ i ∈ I, δ i (fl X v (y ^ m))).val + p ^ e * c) ∈ parRel X T δ B := by
  obtain ⟨c, h⟩ : (p : R) ^ e ∣ ((X.wt T δ (tor X v I (y ^ m)))⁻¹ * Par.nu R X B (j ^ m)).val - (∏ i ∈ I, δ i (fl X v (y ^ m))).val := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Units.val_mul, map_mul, d.wt X δ hv, Par.nu_eq X (fin.subset le)]; simp [-pow_ite, d.eps]
  exact ⟨c, (Par.mem_rel (fin.subset le)).2 ⟨_, Par.tri_on t le, by rw [← h, add_sub_cancel, BorelIwasawa.wt_part]⟩⟩

variable (𝒴 : ∀ v : Pl K, Set (v.adicCompletion K)ˣ)

variable (T m) in
structure IsPts {π : Rep.{0} R (GA K M)} (q : R) (ps : Bool) (𝒦 : Set (Submodule R π)) : Prop where
  sm : IsSmoothRep π
  free : Module.Free R π
  cut : IsCut 𝒦
  ker : ∀ w, (∀ k ∈ 𝒦, w ∈ k) ↔ w ∈ Ideal.span {q} • (⊤ : Submodule R π)
  fix : ∀ k ∈ 𝒦, ∃ g, ∀ v ∈ T, ∀ y ∈ 𝒴 v, ∀ I (P : Matrix (Fin M) (Fin M) (v.adicCompletion K)) (h : IsProj (fun i => if ps then i.1 else 0) I P) w,
    π.ρ (g * put v (line h.idem (y ^ m)) * g⁻¹) w - w ∈ k

theorem ker_ind {H ι : Type} [Group H] {𝔅 : Set (GA K N × H × R)} {V : Rep.{0} R H} (I : Ideal R) (E : indSub 𝔅 V ≃ₗ[R] ι →₀ V)
    (h : ∀ f : indSub 𝔅 V, (∀ g, f.1 g ∈ I • (⊤ : Submodule R V)) → E f ∈ I • (⊤ : Submodule R (ι →₀ V))) (f) :
    (∀ k ∈ Set.image2 (pt 𝔅) .univ {(I • ⊤ : Submodule R V)}, f ∈ k) ↔ f ∈ I • (⊤ : Submodule R (indSub 𝔅 V)) :=
  ⟨fun z => E.symm_apply_apply f ▸ Submodule.smul_top_le_comap_smul_top I E.symm.toLinearMap (h f fun g => z _ ⟨g, trivial, _, rfl, rfl⟩),
    fun z => Set.forall_mem_image2.2 fun _ _ => forall_eq.2 (Submodule.smul_top_le_comap_smul_top I _ z)⟩

theorem exists_pts (fin : T.Finite) (J J₀ : Subgroup (GA K M)) {𝒱 : Set (Af K)ˣ} (h𝒱 : 𝒱 ∈ 𝓝 1) : ∃ 𝒴 : ∀ v : Pl K, Set (v.adicCompletion K)ˣ, (∀ v, 𝒴 v ∈ 𝓝 1) ∧
    ∀ e m, Deep p e m K → ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], IsNilpotent (p : R) → ∀ π : Rep.{0} R (GA K M), IsTerm X T J J₀ 𝒱 π →
      ∃ (ps : _) (𝒦 : Set (Submodule R π)), IsPts m T 𝒴 ((p : R) ^ e) ps 𝒦 := by
  have o (J : Subgroup (GA K M)) : ∀ᶠ g in 𝓝 1, IsCompactOpenSubgroupAt T J → part T g ∈ J := eventually_imp_distrib_left.2 fun h => h.isOpen.mem_nhds (by simp)
  choose 𝒴 nh hy using fun v : Pl K => ((((continuous_localElement X (v := v)).tendsto' 1 1 (map_one _)).eventually_mem h𝒱).and
    (eventually_line (((BruhatCochains.continuous_localEmbedding₄ v).tendsto' 1 1 (map_one _)).eventually ((o J).and (o J₀))))).exists_mem
  refine ⟨𝒴, nh, fun e m d R _ _ nil π t => ?_⟩
  cases t with
  | test W c c₀ sm free triv =>
    obtain ⟨C, s⟩ := Par.exists_sum c
    obtain ⟨E, hE⟩ := s R W sm
    refine ⟨false, _, Par.isSmoothRep_ind_obj, .of_equiv E.symm, (isCut_base W _).ind fun b h => h.2 ▸ isUnit_one,
      ker_ind _ E fun f z => finsupp_smul_top.2 fun i => hE f i ▸ z _, Set.forall_mem_image2.2 fun g _ => forall_eq.2 ⟨g, fun v hv y n I P h f => ?_⟩⟩
    obtain ⟨a, b⟩ := (hy v y n).2 P h.idem fun i j => h.int i j rfl
    choose u hu using triv ⟨_, a c⟩ (b c₀)
    let bs := Module.Free.chooseBasis R W
    obtain ⟨z, k⟩ := pow_dvd_pow_sub d.dvd (u := W.ρ ⟨_, a c⟩) ⟨bs.constr R fun i => u (bs i), bs.ext fun i => by simp [hu]⟩
    refine (mem_pt _).2 (mem_mult.2 ⟨z (f.1 g), (congrArg (· - f.1 g) (conj_val (a := (⟨_, a c⟩ : J) ^ m) (r := 1) (by simp) g f)).trans ?_⟩)
    rw [← Nat.cast_pow] at k ⊢
    rw [one_smul, map_pow, Nat.cast_smul_eq_nsmul]; exact LinearMap.congr_fun k _
  | ps δ sm triv =>
    have := exists_res X (B := Par.noBlk M K) fin nil sm (Set.empty_subset _) Par.isSm_trivial_rep (Z := .univ) (by simp)
    rw [← Par.ps_eq] at this
    obtain ⟨ι, r, su, k⟩ := this
    let E := LinearEquiv.ofBijective r ⟨(injective_iff_map_eq_zero r).2 fun f z => Subtype.ext (funext fun g => by simpa using (k ⊥ f).1 (z ▸ zero_mem _) g trivial), su⟩
    refine ⟨true, _, Par.isSmoothRep_ind_obj, .of_equiv E.symm, (isCut_base _ _).ind fun b ⟨_, _, h⟩ => h ▸ Units.isUnit _,
      ker_ind _ E fun f z => (k _ f).2 fun g _ => z g, Set.forall_mem_image2.2 fun g _ => forall_eq.2 ⟨g, fun v hv y n I P h f => ?_⟩⟩
    obtain ⟨z, k⟩ := Ideal.mem_span_singleton.1 ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 ((d.wt X δ hv I y).trans (Finset.prod_eq_one fun i _ => by
      rw [← map_pow, Ideal.Quotient.mk_eq_one_iff_sub_mem, Ideal.mem_span_singleton, ← part_localElement X hv]; exact pow_dvd_pow_sub d.dvd (triv _ (hy v y n).1 i))))
    refine (mem_pt _).2 (mem_mult.2 ⟨z • f.1 g, (congrArg (· - f.1 g) (conj_val (𝔅 := psRel X T δ) (a := ()) (r := (X.wt T δ (tor X v I (y ^ m)))⁻¹.val)
      ⟨_, BorelIwasawa.isTri_part X (tri_line X h h.tri (y ^ m)) T, by rw [BorelIwasawa.wt_part]⟩ g f)).trans ?_⟩)
    rw [smul_smul, ← k, sub_smul, one_smul]; rfl

theorem up_of_tri (s : B.o v + M ≤ N / 2 ∨ N / 2 ≤ B.o v) {b} (h : b ∈ Par.blockParabolicSubgroup₃ B) : Up (evG v b).val :=
  fun i j x y => h v (Par.lab_lt_lab_iff.2 ⟨by omega, fun ⟨⟨_, _⟩, _, _⟩ => by omega⟩)

variable {𝒴} in
theorem IsPts.scalar {π : Rep.{0} R (GA K M)} {ps} {𝒦 : Set (Submodule R π)} (h : IsPts m B.V 𝒴 ((p : R) ^ e) ps 𝒦) (d : Deep p e m K) {B'} (hB : Halves p B B')
    {Q : Subgroup (GA K N)} (q : IsParabolicSubgroup B.V Q) (hv : v ∈ B.V) {g} (s : Small (evG v g)) {k} (hk : k ∈ 𝒦) : ∃ I : Finset (Fin N), NotBig I ∧ ∀ y ∈ 𝒴 v, ∃ t, ∀ f,
      indRho (parRel X (wild p K) δ B) π (q.ν t * q.α (localIdele v (y ^ m))).1 f - (∏ i ∈ I with ¬ B.Has v i.1, δ i (fl X v (y ^ m))).val • f ∈ pt _ g k := by
  obtain ⟨a, fix⟩ := h.fix k hk
  obtain ⟨ι, -, lv⟩ := Par.exists_levi X ((finite_wild p K).subset hB.le)
  obtain ⟨I, P, pr, nb, ex⟩ := (s.mul hB.even (up_of_tri (.inl (hB.fst v)) (Par.tri_mem (lv a).2))).1.exists_proj hB.even fun i => if ps then i.1 else Par.lab B v i
  have tri : P.BlockTriangular (Par.lab B v) := fun i j l => pr.tri (by cases ps; exacts [l, (Par.lab_lt_lab_iff.1 l).1])
  have pr' : IsProj (fun i : Fin M => if ps then i.1 else 0) {i | B.idx v i ∈ I} (P.submatrix (B.idx v) (B.idx v)) :=
    ⟨by simpa only [Par.bl, if_pos hv, pr.idem] using (Par.blockPart_mul tri tri).symm, fun i j l => pr.tri (by cases ps; exacts [l.false.elim, Par.idx_mono B v l]),
      fun i j l => pr.int _ _ (by cases ps; exacts [Par.blockIndex_eq_iff.2 (.inr ⟨Par.has_idx hv _, Par.has_idx hv _⟩), congrArg (B.o v + ·) l]), by simp [pr.diagonalEq]⟩
  refine ⟨I, nb, fun y hy => ?_⟩
  obtain ⟨u, u1, u2, eq⟩ := ex (y ^ m)
  refine (q.exists_nu_eq_put hv u1 u2).imp fun t et f => ?_
  have t := Par.tri_mul (Par.tri_mul (lv a).2 (blk_line X pr hv tri (y ^ m) (val_line pr'.idem _))) (lv a⁻¹).2
  rw [one_mul, mul_one, show part B.V a * put v (line pr'.idem (y ^ m)) * part B.V a⁻¹ = (a * put v (line pr'.idem y) * a⁻¹) ^ m from ga_ext fun w => by
    obtain rfl | n := eq_or_ne w v; exacts [by simp [hv], by by_cases l : w ∈ B.V <;> simp [n, l]]] at t
  obtain ⟨c, rel⟩ := d.rel X δ (finite_wild p K) hB.le (hB.le hv) t
  rw [Subgroup.coe_mul, et, q.alpha_localIdele_eq_put hv, ← map_mul, eq_mul_inv_of_mul_eq eq, show put v _ = g * (ι a * put v (line pr.idem (y ^ m)) * ι a⁻¹) * g⁻¹ from ?_,
    mem_pt, Submodule.coe_sub, Pi.sub_apply, conj_val rel, conj_pow, ← map_pow, ← map_pow, add_smul, add_sub_right_comm, Submodule.coe_smul, Pi.smul_apply, ← smul_sub, mul_smul]
  · exact add_mem (k.smul_mem _ (fix v hv y hy _ _ pr' _)) ((h.ker _).2 (mem_mult.2 ⟨_, rfl⟩) k hk)
  · refine ga_ext fun w => ?_
    obtain rfl | n := eq_or_ne w v
    exacts [by simp [mul_assoc], by simp [n]]

theorem Deep.rel_big (d : Deep p e m K) {B' δ'} (hB : Halves p B B') (sw : UnipotentRadical₂.IsSwap p B B' δ δ') (hv : v ∈ B.V) (y : (v.adicCompletion K)ˣ) :
    ∃ c : R, (put v (line (E_mul_self₂ N (v.adicCompletion K)) (y ^ m)), 1, (∏ i, δ (half₂ i) (fl X v (y ^ m))).val + p ^ e * c) ∈ parRel X (wild p K) δ' B' := by
  have mem (i : Fin N) : i ∈ Finset.univ.image half₁ ↔ i.1 < N / 2 := Finset.mem_image.trans ⟨fun ⟨j, _, e⟩ => e ▸ j.2, fun l => ⟨⟨i, l⟩, by simp, rfl⟩⟩
  have pr : IsProj (Par.lab B' v) (Finset.univ.image half₁) (E N (v.adicCompletion K)) :=
    ⟨E_mul_self₂ .., Matrix.blockTriangular_diagonal _, fun i j _ => by rw [E, Matrix.diagonal_apply]; split_ifs <;> simp, fun i => by simp only [mem, E, Matrix.diagonal_apply_eq]⟩
  have o := hB.snd v
  have t := blk_line X pr (hB.same ▸ hv) pr.tri (y ^ m) (g := 1 ^ m) (Matrix.ext fun i j => by simp [E, Matrix.diagonal_apply, Blk.idx, o, add_assoc])
  rw [(put v).map_pow 1, Finset.filter_true_of_mem fun i l ⟨_, _⟩ => by rw [mem] at l; omega] at t
  have := d.rel X δ' (finite_wild p K) (hB.same.le.trans hB.le) (hB.le hv) t
  have sw (i) := sw.here v hv i (fl X v (y ^ m))
  rw [part_localElement X (Set.mem_singleton v)] at sw
  rw [map_one, one_pow, Finset.prod_image (g := half₁) fun _ _ _ _ e => Fin.ext (Fin.mk.inj e)] at this
  simpa only [sw] using this

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
