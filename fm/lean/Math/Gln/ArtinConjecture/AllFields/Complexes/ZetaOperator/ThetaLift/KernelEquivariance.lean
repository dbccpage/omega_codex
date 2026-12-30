import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.CorrespondenceFormula
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Stokes
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFace
open Matrix Ch ArtinAllFields.Cx Lc Filter Topology
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}

theorem eps_one [Algebra ℤ_[p] R] (ch : (p : R) = 0) : eps p X.P R = 1 := by
  obtain ⟨ζ, z⟩ := X.mu
  ext x
  simpa [ch, sub_eq_zero] using X.dvd_eps (R := R) X.P (m := 1)
    (fun v _ => ⟨_, by rw [pow_one]; exact z.map_of_injective (algebraMap K (v.adicCompletion K)).injective⟩) x

section
variable {π : Submodule R (GA K n → W)} {φ φ' : GA K (n + 1) → GA K n → W}

variable (X S χ O φ) in
def av (g : GA K (n + 1)) (x : GA K n) : W := avg X S χ O fun t => φ (g * levi (1, t)) x

theorem ker_eq (z) : ker X S χ O φ z = kr p R S (av X S χ O φ) z.2 z.1 := rfl

variable (n S) in
def tor : GA K 1 →* GA K (n + 1) := (levi.comp (.inr _ _)).comp (part S)
theorem tor_eq (t) : part S (levi (1, t)) = tor n S t := by simp [tor, part_levi]
theorem av_eq_finsum (g x) : av X S χ O φ g x = ∑ᶠ t : GA K 1 ⧸ O.comap (part S), chr X S χ t.out • φ (g * tor n S t.out) x := rfl
theorem exists_ne_zero_of_av_ne_zero {g x} (h : av X S χ O φ g x ≠ 0) : ∃ t, φ (g * tor n S t) x ≠ 0 := by contrapose! h; simp [av_eq_finsum, h]
theorem chr_sum {ι : Type} (t) (f : ι → W) : chr X S χ t • ∑ᶠ i, f i = ∑ᶠ i, chr X S χ t • f i :=
  (DistribMulAction.toAddEquiv W ((chr X S χ).toHomUnits t)).map_finsum _

variable (hO : IsLastVectorLevel X S χ O) (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) π))
include hO m

theorem eventually_av_eq_sum (g) : ∀ᶠ T : Finset (GA K 1 ⧸ O.comap (part S)) in atTop, av X S χ O φ g = ∑ t ∈ T, chr X S χ t.out • φ (g * tor n S t.out) := by
  obtain ⟨_, C, -, c, k⟩ := Blk.par_proper true (m.1.compact.isCompact.image (continuous_const_mul g⁻¹))
  have : DiscreteTopology (GA K 1 ⧸ O.comap (part S)) := QuotientGroup.discreteTopology (hO.isOpen.preimage (continuous_part S))
  have f := (c.image ((QuotientGroup.continuous_mk (N := O.comap (part S))).comp continuous_snd)).finite_of_discrete
  refine (eventually_ge_atTop f.toFinset).mono fun T le => funext fun x => ?_
  rw [av_eq_finsum, Finset.sum_apply]
  refine finsum_eq_sum_of_support_subset _ fun t ne => le (f.mem_toFinset.2 ⟨(1, part S t.out), (k 0 _ ?_).2, Eq.trans ?_ (QuotientGroup.out_eq' t)⟩)
  · exact ⟨g * tor n S t.out, subset_tsupport _ (Function.ne_iff.2 ⟨x, right_ne_zero_of_smul ne⟩), by simp [tor]⟩
  · exact QuotientGroup.eq.2 (by simp [part_part])

theorem good : Good p S (av X S χ O φ) π (chr X S χ) where
  mem g := by
    obtain ⟨T, e⟩ := (eventually_av_eq_sum hO m g).exists
    rw [e]; exact sum_mem fun _ _ => Submodule.smul_mem _ _ (m.2.1 _)
  off u k g := by
    funext x
    simp only [av_eq_finsum, ← tor_eq, (part_commute Sᶜ S disjoint_compl_left u _).right_comm, m.2.2 _ (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem (part Sᶜ) k))]
  tor g t := by
    funext x
    rw [Pi.smul_apply, av_eq_finsum g, chr_sum, ← finsum_comp_equiv (MulAction.toPerm t), av_eq_finsum]
    refine finsum_congr fun s => ?_
    obtain ⟨⟨u, k⟩, e⟩ := QuotientGroup.mk_out_eq_mul (O.comap (part S)) (t • s.out)
    rw [MulAction.Quotient.mk_smul_out] at e
    have c : chr X S χ u = 1 := by simpa [chr, cls_part, part_part] using hO.triv _ k
    have i := m.2.2 (tor n S u) (Subgroup.mem_sup_left ⟨_, k, rfl⟩)
    rw [MulAction.toPerm_apply, e, smul_smul, ← map_mul]
    simp [← mul_assoc, i, c, tor_eq]
  left := by
    have i : Ind.IsInd (1 : (⊥ : Subgroup (GA K (n + 1))) →* Rˣ) φ :=
      ⟨by simp, m.1.smooth, _, m.1.compact, fun a ne => ⟨1, by simpa using subset_tsupport φ ne⟩⟩
    exact i.smooth.mono fun u e g => funext fun x => by simp only [av, mul_assoc, e]
  cpt := ⟨_, m.1.compact, fun g x ne => (exists_ne_zero_of_av_ne_zero ne).imp fun t k => by rw [tor_eq]; exact subset_tsupport φ (Function.ne_iff.2 ⟨x, k⟩)⟩
  fin := by
    choose! T k using fun f (h : f ∈ coef S (cong p K n) π) => coef_finite (U' := cong p K n) h isOpen_cong
    refine ⟨(m.1.finite.toFinset.biUnion T).image (↑), fun g x ne => ?_⟩
    obtain ⟨t, ne⟩ := exists_ne_zero_of_av_ne_zero ne
    obtain ⟨l, a, b⟩ := k _ (m.2.1 _) x ne
    exact Finset.mem_image.2 ⟨l, Finset.mem_biUnion.2 ⟨_, by simp, a⟩, QuotientGroup.eq.2 (by simpa [lat, part_part] using part_mem_cong Sᶜ b)⟩

theorem ker_comb (m' : φ' ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) π)) (r : R) :
    ker X S χ O (r • φ + φ') = r • ker X S χ O φ + ker X S χ O φ' := by
  have k := add_mem (Submodule.smul_mem _ r m) m'
  have e : av X S χ O (r • φ + φ') = r • av X S χ O φ + av X S χ O φ' := funext fun g => by
    obtain ⟨T, a, b, c⟩ := ((eventually_av_eq_sum hO m g).and ((eventually_av_eq_sum hO m' g).and (eventually_av_eq_sum hO k g))).exists
    simp only [a, b, c, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm r]
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, ker_eq, e]
  exact (good hO m).kr_smul_add (good hO m') (e ▸ good hO k)

theorem isSch_ker (fin : S.Finite) : IsSch .univ fun y a => ker X S χ O φ (a, y) := ⟨(good hO m).smooth fin, (good hO m).compact, Set.subset_univ _⟩

omit hO m in
theorem ker_ne {a y} (ne : ker X S χ O φ (a, y) ≠ 0) :
    ∃ g x, φ g x ≠ 0 ∧ ∀ F G, X.Stable .univ (F, G) y → EndAndLeviPositions.Dom X S n (X.pos F a) (X.pos G x) := by
  rw [ker_eq] at ne
  obtain ⟨x, r, -, ne⟩ := exists_rel_of_kr_ne_zero ne
  obtain ⟨t, ne⟩ := exists_ne_zero_of_av_ne_zero ne
  have c : Carries S n y a x := fun v s i j l => by
    have := congrFun₂ ((r.left x⁻¹).map s) i ⟨j, l⟩
    rw [Matrix.mul_assoc]
    exact Eq.trans this (by simp [one_apply, Fin.ext_iff])
  exact ⟨_, x, ne, fun F G st => EndAndLeviPositions.dom_of_jump n.le_succ le_rfl (X.jump_of_carries (F := (F, G)) c fun v _ => st v trivial)⟩
end

variable [Algebra ℤ_[p] R] {H : Hyp n R X S} {φ : GA K (n + 1) → GA K n → H.W} {c : Ker (n + 1) n K R} {s t : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K n × GA K 1)}

theorem ker_act (hO : IsLastVectorLevel X S χ O) (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) H.π)) (γ z) :
    ker X S χ O (((big n X S O).tot (base χ H)).ρ γ φ) z = ker X S χ O φ (X.mv (γ.1, γ.2.1)⁻¹ z) := by
  obtain ⟨γ, δ, t⟩ := γ
  simp only [ker_eq, Side.mv, Side.mvMat, Prod.inv_mk, map_inv, inv_inv]
  rw [Matrix.mul_assoc, (good hO m).kernel_mul_right, kernel_mul_left₂, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  refine congrArg (kr p R S · z.2 z.1) (funext₂ fun g x => ?_)
  have e (g) : av X S χ O φ g = chr X S χ t • av X S χ O φ (g * part S (levi (1, t))) := by
    rw [(good hO m).tor, smul_smul, ← map_mul]; simp
  rw [e, Pi.smul_apply, av_eq_finsum, av_eq_finsum, chr_sum]
  refine finsum_congr fun s => ?_
  generalize s.out = s
  have comm (a b : GA K 1) : a * b = b * a := Units.ext (Matrix.ext (by simp [Matrix.mul_apply, mul_comm]))
  have k : tor n S s * (big n X S O).r (δ, t) = (part S (levi ((X.emb δ)⁻¹, 1)))⁻¹ * (part S (levi (1, t)) * tor n S s) := by
    simp only [← tor_eq, part_levi, big_r, MonoidHom.comp_apply, ← map_inv, ← map_mul]
    simp [right, comm (part S s)]
  rw [smul_comm (chr X S χ t)]
  simp only [CorrespondenceFibre₃.tot_ρ, mul_assoc, k]; rfl

variable (h : H.Ok χ) (ch : (p : R) = 0) (hO : IsLastVectorLevel X S χ O) (hc : X.IsKernel c) (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) H.π))
include h hO m

include ch in
theorem ker_mem : ker X S χ O φ ∈ schwartzTensor _ (coef S (cong p K _) (X.ind S H.π χ)) :=
  mem_schwartzTensor.2 ⟨isSch_ker hO m h.lev.finite, (good hO m).kr_mem_coef_ind₂ h.lev.finite (eps_one ch)⟩

include hc
theorem cap_ne (le : t ⊆ s) {a} (ne : faceCap X S χ O c t φ a ≠ 0) : ∃ y ∈ Tr.supp X (X.shape _ _ R) Prod.fst s, ker X S χ O φ (a, y) ≠ 0 := by
  contrapose! ne
  exact Tr.push_mem (X := X) (σ := X.shape _ _ R) (M := vanish R H.W {a}) hc.1 (isSch_ker hO m h.lev.finite) le
    (fun y k => by simpa using ne y k) a rfl

theorem cap_null (le : t ⊆ s) (ok : (fib K (n + 1) n).ok (s.map Prod.fst)) (z : ∀ g, φ g ∈ (base χ H).null (s.map Prod.snd)) (E) :
    faceCap X S χ O c t φ ∈ (H.high χ E).null (s.map forget) := fun a al => by_contra fun ne => by
  obtain ⟨y, su, ne⟩ := cap_ne h hO hc m le ne
  obtain ⟨g, x, ne, dom⟩ := ker_ne ne
  refine ne (z g x fun G sh => ?_)
  obtain ⟨F, k, st⟩ := Tr.partner al su ok (List.Subset.refl _) G sh (Tr.isShape X)
  exact (dom F G st).down h.lev k

theorem cap_end (le : t ⊆ s) {a} (ne : faceCap X S χ O c t φ a ≠ 0) (b : Bool) {F E} (sh : Shares (s.map Prod.fst) (F, if b then n else 0))
    (k : F ≠ if b then ⊤ else ⊥) (al : X.Allows (X.allow S (step n H.𝓘 E)) F a) : b ∈ E ∧ Module.finrank K F = Module.finrank K (endSub n K b) := by
  obtain ⟨y, su, ne⟩ := cap_ne h hO hc m le ne
  obtain ⟨g, x, -, dom⟩ := ker_ne ne
  refine survive h.lev h.pos h.proper (dom _ _ (su _ ?_)) k al
  simp only [Shares, List.forall_mem_map] at sh ⊢
  split_ifs at sh ⊢ <;> exact fun v q => ⟨by simpa using sh v q, by simp⟩

theorem cap_bd (le : t ⊆ s) {b} (ne : faceCap X S χ O c t φ ∉ (H.high χ {b}).null (s.map forget)) {F i} (sh : Shares (s.map Prod.fst) (F, i))
    (k : F ≠ ⊥ ∧ i = 0 ∨ F ≠ ⊤ ∧ i = n) : i = (if b then n else 0) ∧ Module.finrank K F = Module.finrank K (endSub n K b) := by
  obtain ⟨a, al, ne⟩ := not_forall₂.1 ne
  obtain ⟨b', q, rfl⟩ : ∃ b : Bool, F ≠ (if b then ⊤ else ⊥) ∧ i = if b then n else 0 := k.elim (⟨false, ·⟩) (⟨true, ·⟩)
  obtain ⟨rfl, e⟩ := cap_end h hO hc m le ne b' sh q (al F (List.forall_mem_map.2 fun v r => ⟨_, sh _ (List.mem_map_of_mem r), rfl⟩))
  exact ⟨rfl, e⟩

omit m
theorem cap_zero : faceCap X S χ O c t (0 : GA K (n + 1) → GA K n → H.W) = 0 := funext fun _ => by_contra fun ne =>
  let ⟨_, _, ne⟩ := cap_ne h hO hc (zero_mem _) (List.Subset.refl t) ne
  let ⟨_, _, ne, _⟩ := ker_ne ne
  ne rfl

omit h hO hc in
theorem sub_cases {G : Type} [Group G] {C : CorrespondenceFibre₃ G _ _ _} (m : φ ∈ (C.tot (base χ H)).sub s) :
    φ ∈ schwartzOnQuotient C.V (coef S (cong p K n) H.π) ∧ (φ = 0 ∨ C.𝔉.ok (s.map Prod.fst)) := by
  rw [CorrespondenceFibre₃.tot_sub] at m
  split_ifs at m with o
  · exact ⟨m, .inr o⟩
  · obtain rfl : φ = 0 := m; exact ⟨zero_mem _, .inl rfl⟩

include ch
theorem cocycle_whole (E) : ((whole (big n X S O)).tot (base χ H)).IsCocycle (H.high χ E) Prod.fst forget (deg K * (n + 1) * n) (faceCap X S χ O c) := by
  have : NeZero n := ⟨h.pos⟩
  have k := X.isCocycle_push (X.valid_sys : (H.high χ E).Valid) hc
  have mem {s φ} (m : φ ∈ ((whole (big n X S O)).tot (base χ H)).sub s) := ker_mem h ch hO (sub_cases m).1
  refine ⟨⟨fun γ v => Tr.forget_act γ.1 v.1 v.2 v.2, fun t l => .of_comb fun r a ma b mb => ?_, fun γ t l φ m => ?_,
    fun s t _ l φ m => k.sub _ _ (List.Subset.refl _) (by simpa using l) _ (mem m), fun s t le _ φ m z => ?_⟩, fun s t le l φ m => ?_⟩
  · rw [faceCap, ker_comb hO (sub_cases ma).1 (sub_cases mb).1]
    exact (k.lin _ (by simpa using l)).comb r (mem ma) (mem mb)
  · refine Eq.trans (congrArg₂ (push c) ?_ (funext fun z => ?_)) (k.eqv (γ.1, γ.2.1) (t.map (Prod.map id Prod.fst)) (by simpa using l) _ (mem m))
    · rw [List.map_map, List.map_map]; rfl
    · exact (ker_act hO (sub_cases m).1 γ z).trans (by simp [Side.orientationGenerator, eps_one ch])
  · obtain ⟨m, rfl | o⟩ := sub_cases m
    · rw [cap_zero h hO hc]; exact zero_mem _
    rw [CorrespondenceFibre₃.tot_null, if_neg (by exact id)] at z
    exact cap_null h hO hc m le o (z · trivial) E
  · have := k.closed _ _ (List.map_subset (Prod.map id Prod.fst) le) (by simpa using l) _ (mem m)
    rwa [ArtinSoluble.Z.K.cob_map, List.map_map] at this

theorem cocycle_face (b) :
    ((face n X S O b).tot (base χ H)).IsCocycle (X.parSys S b H.π χ H.𝓘) Prod.fst forget (deg K * (n + 1) * n) (faceCap X S χ O c) := by
  have k := cocycle_whole h ch hO hc {b}
  have mem {s φ} (m : φ ∈ ((face n X S O b).tot (base χ H)).sub s) : φ ∈ ((whole (big n X S O)).tot (base χ H)).sub s := by
    obtain ⟨m, rfl | o⟩ := sub_cases m
    · exact zero_mem _
    · rwa [CorrespondenceFibre₃.tot_sub, if_pos (by exact o.1)]
  refine ⟨⟨fun γ => k.act (γ.1, γ.2), fun t l => .of_comb fun r a ma b mb => (k.lin t l).comb r (mem ma) (mem mb),
    fun γ t l φ m => k.eqv (γ.1, γ.2) t l φ (mem m), fun s t le l φ q => ?_, fun s t le l φ q z => ?_⟩, fun s t le l φ m => k.closed s t le l φ (mem m)⟩ <;>
    obtain ⟨m, rfl | o⟩ := sub_cases q <;> try (rw [cap_zero h hO hc]; exact zero_mem _)
  · rw [End.parSys_sub (List.forall_mem_map.2 fun v r => by exact ⟨_, o.2 _ (List.mem_map_of_mem r), rfl⟩)]
    refine ⟨k.sub s t le l φ (mem q), fun a al => by_contra fun ne => (cap_end h hO hc m le ne b o.2 (fun e => ?_) al).1⟩
    split_ifs at e
    · simpa using EndAndLeviPositions.end_le (b := !b) h.pos (le_top.trans e.ge)
    · simpa using EndAndLeviPositions.end_le (c := !b) h.pos (e.trans_le bot_le)
  rw [CorrespondenceFibre₃.tot_null] at z
  split_ifs at z with bd
  swap; · exact cap_null h hO hc m le o.1 (z · trivial) {b}
  obtain ⟨⟨F, i⟩, sh, e, n₀, n₁, n₂⟩ := bd
  by_contra ne
  obtain ⟨rfl, r⟩ := cap_bd h hO hc m le (b := b) ne sh (Or.imp (fun e : i = 0 => ⟨fun f => n₀ (Prod.ext f e), e⟩)
    (fun e : i = n => ⟨fun f => n₂ (Prod.ext f e), e⟩) (by dsimp only at e; split_ifs at e <;> omega))
  obtain ⟨v, mv⟩ := List.exists_mem_of_length_eq_add_one l
  replace mv := List.mem_map_of_mem (f := Prod.fst) (le mv)
  exact n₁ (Prod.ext ((v.1.chain.total (sh _ mv) (o.2 _ mv)).elim (fun l => Submodule.eq_of_le_of_finrank_eq l.1 r)
    fun l => (Submodule.eq_of_le_of_finrank_eq l.1 r.symm).symm) rfl)

theorem htpy (b) (v : ((big n X S O).tot (base χ H)).Valid) (w : ((whole (big n X S O)).tot (base χ H)).Valid)
    (u : ((face n X S O b).tot (base χ H)).Valid) : Htpy R (-1 - (deg K * (n + 1) * n : ℕ))
    (inc _ (H.high χ {b}) ∘ inc _ (H.edge χ b) ∘ facePushforward χ O b H c ∘ (big n X S O).toFace (base χ H) (faceFib n K b)) 0 := by
  have k := cocycle_whole h ch hO hc {b}
  have f := cocycle_face h ch hO hc b
  obtain ⟨vp, i₁, -⟩ := h.shapiro b
  have i₂ : (H.edge χ b).IsMap (H.high χ {b}) id id id := ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ m => by rw [List.map_id]; exact m⟩
  refine stokes (𝔎 := faceFib n K b) Cut.valid_fib v w _ (k.isHom w X.valid_sys) (inc _ (H.high χ {b}) ∘ₗ inc _ (H.edge χ b) ∘ₗ facePushforward χ O b H c)
    ((i₂.isHom X.valid_rel X.valid_sys).comp ((i₁.isHom vp X.valid_rel).comp (f.isHom u vp))).comm (fun t φ m o => ?_) fun t φ m bd no => ?_
  · have q : φ ∈ ((face n X S O b).tot (base χ H)).sub t := by rw [CorrespondenceFibre₃.tot_sub, if_pos o]; exact (sub_cases m).1
    rw [k.cap_of w X.valid_sys m, LinearMap.comp_apply, LinearMap.comp_apply, facePushforward, f.cap_of u vp q]
    obtain e | ⟨ne, l⟩ := CapAux.faces (deg K * (n + 1) * n) t
    · simp only [e, List.map_nil, Sys.of_nil, map_zero]
    have r := f.mem_take vp q ne (List.Subset.refl _) l
    rw [i₁.map_of r, i₂.map_of (i₁.sub _ (mt List.map_eq_nil_iff.1 ne) _ r), List.map_id, List.map_id]; rfl
  rw [k.cap_of w X.valid_sys m]
  refine X.valid_sys.of_null_le (by_contra fun ne => no ?_) (List.map_subset forget (List.take_subset _ t))
  obtain ⟨q, rfl | o⟩ := sub_cases m
  · rw [cap_zero h hO hc] at ne; exact (ne (zero_mem _)).elim
  obtain ⟨F, i, sh, r⟩ : ∃ F i, Shares (t.map Prod.fst) (F, i) ∧ (F ≠ ⊥ ∧ i = 0 ∨ F ≠ ⊤ ∧ i = n) := by
    obtain ⟨F, a | a⟩ := bd; exacts [⟨F, _, a.2, .inl ⟨a.1, rfl⟩⟩, ⟨F, _, a.2, .inr ⟨a.1, rfl⟩⟩]
  obtain ⟨rfl, e⟩ := cap_bd h hO hc q (List.drop_subset _ t) ne sh r
  obtain ⟨γ, e⟩ := End.exists_move e
  exact ⟨γ, Cut.valid_fib.admissibleAct γ _ o, List.forall_mem_map.2 fun v r => ⟨_, sh v r, Prod.ext e rfl⟩⟩

end ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFace
