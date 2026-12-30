import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Corestriction
open Filter Topology Function
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.Pull
variable {p : ℕ} [Fact p.Prime] {K K' : PField p} {R n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] {s : Weil p} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {ρ : ContinuousWeilRep K R n} {ρ' : ContinuousWeilRep K' R n}

variable (p) in
def mv (X : Matrix m n R) : (n → Per p R) →+ m → Per p R := .mk' (X.map (algebraMap R _)).mulVec (Matrix.mulVec_add _)

theorem mv_apply (X : Matrix m n R) (x) : mv p X x = X.map (algebraMap R _) *ᵥ x := rfl
theorem mv_mv (X : Matrix m n R) (Y : Matrix n k R) (x) : mv p X (mv p Y x) = mv p (X * Y) x := by simp [mv_apply]
theorem mv_one (x) : mv p (1 : Matrix n n R) x = x := by simp [mv_apply]
theorem mv_cont (X : Matrix m n R) : Continuous (mv p X) := continuous_const.matrix_mulVec continuous_id
theorem mv_smul (X : Matrix m n R) (x) : mv p X (s • x) = s • mv p X x := by
  ext; simp [mv_apply, Matrix.mulVec, dotProduct, Finset.smul_sum]
theorem tw_eq (w x) : tw ρ w x = mv p (ρ w) (w.1 • x) := rfl

variable (ρ) in
def rep : Representation R (weil K) (n → Per p R) where
  toFun w := tw ρ w
  map_one' := LinearMap.ext fun x => by simp [tw_eq, mv_one]
  map_mul' v w := LinearMap.ext fun x => by simp [tw_eq, mv_smul, mv_mv, mul_smul]

theorem tw_char {δ : Kˣ →ₜ* Rˣ} (w x) : tw (ofChar δ) w x = (δ (recip w) : R) • w.1 • x := by ext; simp [tw_apply]

theorem cls_sum {ι : Type} [Fintype ι] {c : ι → _} (h : ∀ i, c i ∈ Z1 ρ) : cls ρ (∑ i, c i) = ∑ i, cls ρ (c i) := by
  simp only [cls_eq (sum_mem fun i _ => h i), cls_eq (h _), ← map_sum]
  exact congrArg _ (Subtype.ext (by simp))

theorem pull_self {δ : Kˣ →ₜ* Rˣ} {w : weil K} (h : Conj w.1 (ofChar δ) (ofChar δ)) (x : H δ) : (δ (recip w) : R) • h.pull x = x := by
  obtain ⟨c, z, rfl⟩ := x.exists_cls
  rw [h.pull_cls z, ← cls_smul _ (h.mem z), cls_eq_iff (Submodule.smul_mem _ _ (h.mem z)) z]
  refine ⟨c w, funext fun v => ?_⟩
  show tw _ v (c w) - c w = (δ (recip w) : R) • w.1 • c (w⁻¹ * v * w) - c v
  rw [← tw_char, sub_eq_sub_iff_add_eq_add, add_comm, ← z.2, add_comm, ← z.2, mul_assoc, mul_inv_cancel_left]

theorem exact {ρ₁ : ContinuousWeilRep K R m} {ρ₂ : ContinuousWeilRep K R k} {X : Matrix n m R} {Y : Matrix k n R}
    (a : IsPeriod (X.map (algebraMap R _)) ρ₁ ρ) (b : IsPeriod (Y.map (algebraMap R _)) ρ ρ₂) (i : Injective X.mulVec)
    (e : Exact X.mulVec Y.mulVec) (s : Surjective Y.mulVec) : Exact a.mul b.mul := by
  obtain ⟨S, hS⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 s
  have YX : Y * X = 0 := Matrix.ext_iff_mulVec.2 fun v => by simpa using e.apply_apply_eq_zero v
  obtain ⟨T, hT⟩ : ∃ T : Matrix m n R, X * T = 1 - S * Y := by
    have : Y * (1 - S * Y) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hS]
    choose t h using fun j => (e fun i => (1 - S * Y : Matrix n n R) i j).1 (funext fun i => congrFun₂ this i j)
    exact ⟨.of fun i j => t j i, Matrix.ext fun i j => congrFun (h j) i⟩
  have TX : T * X = 1 := Matrix.ext_iff_mulVec.2 fun v => i (by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hT]; simp [Matrix.sub_mul, Matrix.mul_assoc, YX])
  have inj : Injective (mv p X) := LeftInverse.injective (g := mv p T) fun x => by rw [mv_mv, TX, mv_one]
  have eX : ∀ w x, mv p X (tw ρ₁ w x) = tw ρ w (mv p X x) := a.mor.comm
  have eY : ∀ w x, mv p Y (tw ρ w x) = tw ρ₂ w (mv p Y x) := b.mor.comm
  refine fun y => ⟨fun h => ?_, ?_⟩; swap
  · rintro ⟨x, rfl⟩
    obtain ⟨c, z, rfl⟩ := x.exists_cls
    rw [a.mul_cls z, b.mul_cls (a.mem z), ← cls_zero]
    exact congrArg _ (funext fun w => (mv_mv Y X _).trans (by simp [YX, mv_apply]))
  obtain ⟨c, z, rfl, h0⟩ : ∃ c ∈ Z1 ρ, cls ρ c = y ∧ ∀ w, mv p Y (c w) = 0 := by
    obtain ⟨c, z, rfl⟩ := y.exists_cls
    obtain ⟨x, h⟩ := (cls_eq_zero (b.mem z)).1 ((b.mul_cls z).symm.trans h)
    have z' := sub_mem z (cob_mem ρ (mv p S x))
    refine ⟨_, z', ((cls_eq_iff z z').2 ⟨_, (sub_sub_cancel _ _).symm⟩).symm, fun w => ?_⟩
    simp only [Pi.sub_apply, cob_apply, map_sub, eY, mv_mv, hS, mv_one]
    exact sub_eq_zero.2 (congrFun h w).symm
  have k : ∀ w, mv p X (mv p T (c w)) = c w := fun w => by
    rw [mv_mv, hT, mv_apply, Matrix.map_sub _ (map_sub _), Matrix.sub_mulVec, ← mv_apply, ← mv_apply, ← mv_mv, h0, map_zero, sub_zero, mv_one]
  have z' : (fun w => mv p T (c w)) ∈ Z1 ρ₁ := ⟨(mv_cont T).comp z.1, fun v w => inj (by simp only [map_add, eX, k]; exact z.2 v w)⟩
  exact ⟨_, (a.mul_cls z').trans (congrArg _ (funext k))⟩

def hom (h : Conj s ρ ρ') : weil K' →* weil K := h.mor.φ

@[simp] theorem hom_val (h : Conj s ρ ρ') (w) : (hom h w).1 = s⁻¹ * w * s := rfl

theorem mem_hom (h : Conj s ρ ρ') {w} : w ∈ (hom h).range ↔ s * w.1 * s⁻¹ ∈ weil K' :=
  ⟨by rintro ⟨w, rfl⟩; simp [mul_assoc], fun m => ⟨⟨_, m⟩, by ext; simp [mul_assoc]⟩⟩

theorem smul_rep (h : Conj s ρ ρ') (w x) : s • rep ρ (hom h w) x = tw ρ' w (s • x) := h.mor.comm w x

variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K']

variable (K) in
theorem index_weil : (weil K).index = Module.finrank ℚ_[p] K := by
  rw [← AlgHom.card ℚ_[p] K (PadicAlgCl p), ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun q => (gal q.out).toAlgHom.comp K.val) ⟨fun a b e => ?_, fun σ => ?_⟩
  · rw [← a.out_eq', ← b.out_eq', QuotientGroup.eq, WeilDegreesDigits.inv_mul_mem]; exact DFunLike.congr_fun e.symm
  · obtain ⟨w, h⟩ := exists_weil_emb σ
    exact ⟨w, AlgHom.ext fun x => (WeilDegreesDigits.inv_mul_mem.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (w : _ ⧸ weil K))) x).symm.trans (h x)⟩

theorem index_hom (h : Conj s ρ ρ') : (hom h).range.index * Module.finrank ℚ_[p] K = Module.finrank ℚ_[p] K' := by
  rw [← index_weil, ← index_weil, ← (weil K').index_comap_of_surjective (f := (MulAut.conj s).toMonoidHom) (MulAut.conj s).surjective,
    show (hom h).range = ((weil K').comap (MulAut.conj s).toMonoidHom).subgroupOf _ from Subgroup.ext fun _ => mem_hom h]
  exact Subgroup.relIndex_mul_index fun w m => by simpa [mul_assoc] using h.conj_mem ⟨s * w * s⁻¹, m⟩

instance (h : Conj s ρ ρ') : Fintype (weil K ⧸ (hom h).range) :=
  Subgroup.fintypeOfIndexNeZero (left_ne_zero_of_mul ((index_hom h).trans_ne Module.finrank_pos.ne'))

theorem isOpen_hom (h : Conj s ρ ρ') : IsOpenEmbedding (hom h) := .of_comp _ (WeilDegreesDigits.isOpen_weil K).isOpenEmbedding_subtypeVal
  (((Homeomorph.mulLeft s⁻¹).trans (.mulRight s)).isOpenEmbedding.comp (WeilDegreesDigits.isOpen_weil K').isOpenEmbedding_subtypeVal)

theorem index_smul (h : Conj s ρ ρ') {x} (e : h.pull x = 0) : (Fintype.card (weil K ⧸ (hom h).range) : R) • x = 0 := by
  obtain ⟨c, z, rfl⟩ := x.exists_cls
  obtain ⟨m, e⟩ := (cls_eq_zero (h.mem z)).1 ((h.pull_cls z).symm.trans e)
  obtain ⟨y, k⟩ := Corestriction₃.trace_cob (rep ρ) (hom h) (.id _) (fun _ _ => rfl) z.2 (s⁻¹ • m) fun u => smul_left_cancel s (by
    rw [smul_sub, smul_rep, smul_inv_smul]; exact (congrFun e u).symm)
  rw [← cls_smul _ z, cls_eq_zero (Submodule.smul_mem _ _ z)]
  exact ⟨y, funext fun w => (k w).trans (by simp [Nat.cast_smul_eq_nsmul])⟩

theorem shapiro (h : Conj 1 ρ ρ') {τ : ContinuousWeilRep K' R m} {Y : Matrix m n R} (a : IsPeriod (Y.map (algebraMap R _)) ρ' τ) {U}
    (hU : (hom h).range = U) (b : Bijective fun (v : n → R) (g : weil K ⧸ U) => Y *ᵥ ρ g.out⁻¹ *ᵥ v) : Bijective (a.mul ∘ₗ h.pull) := by
  classical
  subst hU
  let B : Matrix ((weil K ⧸ (hom h).range) × m) n R := .of fun x => (Y * ρ x.1.out⁻¹) x.2
  simp only [Matrix.mulVec_mulVec] at b
  have b : Bijective B.mulVec := (Equiv.curry _ _ _).symm.bijective.comp b
  obtain ⟨C, BC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 b.2
  have CB : C * B = 1 := Matrix.ext_iff_mulVec.2 fun v => b.1 (by simp [← Matrix.mul_assoc, BC])
  have key : ∀ x (q : weil K ⧸ (hom h).range) i, mv p Y (rep ρ q.out⁻¹ x) i = q.out.1⁻¹ • mv p B x (q, i) := fun x q i => by
    show mv p Y (tw ρ _ x) i = _
    rw [tw_eq, mv_mv, mv_smul]; rfl
  obtain ⟨inj, surj⟩ := Corestriction₃.shapiro (rep ρ) (hom h) (isOpen_hom h) (fun w => (tw ρ w).continuous) (rep τ) (mv p Y)
    (fun u x => by have := smul_rep h u x; rw [one_smul, one_smul] at this; rw [this]; exact a.mor.comm u x)
    (fun x e => by
      rw [← mv_one (R := R) x, ← CB, ← mv_mv, show mv p B x = 0 from funext fun y =>
        (smul_eq_zero_iff_eq _).1 ((key x y.1 y.2).symm.trans (congrFun (e _) _)), map_zero])
    (fun y => mv p C fun x => x.1.out.1 • y x.1 x.2) ((mv_cont C).comp (continuous_pi fun x => (continuous_apply_apply x.1 x.2).const_smul x.1.out.1))
    fun y q => funext fun i => by rw [key, mv_mv, BC, mv_one, inv_smul_smul]
  have val : ∀ c ∈ Z1 ρ, (fun u => mv p Y (c (hom h u))) ∈ Z1 τ ∧ (a.mul ∘ₗ h.pull) (cls ρ c) = cls τ fun u => mv p Y (c (hom h u)) := fun c z => by
    have := And.intro (a.mem (h.mem z)) (a.mul_cls (h.mem z))
    rw [← h.pull_cls z] at this
    simp only [one_smul] at this; exact this
  refine ⟨(injective_iff_map_eq_zero _).2 fun x e => ?_, fun x => ?_⟩ <;> obtain ⟨c, z, rfl⟩ := x.exists_cls
  · obtain ⟨n, e⟩ := (cls_eq_zero (val c z).1).1 ((val c z).2.symm.trans e)
    exact (cls_eq_zero z).2 ((inj c z.2 n (congrFun e)).imp fun _ => funext)
  · obtain ⟨d, n, zd, e⟩ := surj c z.1 z.2
    exact ⟨_, (val d zd).2.trans ((cls_eq_iff (val d zd).1 z).2 ⟨n, funext e⟩)⟩

variable {δ : Kˣ →ₜ* Rˣ} {δ' : K'ˣ →ₜ* Rˣ}

theorem char_hom (h : Conj s (ofChar δ) (ofChar δ')) (u) : δ (recip (hom h u)) = δ' (recip u) := Units.ext (congrFun₂ (h.eq u) () ())

section
variable (h : Conj s (ofChar δ) (ofChar δ')) {t : weil K → Weil p} (g : ∀ w, Conj (t w) (ofChar δ') (ofChar δ')) (e : ∀ w, t w = s * w.1 * s⁻¹)
include e

theorem fix_pull (w y) : (δ (recip w) : R) • (g w).pull (h.pull y) = h.pull y := by
  have k : Conj w.1 (ofChar δ) (ofChar δ) := ⟨fun v => (w⁻¹ * v * w).2, fun v => Matrix.ext fun _ _ =>
    show (δ (recip (w⁻¹ * v * w)) : R) = δ (recip v) by rw [map_mul recip, map_mul recip, map_inv, inv_mul_cancel_comm]⟩
  conv_rhs => rw [← pull_self k y, map_smul]
  obtain ⟨c, z, rfl⟩ := y.exists_cls
  rw [h.pull_cls z, (g w).pull_cls (h.mem z), k.pull_cls z, h.pull_cls (k.mem z)]
  simp [e, mul_assoc, mul_smul]

theorem norm_mem (x) : ∃ y, h.pull y = ∑ q : weil K ⧸ (hom h).range, (δ (recip q.out) : R) • (g q.out).pull x := by
  obtain ⟨c, z, rfl⟩ := x.exists_cls
  obtain ⟨d, m, zd, k⟩ := Corestriction₃.res_cor (rep (ofChar δ)) (hom h) (isOpen_hom h) (fun w => (tw _ w).continuous) (c := fun u => s⁻¹ • c u)
    (z.1.const_smul s⁻¹) (fun u v => smul_left_cancel s (by simp only [smul_add, smul_rep, smul_inv_smul, z.2]))
    (fun w u => ⟨_, (g w).conj_mem u⟩) fun w u => by ext; simp [e, mul_assoc]
  have zq := fun q : weil K ⧸ (hom h).range => Submodule.smul_mem _ (δ (recip q.out) : R) ((g q.out).mem z)
  use cls _ d
  simp only [h.pull_cls zd, (g _).pull_cls z, ← cls_smul _ ((g _).mem z)]
  rw [← cls_sum zq, cls_eq_iff (h.mem zd) (sum_mem fun q _ => zq q)]
  refine ⟨s • m, funext fun u => ?_⟩
  rw [cob_apply, ← smul_rep h, ← smul_sub, k, smul_sub, Finset.smul_sum, Pi.sub_apply, Finset.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun q _ => (congrArg _ (tw_char _ _)).trans ((smul_comm _ _ _).trans ?_))
  simp only [Pi.smul_apply, e, mul_smul]
end

theorem partial_fractions {W ι P : Type} [DecidableEq ι] [CommRing P] [Algebra R P] (A : W → P →ₐ[R] P) (S : Finset ι) (ne : S.Nonempty)
    (L : ι → P) (cop : ∀ i j, i ≠ j → IsCoprime (L i) (L j)) (reg : ∀ i, IsLeftRegular (L i)) (μ : ι → W → R) (eig : ∀ i w, μ i w • A w (L i) = L i)
    (d : W → R) (x : P) (c : W → P) (h : ∀ w, (∏ i ∈ S, L i) * c w = (d w * ∏ i ∈ S, μ i w) • A w x - x) :
    ∃ (t : ι → P) (C : ι → W → P), x = ∑ i ∈ S, t i * ∏ j ∈ S \ {i}, L j ∧
      (∀ i ∈ S, ∀ w, L i * C i w = (d w * μ i w) • A w (t i) - t i) ∧ ∀ w, c w = ∑ i ∈ S, C i w := by
  obtain ⟨u, hu⟩ := (exists_sum_eq_one_iff_pairwise_coprime (s := L) ne).2 fun i j n => cop _ _ (Subtype.coe_ne_coe.2 n)
  obtain ⟨t, e⟩ : ∃ t : ι → P, x = ∑ i ∈ S, t i * ∏ j ∈ S \ {i}, L j := ⟨fun i => x * u i, by simp only [mul_assoc, ← Finset.mul_sum, hu, mul_one]⟩
  have key : ∀ w, (∏ i ∈ S, L i) * c w = ∑ i ∈ S, ((d w * μ i w) • A w (t i) - t i) * ∏ j ∈ S.erase i, L j := fun w => by
    rw [h, e, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i m => ?_
    rw [← S.erase_eq, ← S.mul_prod_erase _ m, ← mul_assoc, map_mul, mul_smul_mul_comm, map_prod, ← Finset.prod_smul]
    simp only [eig, sub_mul]
  have : ∀ i ∈ S, ∀ w, L i ∣ (d w * μ i w) • A w (t i) - t i := fun i m w => by
    have := (S.dvd_prod_of_mem L m).mul_right (c w)
    rw [key, ← S.add_sum_erase _ m, dvd_add_left (Finset.dvd_sum fun j n =>
      (Finset.dvd_prod_of_mem L (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase n).symm, m⟩)).mul_left _)] at this
    exact (IsCoprime.prod_right fun j n => cop _ _ (Finset.ne_of_mem_erase n).symm).dvd_of_dvd_mul_right this
  choose! C hC using this
  refine ⟨t, C, e, fun i m w => (hC i m w).symm, fun w => IsLeftRegular.prod (s := S) (fun i _ => reg i) ((key w).trans ?_)⟩
  exact (Finset.sum_congr rfl fun i m => by rw [hC i m, mul_right_comm, S.mul_prod_erase _ m]).trans (Finset.mul_sum _ _ _).symm

variable (un : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R))
include un

theorem injective (h : Conj s ρ ρ') : Injective h.pull :=
  (injective_iff_map_eq_zero _).2 fun _ e => (un _ Fintype.card_ne_zero).smul_eq_zero.1 (index_smul h e)

theorem orth {G U ι : Type} [Group G] [Group U] [Fintype ι] [DecidableEq ι] (φ : U →* G) [Fintype (G ⧸ φ.range)] (χ : ι → G →* Rˣ) (η : U → Rˣ)
    (e : ∀ i u, χ i (φ u) = η u) (d : Pairwise fun i j => ∃ g, IsUnit ((χ i g : R) - χ j g)) (c : Fintype.card ι = Fintype.card (G ⧸ φ.range)) :
    (∀ i j, ∑ q : G ⧸ φ.range, (χ i q.out / χ j q.out).1 = if i = j then (Fintype.card ι : R) else 0) ∧ ∀ g ∉ φ.range, ∑ i, (χ i g : R) = 0 := by
  classical
  refine (and_iff_left_of_imp fun o g n => ?_).2 fun i j => ?_
  · obtain ⟨r, hr⟩ := (un _ (c.trans_ne Fintype.card_ne_zero)).exists_left_inv
    have : Matrix.of (fun i (q : G ⧸ φ.range) => (χ i q.out).1) * r • Matrix.of (fun (q : G ⧸ φ.range) j => (χ j q.out)⁻¹.1) = 1 := by
      ext i j
      rw [Matrix.mul_smul]
      exact (congrArg (r * ·) (o i j)).trans (by simp [hr, Matrix.one_apply])
    have := congrFun₂ ((Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq c)).1 this) (1 : G) g
    obtain ⟨u, hu⟩ := Corestriction₃.exists_out φ g; obtain ⟨v, hv⟩ := Corestriction₃.exists_out φ 1
    rw [Matrix.one_apply_ne fun e => n (by simpa using QuotientGroup.eq.1 e)] at this
    simpa [Matrix.mul_apply, hu, hv, e, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, (IsUnit.of_mul_eq_one _ hr).mul_right_eq_zero] using this
  split_ifs with n
  · simp [n, c]
  obtain ⟨g, u⟩ := d n
  rw [← u.mul_right_eq_zero, sub_mul, sub_eq_zero]
  conv_rhs => rw [← Corestriction₃.sum_mul φ (fun x => (χ i x / χ j x).1) (by simp [e]) g]
  simp only [map_mul, mul_div_mul_comm, Units.val_mul, ← Finset.mul_sum]
  rw [← mul_assoc, ← Units.val_mul, mul_div_cancel]

theorem sum_bijective [Nontrivial R] {ι : Type} [Fintype ι] {δ : ι → Kˣ →ₜ* Rˣ} (h : ∀ i, Conj s (ofChar (δ i)) (ofChar δ'))
    (d : Pairwise fun i i' => ∃ u, IsUnit ((δ i u : R) - δ i' u)) (c : Fintype.card ι * Module.finrank ℚ_[p] K = Module.finrank ℚ_[p] K') :
    Bijective fun x : ∀ i, H (δ i) => ∑ i, (h i).pull (x i) := by
  classical
  have n0 := left_ne_zero_of_mul (c.trans_ne Module.finrank_pos.ne')
  obtain ⟨o⟩ := Fintype.card_pos_iff.1 n0.bot_lt
  have e : ∀ i u, δ i (recip (hom (h o) u)) = δ' (recip u) := fun i => char_hom (h i)
  obtain ⟨o₁, o₂⟩ := orth un (hom (h o)) (fun i => ((δ i).comp recip).toMonoidHom) _ e (fun i j n => recip_surjective.exists.1 (d n))
    ((Nat.eq_of_mul_eq_mul_right Module.finrank_pos (c.trans (index_hom (h o)).symm)).trans Nat.card_eq_fintype_card)
  have g : ∀ w : weil K, Conj (s * w.1 * s⁻¹) (ofChar δ') (ofChar δ') := fun w => by
    have r : ∀ v, recip (w⁻¹ * v * w) = recip v := by simp
    have : ∀ u, w⁻¹ * hom (h o) u * w ∈ (hom (h o)).range := fun u => by_contra fun n => (un _ n0).ne_zero <| by
      have : ∑ i, (δ i (recip (w⁻¹ * hom (h o) u * w)) : R) = 0 := o₂ _ n
      rw [r] at this; simpa [e] using this
    refine ⟨fun u => by simpa [mul_assoc] using (mem_hom _).1 (this u), fun u => Matrix.ext fun _ _ => ?_⟩
    rw [ofChar_apply, ofChar_apply, ← e o, ← e o, ← r (hom _ u)]
    exact congrArg (fun v => (δ o (recip v) : R)) (Subtype.ext (by simp [mul_assoc]))
  refine ⟨fun x y E => funext fun i => injective un (h i) ((un _ n0).smul_left_cancel.1 ?_), fun x => ?_⟩
  · have : ∀ j y, (∑ q : weil K ⧸ (hom (h o)).range, (δ i (recip q.out) : R) • (g q.out).pull) ((h j).pull y) =
        (if i = j then (Fintype.card ι : R) else 0) • (h j).pull y := fun j y => by
      rw [← o₁, LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ => ?_
      conv_rhs => rw [← fix_pull (h j) g (fun _ => rfl) q.out y, smul_smul, ← Units.val_mul]
      exact congrArg (fun u : Rˣ => u.1 • (g q.out).pull ((h j).pull y)) (div_mul_cancel _ _).symm
    generalize (∑ q : weil K ⧸ (hom (h o)).range, (δ i (recip q.out) : R) • (g q.out).pull) = P at this
    simpa [this] using congrArg P E
  obtain ⟨x, rfl⟩ := (un _ n0).smul_bijective.2 x
  have : ∀ i, ∃ y, (h i).pull y = ∑ q : weil K ⧸ (hom (h o)).range, (δ i (recip q.out) : R) • (g q.out).pull x :=
    fun i => norm_mem (h i) g (fun _ => rfl) x
  choose y hy using this
  use y
  simp only [hy]; rw [Finset.sum_comm]; simp only [← Finset.sum_smul]
  refine Corestriction₃.sum_one (hom (h o)) (fun w => (∑ i, (δ i (recip w) : R)) • (g w).pull x) (fun w n => smul_eq_zero_of_left (o₂ w n) _) fun u => ?_
  have : ∀ {t} (k : Conj t (ofChar δ') (ofChar δ')), t = u.1 → (δ' (recip u) : R) • k.pull x = x := by rintro _ k rfl; exact pull_self k x
  simp only [e, Finset.sum_const, nsmul_eq_mul, mul_smul, Finset.card_univ]
  rw [this _ (by simp [mul_assoc])]

end ArtinSoluble.L.Blk.Pull
