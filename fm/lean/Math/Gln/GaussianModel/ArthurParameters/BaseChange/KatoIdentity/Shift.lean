import Gln.GaussianModel.ArthurParameters.BaseChange.Defs
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.OrbitMeans
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LocalParabolic

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open NumberField Matrix Filter Topology Chevalley IsDedekindDomain.HeightOneSpectrum
open GaussianFoundations.Ideles (Place)
variable {ι n E H R : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CommRing R] {v : Place E} (ℓ : Tame v) {μ ν : ι → ℤ}

local notation "K" => adicCompletion E v

def root (α : C.Root) (c : R) : G.points R := ⟨_, G.x_mem α c⟩

theorem toral_conj (z : ι → Rˣ) (α) (c : R) : toral G z * root G α c * (toral G z)⁻¹ = root G α (char α.wt z * c) :=
  mul_inv_eq_of_eq_mul (Subtype.ext (G.torus_mul_x ..))

theorem conj_mem_U' (z) {u : G.points R} (m : u.1 ∈ G.U R ν) : (toral G z * u * (toral G z)⁻¹).1 ∈ G.U R ν := G.conj_mem_U _ (G.torus_mem_P _ z) m

theorem factor_points {O : Type} [CommRing O] [Algebra O R] (D : Disc O R) (r : C.IsRegular ν) {g : G.points R} (m : g.1 ∈ G.I D) :
    ∃ u ∈ (G.U R ν ⊓ G.ProUnipotentIwahori D).subgroupOf (G.points R), ∃ z : ι → Oˣ, ∃ u' ∈ (G.U R (-ν) ⊓ G.ProUnipotentIwahori D).subgroupOf (G.points R),
      g = u * toral G (fun i => Units.map (algebraMap O R).toMonoidHom (z i)) * u' := by
  obtain ⟨u, p, z, u', q, e⟩ := G.factor_I _ _ r.neg m
  rw [neg_neg] at p
  rw [affTorus_eq] at e
  exact ⟨⟨u, G.U_le_points _ p.1⟩, p, z, ⟨u', G.U_le_points _ q.1⟩, q, Subtype.ext e⟩

theorem mem_pow_iff' (D : Disc (v.adicCompletionIntegers E) K) (val : Valued.v D.τ.1 = .exp (-1 : ℤ)) {k} {c : K} : c ∈ D.pow k ↔ Valued.v c ≤ .exp (-k) := by
  have e : Valued.v (D.τ ^ k).1 = .exp (-k) := by rw [Units.val_zpow_eq_zpow_val, map_zpow₀, val, ← WithZero.exp_zsmul]; simp
  rw [Disc.mem_pow, ← e]
  refine ⟨fun ⟨d, h⟩ => ?_, fun h => ⟨⟨c / (D.τ ^ k).1, ?_⟩, mul_div_cancel₀ _ (Units.ne_zero _)⟩⟩
  · rw [← h, map_mul]; exact mul_le_of_le_one_right' d.2
  · rw [mem_adicCompletionIntegers, map_div₀]; exact div_le_one_of_le₀ h zero_le

theorem mem_pow_iff {k} {c : K} : c ∈ (disc v).pow k ↔ Valued.v c ≤ .exp (-k) := mem_pow_iff' _ (disc_τ v)

theorem root_mem {α : C.Root} {c : K} : root G α c ∈ radical G v ↔ c ∈ (disc v).pow (if α.Pos then 0 else 1) := G.x_mem_group α

theorem exists_affTorus {z : ι → Kˣ} (h : ∀ i, Valued.v (z i).1 = 1) : ∃ y, G.affTorus (disc v) y = G.torus z ∧ ∀ i, (y i).1.1 = z i :=
  ⟨fun i => (adicCompletionIntegers.isUnit_iff_valued_eq_one (a := ⟨_, (h i).le⟩) |>.2 (h i)).unit,
    (G.affTorus_eq ..).trans (congrArg _ (funext fun _ => Units.ext rfl)), fun _ => rfl⟩

theorem torus_mem_I {z : ι → Kˣ} (h : ∀ i, Valued.v (z i).1 = 1) : G.torus z ∈ G.I (disc v) :=
  let ⟨y, e, _⟩ := exists_affTorus G h; e ▸ G.affTorus_mem _ y

theorem iwahori_le {g} (m : g ∈ iwahori G ℓ) : g.1 ∈ G.I (disc v) :=
  (sup_le (c := (G.I (disc v)).subgroupOf _) (fun _ h => G.proUnipotentIwahori_le _ h)
    (Subgroup.map_le_iff_le_comap.2 fun _ h => torus_mem_I G fun i => ℓ.unit _ (h i trivial)) : iwahori G ℓ ≤ _) m

theorem radical_le : radical G v ≤ iwahori G ℓ := le_sup_left
theorem iwahori_le_integral : iwahori G ℓ ≤ G.integral v := fun _ m => (G.mem_integral_hyper v).2 (G.I_le_hyper _ (iwahori_le G ℓ m))

variable (v) in
theorem isOpen_radical : IsOpen (radical G v : Set (G.points K)) := by
  have o (k) : ((disc v).pow k : Set K) ∈ 𝓝 0 := by
    filter_upwards [(continuous_const_mul ((disc v).τ ^ k)⁻¹.1).tendsto' 0 0 (mul_zero _) ((Valued.isOpen_valuationSubring K).mem_nhds (zero_mem _))] with c m
    exact (disc v).mem_pow.2 ⟨⟨_, m⟩, Units.mul_inv_cancel_left _ _⟩
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Eventually.and (.of_forall fun g => G.points_le_scheme g.2) ?_)
  exact eventually_all.2 fun a => eventually_all.2 fun b =>
    ((G.isClosedEmbedding_points.continuous.matrix_elem a b).sub continuous_const).tendsto' (1 : G.points K) 0 (sub_self _) (o _)

theorem isOpen_iwahori : IsOpen (iwahori G ℓ : Set (G.points K)) := Subgroup.isOpen_mono (radical_le G ℓ) (isOpen_radical G v)

instance (ℓ' : Tame v) : Finitary (G.points K ⧸ iwahori G ℓ') (iwahori G ℓ) :=
  finitary_of_compact _ _ (G.isCompact_integral v) (iwahori_le_integral G ℓ) (isOpen_iwahori G ℓ')

instance : Finitary (G.points K ⧸ iwahori G ℓ) (G.integral v) := finitary_of_compact _ _ (G.isCompact_integral v) le_rfl (isOpen_iwahori G ℓ)
instance : Finitary (G.points K ⧸ G.integral v) (G.integral v) := ⟨Spectrum.finite_cosets _ (G.isCompact_integral v) (G.isOpen_integral v)⟩

variable (v ν) in
def unip : Subgroup (G.points K) := (G.U K ν ⊓ G.ProUnipotentIwahori (disc v)).subgroupOf _

theorem unip_le {S : Subgroup (G.points K)} (h : ∀ α : C.Root, 0 < α.wt ⬝ᵥ ν → ∀ c ∈ (disc v).pow (if α.Pos then 0 else 1), root G α c ∈ S) : unip G v ν ≤ S :=
  fun _ m => (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 (G.U_inf_le ν (H := S.map (Subgroup.subtype _)) (fun α p c m => ⟨_, h α p c m, rfl⟩) m)

variable (v) in
theorem U_inf_hyper : G.U K C.reg ⊓ G.hyper (disc v) = G.U K C.reg ⊓ G.ProUnipotentIwahori (disc v) :=
  le_antisymm (G.U_inf_le _ fun α p c m => ⟨G.x_mem_U α _ p c, (root_mem G).2 (by rwa [ite_eq_left (show α.Pos from p)])⟩)
    (inf_le_inf_left _ ((G.proUnipotentIwahori_le _).trans (G.I_le_hyper _)))

variable {G ℓ} in
theorem factor (r : C.IsRegular ν) {g} (m : g ∈ iwahori G ℓ) :
    ∃ u ∈ unip G v ν, ∃ z, (∀ i, Valued.v (z i).1 = 1) ∧ toral G z ∈ iwahori G ℓ ∧ ∃ u' ∈ unip G v (-ν), g = u * toral G z * u' := by
  obtain ⟨u, p, z, u', q, e⟩ := factor_points G _ r (iwahori_le G ℓ m)
  refine ⟨u, p, _, fun i => ?_, ?_, u', q, e⟩
  · exact adicCompletionIntegers.isUnit_iff_valued_eq_one.1 (z i).isUnit
  · rwa [e, Subgroup.mul_mem_cancel_right _ (radical_le G ℓ (x := u') q.2), Subgroup.mul_mem_cancel_left _ (radical_le G ℓ (x := u) p.2)] at m

variable {G} in
theorem conj_mem_unip {z : ι → Kˣ} (h : ∀ α : C.Root, 0 < α.wt ⬝ᵥ ν → Valued.v (char α.wt z).1 ≤ 1) {u} (m : u ∈ unip G v ν) :
    toral G z * u * (toral G z)⁻¹ ∈ unip G v ν := by
  refine unip_le G (S := (unip G v ν).comap (MulAut.conj (toral G z)).toMonoidHom) (fun α p c m => ?_) m
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, toral_conj]
  exact ⟨G.x_mem_U α _ p _, (root_mem G).2 ((disc v).mul_mem (mem_pow_iff (k := 0) |>.2 (h α p)) m)⟩

def step (μ : ι → ℤ) : G.points K := toral G (ℓ.ϖ ^ μ ·)

theorem step_add (μ ν) : step G ℓ (μ + ν) = step G ℓ μ * step G ℓ ν := by simp only [step, ← map_mul, Pi.add_apply, _root_.zpow_add]; rfl

theorem val_zpow (k : ℤ) : Valued.v (ℓ.ϖ ^ k).1 = .exp (-(ℓ.d * k)) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ℓ.val, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_comm]

theorem _root_.ArthurParameters.Change.Contracts.isDominant (p : Contracts C μ) : C.IsDominant μ := fun i => (p i).le

variable {G} in
theorem step_conj (d : C.IsDominant μ) {u} (m : u ∈ unip G v C.reg) : step G ℓ μ * u * (step G ℓ μ)⁻¹ ∈ unip G v C.reg := by
  refine conj_mem_unip (fun α p => ?_) m
  rw [char_zpow, val_zpow, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
  exact mul_nonneg (by omega) (d.nonneg (Cartan.Root.Pos.mem_cone p))

variable {G} in
theorem step_inv_conj (d : C.IsDominant μ) {u} (m : u ∈ unip G v (-C.reg)) : (step G ℓ μ)⁻¹ * u * step G ℓ μ ∈ unip G v (-C.reg) := by
  have := conj_mem_unip (z := (ℓ.ϖ ^ μ ·)⁻¹) (fun α p => ?_) m
  · rwa [map_inv, inv_inv] at this
  rw [map_inv, ← char_neg, char_zpow, val_zpow, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos, ← α.neg_wt]
  exact mul_nonneg (by omega) (d.nonneg (Cartan.Root.Pos.mem_cone (by simpa [Cartan.Root.Pos] using p)))

variable {G ℓ} in
theorem mul_step (d : C.IsDominant μ) {k} (m : k ∈ iwahori G ℓ) : ∃ u ∈ unip G v C.reg, ∃ j ∈ iwahori G ℓ, k * step G ℓ μ = u * step G ℓ μ * j := by
  obtain ⟨u, p, z, -, t, u', q, rfl⟩ := factor C.isRegular_reg m
  refine ⟨u, p, _, mul_mem t (radical_le G ℓ (step_inv_conj ℓ d q).2), ?_⟩
  have : Commute (step G ℓ μ) (toral G z) := (Commute.all _ _).map _
  simp [mul_assoc, this.left_comm]

theorem sum_nonneg (d : C.IsDominant μ) : 0 ≤ ∑ i, μ i := by
  have : 0 ≤ (∑ α : C.Root with α.Pos, α.wt) ⬝ᵥ μ := by
    rw [sum_dotProduct]; exact Finset.sum_nonneg fun α m => d.nonneg (Finset.mem_filter.1 m).2.mem_cone
  rw [C.sum_pos_roots] at this
  simpa [dotProduct, ← Finset.mul_sum] using this

theorem step_eq (ℓ' : Tame v) (e : ℓ.d • μ = ℓ'.d • ν) : ((step G ℓ μ)⁻¹ * step G ℓ' ν).1 ∈ G.I (disc v) := by
  rw [step, step, ← map_inv, ← map_mul]
  refine torus_mem_I G fun i => ?_
  have : ℓ.d * μ i = ℓ'.d * ν i := by simpa using congrFun e i
  rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, val_zpow, val_zpow, this]
  exact inv_mul_cancel₀ WithZero.exp_ne_zero

theorem card_orb (d : C.IsDominant μ) : ((orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ)).card : ℂ) = (((v.asIdeal.absNorm : ℂ) ^ ℓ.d) ^ ∑ i, μ i) ^ 2 := by
  have card : Nat.card (_ ⧸ Ideal.span {(disc v).t}) = _ := Spectrum.Induce.card_residues v
  have := Nat.finite_of_card_ne_zero (card.trans_ne (Spectrum.absNorm_ne_zero v))
  have d' : C.IsDominant (ℓ.d • μ) := fun i => by rw [dotProduct_smul]; exact nsmul_nonneg (d i) _
  have h := G.card_orbit _ (disc v) d'
  have e (u : GL n K) : (↑(u * G.cochar (ℓ.d • μ) (disc v).τ) : _ ⧸ G.hyper (disc v)) = ↑(u * (step G ℓ μ).1) := by
    rw [QuotientGroup.eq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, cochar_eq]
    exact G.I_le_hyper _ (step_eq G ⟨ℓ.S, ℓ.unit, _, 1, one_pos, disc_τ v⟩ ℓ (one_smul ..))
  have o : (orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ) : Set _) = (fun u => (↑(u * step G ℓ μ) : _ ⧸ iwahori G ℓ)) '' unip G v C.reg := by
    refine Set.ext fun y => mem_orb.trans ⟨?_, fun ⟨u, m, e⟩ => ⟨u, radical_le G ℓ m.2, e⟩⟩
    rintro ⟨k, m, rfl⟩
    obtain ⟨u, p, j, q, e⟩ := mul_step d m
    exact ⟨u, p, by simp [e, QuotientGroup.mk_mul_of_mem _ q]⟩
  simp only [e, ncard_orbit, card, U_inf_hyper] at h
  rw [← Subgroup.relIndex_subgroupOf (inf_le_left.trans (G.U_le_points _))] at h
  rw [← Set.ncard_coe_finset, o, ncard_orbit]
  refine (congrArg Nat.cast (Eq.trans (congrArg Subgroup.index (Subgroup.ext fun u : unip G v C.reg => ?_)) h)).trans ?_
  swap
  · rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (by have := sum_nonneg d'; omega)]
    simp only [← zpow_natCast, ← _root_.zpow_mul, Pi.smul_apply, ← Finset.smul_sum]
    congr 1; simp; ring
  · simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← Subgroup.coe_inv, ← Subgroup.coe_mul]
    have := conj_mem_U' G (ℓ.ϖ ^ μ ·)⁻¹ (u := u.1) u.2.1
    rw [map_inv, ← step] at this
    generalize (step G ℓ μ)⁻¹ * u.1 * (step G ℓ μ)⁻¹⁻¹ = x at this ⊢
    exact ⟨fun m => G.I_le_hyper _ (iwahori_le G ℓ m), fun m => radical_le G ℓ (x := x) ((U_inf_hyper G v).le ⟨this, m⟩).2⟩

theorem exists_shift_eq (d : C.IsDominant μ) : ∃ S : Finset (G.points K), (∀ u ∈ S, u ∈ unip G v C.reg) ∧
    Set.BijOn (fun u => (↑(u * step G ℓ μ) : _ ⧸ iwahori G ℓ)) S (orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ)) ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : G.points K →* H ≃ₗᵢ[ℂ] H) (x),
      shift G ℓ π μ x = (((v.asIdeal.absNorm : ℂ) ^ ℓ.d) ^ ∑ i, μ i)⁻¹ • ∑ u ∈ S, π (u * step G ℓ μ) (proj π (iwahori G ℓ) x) := by
  obtain ⟨S, le, bij⟩ := Set.SurjOn.exists_bijOn_subset (f := fun u => (↑(u * step G ℓ μ) : _ ⧸ iwahori G ℓ)) (s := unip G v C.reg)
    (t := orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ)) fun y l => by
      obtain ⟨k, m, rfl⟩ := mem_orb.1 l
      obtain ⟨u, p, j, q, e⟩ := mul_step d m
      exact ⟨u, p, by simp [e, QuotientGroup.mk_mul_of_mem _ q]⟩
  lift S to Finset (G.points K) using bij.finite_iff_finite.2 (Finset.finite_toSet _)
  refine ⟨S, le, bij, fun π x => ?_⟩
  rw [shift, _root_.smul_apply, coset_apply, ← step, proj_eq_avg (proj_mem π (iwahori G ℓ) x), avg_apply, mean_apply, card_orb G ℓ d, smul_smul,
    Finset.sum_nbij _ bij.1 bij.2.1 bij.2.2 (g := fun p => π p.out (proj π _ x)) fun u _ => (rep_out (proj_mem π (iwahori G ℓ) x) _).symm]
  exact congrArg (· • _) (by rw [sq, ← div_eq_mul_inv, div_self_mul_self'])

theorem proj_coset (π : G.points K →* H ≃ₗᵢ[ℂ] H) (d : C.IsDominant μ) {y} (h : ∀ u ∈ unip G v C.reg, y * u * y⁻¹ ∈ iwahori G ℓ) (x) :
    proj π (iwahori G ℓ) (π y (coset π (iwahori G ℓ) (step G ℓ μ) x)) = coset π (iwahori G ℓ) (y * step G ℓ μ) x := by
  refine apply_proj (L := iwahori G ℓ) (proj π _ * op π y).toLinearMap (proj_mem π (iwahori G ℓ) x) fun k m => ?_
  obtain ⟨u, p, j, q, e⟩ := mul_step d m
  rw [coset_apply, ← proj_rep (h u p) (π (y * _) _), e]
  simp [proj_mem π _ x j q]

theorem shift_add (π : G.points K →* H ≃ₗᵢ[ℂ] H) (p : C.IsDominant μ) (q : C.IsDominant ν) : shift G ℓ π (μ + ν) = shift G ℓ π μ * shift G ℓ π ν := by
  simp only [shift, smul_mul_smul_comm]
  congr 1
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact zpow_add₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Spectrum.absNorm_ne_zero v))) _ _
  · ext x
    have := proj_coset G ℓ π q (fun u m => radical_le G ℓ (step_conj ℓ p m).2) x
    rw [← step_add] at this
    simpa [coset_apply, step] using this.symm

end ArthurParameters.Change.KatoIdentity
