import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.BernsteinLattice
import Gln.GaussianModel.Foundations.Ideles.SiteEquidistribution

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open NumberField Matrix MeasureTheory Filter Topology Chevalley IsDedekindDomain.HeightOneSpectrum
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing Pointwise
variable {ι n E H Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Group Γ] {v : Place E} (ℓ : Tame v) {μ : ι → ℤ} {χ : ι → ℂˣ}

local notation "K" => adicCompletion E v

section
variable (π : Γ →* H ≃ₗᵢ[ℂ] H) (I J : Subgroup Γ) [Finitary (Γ ⧸ I) I] [Finitary (Γ ⧸ I) J] (ψ : ℕ → H)

def tail (y : Γ) : Germ (atTop : Filter ℕ) H := ↑fun k => proj π I (π y (ψ k))

def scaling : Subgroup Γ where
  carrier := {b | ∃ c : ℂˣ, ∀ y, tail π I ψ (y * b) = c • tail π I ψ y}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨c, p⟩ ⟨d, q⟩ => ⟨d * c, fun y => by rw [← mul_assoc, q, p, mul_smul]⟩
  inv_mem' := fun ⟨c, p⟩ => ⟨c⁻¹, fun y => by rw [eq_inv_smul_iff, ← p, inv_mul_cancel_right]⟩

variable {π I ψ} in
theorem module_of_tail {φ} (one : ∀ k, proj π I (ψ k) = φ) {S : Set Γ} (fin : S.Finite) (cover : ∀ y, ∃ b ∈ scaling π I ψ, ∃ s ∈ S, ∃ k ∈ J, y = b * (s * k)) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ φ ∈ V ∧ ∀ x, ∀ y ∈ V, coset π I x y ∈ V := by
  let W := Submodule.span ℂ (Set.range (tail π I ψ))
  let const : H →ₗ[ℂ] Germ (atTop : Filter ℕ) H := ⟨⟨.const, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have h := FiniteDimensional.span_of_finite ℂ (fin.image2 (fun s (p : Γ ⧸ I) => tail π I ψ (s * p.out)⁻¹) (orb J ((1 : Γ) : Γ ⧸ I)).finite_toSet)
  have : FiniteDimensional ℂ W := @Submodule.finiteDimensional_of_le _ _ _ _ _ _ _ h <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun y => by
    obtain ⟨b, m, s, p, k, q, e⟩ := cover y⁻¹
    obtain ⟨c, h⟩ := inv_mem m
    obtain ⟨l, o⟩ := QuotientGroup.mk_out_eq_mul I k
    rw [inv_eq_iff_eq_inv.1 e, _root_.mul_inv_rev, h]
    refine Submodule.smul_mem _ c.1 (Submodule.subset_span ⟨s, p, k, mem_orb.2 ⟨k, q, by simp⟩, congrArg Germ.ofFun (funext fun j => ?_)⟩)
    rw [o, ← mul_assoc, _root_.mul_inv_rev, map_mul]
    exact proj_rep l⁻¹.2 _
  refine ⟨W.comap const, .of_injective (const.submoduleComap W) fun a b e => Subtype.ext (Germ.const_inj.1 congr($e.1)),
    Submodule.subset_span ⟨1, congrArg Germ.ofFun (funext (by simpa using one))⟩, fun x y m => ?_⟩
  let T : Germ (atTop : Filter ℕ) H →ₗ[ℂ] Germ (atTop : Filter ℕ) H := ⟨⟨.map (coset π I x), by rintro ⟨a⟩ ⟨b⟩; exact congrArg Germ.ofFun (funext fun _ => map_add _ _ _)⟩,
    by rintro c ⟨a⟩; exact congrArg Germ.ofFun (funext fun _ => map_smul (coset π I x) c _)⟩
  refine (Submodule.span_le (p := W.comap T)).2 (Set.range_subset_iff.2 fun y => ?_) m
  refine Set.mem_of_eq_of_mem (s := (W : Set _)) (x := T (tail π I ψ y)) ?_
    (mean_mem (L := I) (p := (↑x⁻¹ : Γ ⧸ I)) (F := fun p => tail π I ψ (p.out⁻¹ * y)) W fun _ _ => Submodule.subset_span ⟨_, rfl⟩)
  refine .trans (congrArg Germ.ofFun (funext fun k => ext_inner_right ℂ fun z => ?_))
    (map_mean (V := ℕ → H) (F := fun (p : Γ ⧸ I) k => proj π I (π (p.out⁻¹ * y) (ψ k))) ⟨⟨Germ.ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
  dsimp only [Function.comp_apply]
  rw [coset_apply, proj_proj, ← coset_apply, inner_coset, coset_apply, proj_eq_avg (proj_mem π I z), avg_apply]
  simp only [mean_apply, Pi.smul_apply, Finset.sum_apply, inner_smul_left, inner_smul_right, inner_sum, sum_inner, inner_proj, inner_rep]
  simp

end

theorem step_zsmul (k : ℤ) : step G ℓ (k • μ) = step G ℓ μ ^ k := (AddMonoidHom.mk' (fun μ => Additive.ofMul (step G ℓ μ)) (step_add G ℓ)).map_zsmul k μ
theorem step_nsmul (k : ℕ) : step G ℓ (k • μ) = step G ℓ μ ^ k := by rw [← natCast_zsmul, step_zsmul, zpow_natCast]
theorem step_neg : step G ℓ (-μ) = (step G ℓ μ)⁻¹ := by rw [← neg_one_zsmul, step_zsmul, _root_.zpow_neg_one]

theorem eventually_root (y : G.points K) {α : C.Root} (p : 0 < α.wt ⬝ᵥ μ) (j) :
    ∀ᶠ k : ℕ in atTop, ∀ c ∈ (disc v).pow j, MulAut.conj (y * step G ℓ μ ^ k) (root G α c) ∈ iwahori G ℓ := by
  have : Continuous fun c : K => y * root G α c * y⁻¹ := (continuous_const.mul ((G.continuous_x α).subtype_mk _)).mul continuous_const
  have z : root G α (0 : K) = 1 := Subtype.ext (G.x_zero α)
  obtain ⟨ε, pos, h⟩ := Metric.isOpen_iff.1 ((isOpen_iwahori G ℓ).preimage this) 0 (by simp [z])
  have lt : ‖(ℓ.ϖ ^ (α.wt ⬝ᵥ μ)).1‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, val_zpow, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
    exact mul_pos (mod_cast ℓ.pos) p
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).mul_const ((disc v).τ ^ j).1).norm.eventually_lt_const (u := ε) (by simpa)] with k lt c m
  obtain ⟨d, rfl⟩ := (disc v).mem_pow.1 m
  rw [map_mul, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, ← step_nsmul, step, toral_conj]
  refine h (mem_ball_zero_iff.2 (lt.trans_le' ?_))
  rw [char_zpow, dotProduct_smul, nsmul_eq_mul', _root_.zpow_mul, zpow_natCast, ← mul_assoc, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (GaussianFoundations.Ideles.mem_integers.1 d.2)

theorem exists_cover {B : Subgroup (G.points K)} (t : ∀ μ, Contracts C μ → step G ℓ μ ∈ B) (r : ∀ α : C.Root, 0 < α.wt ⬝ᵥ -C.reg → ∀ c, root G α c ∈ B) :
    ∃ S : Set (G.points K), S.Finite ∧ ∀ y, ∃ b ∈ B, ∃ s ∈ S, ∃ k ∈ G.integral v, y = b * (s * k) := by
  let o : Tame v := ⟨ℓ.S, ℓ.unit, _, 1, one_pos, disc_τ v⟩
  replace t (μ) : step G ℓ μ ∈ B := by
    obtain ⟨ν, le⟩ := exists_above C (1 ⊔ (1 - C.A *ᵥ μ))
    rw [sup_le_iff, sub_le_iff_le_add', ← mulVec_add] at le
    rw [← B.mul_mem_cancel_right (t ν le.1), ← step_add]
    exact t _ le.2
  refine ⟨_, (Set.finite_Icc 0 fun _ => (ℓ.d : ℤ)).image (step G o), fun y => ?_⟩
  obtain ⟨ξ, ⟨u, p, k, q, e⟩, -⟩ := G.iwasawa _ (disc v) C.isRegular_reg.neg (G.points_le_scheme y.2)
  obtain ⟨u', hu, eu⟩ := G.U_le _ (H := B.map (Subgroup.subtype _)) (fun α p c => ⟨_, r α p c, rfl⟩) p
  obtain ⟨k', hk, ek⟩ := Spectrum.exists_integral G v q
  have pos : (0 : ℤ) < ℓ.d := mod_cast ℓ.pos
  have h := (G.mem_integral_hyper v).2 (G.I_le_hyper _ (step_eq G ℓ o (μ := (ξ · / ℓ.d)) (one_smul ..).symm))
  refine ⟨_, B.mul_mem hu (t (ξ · / ℓ.d)), _, ⟨(ξ · % ℓ.d), ⟨fun _ => Int.emod_nonneg _ pos.ne', fun _ => (Int.emod_lt_of_pos _ pos).le⟩, rfl⟩, _, mul_mem h hk, ?_⟩
  have comm (μ ν) : Commute (step G ℓ μ) (step G o ν) := (Commute.all _ _).map (toral G)
  rw [mul_assoc, (comm _ _).left_comm, mul_assoc, mul_inv_cancel_left, ← mul_assoc _ _ k', ← step_add,
    show (ξ · % ℓ.d) + ℓ.d • (ξ · / ℓ.d) = ξ from funext fun i => by simp [Int.emod_add_mul_ediv], ← mul_assoc]
  rw [← eu, ← ek, cochar_eq] at e
  exact Subtype.ext e

theorem exists_module (π : G.points K →* H ≃ₗᵢ[ℂ] H) {φ} (e : ∀ μ, Contracts C μ → ∃ c : ℂˣ, coset π (iwahori G ℓ) (step G ℓ μ) φ = c.1 • φ) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ φ ∈ V ∧ ∀ x, ∀ y ∈ V, coset π (iwahori G ℓ) x y ∈ V := by
  obtain ⟨c, h⟩ := e _ C.A_reg_pos
  have dom := Contracts.isDominant C.A_reg_pos
  have fix : φ ∈ fixed π (iwahori G ℓ) := (Submodule.smul_mem_iff _ c.ne_zero).1 (by rw [← h, coset_apply]; exact proj_mem _ _ _)
  obtain ⟨ψ, val⟩ : ∃ ψ : ℕ → H, ∀ y k, proj π (iwahori G ℓ) (π y (ψ k)) = (c.1 ^ k)⁻¹ • proj π (iwahori G ℓ) (π (y * step G ℓ C.reg ^ k) φ) :=
    ⟨fun k => (c.1 ^ k)⁻¹ • π (step G ℓ C.reg ^ k) φ, by simp⟩
  obtain ⟨S, fin, cover⟩ := exists_cover G ℓ (B := scaling π (iwahori G ℓ) ψ) (fun μ p => (e μ p).imp fun d h y => Germ.coe_eq.2 (by
    filter_upwards [eventually_all.2 fun α : C.Root => eventually_all.2 fun p : α.Pos => eventually_root G ℓ y p (if α.Pos then 0 else 1)] with k small
    have := proj_coset G ℓ π p.isDominant (y := y * step G ℓ C.reg ^ k) (unip_le G (S := (iwahori G ℓ).comap (MulAut.conj _).toMonoidHom) small) φ
    rw [h, coset_apply, proj_eq_self.2 fix, (show Commute (step G ℓ C.reg) (step G ℓ μ) from (Commute.all _ _).map (toral G)).pow_left k |>.right_comm] at this
    simp only [Function.comp_apply, val, ← this, map_smul]
    exact smul_comm _ d _)) fun α p x => ⟨1, fun y => (Germ.coe_eq.2 (by
    obtain ⟨j, m⟩ := (disc v).exists_mem_pow x
    filter_upwards [eventually_root G ℓ 1 p j] with k small
    rw [val, val]
    conv_rhs => rw [← fix _ (small x m)]
    rw [MulAut.conj_apply, step_neg, inv_pow]
    generalize step G ℓ C.reg ^ k = a
    simp)).trans (one_smul _ (tail π (iwahori G ℓ) ψ y)).symm⟩
  refine module_of_tail (G.integral v) (fun k => ?_) fin cover
  refine .trans (by simp) ((val 1 k).trans ((inv_smul_eq_iff₀ (by simp)).2 ?_))
  rw [one_mul]
  induction k with
  | zero => simpa using proj_eq_self.2 fix
  | succ k ih =>
    have := proj_coset G ℓ π dom (fun u m => radical_le G ℓ (step_conj ℓ (μ := k • C.reg) (fun i => by rw [dotProduct_smul]; exact nsmul_nonneg (dom i) _) m).2) φ
    rw [h, coset_apply, proj_eq_self.2 fix, step_nsmul, map_smul, map_smul, ih] at this
    rw [pow_succ, ← this, pow_succ', mul_smul]

theorem rep_eq_self (π : G.points K →* H ≃ₗᵢ[ℂ] H) {φ} (h : coset π (iwahori G ℓ) (step G ℓ C.reg) φ = φ) (x) : π x φ = φ := by
  have fix : φ ∈ fixed π (iwahori G ℓ) := by rw [← h, coset_apply]; exact proj_mem _ _ _
  obtain ⟨S, mem⟩ : ∃ S : Subgroup (G.points K), ∀ x, x ∈ S ↔ π x φ = φ :=
    ⟨⟨⟨⟨{x | π x φ = φ}, by simp +contextual⟩, by simp⟩, fun {x} (h : π x φ = φ) => by simpa using (congrArg (π x⁻¹) h).symm⟩, fun _ => .rfl⟩
  rw [coset_apply, proj_eq_self.2 fix] at h
  have a : step G ℓ C.reg ∈ S := (mem _).2 ((proj_eq_self.2 ((Submodule.mem_iff_norm_starProjection _ _).2 ((congrArg norm h).trans (by simp)))).symm.trans h)
  refine (mem _).1 (mem_of_roots S (fun α c => ?_) x)
  obtain ⟨μ, p, b⟩ : ∃ μ, 0 < α.wt ⬝ᵥ μ ∧ step G ℓ μ ∈ S :=
    (C.isRegular_reg α).lt_or_gt.elim (fun p => ⟨-C.reg, by simpa, by rwa [step_neg, S.inv_mem_iff]⟩) fun p => ⟨_, p, a⟩
  obtain ⟨j, m⟩ := (disc v).exists_mem_pow c
  obtain ⟨k, h⟩ := (eventually_root G ℓ 1 p j).exists
  have := (mem _).2 (fix _ (h c m))
  rwa [one_mul, MulAut.conj_apply, S.mul_mem_cancel_right (S.inv_mem (S.pow_mem b k)), S.mul_mem_cancel_left (S.pow_mem b k)] at this

variable (v)

theorem place_root (α c) : G.place v (root G α c) = root G α (adeleAt v c) :=
  Subtype.ext (Units.ext ((matrixAt_exp v (G.coe_x α c)).trans (G.coe_x ..).symm))

theorem adeleAt_mul (z : E) (c : K) : adeleAt v (algebraMap E K z * c) = algebraMap E 𝔸[E] z * adeleAt v c :=
  GaussianFoundations.Ideles.Adele.ext (by simp) fun w => by obtain rfl | ne := eq_or_ne w v <;> simp [*]

open GaussianFoundations.Ideles in
theorem dense_adeles : DenseRange fun p : K × E => adeleAt v p.1 + algebraMap E 𝔸[E] p.2 := fun u => mem_closure_iff_nhds.2 fun V m => by
  obtain ⟨δ, pos, h⟩ := eventually_fine.1 (exists_round ((continuous_sub_left u).tendsto' 0 u (sub_zero u) m))
  obtain ⟨c, ne, lt⟩ : ∃ c : K, 0 < ‖c‖ ∧ ‖c‖ < δ := by
    obtain ⟨k, lt⟩ := exists_pow_lt_of_lt_one pos (Valued.toNormedField.norm_lt_one_iff.2 ((disc_τ v).trans_lt (WithZero.exp_lt_exp (b := 0) |>.2 (by simp))))
    exact ⟨_, norm_pos_iff.2 (pow_ne_zero k (disc v).τ.ne_zero), (norm_pow _ _).trans_lt lt⟩
  obtain ⟨g, h, -⟩ := h (atFin v (.mk0 c (norm_pos_iff.1 ne))) (by
    change (∏ w, _) * _ ≤ δ
    rw [finprod_eq_single _ v fun w ne => by simp [fin_ne ne]]
    simpa using lt.le) 0
  have (c : Kˣ) : (atFin v c).1 = adeleAt v (c.1 - 1) + 1 := Adele.ext (by rw [map_add, Arithmetic.arch_adeleAt, zero_add]; rfl) fun w => by
    obtain rfl | ne := eq_or_ne w v
    exacts [(congrArg Units.val (fin_self c)).trans (by simp), (congrArg Units.val (fin_ne ne c)).trans (by simp [ne])]
  refine ⟨_, h u, (algebraMap E K (g u) * (c - 1), g u), ?_⟩
  simp only [adeleAt_mul, site, this, Units.val_mk0]
  ring

theorem exists_const {φ} (h : ∀ x, automorphic G E (G.place v x) φ = φ) : ∃ c : ℂ, φ = Lp.const 2 (G.measure E) c := by
  have : (G.place v).range.Normal := ⟨fun _ ⟨x, e⟩ g => ⟨G.component v g * x * (G.component v g)⁻¹, by
    rw [← e, ← (G.commute_place v (g := g * (G.place v (G.component v g))⁻¹) (by simp) _).mul_inv_cancel]
    simp only [map_mul, map_inv]; group⟩⟩
  refine (exists_eventuallyEq_const_of_forall_separating (f := φ) (l := ae (G.measure E)) MeasurableSet fun s ms => ?_).imp fun c e =>
    Lp.ext (e.trans (Lp.coeFn_const _ _ c).symm)
  rw [← ae_haar, ← ae_haar]
  refine Arithmetic.ergodic (G.haar E) (Λ := G.rational E) (G.place v).range (s := {g | φ (QuotientGroup.mk g) ∈ s}) ?_
    (QuotientGroup.continuous_mk.measurable ((Lp.stronglyMeasurable φ).measurable ms))
    (fun g m => (G.ae_haar fun ω : G.Space E => φ (g • ω) ∈ s → φ ω ∈ s).2 ?_) fun γ k g => by simp [QuotientGroup.mk_mul_of_mem g k]
  · rw [← Subgroup.normal_mul]
    refine mem_of_roots (Subgroup.topologicalClosure _) fun α c => map_mem_closure (f := root G α) ((G.continuous_x α).subtype_mk _) (dense_adeles v c) ?_
    refine Set.forall_mem_range.2 fun p => ?_
    rw [show ∀ a b : 𝔸[E], root G α (a + b) = root G α a * root G α b from fun _ _ => Subtype.ext (G.x_add ..), ← place_root]
    exact Subgroup.mul_mem_sup ⟨_, rfl⟩ ⟨_, G.x_mem α p.2, G.map_x ..⟩
  · obtain ⟨x, e⟩ := inv_mem m
    filter_upwards [coe_regular (μ := G.measure E) (G.place v x) φ] with ω p
    rw [h, e, inv_inv] at p
    rw [p]; exact id

end ArthurParameters.Change.KatoIdentity
