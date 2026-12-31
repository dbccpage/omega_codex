import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Shift
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.SplittingField

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open NumberField Chevalley Filter Topology
open GaussianFoundations.Ideles (Place near mem_integers)
open DoubleCoset (doubleCoset mem_doubleCoset)
open scoped Pointwise
variable {ι n E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E] (v : Place E)

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

def ones : Subgroup Kˣ := (near K one_pos).1

def depth (k : ℕ) : Subgroup (G.points K) :=
  (G.group ((disc v).gauge (if 0 < · ⬝ᵥ C.reg then k else k + 1) fun _ _ => by simp only [add_dotProduct]; omega)).subgroupOf _

variable {G v} {μ ν : ι → ℤ} {z z' : ι → (v.adicCompletion E)ˣ} {k l M : ℕ} {θ : v.adicCompletion E →+* v.adicCompletion E}

theorem mem_ones {x} : x ∈ ones v ↔ ‖x.1 - 1‖ < 1 :=
  and_iff_right_of_imp fun h => by simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.ne.trans_eq (norm_one (α := K)).symm)

theorem mem_pow_norm {k : ℤ} {c : K} : c ∈ (disc v).pow k ↔ ‖c‖ ≤ (GaussianFoundations.Ideles.pnorm v : ℝ)⁻¹ ^ k := by
  rw [inv_zpow', GaussianFoundations.Ideles.norm_le_zpow_iff, KatoIdentity.mem_pow_iff]

theorem mem_pow_one {c : K} : c ∈ (disc v).pow 1 ↔ ‖c‖ < 1 := by rw [mem_pow_norm, zpow_one, GaussianFoundations.Ideles.norm_lt_one_iff]

theorem mem_depth {g} : g ∈ depth G v k ↔ ∀ a b, g.1 a b - (if a = b then 1 else 0) ∈ (disc v).pow (if 0 < (G.wt a - G.wt b) ⬝ᵥ C.reg then k else k + 1) :=
  and_iff_right (G.points_le_scheme g.2)

theorem depth_zero : depth G v 0 = radical G v := rfl
theorem depth_le : depth G v k ≤ radical G v := fun _ m => (mem_depth (k := 0)).2 fun a b => (disc v).pow_anti (by omega) (mem_depth.1 m a b)

theorem conj_mem_depth {g x} (p : g ∈ radical G v) (q : x ∈ depth G v k) : g * x * g⁻¹ ∈ depth G v k := by
  refine G.conj_mem_group (fun a b => (disc v).mul_mem a b ?_) p q
  simp only [add_dotProduct]; omega

theorem map_mem_depth (iso : ∀ x, ‖θ x‖ = ‖x‖) {x} (m : x ∈ depth G v k) : G.mapPoints θ x ∈ depth G v k := mem_depth.2 fun a b => mem_pow_norm.2 <| by
  simpa only [map_sub, MonoidWithZeroHom.map_ite_one_zero] using! (iso _).trans_le (mem_pow_norm.1 (mem_depth.1 m a b))

theorem map_mem_radical {F : Type} [Field F] [NumberField F] {f : E →+* F} {w} (h : below f w = v) {g} : G.mapPoints (localMap f h) g ∈ radical G w ↔ g ∈ radical G v := by
  simp only [← depth_zero, mem_depth]
  refine forall₂_congr fun a b => ?_
  rw [← MonoidWithZeroHom.map_ite_one_zero (localMap f h), show (G.mapPoints (localMap f h) g).1 a b = localMap f h (g.1 a b) from rfl, ← map_sub]
  generalize g.1 a b - _ = x
  split_ifs
  · simp only [mem_pow_norm, Nat.cast_zero, zpow_zero, localMap_le_one]
  · exact mem_pow_one.trans ((localMap_lt_one h).trans mem_pow_one.symm)

theorem toral_mem : toral G z ∈ radical G v ↔ ∀ i, z i ∈ ones v := by
  refine ⟨fun m i => char_single z i ▸ G.char_mem _ (fun a => mem_ones.2 (mem_pow_one.1 ?_)) _, fun m => G.torus_mem_group fun a => ?_⟩
  · simpa [toral, coe_torus] using (mem_depth (k := 0)).1 m a a
  · exact (disc v).pow_anti (by simp) (mem_pow_one.2 (mem_ones.1 (prod_mem fun i _ => zpow_mem (m i) _)))

theorem isCompact_radical : IsCompact (radical G v : Set (G.points K)) :=
  (G.isCompact_integral v).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (KatoIdentity.isOpen_radical G v)) fun _ m => (G.mem_integral_hyper v).2 (G.I_le_hyper _ (G.proUnipotentIwahori_le _ m))

theorem exists_root_ones {p : ℕ} (lt : ‖(p : K)‖ < 1) (pos : 0 < l) (co : p.Coprime l) {x} (m : x ∈ ones v) : ∃ r ∈ ones v, r ^ l = x := by
  refine exists_root (Units.isEmbedding_val₀.isCompact_iff.2 ?_) m (Units.isEmbedding_val₀.tendsto_nhds_iff.2 (tendsto_pow_pow lt m.2)) pos co
  have e : Units.val '' (ones v : Set Kˣ) = Metric.ball 1 1 := Set.ext fun x => .trans
    ⟨fun ⟨_, m, e⟩ => e ▸ m.2, fun h => ⟨.mk0 x (by rintro rfl; simp at h), mem_ones.2 h, rfl⟩⟩ mem_ball_iff_norm.symm
  exact (Arithmetic.isCompact_integers v).of_isClosed_subset (e ▸ IsUltrametricDist.isClosed_ball ..) (Set.image_subset_iff.2 fun _ m => mem_integers.2 m.1.le)

theorem IsTame.exists_near (h : IsTame θ l M) {y} (m : Units.map θ y / y ∈ ones v) : ∃ x, θ x = x ∧ ‖x / y.1 - 1‖ < 1 := by
  have (k : ℕ) : ‖θ^[k] y - y‖ ≤ ‖θ y - y‖ := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ← sub_add_sub_cancel _ (θ y), ← map_sub]; grw [IsUltrametricDist.norm_add_le_max, h.norm, ih, max_self]
  refine ⟨(∑ k ∈ .range l, θ^[k] y) / l, ?_, lt_of_le_of_lt ?_ m.2⟩
  · rw [map_div₀, map_natCast, map_sum]
    exact congrArg (· / _) (by simpa [-Function.iterate_succ, Function.iterate_succ_apply', h.order] using
      (Finset.sum_range_succ' (θ^[·] y) l).symm.trans (Finset.sum_range_succ ..))
  rw [Units.val_div_eq_div_val, div_div, div_sub_one (by simp [h.prime.ne_zero]), div_sub_one y.ne_zero, norm_div, norm_div, norm_mul, h.unit, one_mul]
  gcongr ?_ / _
  convert IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .range l) (norm_nonneg _) fun k _ => this k <;> simp

theorem exists_limit {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] {I : Set A} (c : IsCompact I) {θ : A → A} (cont : Continuous θ)
    {a x : A} {g t : ℕ → A} (mg : ∀ k, g k ∈ I) (mt : ∀ k, t k ∈ I) (comm : ∀ k, Commute (t k) a)
    (lim : Tendsto (fun k => (a * t k)⁻¹ * (g k * x * (θ (g k))⁻¹)) atTop (𝓝 1)) : ∃ g ∈ I, ∃ t ∈ I, Commute t a ∧ g * x * (θ g)⁻¹ = a * t := by
  obtain ⟨⟨g, s⟩, ⟨mg, ms, comm⟩, e⟩ := ((c.prod (c.inter_right (isClosed_eq (continuous_mul_const a) (continuous_const_mul a)))).image
    (f := fun p => (a * p.2)⁻¹ * (p.1 * x * (θ p.1)⁻¹)) (by fun_prop)).isClosed.mem_of_tendsto lim (.of_forall fun k => ⟨(g k, t k), ⟨mg k, mt k, comm k⟩, rfl⟩)
  exact ⟨g, mg, s, ms, comm, (inv_mul_eq_one.1 e).symm⟩

def HasOrder (μ : ι → ℤ) (z : ι → Kˣ) : Prop := ∀ i, Valued.v (z i).1 = WithZero.exp (-μ i)

namespace HasOrder
variable (h : HasOrder μ z)
include h

theorem val (χ) : Valued.v (char χ z).1 = WithZero.exp (-(χ ⬝ᵥ μ)) := by
  simp only [char, MonoidHom.mk'_apply, dotProduct]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons, Units.val_mul, map_mul, ih, Units.val_zpow_eq_zpow_val, map_zpow₀, h, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    congr 1; simp [add_comm]

theorem inv : HasOrder (-μ) z⁻¹ := fun i => by simp [h i]

theorem mul {t} (m : toral G t ∈ radical G v) : HasOrder μ (z * t) := fun i => by
  have e := (toral_mem.1 m i).1
  simp [h i, le_antisymm (Valued.toNormedField.norm_le_one_iff.1 e.le) (Valued.toNormedField.one_le_norm_iff.1 e.ge)]

theorem separates (h' : HasOrder μ z') (sep : ∀ a b, G.wt a ⬝ᵥ μ = G.wt b ⬝ᵥ μ → G.wt a = G.wt b) : Separates G z z' := fun a b ne =>
  (sub_ne_zero.2 fun e => ne (sep a b (by simpa [h.val, h'.val] using congr(Valued.v $e)))).isUnit

theorem contract (pos : ∀ α : C.Root, 0 < α.wt ⬝ᵥ ν → 0 < α.wt ⬝ᵥ μ) {u : G.points K} (p : u.1 ∈ G.U K ν) (q : u ∈ depth G v k) :
    toral G z * u * (toral G z)⁻¹ ∈ depth G v (k + 1) := by
  suffices u.1 ∈ ((depth G v (k + 1)).comap (MulAut.conj (toral G z)).toMonoidHom).map (Subgroup.subtype _) from
    (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 this |> Subgroup.mem_comap.1
  refine SetLike.le_def.1 (G.U_inf_le ν fun α p c m => ?_) (Subgroup.mem_inf.2 ⟨p, Subgroup.mem_subgroupOf.1 q⟩)
  refine ⟨KatoIdentity.root G α c, ?_, rfl⟩
  have := pos α p
  change toral G z * KatoIdentity.root G α c * (toral G z)⁻¹ ∈ depth G v (k + 1)
  rw [KatoIdentity.toral_conj]
  refine (G.x_mem_group α).2 ((disc v).mul_mem (KatoIdentity.mem_pow_iff.2 (h.val α.wt).le) m ?_)
  beta_reduce; omega

set_option maxHeartbeats 500000 in
theorem mem_coset (c : Contracts C μ) (sep : Separates G z z) (iso : ∀ x, ‖θ x‖ = ‖x‖) {θ' : K →+* K} (inv : ∀ x, θ (θ' x) = x) {x} :
    x ∈ doubleCoset (toral G z) (radical G v) (radical G v) ↔ ∃ g ∈ radical G v, ∃ t, toral G t ∈ radical G v ∧ g * x * (G.mapPoints θ g)⁻¹ = toral G (z * t) := by
  have stable {g} : g ∈ radical G v → G.mapPoints θ g ∈ radical G v := map_mem_depth (k := 0) iso
  refine mem_doubleCoset.trans ⟨fun ⟨a, ma, b, mb, e⟩ => ?_, fun ⟨g, m, t, mt, e⟩ => ⟨_, inv_mem m, _, mul_mem mt (stable m), by
    simpa [mul_assoc] using congr(g⁻¹ * $e * G.mapPoints θ g)⟩⟩
  have pos (α : C.Root) (p : α.Pos) : 0 < α.wt ⬝ᵥ μ := C.cone_pos c p.mem_cone fun e => by simp [Cartan.Root.Pos, e] at p
  have (k : ℕ) : ∃ g ∈ radical G v, ∃ t, toral G t ∈ radical G v ∧ (toral G (z * t))⁻¹ * (g * x * (G.mapPoints θ g)⁻¹) ∈ depth G v k := by
    induction k with
    | zero => exact ⟨_, inv_mem ma, 1, by simp, by simpa [e, mul_assoc, depth_zero] using mul_mem mb (stable ma)⟩
    | succ k ih =>
      obtain ⟨g, mg, t, mt, m⟩ := ih
      obtain ⟨u, ⟨p, mu⟩, s, ms : toral G s ∈ depth G v k, u', ⟨p', mu'⟩, e⟩ := G.factor C.isRegular_reg.neg ((disc v).small (by simp)) m
      rw [neg_neg] at p
      lift u to G.points K using G.U_le_points _ p
      lift u' to G.points K using G.U_le_points _ p'
      replace e : (toral G (z * t))⁻¹ * (g * x * (G.mapPoints θ g)⁻¹) = u * toral G s * u' := Subtype.ext e
      have m' := map_mem_depth (θ := θ') (fun x => by rw [← iso, inv]) (x := u') mu'
      have up := (h.mul mt).contract pos p mu
      have down := (h.mul mt).inv.contract (ν := -C.reg) (fun α p => by simpa using pos (-α) (by simpa [Cartan.Root.Pos] using p))
        (u := G.mapPoints θ' u') (G.map_mem_U _ θ' p') m'
      refine ⟨_, mul_mem (mul_mem (inv_mem (depth_le up)) (depth_le m')) mg, t * s, map_mul (toral G) t s ▸ mul_mem mt (depth_le ms), Set.mem_of_eq_of_mem ?_
        (mul_mem (conj_mem_depth (inv_mem (depth_le (mul_mem (a := u) mu ms))) down) (map_mem_depth iso up))⟩
      rw [← mul_assoc z, map_mul _ (z * t), map_inv (toral G)]
      generalize toral G (z * t) = b at e
      rw [inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at e
      simp only [map_mul, map_inv, e, show G.mapPoints θ (G.mapPoints θ' u') = u' from ext_entries fun _ _ => inv _]
      simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left]
  choose g mg t mt m using this
  have cont := continuous_mapPoints (G := G) (AddMonoidHomClass.isometry_of_norm θ iso).continuous
  have lim {y : ℕ → _} (m : ∀ k, y k ∈ depth G v k) : Tendsto y atTop (𝓝 1) :=
    G.isClosedEmbedding_points.tendsto_nhds_iff.2 <| tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => tendsto_sub_nhds_zero_iff.1 <|
      squeeze_zero_norm (fun k : ℕ => (mem_pow_norm.1 ((disc v).pow_anti (j := k) (by omega) (mem_depth.1 (m k) a b))).trans_eq (zpow_natCast ..))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (GaussianFoundations.Ideles.one_lt_pnorm' v)))
  obtain ⟨g, mg, s, ms, comm, e⟩ := exists_limit isCompact_radical cont mg mt (fun k => commute_toral G (t k) z) (lim fun k => map_mul (toral G) z _ ▸ m k)
  obtain ⟨t, rfl⟩ := sep.exists_toral (g := s) comm
  exact ⟨g, mg, t, ms, by rw [e, map_mul]⟩

theorem relIndex (c : Contracts C μ) : ((ConjAct.toConjAct (toral G z) • radical G v).relIndex (radical G v) : ℂ) = ((v.asIdeal.absNorm : ℂ) ^ ∑ i, μ i) ^ 2 := by
  let ℓ : Tame v := ⟨⊥, by simp, _, 1, one_pos, disc_τ v⟩
  have e : iwahori G ℓ = radical G v := by simp [iwahori, ℓ, Subgroup.pi_bot]
  have m : ((toral G z)⁻¹ * KatoIdentity.step G ℓ μ).1 ∈ G.I (disc v) := by
    rw [KatoIdentity.step, ← map_inv, ← map_mul]; exact KatoIdentity.torus_mem_I G fun i => by simp [h i, ℓ, disc_τ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
  rw [← pow_one (v.asIdeal.absNorm : ℂ), ← KatoIdentity.card_orb G ℓ c.isDominant, ← Set.ncard_coe_finset, Nat.cast_inj]
  refine .trans ?_ ((ncard_orbit (iwahori G ℓ) (iwahori G ℓ) (KatoIdentity.step G ℓ μ)).symm.trans (congrArg _ (Set.ext fun _ => by
    rw [Finset.mem_coe, KatoIdentity.mem_orb]; rfl)))
  rw [e]
  congr 1
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  have (x y : G.points K) (m : x.1 ∈ G.I (disc v)) : y ∈ radical G v → x * y * x⁻¹ ∈ radical G v := G.conj_mem_proUnipotentIwahori _ m
  exact ⟨fun h => by simpa [ConjAct.smul_def, mul_assoc] using this ((toral G z)⁻¹ * KatoIdentity.step G ℓ μ)⁻¹ _ (inv_mem m) h,
    fun h => by simpa [ConjAct.smul_def, mul_assoc] using this _ _ m h⟩

end HasOrder
end ArthurParameters.Change.Norms
