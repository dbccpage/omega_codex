import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma.WallCrossing
import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma.ApartmentLine
noncomputable section
open Filter Topology Relation
namespace ArtinSoluble.Jacquet
set_option linter.unusedSectionVars false
variable {N : ℕ} {K C M M' : Type} [NormedField K] [Field C] [AddCommGroup M] [Module C M] [AddCommGroup M'] [Module C M']
  (ρ : Representation C (GL (Fin N) K) M) (ϑ : Fin N → Kˣ →* C)

def Smooth {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ρ : Representation C Γ M) : Prop := ∀ v, ∀ᶠ g in 𝓝 1, ρ g v = v

variable (N K) in
def unip : Set (GL (Fin N) K) := {g | ∀ k l, l ≤ k → g.val k l = if k = l then 1 else 0}

def killed : Submodule C M := co ρ (unip N K) ⊔
  .span C {x | ∃ t : Fin N → Kˣ, (∀ k, ‖(t k : K)‖ = 1) ∧ ∃ m, ρ (diag t) m - (∏ k, ϑ k (t k)) • m = x}

structure IsType (r : Fin N → Fin N → ℝ) : Prop where
  pos : ∀ k l, 0 < r k l
  isCompl : ∀ {M : Type} [AddCommGroup M] [Module C M] {ρ : Representation C (GL (Fin N) K) M}, Smooth ρ → IsCompl (fix ρ ϑ r) (killed ρ ϑ)

variable {ρ ϑ} {v : M} {i j : Fin N}

theorem Smooth.locallyConstant (h : Smooth ρ) (v : M) : IsLocallyConstant (ρ · v) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  filter_upwards [((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually (h v)] with x hx
  simpa using congrArg (ρ g) hx

theorem elementary_mem_unipotent (h : i < j) (b : K) : el i j b ∈ unip N K := fun k l le => by
  simp only [coe_elementary_eq_transvection h.ne, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]; grind

theorem co_unip_le {P : Submodule C M} (h : ∀ i j, i < j → ∀ b m, ρ (el i j b) m - m ∈ P) : co ρ (unip N K) ≤ P := co_le fun g hg => by
  let H : Subgroup (GL (Fin N) K) :=
    { carrier := {g | ∀ m, ρ g m - m ∈ P}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb m => by simpa using add_mem (ha (ρ b m)) (hb m)
      inv_mem' := fun {a} ha m => by simpa using neg_mem (ha (ρ a⁻¹ m)) }
  obtain ⟨A, hA⟩ : ∃ A : Fin N → Fin N → AddSubgroup K, ∀ k l a, a ∈ A k l ↔ k < l ∨ a = 0 :=
    ⟨fun k l => if k < l then ⊤ else ⊥, fun k l a => by by_cases c : k < l <;> simp [c]⟩
  refine mem_of_entries A ?_ ?_ ?_ H ?_ ?_ ?_ <;> simp only [hA]
  · grind
  · simp
  · grind
  · rintro k l _ b (c | rfl)
    exacts [h k l c b, by simp]
  · simp [sub_eq_zero, dg]
  · exact fun k l => (lt_or_ge k l).imp_right fun c => sub_eq_zero.2 (hg k l c)

theorem continuous_elementary (h : i ≠ j) : Continuous (el i j : K → _) := by
  have : Continuous (Matrix.transvection i j : K → _) :=
    continuous_const.add (continuous_matrix fun k l => continuous_id.if_const _ continuous_const)
  exact Units.continuous_iff.2 (by simpa [el, h, Function.comp_def] using ⟨this, this.comp continuous_neg⟩)

theorem continuous_diag : Continuous (diag : (Fin N → Kˣ) → _) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_diagonal (continuous_pi fun k => Units.continuous_val.comp (continuous_apply k)),
    Continuous.matrix_diagonal (continuous_pi fun k => Units.continuous_coe_inv.comp (continuous_apply k))⟩

variable [CharZero C] [ProperSpace K]

theorem Smooth.torus (h : Smooth ρ) (hϑ : ∀ k, IsLocallyConstant (ϑ k)) (v : M) :
    (∃ w, w - v ∈ killed ρ ϑ ∧ ∀ t : Fin N → Kˣ, (∀ k, ‖(t k : K)‖ = 1) → ρ (diag t) w = (∏ k, ϑ k (t k)) • w) ∧
    (v ∈ killed ρ ϑ → (∀ t : Fin N → Kˣ, (∀ k, ‖(t k : K)‖ = 1) → ρ (diag t) v - (∏ k, ϑ k (t k)) • v ∈ co ρ (unip N K)) →
      v ∈ co ρ (unip N K)) := by
  let T : Subgroup (Fin N → Kˣ) :=
    { carrier := {t | ∀ k, ‖(t k : K)‖ = 1}, one_mem' := by simp, mul_mem' := by simp_all, inv_mem' := by simp_all }
  have : CompactSpace T := isCompact_iff_compactSpace.1 <| isCompact_pi_infinite (s := fun _ : Fin N => {s : Kˣ | ‖(s : K)‖ = 1}) fun _ => by
    convert Units.isEmbedding_val₀.isCompact_preimage' (isCompact_sphere (0 : K) 1) fun a ha => ⟨.mk0 a (by rintro rfl; simp at ha), rfl⟩
    ext; simp
  obtain ⟨σ, hσ⟩ : ∃ σ : Representation C T M, ∀ t m, σ t m = (∏ k, ϑ k (t.1 k))⁻¹ • ρ (diag t.1) m :=
    ⟨⟨⟨fun t => (∏ k, ϑ k (t.1 k))⁻¹ • ρ (diag t.1), by simp⟩, by simp [Finset.prod_mul_distrib, mul_smul]⟩, fun _ _ => rfl⟩
  have ne (t : T) : ∏ k, ϑ k (t.1 k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => ((Group.isUnit _).map _).ne_zero
  have key (P : Submodule C M) t m : σ t m - m ∈ P ↔ ρ (diag t.1) m - (∏ k, ϑ k (t.1 k)) • m ∈ P := by
    rw [← P.smul_mem_iff (ne t), hσ, smul_sub, smul_inv_smul₀ (ne t)]
  have fin m : (Set.range (σ · m)).Finite := IsLocallyConstant.range_finite <| (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
    filter_upwards [((h.locallyConstant m).comp_continuous (continuous_diag.comp continuous_subtype_val)).eventually_eq t,
      eventually_all.2 fun k => ((hϑ k).comp_continuous ((continuous_apply k).comp continuous_subtype_val)).eventually_eq t] with s a b
    simp only [Function.comp] at a b
    simp only [hσ, a, b]
  refine ⟨?_, fun a b => mem_of_fixed (S := .univ) fin (fun t m hm => ?_) (fun t => (key _ _ _).2 (b t t.2)) ?_⟩
  · obtain ⟨A, a, b⟩ := exists_mean fin fun _ : Unit => v
    exact ⟨A v, a _ _ fun t => (key _ _ _).2 (Submodule.mem_sup_right (Submodule.subset_span ⟨t, t.2, v, rfl⟩)),
      fun t ht => sub_eq_zero.1 ((key ⊥ ⟨t, ht⟩ _).1 (sub_eq_zero.2 (b () _).1))⟩
  · rw [hσ]
    refine Submodule.smul_mem _ _ (co_unip_le (P := (co ρ (unip N K)).comap (ρ (diag t.1))) (fun i j c b m => ?_) hm)
    rw [Submodule.mem_comap, map_sub, ← rep_mul, diag_mul_elementary c.ne, rep_mul]
    exact sub_mem_co (elementary_mem_unipotent c _) _
  · refine SetLike.le_def.1 (sup_le_sup_left (Submodule.span_le.2 ?_) _) a
    rintro _ ⟨t, ht, m, rfl⟩
    exact (key _ ⟨t, ht⟩ m).1 (sub_mem_co (Set.mem_univ _) m)

variable [IsUltrametricDist K]

variable (K) in
theorem exists_digits : ∃ D : Finset K, Digits D := by
  classical
  obtain ⟨t, ht, fin, cov⟩ := (isCompact_closedBall (0 : K) 1).finite_cover_balls one_pos
  obtain ⟨D, h0, hD, mx⟩ := ((insert 0 fin.toFinset).powerset.filter fun D => ∀ a ∈ D, ∀ b ∈ D, ‖a - b‖ < 1 → a = b).exists_le_maximal
    (a := {0}) (by simp)
  simp only [Finset.mem_filter, Finset.mem_powerset] at hD mx
  refine ⟨D, by simpa using h0, fun d hd => ?_, hD.2, fun a ha => ?_⟩
  · rcases Finset.mem_insert.1 (hD.1 hd) with rfl | h
    · simp
    · simpa using ht (fin.mem_toFinset.1 h)
  obtain ⟨x, hx, lt⟩ := Set.mem_iUnion₂.1 (cov (mem_closedBall_zero_iff.2 ha))
  rw [mem_ball_iff_norm] at lt
  by_contra H
  have far d (hd : d ∈ D) : ¬ ‖x - d‖ < 1 := fun c =>
    H ⟨d, hd, by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt lt c)⟩
  refine H ⟨x, @mx (insert x D) ⟨Finset.insert_subset (by simp [hx]) hD.1, ?_⟩ (D.subset_insert x) x (by simp), lt⟩
  simp only [Finset.mem_insert]
  rintro a (rfl | ha) b (rfl | hb) c
  exacts [rfl, (far b hb c).elim, (far a ha (by rwa [norm_sub_rev])).elim, hD.2 a ha b hb c]

theorem Smooth.eq_zero (h : Smooth ρ) (ht : Fin N → ℕ) {r : Fin N → Fin N → ℝ} (hv : v ∈ fix ρ ϑ r)
    (hc : v ∈ co ρ {g | ∃ k l, ht k < ht l ∧ g ∈ root k l (r k l)}) : v = 0 := by
  obtain ⟨R, R1, hR⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun k => eventually_all.2 fun l => eventually_ge_atTop (r k l))).exists
  have R0 : 0 < R := by linarith
  let T : Submonoid (Matrix (Fin N) (Fin N) K) :=
    { carrier := {g | ∀ k l, ‖g k l‖ ≤ R ^ (ht l - ht k : ℤ)}
      one_mem' := fun k l => by rw [Matrix.one_apply]; split_ifs with e; simp [e]; rw [norm_zero]; positivity
      mul_mem' := fun a b k l => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (zpow_pos R0 (ht l - ht k)).le fun m _ =>
        (norm_mul_le_of_le (a k m) (b m l)).trans_eq (by rw [← zpow_add₀ R0.ne']; simp) }
  have cpt : IsCompact (T.units : Set (GL (Fin N) K)) := Submonoid.units_isCompact <| by
    have := isCompact_pi_infinite fun k => isCompact_pi_infinite fun l => isCompact_closedBall (0 : K) (R ^ (ht l - ht k : ℤ))
    simp only [mem_closedBall_zero_iff] at this
    exact this
  let _ := MulAction.compHom M ρ
  let H := T.units ⊓ MulAction.stabilizer (GL (Fin N) K) v
  have := isCompact_iff_compactSpace.1 cpt
  refine mem_of_fixed (σ := ρ.comp H.subtype) (P := ⊥) (S := .univ) (fun m => ?_) (by simp) (fun g => sub_eq_zero.2 g.2.2)
    (Submodule.mem_sup_right (co_le ?_ hc))
  · exact ((h.locallyConstant m).comp_continuous (continuous_subtype_val (p := (· ∈ (T.units : Set (GL (Fin N) K)))))).range_finite.subset
      fun _ ⟨g, e⟩ => ⟨⟨g, g.2.1⟩, e⟩
  rintro _ ⟨k, l, lt, b, hb, rfl⟩
  have ne : k ≠ l := ne_of_apply_ne ht lt.ne
  have mem (b : K) (hb : ‖b‖ ≤ r k l) : (el k l b).val ∈ T := fun x y => by
    rw [coe_elementary_eq_transvection ne]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (T.one_mem x y) ?_)
    rw [Matrix.single_apply]
    split_ifs with e
    · exact hb.trans ((hR k l).trans ((zpow_one R).ge.trans (zpow_le_zpow_right₀ R1 (by grind))))
    · rw [norm_zero]; positivity
  have inv : (el k l b)⁻¹ = el k l (-b) := inv_eq_of_mul_eq_one_left (by simp [← elementary_add])
  exact sub_mem_co (σ := ρ.comp H.subtype) (g := ⟨el k l b,
    T.mem_units_of_val_mem_inv_val_mem (mem b hb) (inv ▸ mem _ (by simpa using hb)), hv.2 k l ne b hb⟩) trivial

structure Cond (ϑ : Fin N → Kˣ →* C) (π : K) (e : Fin N → Fin N → ℕ) : Prop where
  pos : 0 < ‖π‖
  lt : ‖π‖ < 1
  max : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖
  le_iff : ∀ i j m, e i j ≤ m ↔ ∀ s : Kˣ, ‖(s : K) - 1‖ ≤ ‖π‖ ^ (m + 1) → ϑ i s = ϑ j s

namespace Cond
variable {π : K} {e : Fin N → Fin N → ℕ} {f g : Fin N → Fin N → ℤ} (c : Cond ϑ π e)
include c

theorem anti {a b : ℤ} (h : a ≤ b) : ‖π‖ ^ b ≤ ‖π‖ ^ a := zpow_le_zpow_right_of_le_one₀ c.pos c.lt.le h

theorem step (ne : i ≠ j) (same : ∀ k l, s(k, l) ≠ s(i, j) → f k l = g k l) (a : f i j ≤ g i j + 1) (b : f j i ≤ g j i)
    (conc : ∀ k l m, g k m ≤ g k l + g l m) (sum : e i j + 1 ≤ g i j + g j i) :
    Step ϑ (‖π‖ ^ f · ·) (‖π‖ ^ g · ·) i j (π ^ g i j) := by
  have : ‖π ^ g i j‖ * ‖π‖ ^ g j i ≤ ‖π‖ ^ (e i j + 1) := by rw [norm_zpow, ← zpow_add₀ c.pos.ne']; exact_mod_cast c.anti sum
  exact ⟨ne, zpow_ne_zero _ (norm_pos_iff.1 c.pos), fun k l h => by rw [same k l h], (norm_zpow _ _).symm,
    fun x hx => (norm_mul_le_of_le (norm_zpow _ _).le (c.max x hx)).trans (zpow_add_one₀ c.pos.ne' _ ▸ c.anti a), c.anti b,
    fun k l m => zpow_add₀ c.pos.ne' _ _ ▸ c.anti (conc k l m), this.trans_lt (pow_lt_one₀ c.pos.le c.lt (by simp)),
    fun s hs => (c.le_iff i j _).1 le_rfl s (hs.trans this)⟩

theorem cross (h : Smooth ρ) (hf : Tight e f) (hg : Tight e g) (ne : i ≠ j) (a : g i j + 1 = f i j)
    (same : ∀ k l, s(k, l) ≠ s(i, j) → f k l = g k l) (hv : v ∈ fix ρ ϑ (‖π‖ ^ f · ·)) :
    (∃ w ∈ fix ρ ϑ (‖π‖ ^ g · ·), w - v ∈ co ρ (root i j (‖π‖ ^ g i j)) ∧ (w = 0 → v = 0)) ∧
      ∃ w ∈ fix ρ ϑ (‖π‖ ^ g · ·), w - v ∈ co ρ (root j i (‖π‖ ^ f j i)) := by
  obtain ⟨D, hD⟩ := exists_digits K
  have sf := hf.sum i j ne
  have sg := hg.sum i j ne
  have S := c.step ne same a.ge (by omega) hg.conc sg.ge
  refine And.imp_left (a := ∑ d ∈ D, ρ (el i j (π ^ g i j * d)) v = 0 → v = 0) (fun H => ?_) ?_
  · rw [← norm_zpow]
    exact ⟨_, Submodule.smul_mem _ _ (S.sum_mem hv hD), mean_sub_mem ⟨0, hD.zero⟩ fun _ hd => sub_mem_co (hD.mem_root hd) v,
      fun z => H ((smul_eq_zero.1 z).resolve_left (by simpa using Finset.ne_empty_of_mem hD.zero))⟩
  have E : ‖π ^ g i j‖ * ‖π‖ ^ f j i = ‖π‖ ^ e i j := by rw [norm_zpow, ← zpow_add₀ c.pos.ne', ← zpow_natCast]; congr 1; omega
  by_cases! H : ∃ s : Kˣ, ‖(s : K)‖ = 1 ∧ ‖(s : K) - 1‖ ≤ ‖π‖ ^ e i j ∧ ϑ i s ≠ ϑ j s
  · obtain ⟨s, h1, h2, h3⟩ := H
    have := S.ramified hv hD h1 (h2.trans E.ge) h3
    refine ⟨fun z => ?_, _, S.sum_mem hv hD, this⟩
    rw [z, zero_sub, neg_mem_iff] at this
    exact h.eq_zero (Pi.single i 1) hv (co_mono (by exact fun g hg => ⟨j, i, by simp [ne], hg⟩) this)
  rcases z : e i j with _ | m <;> rw [z] at H E
  · exact S.unramified hv hD (fun k l m => zpow_add₀ c.pos.ne' _ _ ▸ c.anti (hf.conc k l m))
      (by rw [norm_inv]; exact eq_inv_of_mul_eq_one_right E) fun s hs => H s hs (by
        rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hs]))
  · have := (c.le_iff i j m).2 fun s hs => H s (norm_eq_one (hs.trans_lt (pow_lt_one₀ c.pos.le c.lt (by simp)))) hs
    omega

theorem inj (h : Smooth ρ) (m : ReflTransGen (Move e) f g) (hv : v ∈ fix ρ ϑ (‖π‖ ^ f · ·))
    (hc : v ∈ co ρ {x | ∃ k l, k < l ∧ x ∈ root k l (‖π‖ ^ g k l)}) : v = 0 := by
  induction m using ReflTransGen.head_induction_on generalizing v with
  | refl => exact h.eq_zero Fin.val hv hc
  | head m m' ih =>
    obtain ⟨hf, hg, i, j, lt, a, same⟩ := m
    obtain ⟨w, hw, sub, z⟩ := (c.cross h hf hg lt.ne a same hv).1
    exact z (ih hw ((Submodule.sub_mem_iff_left _ hc).1
      (co_mono (by exact fun _ ⟨b, hb, E⟩ => ⟨i, j, lt, b, le_trans hb (c.anti (le_of_moves m' lt)), E⟩) sub)))

variable {P : Submodule C M} (hP : ∀ i j, i < j → ∀ r, co ρ (root i j r) ≤ P)
include hP

theorem surj (h : Smooth ρ) (m : ReflTransGen (Move e) f g) (le : fix ρ ϑ (‖π‖ ^ f · ·) ≤ P) : fix ρ ϑ (‖π‖ ^ g · ·) ≤ P := by
  induction m with
  | refl => exact le
  | tail _ m ih =>
    intro v hv
    obtain ⟨hf, hg, i, j, lt, a, same⟩ := m
    obtain ⟨w, hw, sub⟩ := (c.cross h hg hf lt.ne' (by linarith [hf.sum i j lt.ne, hg.sum i j lt.ne])
      (fun k l n => (same k l (n.trans_eq Sym2.eq_swap)).symm) hv).2
    exact (P.sub_mem_iff_right (ih hw)).1 (hP i j lt _ sub)

theorem grow (hg : Tight e g) (m : ReflTransGen (Move e) f g) (le : fix ρ ϑ (‖π‖ ^ g · ·) ≤ P) :
    fix ρ ϑ (fun k l => ‖π‖ ^ Max.max (f k l) (g k l)) ≤ P := by
  obtain ⟨D, hD⟩ := exists_digits K
  induction m using ReflTransGen.head_induction_on with
  | refl => simpa using le
  | @head f f' m _ ih =>
    intro v hv
    obtain ⟨hf, hf', i, j, lt, a, same⟩ := m
    have s := hf.sum i j lt.ne
    have s' := hf'.sum i j lt.ne
    obtain ⟨w, hw, sub⟩ := (c.step (f := fun k l => Max.max (f k l) (g k l)) (g := fun k l => Max.max (f' k l) (g k l)) lt.ne
      (fun k l n => by rw [same k l n]) (by omega) (by omega)
      (fun k l m => by have := hf'.conc k l m; have := hg.conc k l m; omega) (by omega)).transfer hv hD
    exact (P.sub_mem_iff_right (ih hw)).1 (hP i j lt _ sub)

end Cond

theorem exists_isType {π : K} (ne : π ≠ 0) (lt : ‖π‖ < 1) (mx : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) (hϑ : ∀ k, IsLocallyConstant (ϑ k)) :
    ∃ r, IsType ϑ r := by
  classical
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt
  obtain ⟨e, c⟩ : ∃ e, Cond ϑ π e := by
    have ex i j : ∃ m, ∀ s : Kˣ, ‖(s : K) - 1‖ ≤ ‖π‖ ^ (m + 1) → ϑ i s = ϑ j s := by
      have := eventually_all.2 fun k => (hϑ k).eventually_eq 1
      rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at this
      obtain ⟨m, hm⟩ := ((lim.comp (tendsto_add_atTop_nat 1)).eventually (eventually_closedBall_subset this)).exists
      exact ⟨m, fun s hs => by simp [hm (mem_closedBall_iff_norm.2 hs) s rfl]⟩
    exact ⟨fun i j => Nat.find (ex i j), norm_pos_iff.2 ne, lt, mx, fun i j m =>
      ⟨fun le s hs => Nat.find_spec (ex i j) s (hs.trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le (by omega))), Nat.find_min' (ex i j)⟩⟩
  have symm k l : e k l ≤ e l k := (c.le_iff _ _ _).2 fun s hs => ((c.le_iff _ _ _).1 le_rfl s hs).symm
  obtain ⟨f₀, -, line⟩ := exists_line (fun k l => (symm k l).antisymm (symm l k)) fun k l m => (c.le_iff _ _ _).2 fun s hs =>
    ((c.le_iff k l _).1 le_self_add s hs).trans ((c.le_iff l m _).1 le_add_self s hs)
  refine ⟨(‖π‖ ^ f₀ · ·), fun _ _ => zpow_pos c.pos _, fun {M _ _ ρ} h =>
    ⟨Submodule.disjoint_def.2 fun v hv hk => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩⟩
  · let F (B : ℤ) := co ρ {x | ∃ k l, k < l ∧ x ∈ root k l (‖π‖ ^ (-B))}
    have mono : Monotone F := fun a b le => co_mono fun _ ⟨k, l, n, x, hx, E⟩ => ⟨k, l, n, x, le_trans hx (c.anti (by omega)), E⟩
    have : v ∈ ⨆ B, F B := by
      refine co_unip_le (fun i j n b m => ?_) ((h.torus hϑ v).2 hk fun t ht => by simp [hv.1 t ht])
      obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_inv₀ c.pos).2 lt)
      exact Submodule.mem_iSup_of_mem (B : ℤ) (sub_mem_co (by exact ⟨i, j, n, b, by simpa using hB.le, rfl⟩) m)
    obtain ⟨B, hB⟩ := (Submodule.mem_iSup_of_directed _ mono.directed_le).1 this
    obtain ⟨f, g, -, -, m, far⟩ := line B
    exact c.inj h m hv (co_mono (by exact fun _ ⟨k, l, n, x, hx, E⟩ => ⟨k, l, n, x, le_trans hx (c.anti (far k l n).2), E⟩) hB)
  · obtain ⟨w, sub, eig⟩ := (h.torus hϑ v).1
    refine (Submodule.sub_mem_iff_right _ ?_).1 (Submodule.mem_sup_right sub)
    obtain ⟨B, hB⟩ := (eventually_all.2 fun k => eventually_all.2 fun l => eventually_all.2 fun n : k ≠ l =>
      lim.eventually (eventually_closedBall_subset (((continuous_elementary n).tendsto' 0 1 (elementary_zero₂ k l)).eventually (h w)))).exists
    obtain ⟨f, g, hg, m, m', far⟩ := line B
    have hP i j (n : i < j) r : co ρ (root i j r) ≤ fix ρ ϑ (‖π‖ ^ f₀ · ·) ⊔ killed ρ ϑ :=
      le_sup_of_le_right (le_sup_of_le_left (co_mono fun _ ⟨b, _, E⟩ => E ▸ elementary_mem_unipotent n b))
    refine c.grow hP hg (m.trans m') (c.surj hP h m' le_sup_left) ⟨eig, fun k l n b hb =>
      hB k l n (mem_closedBall_zero_iff.2 (hb.trans (zpow_natCast ‖π‖ B ▸ c.anti ?_)))⟩
    have := far k l; have := far l k; have := hg.sum k l n
    omega

end ArtinSoluble.Jacquet
