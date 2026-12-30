import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.GeometricLemma

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
open KatoIdentity (orb step unip)
variable {X : Type} [MeasurableSpace X] {m : Measure X} {T : Set X}

theorem exists_lp {f : X → ℂ} (h : Measurable f) (fin : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂m < ⊤) : ∃ φ : Lp ℂ 2 m, φ =ᵐ[m] f :=
  ⟨_, MemLp.coeFn_toLp (memLp_iff.2 (by simpa [← Spectrum.eLpNorm_sq m h] using fin))⟩

theorem tendsto_of_norm_ne {f g : ℕ → X → ℂ} {z : ℂ} (mf : ∀ k, Measurable (f k)) (mg : ∀ k, Measurable (g k)) (fin : ∀ k, ∫⁻ x, ‖f k x‖ₑ ^ 2 ∂m < ⊤)
    (e : ∀ k, ∫⁻ x, ‖g k x‖ₑ ^ 2 ∂m = ∫⁻ x, ‖f k x‖ₑ ^ 2 ∂m) (t : Tendsto (fun k => ∫⁻ x, ‖g k x - z * f k x‖ₑ ^ 2 ∂m) atTop (𝓝 0)) (ne : ‖z‖ ≠ 1) :
    Tendsto (fun k => ∫⁻ x, ‖f k x‖ₑ ^ 2 ∂m) atTop (𝓝 0) := by
  have := ENNReal.Tendsto.const_mul (a := ‖(1 - ‖z‖)⁻¹‖ₑ ^ 2) t (.inr (ENNReal.pow_ne_top enorm_ne_top))
  rw [mul_zero] at this
  refine tendsto_nhds_bot_mono' this fun k => ?_
  obtain ⟨⟨φ, p⟩, ψ, q⟩ := And.intro (exists_lp (mf k) (fin k)) (exists_lp (mg k) ((e k).trans_lt (fin k)))
  have e : ‖ψ‖ = ‖φ‖ := by simpa only [lintegral_norm_sq p, lintegral_norm_sq q, (ENNReal.pow_right_strictMono two_ne_zero).injective.eq_iff, enorm_eq_iff_norm_eq] using e k
  rw [lintegral_norm_sq p, lintegral_norm_sq (f := fun x => g k x - z * f k x) ((Lp.coeFn_sub ψ _).trans (q.sub ((Lp.coeFn_smul z φ).trans (p.const_smul z)))),
    ← mul_pow, ← enorm_smul]
  refine pow_le_pow_left' (enorm_le_iff_norm_le.2 ?_) 2
  rw [norm_smul, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 ne.symm))]
  simpa [e, norm_smul, ← one_sub_mul] using abs_norm_sub_norm_le ψ (z • φ)

theorem lintegral_indicator_sq (h : MeasurableSet T) (f : X → ℝ≥0∞) : ∫⁻ x, T.indicator f x ^ 2 ∂m = ∫⁻ x in T, f x ^ 2 ∂m := by
  classical simp [← lintegral_indicator h, Set.indicator_apply]

section
variable {Γ : Type} [Group Γ] [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m] {e : ℕ → X → ℂ}

theorem lintegral_cell {N P L : Subgroup Γ} (stab : ∀ p ∈ T, ∀ x : Γ, x • p ∈ T ↔ x ∈ P) (disj : ∀ x ∈ N, x ∈ P → x = 1)
    (factor : ∀ x ∈ L, ∃ j ∈ N ⊓ L, ∃ p ∈ P, j * p = x) {a} (ha : a ∈ P) (normal : ∀ j ∈ N, a * j * a⁻¹ ∈ N) (small : ∀ j ∈ N ⊓ L, a⁻¹ * j * a ∈ N ⊓ L)
    (meas : MeasurableSet ((L : Set Γ) • T)) {k} (index : (L.comap (MulAut.conj a).toMonoidHom).relIndex (N ⊓ L) = k) (ne : k ≠ 0) {f : X → ℝ≥0∞}
    (inv : ∀ j ∈ L, ∀ x, f (j • x) = f x) : ∫⁻ x in (L : Set Γ) • T, f x ∂m = k * ∫⁻ x in (L : Set Γ) • T, f (a⁻¹ • x) ∂m := by
  have mem {x} : x ∈ (L : Set Γ) • T ↔ ∃ j ∈ N ⊓ L, ∃ p ∈ T, j • p = x := ⟨fun ⟨x, h, p, q, e⟩ => by
    obtain ⟨j, hj, y, r, rfl⟩ := factor x h
    exact ⟨j, hj, _, (stab p q y).2 r, (mul_smul ..).symm.trans e⟩, fun ⟨j, h, e⟩ => ⟨j, h.2, e⟩⟩
  generalize (L : Set Γ) • T = Y at *
  let Q := ↥(N ⊓ L) ⧸ (L.comap (MulAut.conj a).toMonoidHom).subgroupOf (N ⊓ L)
  have : Fintype Q := Subgroup.fintypeOfIndexNeZero (index.trans_ne ne)
  have key (q : Q) (j : ↥(N ⊓ L)) {p} (hp : p ∈ T) : (a * q.out.1⁻¹) • j.1 • p ∈ Y ↔ q = j := by
    have n := normal _ (q.out⁻¹ * j).2.1
    refine mem.trans (.trans ⟨fun ⟨i, hi, r, hr, e⟩ => ?_, fun h => ⟨_, ⟨n, h⟩, _, (stab p hp a).2 ha, by simp [mul_smul]⟩⟩
      (QuotientGroup.eq.symm.trans (Eq.congr_left q.out_eq')))
    exact Set.mem_of_eq_of_mem (s := (L : Set Γ)) (inv_mul_eq_one.1 (disj _ (N.mul_mem (N.inv_mem hi.1) n) ((stab _ ((stab p hp a).2 ha) _).1
      (by simpa [eq_inv_smul_iff.2 e, mul_smul] using hr)))).symm hi.2
  have sub (q : Q) : ((a * q.out.1⁻¹) • ·) ⁻¹' Y ⊆ Y := fun x h => by
    obtain ⟨j, hj, p, hp, e⟩ := mem.1 h
    exact mem.2 ⟨_, mul_mem q.out.2 (small j hj), _, (stab p hp _).2 (inv_mem ha), by simp [mul_smul, e]⟩
  trans ∫⁻ x in ⋃ q : Q, ((a * q.out.1⁻¹) • ·) ⁻¹' Y, f x ∂m
  · rw [(Set.iUnion_subset sub).antisymm fun x h => by
      obtain ⟨j, hj, p, hp, rfl⟩ := mem.1 h
      exact Set.mem_iUnion.2 ⟨_, (key _ ⟨j, hj⟩ hp).2 rfl⟩]
  rw [lintegral_iUnion (fun _ => measurable_const_smul _ meas) fun q r ne => Set.disjoint_left.2 fun x h h' => by
    obtain ⟨j, hj, p, hp, rfl⟩ := mem.1 (sub q h)
    exact ne (((key q ⟨j, hj⟩ hp).1 h).trans ((key r ⟨j, hj⟩ hp).1 h').symm)]
  rw [tsum_fintype, Finset.sum_eq_card_nsmul fun q _ => .trans (by simp [mul_smul, inv _ (L.inv_mem q.out.2.2)])
    ((measurePreserving_smul (a * q.out.1⁻¹) m).setLIntegral_comp_preimage_emb (measurableEmbedding_const_smul _) (f <| a⁻¹ • ·) Y),
    nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, ← index]
  rfl

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

variable (Γ m T) in
def faint : Submodule ℂ (ℕ → X → ℂ) where
  carrier := {e | ∃ f, TendstoZeroL2 m f ∧ ∀ᶠ j : Γ in 𝓝 1, ∀ k, ∀ p ∈ T, ‖e k p‖ₑ ≤ f k (j • p)}
  zero_mem' := ⟨_, .zero, by simp⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, (b.and d).mono fun _ h k p m => (enorm_add_le _ _).trans (add_le_add (h.1 k p m) (h.2 k p m))⟩
  smul_mem' := fun c _ ⟨_, a, b⟩ => ⟨_, a.mul (enorm_ne_top (x := c)), b.mono fun _ h k p m => (enorm_mul _ _).trans_le (mul_le_mul_right (h k p m) _)⟩

theorem faint_smul (h : e ∈ faint m T Γ) {x : Γ} (mem : ∀ p ∈ T, x • p ∈ T) : (fun k p => e k (x • p)) ∈ faint m T Γ :=
  let ⟨_, a, b⟩ := h
  ⟨_, a.smul x, (((IsTopologicalGroup.continuous_conj x).tendsto' 1 1 (by simp)).eventually b).mono fun j h k p m => by simpa [mul_smul] using h k _ (mem p m)⟩

theorem faint_compact (h : e ∈ faint m T Γ) {Z : Set Γ} (c : IsCompact Z) : ∃ f, TendstoZeroL2 m f ∧ ∀ z ∈ Z, ∀ k, ∀ p ∈ T, ‖e k p‖ₑ ≤ f k (z • p) := by
  obtain ⟨f, a, b⟩ := h
  obtain ⟨s, sub⟩ := compact_covered_by_mul_left_translates c ⟨1, mem_interior_iff_mem_nhds.2 b⟩
  refine ⟨_, .sum (s := s) fun g _ => a.smul g, fun z hz k p hp => ?_⟩
  obtain ⟨g, hg, h⟩ := Set.mem_iUnion₂.1 (sub hz)
  exact (h k p hp).trans (mul_smul g z p ▸ Finset.single_le_sum_of_canonicallyOrdered (f := fun g : Γ => f k (g • z • p)) hg)

end

variable (σ : C'.Embedding C) (v : Place E)

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

def first : Subgroup (G.points K) := (G.group ((disc v).gauge (fun _ => 1) (by simp))).subgroupOf _

theorem isOpen_first : IsOpen (first G v : Set (G.points K)) := by
  rw [show (first G v : Set (G.points K)) = ⋂ (a) (b), (fun g => (g.1.1 - 1) a b) ⁻¹' Metric.closedBall 0 ‖(disc v).τ.1‖ from Set.ext fun g =>
    (and_iff_right (G.points_le_scheme g.2)).trans (.trans (forall₂_congr fun a b => KatoIdentity.mem_pow_iff.trans (by
      rw [Set.mem_preimage, mem_closedBall_zero_iff, Valued.toNormedField.norm_le_iff, disc_τ]; rfl)) Set.mem_iInter₂.symm)]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => (IsUltrametricDist.isOpen_closedBall _ (by simp)).preimage
    (((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).matrix_elem a b)

theorem first_le : first G v ≤ radical G v := fun _ => (G.group_mono (fun _ => (disc v).pow_anti (by dsimp only; omega)) ·)

variable {v} (ℓ : Tame v)

theorem conj_first (w) {j} (m : j ∈ first G v) : weyl G w * j * (weyl G w)⁻¹ ∈ radical G v := first_le G v (G.conj_lift_mem w (fun _ => le_rfl) m)

variable {G} in
theorem mem_gauge_of_U {ν φ ψ h h' u} (p : u ∈ G.U K ν) (q : u ∈ G.group ((disc v).gauge φ h)) (le : ∀ μ, 0 < μ ⬝ᵥ ν → ψ μ ≤ φ μ) :
    u ∈ G.group ((disc v).gauge ψ h') := G.U_inf_le ν (fun α p _ m => (G.x_mem_group α).2 ((disc v).pow_anti (le _ p) m)) ⟨p, q⟩

theorem index_first {ν} (d : C.IsDominant ν) :
    (((first G v).comap (MulAut.conj (step G ℓ ν)).toMonoidHom).relIndex (rad K G (-ν) ⊓ first G v) : ℂ) = scale ℓ ν ^ 2 := by
  let A := G.group ((disc v).gauge (fun μ => 1 + ℓ.d * (μ ⬝ᵥ -ν)) fun _ _ => by rw [add_dotProduct]; linarith)
  let B := G.group ((disc v).gauge (fun _ => 1) (by simp))
  let H := G.U K (-ν) ⊓ G.P K (-ν) ⊓ G.hyper (disc v)
  rw [show (first G v).comap _ = A.subgroupOf _ from Subgroup.ext fun g => .trans (by rw [step_neg, inv_inv]; rfl) (step_conj_iff G (-ν) ℓ (φ := fun _ => 1)),
    show rad K G (-ν) ⊓ first G v = (B ⊓ H).subgroupOf _ from Subgroup.ext fun g =>
      ⟨fun h => ⟨h.2, ⟨h.1, rad_le G _ h.1⟩, G.I_le_hyper _ (G.proUnipotentIwahori_le _ (first_le G v h.2))⟩, fun h => ⟨h.2.1.1, h.1⟩⟩,
    Subgroup.relIndex_subgroupOf (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (G.U_le_points _))))]
  have e := Subgroup.relIndex_inf_mul_relIndex A B H
  rw [show (A ⊓ B).relIndex H = A.relIndex H from congrArg Subgroup.index (Subgroup.ext fun u => and_iff_left_of_imp fun m =>
    mem_gauge_of_U u.2.1.1 m fun μ p => le_add_of_nonneg_right (by positivity)), relIndex_gauge, relIndex_gauge] at e
  have ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := mod_cast Spectrum.absNorm_ne_zero v
  replace e := congrArg ((↑) : ℕ → ℂ) e
  simp only [card_residues, Nat.cast_mul, Nat.cast_pow] at e
  refine mul_right_cancel₀ (pow_ne_zero _ ne) (e.trans ?_)
  simp only [scale, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ ne]
  rw [mul_assoc, mul_comm (∑ i, ν i), Nat.cast_ofNat, ← sum_pos_dot (C := C), Finset.mul_sum]
  simp only [Nat.cast_sum, Finset.sum_filter]
  nth_rw 2 [← Equiv.sum_comp (Equiv.neg C.Root)]
  rw [← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
  have p (h : α.Pos) := d.nonneg h.mem_cone
  have q (h : (-α).Pos) := d.nonneg h.mem_cone
  have r := mul_nonpos_of_nonneg_of_nonpos (b := α.wt ⬝ᵥ ν) ℓ.d.cast_nonneg
  have s := mul_eq_zero_of_right (b := α.wt ⬝ᵥ ν) (ℓ.d : ℤ)
  simp only [Equiv.neg_apply, Root.neg_pos, Root.neg_wt, neg_dotProduct, dotProduct_neg, mul_neg] at q ⊢
  by_cases h : α.Pos <;> simp only [h, not_true, not_false_iff, ite_true, ite_false, true_imp_iff] at p q ⊢ <;> split_ifs <;> omega

variable {G σ ℓ} {χ : ι → ℂˣ} [MulAction (G.points (v.adicCompletion E)) X] [MeasurableConstSMul (G.points (v.adicCompletion E)) X]
  [SMulInvariantMeasure (G.points (v.adicCompletion E)) X m] (stab : ∀ p ∈ T, ∀ x, x • p ∈ T ↔ x ∈ par (v.adicCompletion E) G (face σ))
  (meas : MeasurableSet (SetLike.coe (first G v) • T)) {Φ : ℕ → X → ℂ} (mΦ : ∀ k, Measurable (Φ k)) (fin : ∀ k, ∫⁻ x, ‖Φ k x‖ₑ ^ 2 ∂m < ⊤)

include meas mΦ in
omit [MeasurableConstSMul (G.points (v.adicCompletion E)) X] [SMulInvariantMeasure (G.points (v.adicCompletion E)) X m] in
theorem faint_of_first (level : ∀ j ∈ first G v, ∀ k x, Φ k (j • x) = Φ k x)
    (t : Tendsto (fun k => ∫⁻ x in SetLike.coe (first G v) • T, ‖Φ k x‖ₑ ^ 2 ∂m) atTop (𝓝 0)) : Φ ∈ faint m T (G.points K) :=
  ⟨_, ⟨_, le_rfl, fun k => (mΦ k).enorm.indicator meas, by simpa only [lintegral_indicator_sq meas]⟩, ((isOpen_first G v).eventually_mem (one_mem _)).mono
    fun j h k p q => by rw [Set.indicator_of_mem (Set.smul_mem_smul h q), level j h]⟩

include stab meas mΦ fin

theorem norm_eq_one (level : ∀ j ∈ first G v, ∀ k x, Φ k (j • x) = Φ k x) (no : Φ ∉ faint m T (G.points K)) {z}
    (h : (fun k p => Φ k ((step G ℓ (face σ))⁻¹ • p) - z / scale ℓ (face σ) * Φ k p) ∈ faint m T (G.points K)) : ‖z‖ = 1 := by
  have factor (x) (m : x ∈ first G v) : ∃ j ∈ rad K G (-face σ) ⊓ first G v, ∃ p ∈ par K G (face σ), j * p = x := by
    obtain ⟨j, p, b, q, e⟩ := factor_face G σ ((disc v).small one_pos) m
    exact ⟨⟨j, G.U_le_points _ p.1⟩, p, ⟨b, G.scheme_eq_points.le q.1⟩, q, Subtype.ext e⟩
  have normal (ν j) (m : j ∈ rad K G (-face σ)) : step G ℓ ν * j * (step G ℓ ν)⁻¹ ∈ rad K G (-face σ) := G.conj_mem_U _ (G.torus_mem_P _ _) m
  have small (j) (m : j ∈ rad K G (-face σ) ⊓ first G v) : (step G ℓ (face σ))⁻¹ * j * step G ℓ (face σ) ∈ rad K G (-face σ) ⊓ first G v :=
    ⟨by simpa [step_neg] using normal (-face σ) j m.1, (step_conj_iff G _ ℓ).2 (mem_gauge_of_U m.1 m.2 fun μ p => by rw [dotProduct_neg] at p; nlinarith)⟩
  refine by_contra fun ne => no (faint_of_first meas mΦ level (tendsto_of_norm_ne (g := fun k p => scale ℓ (face σ) * Φ k ((step G ℓ (face σ))⁻¹ • p)) mΦ
    (fun k => ((mΦ k).comp (measurable_const_smul _)).const_mul _) (fun k => (setLIntegral_le_lintegral _ _).trans_lt (fin k)) (fun k => ?_) ?_ ne))
  · have e := index_first G ℓ (face_dominant σ)
    rw [lintegral_cell stab (fun x p q => Subtype.ext (G.eq_one_of_mem _ p q)) factor (step_mem G _ ℓ (face σ)) (normal _) small meas rfl
      (Nat.cast_ne_zero.1 (e.trans_ne (pow_ne_zero _ (scale_ne ℓ _)))) (f := (‖Φ k ·‖ₑ ^ 2)) (by simp +contextual [level]), ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun x => ?_
    rw [enorm_mul, mul_pow, ← enorm_pow, ← e]; simp [← ofReal_norm, step]
  obtain ⟨f, a, le⟩ := faint_compact (Submodule.smul_mem _ (scale ℓ (face σ)) h) (G.isCompact_integral v)
  simp only [← lintegral_indicator_sq meas]
  refine (a.mono fun k => Set.indicator_le ?_).tendsto
  rintro _ ⟨x, hx, p, hp, rfl⟩
  obtain ⟨j, hj, b, hb, rfl⟩ := factor x hx
  simp only [mul_smul]
  refine le_of_eq_of_le (congrArg _ ?_) (le j (KatoIdentity.iwahori_le_integral G ℓ (KatoIdentity.radical_le G ℓ (first_le G v hj.2))) k _ ((stab p hp b).2 hb))
  have := level _ (small j hj).2 k ((step G ℓ (face σ))⁻¹ • b • p)
  simp only [mul_smul, smul_inv_smul] at this
  simp [this, level j hj.2, field, scale_ne]

theorem exists_extreme (cover : ∀ y : X, ∃ x : G.points K, ∃ p ∈ T, x • p = y) (level : ∀ j ∈ iwahori G ℓ, ∀ k x, Φ k (j • x) = Φ k x)
    (inv : ∀ u ∈ rad K G (face σ), ∀ p ∈ T, ∀ (x : G.points K) k, Φ k (x • u • p) = Φ k (x • p)) (no : ¬TendstoZeroL2 m (‖Φ · ·‖ₑ))
    (eigen : ∀ μ, Contracts C μ → TendstoZeroL2 m fun k x =>
      ‖∑ y ∈ orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ), Φ k (y.out⁻¹ • x) - scale ℓ μ * char μ χ * Φ k x‖ₑ) :
    ∃ w, (∀ j, (w • C.simple (σ j)).Pos) ∧ ‖(char (w.co (face σ)) χ).1‖ = 1 ∧
      ¬Tendsto (fun k => ∫⁻ x in SetLike.coe (first G v) • T, ‖Φ k ((weyl G w : G.points K) • x)‖ₑ ^ 2 ∂m) atTop (𝓝 0) ∧
      ∀ ν, (∀ j, 0 ≤ C.A (σ j) ⬝ᵥ ν) → (KatoIdentity.mean (kept G w v) (↑(step G ℓ ν * (weyl G w : G.points K)⁻¹) : _ ⧸ iwahori G ℓ) (fun y k p => Φ k (y.out⁻¹ • p)) -
        (char (w.co ν) χ / scale ℓ ν) • fun k p => Φ k ((weyl G w : G.points K) • p)) ∈ faint m T (G.points K) := by
  set N := faint m T (G.points K)
  have out (x : G.points K) (k p) : Φ k ((x : _ ⧸ iwahori G ℓ).out⁻¹ • p) = Φ k (x⁻¹ • p) := by
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul (iwahori G ℓ) x
    simp [e, mul_smul, level]
  have move (x : G.points K) (y : _ ⧸ iwahori G ℓ) (k p) : Φ k ((x • y).out⁻¹ • p) = Φ k (y.out⁻¹ • x⁻¹ • p) := by
    rw [← MulAction.Quotient.mk_smul_out, out]; simp [mul_smul]
  let F (y : _ ⧸ iwahori G ℓ) := N.mkQ fun k p => Φ k (y.out⁻¹ • p)
  have zero {f} : N.mkQ f = 0 ↔ f ∈ N := Submodule.Quotient.mk_eq_zero N
  have eq {f g} : N.mkQ f = N.mkQ g ↔ f - g ∈ N := Submodule.Quotient.eq N
  refine (geometric (σ := σ) (χ := χ) (F := F) (fun p h y e => zero.2 ?_) (fun μ d x => ?_) (fun u h y => eq.2 ⟨_, .zero, .of_forall fun _ k p q => ?_⟩) ?_).imp
    fun w ⟨pos, ne, centre, h⟩ => ?_
  · simpa only [move] using faint_smul (zero.1 e) fun x q => (stab x q _).2 (inv_mem h)
  · rw [← map_sum, ← map_smul, eq]
    refine ⟨_, (eigen μ d).smul x⁻¹, ?_⟩
    filter_upwards [(IsTopologicalGroup.continuous_conj x⁻¹).tendsto' 1 1 (by simp) ((KatoIdentity.isOpen_iwahori G ℓ).mem_nhds (one_mem _))] with j h k p _
    have := KatoIdentity.mean_smul (L := iwahori G ℓ) (p := (step G ℓ μ : _ ⧸ iwahori G ℓ)) (F := fun y => Φ k (y.out⁻¹ • x⁻¹ • j • p)) h
    simp only [KatoIdentity.mean_apply, smul_right_inj (inv_ne_zero KatoIdentity.card_orb_ne), move] at this
    have l := level _ h k (x⁻¹ • p)
    simp only [mul_smul, inv_smul_smul] at l
    simp only [← this, l, move]; simp [mul_smul, out, mul_assoc]
  · simp [move, inv _ (inv_mem h) p q]
  · contrapose! no
    choose f a le using fun w => faint_compact (zero.1 (no w)) ((G.isCompact_integral v).image (continuous_mul_const (weyl G w)))
    refine (TendstoZeroL2.sum (s := .univ) fun w _ => a w).mono fun k y => ?_
    obtain ⟨x, p, hp, rfl⟩ := cover y
    obtain ⟨w, u, hu, b, hb, rfl⟩ := exists_cell G v x
    replace hu := KatoIdentity.radical_le G ℓ hu
    refine le_trans ?_ (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ w))
    simpa only [out, inv_inv, mul_smul, level u hu] using le w _ ⟨u, KatoIdentity.iwahori_le_integral G ℓ hu, rfl⟩ k _ ((stab p hp b).2 (borel_le_face G σ hb))
  simp only [F, ← KatoIdentity.map_mean, ← map_smul, eq, Ne, zero, out, inv_inv] at ne centre h
  have m' (k) := (mΦ k).fun_comp (measurable_const_smul (weyl G w : G.points K))
  have level' (j) (h : j ∈ first G v) (k x) : Φ k ((weyl G w : G.points K) • j • x) = Φ k ((weyl G w : G.points K) • x) := by
    simpa [mul_smul] using level _ (KatoIdentity.radical_le G ℓ (conj_first G w h)) k ((weyl G w : G.points K) • x)
  refine ⟨pos, norm_eq_one (ℓ := ℓ) stab meas m' (fun k => ?_) level' ne (by simpa [mul_smul] using! centre), mt (faint_of_first meas m' level') ne, h⟩
  exact ((measurePreserving_smul _ m).lintegral_comp ((mΦ k).enorm.pow_const 2)).trans_lt (fin k)

end ArthurParameters.Change.Cusp
