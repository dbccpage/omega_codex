import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.Parabolic
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Shift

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
variable {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] (ν ν' : ι → ℤ) (w : C.Weyl) (v : Place E)

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

def meet (F F' : Gauge ι R) : Gauge ι R := ⟨fun μ => F μ ⊓ F' μ, fun p q => ⟨F.mul p.1 q.1, F'.mul p.2 q.2⟩⟩

theorem group_meet (F F' : Gauge ι R) : G.group F ⊓ G.group F' = G.group (meet F F') :=
  Subgroup.ext fun _ => ⟨fun h => ⟨h.1.1, fun a b => ⟨h.1.2 a b, h.2.2 a b⟩⟩, fun h => ⟨⟨h.1, fun a b => (h.2 a b).1⟩, h.1, fun a b => (h.2 a b).2⟩⟩

theorem relIndex_finite [Finite R] (F F' : Gauge ι R) :
    (G.group F).relIndex (G.U R ν ⊓ G.group F') = ∏ α : C.Root with 0 < α.wt ⬝ᵥ ν, (F α.wt).relIndex (F' α.wt) := by
  have q := Subgroup.relIndex_mul_relIndex ⊥ (G.U R ν ⊓ G.group F' ⊓ G.group F) _ bot_le inf_le_left
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.inf_relIndex_left] at q
  refine mul_left_cancel₀ Nat.card_pos.ne' (q.trans ?_)
  rw [inf_assoc, group_meet, card_U_inf, card_U_inf, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  have q := AddSubgroup.relIndex_mul_relIndex ⊥ (F' α.wt ⊓ F α.wt) _ bot_le inf_le_left
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left, AddSubgroup.inf_relIndex_left] at q
  exact q.symm

variable {ν ν'} in
theorem triple_le {F : Gauge ι R} {H} (h : ∀ α : C.Root, 0 < α.wt ⬝ᵥ ν → 0 ≤ α.wt ⬝ᵥ ν' → ∀ c ∈ F α.wt, G.x α c ∈ H) : G.U R ν ⊓ G.P R ν' ⊓ G.group F ≤ H := by
  rw [inf_assoc, P, group_meet]
  refine G.U_inf_le _ fun α p c m => ?_
  by_cases q : 0 ≤ α.wt ⬝ᵥ ν'
  exacts [h α p q c m.2, by simp [show c = 0 from m.1 q]]

theorem relIndex_gauge (D : Disc Δ L) [Finite (Δ ⧸ Ideal.span {D.t})] (φ h) : (G.group (D.gauge φ h)).relIndex (G.U L ν ⊓ G.P L ν' ⊓ G.hyper D) =
    Nat.card (Δ ⧸ Ideal.span {D.t}) ^ ∑ α : C.Root with 0 < α.wt ⬝ᵥ ν ∧ 0 ≤ α.wt ⬝ᵥ ν', (φ α.wt).toNat := by
  obtain ⟨k, l⟩ := Finite.exists_le (Sum.elim (fun α : C.Root => (φ α.wt).toNat) fun p : n × n => (φ (G.wt p.1 - G.wt p.2)).toNat)
  let π := Ideal.Quotient.mk (.span {D.t ^ k})
  let F : Gauge ι (Δ ⧸ Ideal.span {D.t ^ k}) := ⟨fun μ => (Ideal.span {π D.t ^ (φ μ).toNat}).toAddSubgroup, fun {μ μ'} _ _ p q =>
    Ideal.mem_span_singleton.2 (.trans (by rw [← pow_add]; have := h μ μ'; exact pow_dvd_pow _ (by omega))
      (mul_dvd_mul (Ideal.mem_span_singleton.1 p) (Ideal.mem_span_singleton.1 q)))⟩
  have mem {μ} (l : (φ μ).toNat ≤ k) (c) : π c ∈ F μ ↔ c ∈ Ideal.span {D.t ^ (φ μ).toNat} := by
    rw [← Ideal.mem_quotient_iff_mem (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow D.t l)), Ideal.map_span]; simp [F, π]
  have e₁ : G.U L ν ⊓ G.P L ν' ⊓ G.hyper D = (G.U Δ ν ⊓ G.P Δ ν').map (GeneralLinearGroup.map (algebraMap Δ L)) := by
    refine le_antisymm (triple_le G fun α p q c m => ?_)
      (Subgroup.map_le_iff_le_comap.2 fun u m => ⟨⟨G.map_mem_U _ _ m.1, G.map_mem_P _ _ m.2⟩, (G.hyper_eq D).ge ⟨u, m.1.1, rfl⟩⟩)
    obtain ⟨c, rfl⟩ := D.mem_pow.1 m
    exact ⟨_, ⟨G.x_mem_U α _ p c, G.x_mem_P α _ q c⟩, by simp [map_x]⟩
  have e₂ : G.U _ ν ⊓ G.P _ ν' = (G.U Δ ν ⊓ G.P Δ ν').map (GeneralLinearGroup.map π) :=
    le_antisymm ((le_inf le_rfl inf_le_left).trans <| triple_le G fun α p q => Ideal.Quotient.mk_surjective.forall.2 fun c _ =>
      ⟨_, ⟨G.x_mem_U α _ p c, G.x_mem_P α _ q c⟩, G.map_x _ _ _⟩) (Subgroup.map_le_iff_le_comap.2 fun _ m => ⟨G.map_mem_U _ _ m.1, G.map_mem_P _ _ m.2⟩)
  refine .trans (b := (G.group F).relIndex (G.U _ ν ⊓ G.P _ ν')) ?_ ((relIndex_finite G ν F _).trans ?_)
  · have key {S : Type} [CommRing S] (f : Δ →+* S) (F : Gauge ι S) {u} (m : u ∈ G.scheme Δ) :
        GeneralLinearGroup.map f u ∈ G.group F ↔ ∀ a b, f ((u.1 - 1) a b) ∈ F (G.wt a - G.wt b) :=
      (and_iff_right (G.map_mem_scheme f m)).trans (by simp [Fits, one_apply])
    rw [e₁, e₂, ← Subgroup.relIndex_comap, ← Subgroup.relIndex_comap]
    refine congrArg Subgroup.index (Subgroup.ext fun u => (key _ _ u.2.1.1).trans (.trans (forall₂_congr fun a b => ?_) (key _ _ u.2.1.1).symm))
    rw [mem (l (.inr (a, b))), Ideal.mem_span_singleton, ← D.map_mem_iff]
    refine ⟨fun m => ?_, (D.pow_anti (Int.self_le_toNat _) ·)⟩
    obtain p | p := le_total 0 (φ (G.wt a - G.wt b))
    exacts [D.pow_anti (Int.toNat_of_nonneg p).le m, D.pow_anti (by rw [Int.toNat_of_nonpos p]; rfl) (D.map_mem _)]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.filter_filter, eq_comm, Finset.prod_filter]
  refine Finset.prod_congr rfl fun α _ => ?_
  split_ifs with q
  · rw [show (Gauge.only _ _).toFun α.wt = ⊤ from eq_top_iff.2 fun _ _ no => (no q).elim, AddSubgroup.relIndex_top_right, ← D.card_quotient,
      ← AddSubgroup.index_comap_of_surjective _ (f := π.toAddMonoidHom) Ideal.Quotient.mk_surjective]
    exact congrArg AddSubgroup.index (AddSubgroup.ext (mem (l (.inl α)))).symm
  exact (AddSubgroup.relIndex_eq_one.2 fun c m => (show c = 0 from m q) ▸ zero_mem _).symm

theorem sum_pos_dot : ∑ α : C.Root with α.Pos, α.wt ⬝ᵥ ν = 2 * ∑ i, ν i := by rw [← sum_dotProduct, C.sum_pos_roots, Finset.mul_sum]; rfl

theorem sum_both : ∑ α : C.Root with (w • α).Pos ∧ α.Pos, α.wt ⬝ᵥ ν = ∑ i, w.co ν i + ∑ i, ν i := by
  rw [← mul_right_inj' two_ne_zero, mul_add, ← sum_pos_dot (C := C), ← sum_pos_dot (C := C), two_mul]
  simp only [Finset.sum_filter]
  nth_rw 3 [← Equiv.sum_comp ((Equiv.neg C.Root).trans (MulAction.toPerm w))]
  nth_rw 1 [← Equiv.sum_comp (Equiv.neg C.Root)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by by_cases α.Pos <;> by_cases (w • α).Pos <;> simp [*]

def len : ℕ := (⟨0, w⟩ : C.AffWeyl).length

theorem len_mul (j) : len (w * C.s j) = (⟨0, w⟩ * Node.refl (.inl j) : C.AffWeyl).length := congrArg AffWeyl.length (by ext1 <;> simp [Node.aff])
theorem len_le (j) : len (w * C.s j) ≤ len w + 1 := by grw [len_mul, AffWeyl.length_mul_le]; simp [len]
theorem len_up {j} (p : (w • C.simple j).Pos) : len (w * C.s j) = len w + 1 := (len_mul w j).trans (AffWeyl.length_up (.inr ⟨by simp [Node.aff], p⟩))

theorem lift_mul_N (j) {b} (m : b ∈ G.P K C.reg) : ∃ w', ∃ u ∈ G.ProUnipotentIwahori (disc v), ∃ b' ∈ G.P K C.reg, G.lift w * b * G.N j = u * G.lift w' * b' ∧
    (w' = w ∨ w' = w * C.s j ∧ ((w • C.simple j).Pos → u ∈ G.U K C.reg)) := by
  obtain ⟨c, b', m', e⟩ : ∃ c, ∃ b' ∈ G.P K C.reg, b * G.N j = G.x (C.simple j) c * G.N j * b' := by
    obtain ⟨u, hu, z, rfl⟩ := (G.mem_P _ C.isRegular_reg).1 m
    obtain ⟨c, u', h, e⟩ := G.peels.mul_N ⟨G.U_le_points _ hu, hu⟩ j
    exact ⟨c, _, mul_mem (G.U_le_P _ h.2) (G.torus_mem_P _ _), by rw [mul_assoc, (G.moves_N j).torus_mul, ← mul_assoc, e, mul_assoc]⟩
  rw [mul_assoc, e]
  by_cases h : c ∈ (disc v).pow (if (w • C.simple j).Pos then 0 else 1)
  · obtain ⟨⟨ε, p⟩, z, q⟩ := And.intro (G.lift_mul_x (R := K) (C.simple j) w) (G.lift_mul_N (R := K) w j)
    refine ⟨_, G.x (w • C.simple j) (ε.1 * c), (KatoIdentity.root_mem G).2 (zsmul_eq_mul c ε ▸ zsmul_mem h _), _, mul_mem (G.torus_mem_P _ z) m', ?_,
      .inr ⟨rfl, (G.x_mem_U _ _ · _)⟩⟩
    rw [← mul_assoc, ← mul_assoc, p, mul_assoc _ _ (G.N j), q]; group
  have ne : c ≠ 0 := fun e => h (e ▸ zero_mem _)
  obtain ⟨ε, p⟩ := G.lift_mul_x (R := K) (-C.simple j) w
  have q := congr(G.sl (C.simple j) $(SL2.gauss (m := SL2.upper c * SL2.weyl) (-.mk0 c ne) (by simp)))
  simp only [map_mul, sl_upper, sl_weyl, sl_lower, sl_diag, cochar_eq] at q
  refine ⟨w, G.x (w • -C.simple j) (ε.1 * c⁻¹), (KatoIdentity.root_mem G).2 (zsmul_eq_mul c⁻¹ ε ▸ zsmul_mem ?_ _), (G.x (-C.simple j) c⁻¹)⁻¹ * (G.x (C.simple j) c * G.N j) * b',
    mul_mem ?_ m', by rw [← p]; group, .inl rfl⟩
  · have o : Valued.v c ≠ 0 := by simpa
    rw [KatoIdentity.mem_pow_iff, ← WithZero.exp_log o, WithZero.exp_le_exp] at h
    rw [KatoIdentity.mem_pow_iff, map_inv₀, ← WithZero.exp_log o, ← WithZero.exp_neg, WithZero.exp_le_exp]
    simp only [Root.smul_neg, Root.neg_pos]; grind
  rw [q]
  simpa [mul_assoc] using mul_mem (G.torus_mem_P _ _) (G.x_mem_P _ _ (simple_pos j).le _)

theorem exists_reduction {g} (m : g ∈ G.U K C.reg) : ∃ w', ∃ u ∈ G.ProUnipotentIwahori (disc v), ∃ b ∈ G.P K C.reg, g * G.lift w = u * G.lift w' * b ∧
    (len w' < len w ∨ w' = w ∧ u ∈ G.U K C.reg) := by
  induction w using Weyl.pos_induction with
  | one =>
    obtain ⟨z, e⟩ := G.lift_one (R := K)
    have t := G.torus_mem_P C.reg z
    exact ⟨1, 1, one_mem _, _, mul_mem (inv_mem t) (mul_mem (G.U_le_P _ m) t), by simp [e]⟩
  | step w j pos ih =>
    obtain ⟨w₁, u₁, p, b₁, q, e, h⟩ := ih
    obtain ⟨w₂, u₂, p', b₂, q', e', h'⟩ := lift_mul_N G w₁ v j q
    obtain ⟨z, f⟩ := G.lift_mul_N (R := K) w j
    refine ⟨w₂, _, mul_mem p p', _, mul_mem q' (inv_mem (G.torus_mem_P _ z)), ?_, ?_⟩
    · rw [← mul_inv_eq_of_eq_mul f, ← mul_assoc, ← mul_assoc, e]; simpa only [mul_assoc] using congr(u₁ * $e' * (G.torus z)⁻¹)
    have := len_le w₁ j
    rw [len_up w pos]
    obtain ⟨lt | ⟨rfl, a⟩, rfl | ⟨rfl, b⟩⟩ := And.intro h h'
    exacts [.inl (by omega), .inl (by omega), .inl (by omega), .inr ⟨rfl, mul_mem a (b pos)⟩]

theorem exists_cell (g : G.points K) : ∃ w, ∃ u ∈ radical G v, ∃ b ∈ par K G C.reg, u * weyl G w * b = g := by
  obtain ⟨u, hu, w, z, u', hu', e⟩ := G.bruhat C.isRegular_reg C.isRegular_reg g.2
  obtain ⟨w, k, p, b, q, f, -⟩ := exists_reduction G w v hu
  have m := mul_mem q (mul_mem (G.torus_mem_P _ z) (G.U_le_P _ hu'))
  exact ⟨w, ⟨k, G.scheme_eq_points.le p.1⟩, p, ⟨_, G.scheme_eq_points.le m.1⟩, m, Subtype.ext (by simp [e, f, mul_assoc, coe_weyl])⟩

variable {ν} in
theorem factor_face (σ : C'.Embedding C) {F : Gauge ι R} (small : ∀ c ∈ F 0, ∃ d ∈ F.order 0, (1 + c) * d = 1) {g} (m : g ∈ G.group F) :
    ∃ u ∈ G.U R (-face σ) ⊓ G.group F, ∃ p ∈ G.P R (face σ), u * p = g := by
  obtain ⟨u, hu, z, -, u', hu', rfl⟩ := G.factor C.isRegular_reg small m
  obtain ⟨u, p, b, q, rfl⟩ := exists_mul_of_conj (N := G.U R (-face σ) ⊓ G.group F) (H := G.P R (face σ) ⊓ G.P R (-face σ) ⊓ G.group F)
    (fun g p u q => ⟨G.conj_mem_U _ p.1.2 q.1, (G.group F).mul_mem (mul_mem p.2 q.2) ((G.group F).inv_mem p.2)⟩) (G.U_inf_le _ (fun α neg c m => by
      have := (face_dominant σ).nonneg (Root.Pos.mem_cone (α := -α) (by simpa [Root.Pos] using neg))
      rw [Root.neg_wt, neg_dotProduct] at this
      obtain e | lt := this.eq_or_lt
      · exact Subgroup.mem_sup_right ⟨⟨G.x_mem_P _ _ (by omega) c, G.x_mem_P _ _ (by rwa [dotProduct_neg]) c⟩, (G.x_mem_group α).2 m⟩
      · exact Subgroup.mem_sup_left ⟨G.x_mem_U _ _ (by rwa [dotProduct_neg]) c, (G.x_mem_group α).2 m⟩) hu)
  exact ⟨u, p, _, mul_mem ((G.P R _).mul_mem q.1.1 (G.torus_mem_P _ z)) (U_le_face G σ hu'.1), by group⟩

variable {v}

variable {G ν} in
theorem mem_unip {u} : u ∈ KatoIdentity.unip G v ν ↔ u.1 ∈ G.U K ν ∧ u.1 ∈ G.ProUnipotentIwahori (disc v) := .rfl

variable {G ν} in
theorem conj_rad {p u} (hp : p ∈ par R G ν) (hu : u ∈ rad R G ν) : p * u * p⁻¹ ∈ rad R G ν := G.conj_mem_U ν (p := p.1) (u := u.1) hp hu

theorem step_mem (ℓ : Tame v) (μ) : KatoIdentity.step G ℓ μ ∈ par K G ν := toral_mem _ _ _
theorem unip_le_rad : KatoIdentity.unip G v ν ≤ rad K G ν := fun _ m => Subgroup.mem_subgroupOf.2 (mem_unip.1 m).1
theorem par_le_face (σ : C'.Embedding C) : par R G C.reg ≤ par R G (face σ) := Subgroup.comap_mono (borel_le_face G σ)

theorem step_conj_iff (ℓ : Tame v) {φ h} {g : G.points K} : ((KatoIdentity.step G ℓ ν)⁻¹ * g * KatoIdentity.step G ℓ ν).1 ∈ G.group ((disc v).gauge φ h) ↔
    g.1 ∈ G.group ((disc v).gauge (fun μ => φ μ + ℓ.d * (μ ⬝ᵥ ν)) fun μ μ' => by rw [add_dotProduct]; linarith [h μ μ']) := by
  refine and_congr (iff_of_true (G.points_le_scheme (Subtype.prop _)) (G.points_le_scheme g.2)) (forall₂_congr fun a b => ?_)
  have : (((KatoIdentity.step G ℓ ν)⁻¹ * g * KatoIdentity.step G ℓ ν).1.1 - 1) a b = (g.1.1 - 1) a b / (ℓ.ϖ ^ ((G.wt a - G.wt b) ⬝ᵥ ν)).1 := by
    refine congr($(conj_sub_one (G.torus (ℓ.ϖ ^ ν ·))⁻¹ g.1) a b).trans ?_
    rw [inv_inv, ← map_inv, coe_torus, coe_torus, mul_diagonal, diagonal_mul]
    simp [zpow_sub₀, field]
  refine KatoIdentity.mem_pow_iff.trans (.trans ?_ KatoIdentity.mem_pow_iff.symm)
  rw [this, map_div₀, KatoIdentity.val_zpow, div_le_iff₀ WithZero.exp_pos, ← WithZero.exp_add, neg_add]

end ArthurParameters.Change.Cusp
