import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.CellClosures
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ApproximateEigenvectors
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LocalParabolic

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
open KatoIdentity (orb step unip mean Finitary)
variable (σ : C'.Embedding C) (w : C.Weyl) (v : Place E)

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

theorem card_residues : Nat.card (_ ⧸ Ideal.span {(disc v).t}) = v.asIdeal.absNorm := Spectrum.Induce.card_residues v

instance : Finite (_ ⧸ Ideal.span {(disc v).t}) := Nat.finite_of_card_ne_zero (card_residues v ▸ Spectrum.absNorm_ne_zero v)

def kept : Subgroup (G.points K) := (G.U K (w⁻¹.co C.reg) ⊓ G.P K C.reg ⊓ G.hyper (disc v)).subgroupOf _

theorem pos_iff_le {α : C.Root} : 0 ≤ α.wt ⬝ᵥ C.reg ↔ α.Pos := (C.isRegular_reg α).symm.le_iff_lt

variable {G w v}

theorem kept_le {H} (h : ∀ α : C.Root, α.Pos → ∀ c ∈ (disc v).pow 0, (∀ d ∈ (disc v).pow 0, KatoIdentity.root G α d ∈ kept G w v) → KatoIdentity.root G α c ∈ H) : kept G w v ≤ H :=
  fun _ m => (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 <| triple_le G (fun α p q c m =>
    Subgroup.mem_map_of_mem (Subgroup.subtype _) (h α (pos_iff_le.1 q) c m fun d m => ⟨⟨G.x_mem_U α _ p d, G.x_mem_P α _ q d⟩, (G.x_mem_group α).2 m⟩)) m

theorem kept_le_unip : kept G w v ≤ unip G v C.reg := kept_le fun α p c m _ => ⟨G.x_mem_U α _ p c, (KatoIdentity.root_mem G).2 (by simpa [p])⟩

theorem kept_le_par : kept G w v ≤ par K G (face σ) := kept_le_unip.trans ((unip_le_rad G _).trans ((rad_le G _).trans (par_le_face G σ)))

theorem mem_kept {u} : u ∈ kept G w v ↔ u ∈ par K G C.reg ∧ weyl G w * u * (weyl G w)⁻¹ ∈ unip G v C.reg := by
  simp only [kept, unip, par, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, coe_weyl, ← KatoIdentity.U_inf_hyper, Subgroup.mem_inf]
  have h := G.lift_mem_hyper (disc v) w
  rw [mul_mem_cancel_right (inv_mem h), mul_mem_cancel_left h, and_assoc, and_left_comm]
  refine and_congr_right' (and_congr_left' ⟨fun m => by simpa using G.conj_lift_mem_U _ w m, fun m => ?_⟩)
  obtain ⟨z, e⟩ := G.lift_inv (R := K) w
  convert G.conj_lift_mem_U _ w⁻¹ (G.conj_mem_U _ (G.torus_mem_P _ z) m) using 1
  rw [← mul_inv_eq_of_eq_mul e]; group

variable (G w) (ℓ : Tame v) {μ ν : ι → ℤ}

local notation "𝓑" => G.points K ⧸ iwahori G ℓ

instance : Finitary 𝓑 (kept G w v) := KatoIdentity.finitary_of_compact _ _ (G.isCompact_integral v)
  (fun _ m => KatoIdentity.iwahori_le_integral G ℓ (KatoIdentity.radical_le G ℓ (kept_le_unip m).2)) (KatoIdentity.isOpen_iwahori G ℓ)

theorem step_neg (μ) : step G ℓ (-μ) = (step G ℓ μ)⁻¹ := .trans (by simp [step, Pi.inv_def]) (map_inv (toral G) _)

theorem step_co (μ) : step G ℓ (w.co μ) = weyl G w * step G ℓ μ * (weyl G w)⁻¹ :=
  eq_mul_inv_of_mul_eq (Subtype.ext (by simpa only [cochar_eq] using! (G.lift_mul_cochar w μ ℓ.ϖ).symm))

theorem card_kept (d : C.IsDominant (w.co μ)) : ((orb (kept G w v) (↑(step G ℓ μ * (weyl G w : G.points K)⁻¹) : 𝓑)).card : ℂ) = scale ℓ (w.co μ) * scale ℓ μ := by
  rw [orb, ← Set.ncard_eq_toFinset_card _ _, ← MulAction.index_stabilizer, show MulAction.stabilizer _ _ =
    ((G.group ((disc v).gauge (fun β => 0 + ℓ.d * (β ⬝ᵥ μ)) (by simp [mul_add]))).subgroupOf (G.points K)).subgroupOf (kept G w v) from Subgroup.ext fun u => ?_]
  · rw [← Subgroup.relIndex, kept, Subgroup.relIndex_subgroupOf (inf_le_left.trans (inf_le_left.trans (G.U_le_points _))), relIndex_gauge, card_residues, scale, scale,
      ← zpow_add₀ (pow_ne_zero _ (mod_cast Spectrum.absNorm_ne_zero v)), ← sum_both, Nat.cast_pow, ← zpow_natCast, ← zpow_natCast _ ℓ.d, ← _root_.zpow_mul, Finset.mul_sum, Nat.cast_sum]
    refine congrArg _ (Finset.sum_congr (Finset.filter_congr fun α _ => and_congr (by simp [Root.Pos, Weyl.wt_dot]) pos_iff_le) fun α m => ?_)
    have := d.nonneg (Finset.mem_filter.1 m).2.1.mem_cone
    rw [Root.smul_wt, Weyl.wt_co] at this
    rw [zero_add, Int.toNat_of_nonneg (by positivity)]
  refine (eq_comm.trans QuotientGroup.eq).trans (.trans ?_ (step_conj_iff G μ ℓ (φ := fun _ => 0) (h := by simp)))
  have h := G.lift_mem_hyper (disc v) w
  rw [← hyper, ← mul_mem_cancel_left h, ← mul_mem_cancel_right (inv_mem h)]
  have m := conj_rad (inv_mem (step_mem G _ ℓ (w.co μ))) (unip_le_rad G _ (mem_kept.1 u.2).2)
  have key {x} (m : x ∈ rad K G C.reg) : x ∈ iwahori G ℓ ↔ x.1 ∈ G.hyper (disc v) :=
    ⟨fun k => G.I_le_hyper _ (KatoIdentity.iwahori_le G ℓ k), fun k => KatoIdentity.radical_le G ℓ ((KatoIdentity.U_inf_hyper G v).le ⟨m, k⟩).2⟩
  simpa [step_co, mul_assoc, coe_weyl] using key m

variable {G w σ} in
theorem conj_kept (d : ∀ j, 0 ≤ C.A (σ j) ⬝ᵥ ν) {u} (m : u ∈ kept G w v) :
    ∃ x ∈ rad K G (face σ), ∃ y ∈ kept G w v, x * y = step G ℓ ν * u * (step G ℓ ν)⁻¹ := by
  refine exists_mul_of_conj (fun g m x h => conj_rad (kept_le_par σ m) h)
    (kept_le (H := (rad K G (face σ) ⊔ kept G w v).comap (MulAut.conj (step G ℓ ν)).toMonoidHom) (fun α p c m h => ?_) m)
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, step, KatoIdentity.toral_conj, char_zpow]
  obtain e | lt := ((face_dominant σ).nonneg p.mem_cone).eq_or_lt
  · obtain ⟨M, k⟩ := exists_pos_add σ ν
    have : C.IsDominant (ν + (M : ℤ) • face σ) := fun i => by
      rw [dotProduct_add, dotProduct_smul]; exact (k i).elim (by rintro ⟨j, rfl⟩; simp [d]) le_of_lt
    have := this.nonneg p.mem_cone
    rw [dotProduct_add, dotProduct_smul, ← e, smul_zero, add_zero] at this
    exact Subgroup.mem_sup_right (h _ ((disc v).mul_mem (KatoIdentity.mem_pow_iff.2 (KatoIdentity.val_zpow ℓ _).le) m (by positivity)))
  · exact Subgroup.mem_sup_left (G.x_mem_U α _ lt _)

omit [NumberField E] in
theorem exists_contracts (ν) : ∃ μ, Contracts C (w.co μ) ∧ Contracts C (w.co (ν + μ)) := by
  obtain ⟨M, l⟩ := Finite.exists_le fun i => (C.A i ⬝ᵥ w.co ν).natAbs
  refine ⟨w⁻¹.co ((M + 1 : ℤ) • C.reg), forall_and.1 fun i => ?_⟩
  have : -M ≤ C.A i ⬝ᵥ w.co ν := by have := l i; omega
  simp only [map_add, Weyl.co_inv_co, dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> nlinarith [C.A_reg_pos i]

variable {G ℓ σ} {χ : ι → ℂˣ} {V : Type} [AddCommGroup V] [Module ℂ V] {F : G.points (v.adicCompletion E) ⧸ iwahori G ℓ → V}
  (zero : ∀ p ∈ par (v.adicCompletion E) G (face σ), ∀ y, F y = 0 → F (p • y) = 0)
  (eigen : ∀ μ, Contracts C μ → ∀ x : G.points (v.adicCompletion E),
    ∑ y ∈ orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ), F (x • y) = (scale ℓ μ * char μ χ) • F x)

include zero eigen

theorem mean_kept (min : ∀ w', len w' < len w → F ↑(weyl G w' : G.points K)⁻¹ = 0) (d : Contracts C (w.co μ)) {p} (m : p ∈ par K G (face σ)) :
    mean (kept G w v) (↑(step G ℓ μ * (weyl G w : G.points K)⁻¹) : 𝓑) (fun y => F (p • y)) = (char (w.co μ) χ / scale ℓ μ) • F ↑(p * (weyl G w : G.points K)⁻¹) := by
  rw [KatoIdentity.mean_apply, card_kept G w ℓ d.isDominant, (Finset.sum_of_injOn ((weyl G w : G.points K) • ·) (MulAction.injective _).injOn ?_ ?_ ?_).trans
    (eigen _ d (p * (weyl G w)⁻¹)), smul_smul]
  · congr 1; field [scale_ne]
  · intro y h
    obtain ⟨u, hu, rfl⟩ := KatoIdentity.mem_orb.1 h
    exact KatoIdentity.mem_orb.2 ⟨_, KatoIdentity.radical_le G ℓ (mem_kept.1 hu).2.2, by simp [step_co, mul_assoc]⟩
  swap
  · simp [mul_smul]
  intro y h no
  obtain ⟨k, hk, rfl⟩ := KatoIdentity.mem_orb.1 h
  obtain ⟨u, hu, j, hj, e⟩ := KatoIdentity.mul_step d.isDominant hk
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, e, QuotientGroup.mk_mul_of_mem _ hj] at no ⊢
  obtain ⟨w', x, hx, b, hb, e, h⟩ := exists_reduction G w v (Subgroup.mem_subgroupOf.1 (conj_rad (inv_mem (step_mem G _ ℓ (w.co μ))) (unip_le_rad G _ (inv_mem hu))))
  lift x to G.points K using G.scheme_eq_points.le hx.1
  lift b to G.points K using G.scheme_eq_points.le hb.1
  replace e : (step G ℓ (w.co μ))⁻¹ * u⁻¹ * (step G ℓ (w.co μ))⁻¹⁻¹ * weyl G w = x * weyl G w' * b := Subtype.ext e
  replace hb : step G ℓ μ * b⁻¹ ∈ par K G C.reg := mul_mem (toral_mem _ _ _) (inv_mem hb)
  replace e := inv_mul_eq_of_eq_mul e
  replace hj := KatoIdentity.radical_le G ℓ (x := x) hx
  obtain lt | ⟨rfl, up⟩ := h
  · refine .trans (congrArg F ((QuotientGroup.mk_mul_of_mem _ hj).symm.trans (congrArg _ ?_))) (zero _ (mul_mem m (borel_le_face G σ hb)) _ (min w' lt))
    simp [← e, step_co, mul_assoc]
  refine (no ⟨_, KatoIdentity.mem_orb.2 ⟨_, mem_kept.2 ⟨mul_mem hb (inv_mem (step_mem G _ ℓ μ)), ?_⟩, rfl⟩,
    .trans (congrArg QuotientGroup.mk ?_) (QuotientGroup.mk_mul_of_mem _ hj)⟩).elim
  · simpa [← e, step_co, mul_assoc] using mul_mem hu (KatoIdentity.step_conj ℓ d.isDominant (u := x) ⟨up, hx⟩)
  simp [← e, step_co, mul_assoc]

theorem geometric (inv : ∀ u ∈ rad K G (face σ), ∀ y, F (u • y) = F y) (ne : ∃ w, F ↑(weyl G w : G.points K)⁻¹ ≠ 0) :
    ∃ w, (∀ j, (w • C.simple (σ j)).Pos) ∧ F ↑(weyl G w : G.points K)⁻¹ ≠ 0 ∧
      F ↑(step G ℓ (face σ) * (weyl G w : G.points K)⁻¹) = (char (w.co (face σ)) χ / scale ℓ (face σ)) • F ↑(weyl G w : G.points K)⁻¹ ∧ ∀ ν, (∀ j, 0 ≤ C.A (σ j) ⬝ᵥ ν) →
      mean (kept G w v) (↑(step G ℓ ν * (weyl G w : G.points K)⁻¹) : 𝓑) F = (char (w.co ν) χ / scale ℓ ν) • F ↑(weyl G w : G.points K)⁻¹ := by
  obtain ⟨w, ne, min⟩ := Set.exists_min_image {w | F ↑(weyl (R := K) G w)⁻¹ ≠ 0} len (Set.toFinite _) ne
  replace min (w') (lt : len w' < len w) := not_not.1 (mt (min w') lt.not_ge)
  have par' {u} (m : u ∈ kept G w v) := kept_le_par σ m
  have inv' {p u} (hp : p ∈ par K G (face σ)) (hu : u ∈ rad K G (face σ)) (y) : F (p • u • y) = F (p • y) := by
    simpa [mul_smul] using inv (p * u * p⁻¹) (conj_rad hp hu) (p • y)
  have key (ν) (d : ∀ j, 0 ≤ C.A (σ j) ⬝ᵥ ν) :
      mean (kept G w v) (↑(step G ℓ ν * (weyl G w : G.points K)⁻¹) : 𝓑) F = (char (w.co ν) χ / scale ℓ ν) • F ↑(weyl G w : G.points K)⁻¹ := by
    obtain ⟨μ, p, q⟩ := exists_contracts w ν
    refine smul_right_injective V (div_ne_zero (char (w.co μ) χ).ne_zero (scale_ne ℓ μ)) ?_
    beta_reduce
    rw [← map_smul, KatoIdentity.mean_comm (M := kept G w v) (z := (↑(step G ℓ μ * (weyl G w : G.points K)⁻¹) : 𝓑)) (step G ℓ ν • ·) (fun _ => F) fun k m => by
      simpa [mul_smul, mul_assoc] using (mean_kept w zero eigen min p (mul_mem (par' m) (step_mem G _ ℓ ν))).symm]
    refine KatoIdentity.mean_const fun u m => ?_
    obtain ⟨x, hx, y, hy, e⟩ := conj_kept ℓ d m
    refine (KatoIdentity.mean_congr (y := y • (↑(step G ℓ (ν + μ) * (weyl G w : G.points K)⁻¹) : 𝓑)) (F' := F) fun k m => .trans ?_ (inv' (par' m) hx _)).trans ?_
    · rw [← mul_smul x, e]; simp [KatoIdentity.step_add, mul_assoc]
    rw [KatoIdentity.mean_image (L := kept G w v) (p := (↑(step G ℓ (ν + μ) * (weyl G w : G.points K)⁻¹) : 𝓑)) id Function.injective_id fun _ =>
      (Equiv.mulRight y).exists_congr fun k => by simp [mul_mem_cancel_right hy, mul_assoc]]
    have := mean_kept w zero eigen min q (one_mem _)
    simp only [one_smul, one_mul] at this
    refine this.trans (.trans (congrArg (· • _) ?_) (mul_smul ..))
    simp only [map_add, char_add, scale, Pi.add_apply, Finset.sum_add_distrib, Units.val_mul]
    rw [zpow_add₀ (pow_ne_zero _ (mod_cast Spectrum.absNorm_ne_zero v))]; ring
  refine ⟨w, fun j => by_contra fun no => ne ?_, ne, .trans (KatoIdentity.mean_const fun u m => ?_).symm (key _ (by simp)), key⟩
  · have := len_up (w * C.s (σ j)) (j := σ j) (by simpa [mul_smul])
    rw [mul_assoc, Root.refl_mul_self, mul_one] at this
    refine .trans (by simp) (zero ((weyl G w)⁻¹ * weyl G (w * C.s (σ j))) ?_ _ (min (w * C.s (σ j)) (by omega)))
    obtain ⟨z, e⟩ := G.lift_mul_N (R := K) w (σ j)
    simpa [par, Subgroup.mem_subgroupOf, coe_weyl, ← mul_inv_eq_of_eq_mul e, mul_assoc, sl_weyl] using
      mul_mem (G.sl_mem_P (C.simple (σ j)) _ (face_zero σ j) SL2.weyl) (inv_mem (G.torus_mem_P _ z))
  obtain ⟨x, hx, y, hy, e⟩ := conj_kept (σ := σ) (ν := -face σ) ℓ (by simp) m
  rw [step_neg, inv_inv] at e
  refine .trans ?_ (inv' (step_mem G _ ℓ (face σ)) hx ↑(weyl G w : G.points K)⁻¹)
  rw [← QuotientGroup.mk_mul_of_mem (weyl G w)⁻¹ (KatoIdentity.radical_le G ℓ (mem_kept.1 hy).2.2), eq_mul_inv_of_mul_eq e]; simp [mul_assoc]

end ArthurParameters.Change.Cusp
