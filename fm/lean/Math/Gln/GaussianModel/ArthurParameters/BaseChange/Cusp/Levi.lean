import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ExtremeCell
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.DeepPoints
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.IdempotentSplitting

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
open KatoIdentity (step unip)
variable (σ : C'.Embedding C) {v : Place E} (ℓ : Tame v) {w : C.Weyl}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

theorem dot_levi (j μ) : C.A (σ j) ⬝ᵥ Function.extend σ μ 0 = C'.A j ⬝ᵥ μ := by rw [← dot_extend]; simp [Function.comp_def, σ.map_A]

theorem levi_U_le {ν} (d : ∀ j, 0 < C.A (σ j) ⬝ᵥ ν) : (G.levi σ).U R C'.reg ≤ G.U R ν := fun u m => by
  have p := U_le_points _ _ m
  obtain ⟨μ, e⟩ : ∃ μ, ∀ j, C'.A j ⬝ᵥ μ = C'.A.det * C.A (σ j) ⬝ᵥ ν := ⟨_, dot_adjugate _⟩
  have pos := C'.finite.det_pos
  have h := (((G.levi σ).isUnipotent_iff_above fun j => e j ▸ mul_pos pos (d j)).1 ((isUnipotent_iff _).2 m)).2
  refine (G.mem_U ν).2 ⟨G.points_le_scheme (levi_le G σ p), fun a b lt => ?_⟩
  by_cases o : (G.wt a - G.wt b) ⬝ᵥ (C'.A.det • ν - Function.extend σ μ 0) = 0
  · rw [dotProduct_sub, dotProduct_smul, ← dot_extend, smul_eq_mul, sub_eq_zero] at o
    exact h a b (o.symm.trans_lt (by nlinarith))
  exact sub_eq_zero.2 ((levi_apply (fun j => by rw [dotProduct_sub, dotProduct_smul, dot_levi, e]; simp) p a b o).trans (one_apply_ne fun e => o (by simp [e])).symm)

theorem conj_levi_mem (pos : ∀ j, (w • C.simple (σ j)).Pos) {x} (m : x ∈ iwahori (G.levi σ) ℓ) : weyl G w * (ofLevi G σ x).1 * (weyl G w)⁻¹ ∈ iwahori G ℓ := by
  refine (sup_le (fun x m => KatoIdentity.radical_le G ℓ ?_) (Subgroup.map_le_iff_le_comap.2 fun z m => Subgroup.mem_sup_right ?_) :
    iwahori (G.levi σ) ℓ ≤ (iwahori G ℓ).comap ((MulAut.conj (weyl G w)).toMonoidHom.comp (Subgroup.inclusion (levi_le G σ)))) m
  · have one {x} (m : x ∈ (G.levi σ).group ((disc v).gauge (fun _ => 1) (by simp))) : G.lift w * x * (G.lift w)⁻¹ ∈ G.ProUnipotentIwahori (disc v) :=
      have p := levi_le G σ ((scheme_eq_points _).le m.1)
      conj_first G w (j := ⟨x, p⟩) ⟨G.points_le_scheme p, m.2⟩
    refine (G.levi σ).group_le ((disc v).small (by simp)) (H := (G.ProUnipotentIwahori (disc v)).comap (MulAut.conj (G.lift w)).toMonoidHom)
      (fun z m => one ((torus_mem_gauge _ _ 1 rfl).2 ((torus_mem_gauge _ _ 1 (by simp)).1 m))) (fun α c m => ?_) (Subgroup.mem_subgroupOf.1 m)
    change c ∈ (disc v).pow (if 0 < α.wt ⬝ᵥ C'.reg then 0 else 1) at m
    split_ifs at m with p
    swap
    · exact one ((x_mem_group _ α).2 m)
    have u := levi_U_le G σ (ν := w⁻¹.co C.reg) (by simpa [Root.Pos, Weyl.wt_dot] using pos) (x_mem_U _ α _ p c)
    exact ((KatoIdentity.U_inf_hyper G v).le ⟨by simpa using G.conj_lift_mem_U _ w u,
      G.conj_lift_mem w (fun _ => le_rfl) (F := (disc v).gauge (fun _ => 0) (by simp)) ⟨u.1, (show _ ∈ (G.levi σ).hyper (disc v) from (x_mem_group _ α).2 m).2⟩⟩).2
  have e := levi_torus G σ z
  refine ⟨weylAct (Function.extend σ z 1) w, fun i _ => ℓ.S.prod_mem fun k _ => zpow_mem ?_ _,
    Subtype.ext (eq_mul_inv_of_mul_eq ((G.lift_mul_torus w _).symm.trans (congrArg _ e.symm)))⟩
  classical rw [Function.extend_def]
  split_ifs
  exacts [m _ trivial, one_mem _]

theorem toLevi_mem_radical {u} (m : Subtype.val u ∈ unip G v C.reg) : toLevi K G σ u ∈ radical (G.levi σ) v := by
  obtain ⟨M, k⟩ := exists_pos_add σ (Function.extend σ C'.reg 0)
  have h := ((G.isUnipotent_iff_above (ν := Function.extend σ C'.reg 0 + (M : ℤ) • face σ) fun i => by
    rw [dotProduct_add, dotProduct_smul]; exact (k i).elim (by rintro ⟨j, rfl⟩; simp [dot_levi, C'.A_reg_pos]) id).1 (G.isUnipotent_iff.2 m.1)).2
  have p : (toLevi K G σ u).1 ∈ (G.levi σ).hyper (disc v) :=
    (mem_integral_hyper _ v).1 (toLevi_mem G σ v ((G.mem_integral_hyper v).2 (G.I_le_hyper _ (G.proUnipotentIwahori_le _ m.2))))
  refine ((KatoIdentity.U_inf_hyper _ v).le ⟨(mem_U _ _).2 ⟨p.1, fun a b lt => ?_⟩, p⟩).2
  rw [coe_toLevi, Matrix.sub_apply, block_apply]
  split_ifs with e
  · exact h a b (by rw [dotProduct_add, dotProduct_smul, e, smul_zero, add_zero, ← dot_extend]; exact lt)
  · simp [show a ≠ b from fun o => e (by simp [o])]

theorem ofLevi_step (μ) : (ofLevi G σ (step (G.levi σ) ℓ μ)).1 = step G ℓ (Function.extend σ μ 0) :=
  Subtype.ext (by simpa only [cochar_eq] using! levi_cochar G σ μ ℓ.ϖ)

theorem commute_levi {y : ι → Rˣ} {z} (e : ∀ j, char (C.A (σ j)) y = char (C'.A j) z) (x) :
    Commute (toral G y * (ofLevi G σ (toral _ z)).1⁻¹) (ofLevi G σ x).1 := by
  refine Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 ((G.levi σ).points_le (H := .centralizer {G.torus y * ((G.levi σ).torus z)⁻¹}) (fun j c => ?_) x.2)).symm
  simp only [Subgroup.mem_centralizer_singleton_iff, ← map_inv, mul_assoc, torus_mul_x]
  simp [levi_x, ← mul_assoc, torus_mul_x, e]

variable (E) in
def stem := horo 𝔸[E] G σ ⊔ rationalParabolic E G σ

variable (v)

theorem component_split (s) : G.component v (split G E s) = 1 :=
  (map_toral G _ _).trans (.trans (congrArg (toral G) (a₂ := 1) (funext fun _ => Units.ext (by simp [dilate]))) (map_one _))

theorem exists_centre : ∃ Z, IsCompact Z ∧ ∀ g, ∃ z ∈ Z, ∃ c ∈ par _ G (face σ), ∃ q ∈ stem E G σ,
    G.component v c = 1 ∧ (∀ x, Commute c (ofLevi G σ x).1) ∧ z * c * q = g := by
  obtain ⟨T, cT, unit⟩ := GaussianFoundations.Ideles.exists_compact («K» := E)
  refine ⟨_, (isCompact_maximalCompact₂ G).mul ((isCompact_pi_infinite fun _ : ι => cT).image (f := toral G) (G.isClosedEmbedding_points.continuous_iff.2 (continuous_torus G))), fun g => ?_⟩
  obtain ⟨k, hk, y, u, hu, rfl⟩ := exists_iwasawa G g
  choose a ha using fun i => unit ((dilate E (height (y i)))⁻¹ * y i) (by rw [inorm_height]; simp)
  obtain ⟨s, e⟩ : ∃ s, toral G y = toral G (fun i => (dilate E (height (y i)))⁻¹ * y i * GaussianFoundations.Ideles.diag (a i)) * split G E s * (toral G (GaussianFoundations.Ideles.diag <| a ·))⁻¹ := by
    refine ⟨intMap ℝ C.A *ᵥ fun i => height (y i), ?_⟩
    rw [split_eq, mulVec_mulVec, nonsing_inv_mul _ (isUnit_cartan C), one_mulVec, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun i => by simp only [Pi.mul_apply, Pi.inv_apply]; rw [mul_right_comm, mul_inv_cancel_right, inv_mul_cancel_comm])
  have m := (ofLevi G σ (split _ E (s ∘ σ))).2
  refine ⟨_, Set.mul_mem_mul hk ⟨_, ha, rfl⟩, split G E s * (ofLevi G σ (split _ E (s ∘ σ))).1⁻¹, mul_mem (toral_mem _ _ _) (inv_mem (horo_le G σ m)), _,
    mul_mem (mul_mem (Subgroup.mem_sup_left m) (inv_mem (Subgroup.mem_sup_right (toral_mem_rationalParabolic G σ a)))) (Subgroup.mem_sup_left (mem_horo_of_U (u := u) hu)), ?_,
    commute_levi G σ (by simp [char_dilate, pair_simple]), by rw [e]; simp only [mul_assoc, inv_mul_cancel_left]⟩
  rw [map_mul, map_inv, component_split, one_mul, inv_eq_one]
  exact Subtype.ext congr($(component_split (G.levi σ) v (s ∘ σ)).1)

theorem exists_stem {p} (m : p ∈ par K G (face σ)) : ∃ q ∈ stem E G σ, p * G.component v q ∈ first G v := by
  obtain ⟨ρ, h, z, e⟩ := exists_horo_toral G σ (inv_mem m)
  have d : DenseRange (Units.map (algebraMap E K : E →* K)) :=
    (Dense.preimage (f := Units.val (α := K)) (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap E v) Units.isOpenMap_val).mono <| by
      rintro u ⟨x, e⟩
      exact ⟨.mk0 x fun o => u.ne_zero (by simp [← e, o]), Units.ext e⟩
  obtain ⟨x, hx⟩ := (DenseRange.piMap fun _ : ι => d).exists_mem_open ((isOpen_first G v).preimage (f := fun y => (toral G z)⁻¹ * toral G y)
    (Continuous.const_mul (G.isClosedEmbedding_points.continuous_iff.2 (continuous_torus G)) _)) ⟨z, by simp⟩
  refine ⟨G.place v ρ * _, mul_mem (Subgroup.mem_sup_left ((isFactor G σ v).up ⟨ρ, h⟩)) (Subgroup.mem_sup_right (toral_mem_rationalParabolic G σ x)), ?_⟩
  rw [map_mul, component_place, component, map_toral, ← inv_inv p, ← e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact hx

theorem isCompact_first : IsCompact (first G v : Set (G.points K)) :=
  (G.isCompact_integral v).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_first G v)) fun _ m =>
    (G.mem_integral_hyper v).2 (G.I_le_hyper _ (G.proUnipotentIwahori_le _ (first_le G v m)))

theorem exists_reps : ∃ V, IsOpen V ∧ (∀ g ∈ V, G.component v g ∈ first G v) ∧ (∀ U ∈ 𝓝 1, ∀ᶠ x in 𝓝 1, ∀ g ∈ V, g * (ofLevi G σ x).1 * g⁻¹ ∈ U) ∧
    ∀ g, G.component v g ∈ SetLike.coe (first G v) * SetLike.coe (par K G (face σ)) → ∃ z ∈ V, ∃ ρ ∈ horo _ G σ, ∃ γ ∈ rationalParabolic E G σ, z * (ρ * γ) = g := by
  obtain ⟨Z, cZ, h⟩ := exists_centre G σ v
  have o := (isOpen_first G v).preimage (G.continuous_component v)
  obtain ⟨s, sub, fin, cov⟩ := (cZ.inter_right (((isClosed_par G (face σ)).mul_left_of_isCompact (isCompact_first G v)).preimage (G.continuous_component v))).elim_finite_subcover_image
    (b := (stem E G σ : Set (G.points 𝔸[E]))) (fun q _ => o.preimage (continuous_mul_const q)) fun z ⟨_, j, hj, p, hp, e⟩ => by
      obtain ⟨q, hq, m⟩ := exists_stem G σ v hp
      exact Set.mem_biUnion hq (by simpa [← e, mul_assoc] using mul_mem (SetLike.mem_coe.1 hj) m)
  obtain ⟨W, cW, int⟩ := exists_compact_superset (cZ.mul fin.isCompact)
  refine ⟨_, o.inter (isOpen_interior.mul_right (s := interior W) (t := {c | ∀ x, Commute c (ofLevi G σ x).1})), fun _ => And.left, fun U hU => ?_, fun g m => ?_⟩
  · filter_upwards [(continuous_subtype_val.comp' (continuous_ofLevi (G := G) (σ := σ))).tendsto' 1 1 (by simp) (eventually_conj cW hU)] with x h
    rintro _ ⟨-, z, hz, c, hc, rfl⟩
    simpa [mul_assoc, (hc x).left_comm] using h z (interior_subset hz)
  obtain ⟨z, hz, c, hc, q, hq, one, comm, rfl⟩ := h g
  have le : stem E G σ ≤ par _ G (face σ) := sup_le (horo_le G σ) inf_le_right
  obtain ⟨j, hj, p, hp, e⟩ := m
  obtain ⟨r, hr, m⟩ := Set.mem_iUnion₂.1 (cov ⟨hz, j, hj, p * G.component v q⁻¹, mul_mem hp (G.map_mem_P _ _ (le (inv_mem hq))), by simp [← mul_assoc, e, one]⟩)
  have mr := (stem E G σ).inv_mem (sub hr)
  obtain ⟨ρ, a, γ, b, e⟩ := exists_mul_of_conj (fun _ h _ => conj_mem_horo (Subgroup.mem_inf.1 h).2)
    (mul_mem (mul_mem (Subgroup.mem_sup_left (commutator_mem (inv_mem hc) (le mr))) mr) hq)
  exact ⟨z * r * c, ⟨by simpa [one] using m, Set.mul_mem_mul (int (Set.mul_mem_mul hz hr)) comm⟩, ρ, a, γ, b, by rw [e]; group⟩

end ArthurParameters.Change.Cusp
