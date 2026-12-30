import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.Parabolic
import Gln.GaussianModel.ArthurParameters.BaseChange.CocharacterCone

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
variable {g u k : GL n 𝔸[E]} (i : ι)

variable (C) in
abbrev node := C.inclusion (· ≠ i)

variable (E) in
def maximalPoints : Subgroup (G.points 𝔸[E]) := (maximal G E).subgroupOf _

theorem mem_maximalCompact_iff₂ {g} : g ∈ maximalPoints E G ↔ GeneralLinearGroup.map arch g.1 ∈ isometries _ G.posForm ∧ ∀ a b, g.1 a b ∈ GaussianFoundations.Ideles.integral E :=
  and_congr_right' ((G.mem_group (by exact (GaussianFoundations.Ideles.integral E).one_mem)).trans (and_iff_right (G.points_le_scheme g.2)))

theorem isCompact_maximalCompact₂ : IsCompact (maximalPoints E G : Set (G.points 𝔸[E])) := by
  obtain ⟨r, h⟩ := bounded_maximal G E
  refine (G.isClosedEmbedding_points.isCompact_preimage (GaussianFoundations.Ideles.isCompact_cube (r := r)).matrix).of_isClosed_subset ?_ fun g => h g.1
  have c := (G.isClosedEmbedding_points (R := 𝔸[E])).continuous
  have d := c.matrix_map GaussianFoundations.Ideles.continuous_arch
  change IsClosed {g | g ∈ maximalPoints E G}
  simp only [mem_maximalCompact_iff₂, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq ((d.matrix_conjTranspose.mul continuous_const).mul d) continuous_const).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => GaussianFoundations.Ideles.isClosed_integral.preimage (c.matrix_elem a b))

theorem isClosed_par [TopologicalSpace R] [T2Space R] (ν) : IsClosed (par R G ν : Set (G.points R)) := by
  change IsClosed {g | g ∈ par R G ν}
  simp only [mem_par, Above, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq ((Units.continuous_val.comp continuous_subtype_val).matrix_elem a b) continuous_const

@[fun_prop] theorem continuous_height : Continuous (height (E := E)) := (GaussianFoundations.Ideles.continuous_inorm.log fun x => (GaussianFoundations.Ideles.inorm_pos x).ne').div_const _

def hgt (g : GL n 𝔸[E]) (i : ι) : ℝ := height (Classical.epsilon (fun z => ∃ u ∈ G.U 𝔸[E] C.reg, ∃ k ∈ maximal G E, g = u * G.torus z * k) i)

theorem diag_U {ν u} (m : u ∈ G.U R ν) (a) : u a a = 1 := ((G.mem_U ν).1 m).2.diag a

theorem height_nonpos (hu : u ∈ G.U _ C.reg) {z} (m : u * G.torus z ∈ maximal G E) (a) : height (char (G.wt a) z) ≤ 0 := by
  obtain ⟨r, h⟩ := bounded_maximal G E
  have (j : ℕ) : ∃ u ∈ G.U _ C.reg, u * G.torus (z ^ j) ∈ maximal G E := by
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j ih =>
      obtain ⟨u', p, q⟩ := ih
      exact ⟨_, mul_mem hu (G.conj_mem_U _ (G.torus_mem_P _ z) p), by simpa [pow_succ', mul_assoc] using mul_mem m q⟩
  by_contra! pos
  obtain ⟨j, lt⟩ := exists_lt_nsmul pos r.log
  obtain ⟨u, p, q⟩ := this j
  have := height_le (x := char (G.wt a) (z ^ j)) (by simpa only [Units.val_mul, coe_torus, mul_diagonal, diag_U G p, one_mul] using h _ q a a)
  exact lt.not_ge (by simpa [height, mul_div_assoc] using this)

theorem iwasawaHeight_eq (hu : u ∈ G.U _ C.reg) (z) (hk : k ∈ maximal G E) : hgt G (u * G.torus z * k) = fun i => height (z i) := by
  let P (y) := ∃ u' ∈ G.U 𝔸[E] C.reg, ∃ k' ∈ maximal G E, u * G.torus z * k = u' * G.torus y * k'
  have le {x y} : P x → P y → ∀ a, pair (height <| x ·) (G.wt a) ≤ pair (height <| y ·) (G.wt a) := fun ⟨u, hu, k, hk, e⟩ ⟨u', hu', k', hk', e'⟩ a => by
    have := height_nonpos G (G.conj_mem_U _ (G.torus_mem_P _ y⁻¹) (mul_mem (inv_mem hu') hu)) (z := y⁻¹ * x) (by
      convert mul_mem hk' (inv_mem hk) using 1
      simpa [mul_assoc] using congr((u' * G.torus y)⁻¹ * $(e.symm.trans e') * k⁻¹)) a
    simpa [height_char] using this
  have p : P z := ⟨u, hu, k, hk, rfl⟩
  have q := Classical.epsilon_spec ⟨z, p⟩
  funext i
  have : _ = _ := G.mem_of_wt ((pair (hgt G (u * G.torus z * k))).eqLocus (pair (height <| z ·))) (fun a => (le q p a).antisymm (le p q a)) (Pi.single i 1)
  simpa

attribute [irreducible] hgt

theorem iwasawaHeight_mul (hu : u ∈ G.U _ C.reg) (z) (m : g ∈ G.points _) (hk : k ∈ maximal G E) :
    hgt G (u * G.torus z * g * k) = (fun i => height (z i)) + hgt G g := by
  obtain ⟨u', hu', y, k', hk', rfl⟩ := iwasawa_adeles G m
  rw [iwasawaHeight_eq G hu' y hk']
  simpa [mul_assoc, Pi.add_def] using iwasawaHeight_eq G (mul_mem hu (G.conj_mem_U _ (G.torus_mem_P _ z) hu')) (z * y) (mul_mem hk' hk)

theorem height_unipotent_mul (hu : u ∈ G.U _ C.reg) (m : g ∈ G.points _) : hgt G (u * g) = hgt G g := by simpa [Pi.add_def] using iwasawaHeight_mul G hu 1 m (one_mem _)
theorem height_maximal (m : g ∈ G.points _) (hk : k ∈ maximal G E) : hgt G (g * k) = hgt G g := by simpa [Pi.add_def] using iwasawaHeight_mul G (one_mem _) 1 m hk

theorem height_torus₂ (z) (m : g ∈ G.points _) : hgt G (G.torus z * g) = (fun i => height (z i)) + hgt G g := by
  simpa using iwasawaHeight_mul G (one_mem _) z m (one_mem _)

theorem height_sl (s : SL(2, 𝔸[E])) (m : g ∈ G.points _) :
    ∃ r, hgt G (G.sl (C.simple i) s * g) = hgt G g + Pi.single i r ∧ (s 1 0 = -1 → r + pair (hgt G g) (C.A i) ≤ 0) := by
  obtain ⟨u, hu, z, k, hk, rfl⟩ := iwasawa_adeles G m
  rw [iwasawaHeight_eq G hu z hk]
  obtain ⟨c, rfl⟩ := G.exists_prod _ (C.nodup_roots _) (C.mem_roots _) hu
  obtain ⟨c, q, hq, f⟩ := G.prod_split (fun α => (C.mem_roots _ α).1) c i
  set s' := s * SL2.upper c
  obtain ⟨d, y, κ, r, o⟩ := iwasawa_two (SL2.twist (char (C.A i) z)⁻¹ s')
  refine ⟨height y, ?_, fun e => ?_⟩
  · convert iwasawaHeight_eq G (mul_mem (G.U_le _ (fun α p => G.x_mem_U α _ (wall_pos.1 p).1) (G.conj_mem_U _ (G.sl_mem_P _ _ (C.simple_wall i) s') hq))
      (G.x_mem_U _ _ (simple_pos i) (char (C.simple i).wt z * d))) (z * fun j => y ^ (C.simple i).co j) (mul_mem (r.mem G i) hk) using 2 with j
    · have := G.sl_mul_torus (C.simple i) z s'
      rw [simple_wt, o, map_mul _ _ κ, map_mul _ (SL2.upper d), sl_upper, sl_diag, cochar_eq, ← mul_assoc, ← mul_assoc, torus_mul_x] at this
      simpa [f, s', sl_upper, mul_assoc] using congr(G.sl (C.simple i) s' * q * (G.sl (C.simple i) s')⁻¹ * $this * k)
    · by_cases h : j = i <;> simp [h]
  have e : -(char (C.A i) z).1 = y⁻¹.1 * κ 1 0 := by simpa [s', mul_apply, vecMul, dotProduct, e] using congr($o 1 0)
  suffices (y * (GaussianFoundations.Ideles.diag (-1) * char (C.A i) z)).1 ∈ cube E 1 by simpa [height_char] using height_le this
  simpa only [Units.val_mul, GaussianFoundations.Ideles.diag_val, Units.val_neg, Units.val_one, map_neg, map_one, neg_one_mul, e, Units.mul_inv_cancel_left] using r.small 1 0

theorem pair_of_single (r : ℝ) (μ) : pair (Pi.single i r) μ = μ i * r := by simp [pair_apply, Pi.single_apply]

theorem height_rational (z : ι → Eˣ) (m : g ∈ G.points _) : hgt G (GeneralLinearGroup.map (algebraMap E 𝔸[E]) (G.torus z) * g) = hgt G g := by
  rw [map_torus, height_torus₂ G _ m, add_eq_right]; exact funext fun i => height_diag (z i)

theorem inv_wt_single (w : C.Weyl) (j) : w⁻¹.wt (Pi.single i 1) j = (w • C.simple j).co i := by simpa using w⁻¹.wt_dot (Pi.single i 1) (Pi.single j 1)

theorem pair_step (x : ι → ℝ) (w : C.Weyl) (j) :
    pair x ((w * C.s j)⁻¹.wt (Pi.single i 1)) = pair x (w⁻¹.wt (Pi.single i 1)) - (w • C.simple j).co i * pair x (C.A j) := by
  rw [_root_.mul_inv_rev, Weyl.mul_wt, Root.refl_inv, Root.refl_wt, map_sub, map_zsmul, ← inv_wt_single]; simp

theorem height_lift₂ (w : C.Weyl) (m : g ∈ G.points _) : hgt G (G.lift w * g) i ≤ pair (hgt G g) (w⁻¹.wt (Pi.single i 1)) := by
  induction w using Weyl.pos_induction generalizing g with
  | one =>
    obtain ⟨z, e⟩ := G.lift_one (R := E)
    rw [← G.map_lift 1 (algebraMap E _), e, height_rational G z m]; simp
  | step w j pos ih =>
    obtain ⟨z, e⟩ := G.lift_mul_N (R := E) w j
    have m' := mul_mem (G.map_mem_points (algebraMap E 𝔸[E]) (G.torus_mem z⁻¹)) m
    obtain ⟨r, h, le⟩ := height_sl G j SL2.weyl m'
    rw [height_rational G _ m] at h le
    rw [← G.map_lift _ (algebraMap E _), ← mul_inv_eq_of_eq_mul e, ← map_inv G.torus, map_mul, map_mul, map_lift, map_N, mul_assoc, mul_assoc]
    refine (ih (mul_mem (G.N_mem j) m')).trans ?_
    rw [← sl_weyl, h, pair_add, pair_of_single, inv_wt_single, pair_step]
    nlinarith [le rfl, Int.cast_nonneg (R := ℝ) (Root.pos_iff_co.1 pos i)]

variable (R) in
theorem lift_mem_or (w : C.Weyl) {x} (dom : ∀ j, 0 ≤ pair x (C.A j)) :
    (w⁻¹.wt (Pi.single i 1) = Pi.single i 1 ∧ G.lift w ∈ G.P R (face (node C i))) ∨ pair x (w⁻¹.wt (Pi.single i 1)) + pair x (C.A i) ≤ x i := by
  induction w using Weyl.pos_induction with
  | one => obtain ⟨z, e⟩ := G.lift_one (R := R); exact .inl ⟨by simp, e ▸ G.torus_mem_P _ z⟩
  | step w j pos ih =>
    obtain ⟨e, m⟩ | le := ih
    · obtain rfl | ne := eq_or_ne j i
      · right; rw [pair_step, ← inv_wt_single, e]; simp
      obtain ⟨z, h⟩ := G.lift_mul_N (R := R) w j
      refine .inl ⟨by simp [e, Root.refl_wt, ne], (mul_mem_cancel_right (G.torus_mem_P _ z)).1 (h ▸ mul_mem m ?_)⟩
      exact G.sl_weyl (R := R) j ▸ G.sl_mem_P (C.simple j) (face (node C i)) (face_zero (node C i) ⟨j, ne⟩) _
    right; rw [pair_step]
    linarith [mul_nonneg (Int.cast_nonneg (Root.pos_iff_co.1 pos i)) (dom j)]

theorem continuous_height₂ : Continuous fun g : G.points 𝔸[E] => hgt G g.1 := by
  have : ContinuousOn (fun g : G.points 𝔸[E] => hgt G g.1) (par 𝔸[E] G C.reg) := by
    choose u hu z e using fun b : par 𝔸[E] G C.reg => (G.mem_P _ C.isRegular_reg (g := b.1.1)).1 b.2
    let H : AddSubgroup (ι → ℤ) := ⟨⟨⟨{μ | Continuous fun b => char μ (z b)}, fun p q => by simpa [char_add] using Continuous.fun_mul p q⟩, by simp [continuous_const]⟩,
      fun p => by simpa using Continuous.fun_inv p⟩
    have c := (G.isClosedEmbedding_points (R := 𝔸[E])).continuous
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_pi fun i =>
      (continuous_height.comp (G.mem_of_wt H (fun a => Units.continuous_iff.2 ⟨?_, ?_⟩) (Pi.single i 1))).congr fun b => ?_)
    · exact ((c.comp continuous_subtype_val).matrix_elem a a).congr fun b => by simp [e, coe_torus, diag_U G (hu b)]
    · refine ((c.comp continuous_subtype_val.inv).matrix_elem a a).congr fun b => ?_
      change b.1.1⁻¹.1 a a = _
      rw [e, _root_.mul_inv_rev, ← map_inv, Units.val_mul, coe_torus, diagonal_mul, diag_U G (inv_mem (hu b))]; simp
    · simpa [← e] using (congrFun (iwasawaHeight_eq G (hu b) (z b) (one_mem _)) i).symm
  refine continuous_iff_isClosed.2 fun s c => ?_
  refine (congrArg IsClosed ?_).mpr ((this.preimage_isClosed_of_isClosed (isClosed_par G _) c).mul_right_of_isCompact (isCompact_maximalCompact₂ G))
  refine subset_antisymm (fun g m => ?_) (Set.mul_subset_iff.2 fun b m k hk => ?_)
  swap
  · rw [Set.mem_preimage, Subgroup.coe_mul, height_maximal G b.2 (Subgroup.mem_subgroupOf.1 hk)]; exact m.2
  obtain ⟨u, hu, z, k, hk, e⟩ := iwasawa_adeles G g.2
  have p := mul_mem (G.U_le_points _ hu) (G.torus_mem z)
  rw [Set.mem_preimage, e, height_maximal G p hk] at m
  exact ⟨⟨_, p⟩, ⟨Subgroup.mem_subgroupOf.2 (mul_mem (G.U_le_P _ hu) (G.torus_mem_P _ z)), m⟩, ⟨k, G.scheme_adeles.le hk.2.1⟩, Subgroup.mem_subgroupOf.2 hk, Subtype.ext e.symm⟩

def alt (g : G.points 𝔸[E]) : ι → ℝ := hgt G g.1⁻¹

@[fun_prop] theorem continuous_alt : Continuous (alt (E := E) G) := ((continuous_height₂ (E := E) G).comp continuous_inv).congr fun g => by simp [alt]

theorem exists_iwasawa (g) : ∃ k ∈ maximalPoints E G, ∃ z, ∃ u ∈ rad _ G C.reg, k * toral G z * u = g := by
  obtain ⟨u, hu, z, k, hk, e⟩ := iwasawa_adeles G (inv_mem g.2)
  exact ⟨⟨k, G.scheme_adeles.le hk.2.1⟩⁻¹, (maximalPoints E G).inv_mem hk, z⁻¹, ⟨u, G.U_le_points _ hu⟩⁻¹, (rad _ G _).inv_mem hu,
    Subtype.ext (by simpa [coe_toral, mul_assoc] using congr($e⁻¹).symm)⟩

variable {G i} {k u p : G.points 𝔸[E]}

theorem iwasawaHeight_mul_of_mem_maximalCompact (m : k ∈ maximalPoints E G) (g) : alt G (k * g) = alt G g := by simpa [alt] using height_maximal G g⁻¹.2 (inv_mem m :)
theorem alt_rad (m : u ∈ rad _ G C.reg) (g) : alt G (g * u) = alt G g := by simpa [alt] using height_unipotent_mul G (inv_mem m :) g⁻¹.2
@[simp] theorem alt_one : alt (E := E) G 1 = 0 := by simpa [alt, Pi.zero_def] using iwasawaHeight_eq (E := E) G (one_mem _) 1 (one_mem _)

theorem alt_mul_toral (g) (z : ι → Idele E) : alt G (g * toral G z) = alt G g - fun i => height (z i) := funext fun i => by
  simpa [alt, coe_toral, neg_add_eq_sub] using congrFun (height_torus₂ G z⁻¹ g⁻¹.2) i

theorem alt_toral (z : ι → Idele E) : alt G (toral G z) = -fun i => height (z i) := by simpa using alt_mul_toral (G := G) 1 z

theorem alt_eq (hk : k ∈ maximalPoints E G) (z) (hu : u ∈ rad _ G C.reg) : alt G (k * toral G z * u) = -fun i => height (z i) := by
  rw [alt_rad hu, iwasawaHeight_mul_of_mem_maximalCompact hk, alt_toral]

variable (G) in
theorem alt_lipschitz {Z : Set (G.points 𝔸[E])} (c : IsCompact Z) : ∃ c ≥ 0, ∀ z ∈ Z, ∀ g i, |alt G (z * g) i - alt G g i| ≤ c := by
  obtain ⟨c, le⟩ := (c.mul (isCompact_maximalCompact₂ G)).exists_bound_of_continuousOn (continuous_alt G).continuousOn
  refine ⟨|c|, abs_nonneg c, fun z m g i => le_trans ?_ (((norm_le_pi_norm _ i).trans (le _ (Set.mul_mem_mul m (exists_iwasawa G g).choose_spec.1))).trans (le_abs_self c))⟩
  obtain ⟨hk, t, u, hu, e⟩ := (exists_iwasawa G g).choose_spec
  generalize (exists_iwasawa G g).choose = k at *
  simp [← e, ← mul_assoc, alt_eq hk t hu, alt_rad hu (z * k * _), alt_mul_toral]

theorem alt_horo (m : p ∈ horo _ G (node C i)) (g) : alt G (g * p) i = alt G g i := by
  obtain ⟨u, hu, e : p.1⁻¹ = _⟩ := exists_radical ⟨_, inv_mem m⟩
  have h := (toLevi _ G _ ⟨_, inv_mem m⟩).2
  generalize (toLevi _ G _ ⟨_, inv_mem m⟩).1 = x at e h
  rw [alt, Subgroup.coe_mul, _root_.mul_inv_rev, e, mul_assoc, height_unipotent_mul G (U_face_le G _ hu) (mul_mem (levi_le G _ h) (inv_mem g.2))]
  suffices ∀ g ∈ G.points 𝔸[E], hgt G (x * g) i = hgt G g i from this _ (inv_mem g.2)
  have step (x : GL n 𝔸[E]) (j s) (ih : ∀ g ∈ G.points 𝔸[E], hgt G (x * g) i = hgt G g i) (g) (m : g ∈ G.points _) :
      hgt G (x * G.sl (C.simple (node C i j)) s * g) i = hgt G g i := by
    obtain ⟨r, e, -⟩ := height_sl G (node C i j) s m
    rw [mul_assoc, ih _ (mul_mem (G.scheme_adeles.le (G.sl_mem _ s)) m), e, Pi.add_apply, Pi.single_eq_of_ne (i := node C i j) j.2.symm, add_zero]
  refine points_induction _ h (by simp) (fun x j c ih => ?_) fun x j ih => ?_
  · rw [(levi_x ..).1]; exact step x j _ ih
  · simpa only [sl_weyl] using! step x j SL2.weyl ih

theorem alt_par (m : p ∈ par _ G (face (node C i))) (g) : alt G (g * p) i = alt G g i + alt G p i := by
  obtain ⟨k, hk, z, u, hu, rfl⟩ := exists_iwasawa G p
  rw [mul_mem_cancel_right (show u ∈ par _ G _ from U_le_face G _ hu), mul_mem_cancel_right (toral_mem ..)] at m
  obtain ⟨k', hk', y, u', hu', rfl⟩ := exists_iwasawa G g
  have := alt_horo (commutator_mem (inv_mem (mul_mem (toral_mem G _ y) (show u' ∈ par _ G _ from U_le_face G _ hu'))) (inv_mem m)) (k * (toral G y * u'))
  rw [iwasawaHeight_mul_of_mem_maximalCompact hk] at this
  rw [alt_eq hk z hu, ← mul_assoc, alt_rad hu, ← mul_assoc, alt_mul_toral]
  simpa [mul_assoc, iwasawaHeight_mul_of_mem_maximalCompact hk', sub_eq_add_neg] using this

theorem map_mem_par {f : R →+* S} (inj : Function.Injective f) {ν g} : G.mapPoints f g ∈ par S G ν ↔ g ∈ par R G ν := by
  simp [mem_par, Above, map_eq_zero_iff f inj]

variable (E G) in
abbrev rationalParabolic (σ : C'.Embedding C) := G.rational E ⊓ par _ G (face σ)

theorem exists_mul_toral_eq_of_mem_rationalParabolic {σ : C'.Embedding C} (m : p ∈ rationalParabolic E G σ) :
    ∃ ρ ∈ horo _ G σ, ∃ z : ι → Eˣ, ρ * toral G (GaussianFoundations.Ideles.diag <| z ·) = p := by
  obtain ⟨γ, rfl⟩ := (mem_rational' G).1 m.1
  obtain ⟨ρ, h, z, rfl⟩ := exists_horo_toral G σ ((map_mem_par (AdeleRing.algebraMap_injective (𝓞 E) E)).1 m.2)
  exact ⟨_, map_mem_horo (algebraMap E _) h, z, by rw [map_mul, map_toral]; rfl⟩

theorem alt_mul_of_mem_rationalParabolic (m : p ∈ rationalParabolic E G (node C i)) (g) : alt G (g * p) i = alt G g i := by
  obtain ⟨ρ, h, z, rfl⟩ := exists_mul_toral_eq_of_mem_rationalParabolic m
  simp [← mul_assoc, alt_mul_toral, alt_horo h]

theorem siegel {g γ} (dom : ∀ j, 0 ≤ pair (alt G g) (C.A j)) (m : γ ∈ G.rational E) (no : γ ∉ par _ G (face (node C i))) :
    alt G (g * γ) i + pair (alt G g) (C.A i) ≤ alt G g i := by
  obtain ⟨δ, p, e : _ = γ.1⁻¹⟩ := inv_mem m
  obtain ⟨u, hu, w, z, u', hu', rfl⟩ := G.bruhat C.isRegular_reg C.isRegular_reg p
  replace hu := G.map_mem_U _ (algebraMap E 𝔸[E]) hu
  replace hu' := G.map_mem_U _ (algebraMap E 𝔸[E]) hu'
  simp only [map_mul, map_lift] at e
  obtain ⟨-, h⟩ | le := lift_mem_or 𝔸[E] G i w dom
  · exact (no (inv_mem_iff.1 (show γ.1⁻¹ ∈ G.P _ _ from
      e ▸ mul_mem (mul_mem (mul_mem (U_le_face G _ hu) h) (G.map_mem_P _ _ (G.torus_mem_P _ z))) (U_le_face G _ hu')))).elim
  have p := mul_mem (G.U_le_points _ hu') (inv_mem g.2)
  have q := mul_mem (G.map_mem_points (algebraMap E 𝔸[E]) (G.torus_mem z)) p
  have := height_lift₂ G i w q
  rw [height_rational G z p, height_unipotent_mul G hu' (inv_mem g.2), ← height_unipotent_mul G hu (mul_mem (G.lift_mem w) q)] at this
  exact (add_le_add_left (by simpa [alt, ← e, mul_assoc] using this) _).trans le

attribute [irreducible] alt

end ArthurParameters.Change.Cusp
