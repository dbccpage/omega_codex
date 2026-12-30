import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.IwasawaHeight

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
variable (σ : C'.Embedding C) {i : ι} {r r' : ℝ} {g g' p k : G.points 𝔸[E]} {s : ι → ℝ} {ω : G.Space E} {Z : Set (G.points 𝔸[E])}

theorem conj_mem_rad {ν p u} (hp : p ∈ par R G ν) (hu : u ∈ rad R G ν) : p * u * p⁻¹ ∈ rad R G ν := G.conj_mem_U ν (p := p.1) (u := u.1) hp hu

theorem eventually_conj {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] {Z V : Set A} (c : IsCompact Z) (h : V ∈ 𝓝 1) :
    ∀ᶠ x in 𝓝 1, ∀ z ∈ Z, z * x * z⁻¹ ∈ V :=
  c.eventually_forall_of_forall_eventually fun z _ => Continuous.tendsto' (f := fun p : A × A => p.2 * p.1 * p.2⁻¹) (by fun_prop) (1, z) 1 (by simp) h

variable (E) in
def wide := rad 𝔸[E] G (face σ) ⊔ rationalParabolic E G σ

variable (i r g) in
def Deep : Prop := ∀ u ∈ rad _ G (face (node C i)), ∀ γ ∈ G.rational E, γ ∉ par _ G (face (node C i)) → alt G (g * u * γ) i + r ≤ alt G g i

theorem isClosed_deep : IsClosed {g | Deep (E := E) G i r g} := by
  simp only [Deep, Set.ofPred_forall]
  have c := continuous_pi_iff.1 (continuous_alt (E := E) G) i
  generalize alt (E := E) G = f at *
  refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun γ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_le ((c.comp' ((continuous_mul_const u).mul_const γ)).add_const r) c

theorem split_eq : split G E s = toral G fun i => dilate E (((intMap ℝ C.A)⁻¹ *ᵥ s) i) := rfl
theorem alt_split : alt G (split G E s)⁻¹ = (intMap ℝ C.A)⁻¹ *ᵥ s := by rw [split_eq, ← map_inv, alt_toral]; ext; simp

theorem deep_split (pos : s ≥ 0) : Deep G i (s i) (split G E s)⁻¹ := fun u hu γ m no => by
  have e := alt_rad (u := u) (U_face_le G _ hu) (split G E s)⁻¹
  simpa only [e, alt_split, pair_simple] using siegel (g := (split G E s)⁻¹ * u) (fun j => by rw [e, alt_split, pair_simple]; exact pos j) m no

variable (E) in
theorem exists_reduced : ∃ Z, IsCompact Z ∧ ∀ ω : G.Space E, ∃ z ∈ Z, ∃ s ≥ 0, ↑(z * (split G E s)⁻¹) = ω := by
  obtain ⟨Z, c, h⟩ := reduction G E
  refine ⟨_, c.inv, QuotientGroup.forall_mk.2 fun g => ?_⟩
  obtain ⟨γ, m, s, pos, h⟩ := h g⁻¹
  exact ⟨_, Set.inv_mem_inv.2 h, s, pos, QuotientGroup.eq.2 (by simpa [mul_assoc])⟩

variable (ω) in
def peak (i : ι) : ℝ := ⨆ g : {g : G.points 𝔸[E] // ↑g = ω}, alt G g.1 i

variable {G σ}

theorem exists_of_wide (m : p ∈ wide E G σ) : ∃ u ∈ rad _ G (face σ), ∃ γ ∈ rationalParabolic E G σ, u * γ = p :=
  exists_mul_of_conj (fun _ (h : _ ∈ rationalParabolic E G σ) _ => conj_mem_rad G h.2) m

namespace Deep
variable (h : Deep G i r g)
include h

theorem mono (le : r' ≤ r) : Deep G i r' g := fun u a γ b c => by linarith [h u a γ b c]

theorem mul (m : p ∈ wide E G (node C i)) : Deep G i r (g * p) := fun u hu γ q no => by
  obtain ⟨v, hv, δ, a, rfl⟩ := exists_of_wide m
  rw [← mul_assoc g, alt_mul_of_mem_rationalParabolic a, alt_horo (rad_le_horo G _ hv)]
  simpa [mul_assoc] using h _ (mul_mem hv (conj_mem_rad G a.2 hu)) _ (mul_mem a.1 q) (mt ((par _ G _).mul_mem_cancel_left a.2).1 no)

theorem mem (e : (g : G.Space E) = g') (lt : alt G g i < alt G g' i + r) : ∃ p ∈ rationalParabolic E G (node C i), g * p = g' :=
  ⟨_, ⟨QuotientGroup.eq.1 e, by_contra fun no => lt.not_ge (by simpa using h 1 (one_mem _) _ (QuotientGroup.eq.1 e) no)⟩, by simp⟩

theorem le (pos : 0 ≤ r) (e : (g : G.Space E) = g') : alt G g' i ≤ alt G g i := le_of_not_gt fun lt => by
  obtain ⟨p, m, rfl⟩ := h.mem e (by linarith)
  exact lt.ne' (alt_mul_of_mem_rationalParabolic m g)

theorem deep_mul_of_mem_maximalPoints (m : k ∈ maximalPoints E G) : Deep G i r (k * g) := by simpa only [Deep, mul_assoc, iwasawaHeight_mul_of_mem_maximalCompact m] using h

end Deep

theorem deep_lipschitz (c : IsCompact Z) : ∃ c ≥ 0, ∀ z ∈ Z, ∀ i r g, Deep G i r g → Deep G i (r - c) (z * g) := by
  obtain ⟨c, pos, le⟩ := alt_lipschitz G c
  refine ⟨2 * c, by linarith, fun z m i r g h u a γ b no => ?_⟩
  rw [mul_assoc z, mul_assoc z]
  linarith [h u a γ b no, abs_le.1 (le z m g i), abs_le.1 (le z m (g * u * γ) i)]

theorem alt_le_peak (e : ↑g = ω) : alt G g i ≤ peak G ω i := by
  obtain ⟨Z, c, h⟩ := exists_reduced E G
  obtain ⟨z, -, s, pos, rfl⟩ := h ω
  obtain ⟨c, -, le⟩ := alt_lipschitz G (isCompact_singleton (x := z))
  refine le_ciSup_of_le ⟨alt G (split G E s)⁻¹ i + c, Set.forall_mem_range.2 fun ⟨g, e⟩ => ?_⟩ ⟨g, e⟩ le_rfl
  obtain ⟨g, rfl⟩ := mul_left_surjective z g
  linarith [abs_le.1 (le z rfl g i), (deep_split G (i := i) pos).le (g' := g) (pos i) (by simpa [QuotientGroup.eq, mul_assoc] using e.symm)]

theorem peak_le (h : ∀ g : G.points 𝔸[E], ↑g = ω → alt G g i ≤ r) : peak G ω i ≤ r :=
  @ciSup_le _ _ _ ⟨⟨_, QuotientGroup.out_eq' ω⟩⟩ _ _ fun g => h _ g.2

theorem Deep.peak_eq (h : Deep G i r g) (pos : 0 ≤ r) : peak G (g : G.Space E) i = alt G g i := (peak_le fun _ e => h.le pos e.symm).antisymm (alt_le_peak rfl)

theorem peak_near (h : ∀ g, |alt G (k * g) i - alt G g i| ≤ r) : |peak G (k • ω) i - peak G ω i| ≤ r := by
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (peak_le ((mul_left_surjective k).forall.2 fun g e => ?_)), sub_le_iff_le_add.2 (peak_le fun g e => ?_)⟩
  · linarith [abs_le.1 (h g), alt_le_peak (i := i) (g := g) (MulAction.injective (β := G.Space E) k e)]
  · linarith [abs_le.1 (h g), alt_le_peak (i := i) (g := k * g) congr(k • $e)]

theorem peak_smul_of_mem_maximalCompact (m : k ∈ maximalPoints E G) : peak G (k • ω) = peak G ω := funext fun _ => eq_of_abs_sub_nonpos (peak_near (by simp [iwasawaHeight_mul_of_mem_maximalCompact m]))

theorem peak_lipschitz (c : IsCompact Z) : ∃ c ≥ 0, ∀ z ∈ Z, ∀ ω : G.Space E, ‖peak G (z • ω) - peak G ω‖ ≤ c :=
  (alt_lipschitz G c).imp fun _ h => ⟨h.1, fun z m _ => (pi_norm_le_iff_of_nonneg h.1).2 fun i => peak_near (h.2 z m · i)⟩

theorem peak_split (pos : s ≥ 0) : peak (E := E) G ↑(split G E s)⁻¹ = (intMap ℝ C.A)⁻¹ *ᵥ s :=
  (funext fun i => (deep_split G pos).peak_eq (pos i)).trans (alt_split G)

theorem measurable_peak : Measurable (peak (E := E) G) := measurable_pi_iff.2 fun i => measurable_of_Ioi fun r => by
  convert (QuotientGroup.isOpenMap_coe (N := G.rational E) _ (isOpen_lt (continuous_const (y := r)) ((continuous_apply i).comp (continuous_alt G)))).measurableSet
  refine subset_antisymm (fun ω lt => by_contra fun no => (peak_le fun g e => not_lt.1 fun l => no ⟨g, l, e⟩).not_gt lt) fun ω ⟨g, l, e⟩ => ?_
  exact lt_of_lt_of_le l (alt_le_peak e)

variable (C) in
theorem exists_pair_le : ∃ c ≥ 0, ∀ x i, |pair x (C.A i)| ≤ c * ‖x‖ :=
  ⟨_, norm_nonneg _, fun x i => (norm_le_pi_norm _ i).trans ((intMap ℝ C.A).mulVecLin.toContinuousLinearMap.le_opNorm x)⟩

variable (E G) in
theorem exists_deep : ∃ c ≥ 0, ∀ (ω : G.Space E) i, -c ≤ pair (peak G ω) (C.A i) ∧ ∃ g : G.points 𝔸[E], ↑g = ω ∧ Deep G i (pair (peak G ω) (C.A i) - c) g := by
  obtain ⟨Z, c, red⟩ := exists_reduced E G
  obtain ⟨⟨a, pa, ha⟩, ⟨b, pb, hb⟩, d, pd, hd⟩ := And.intro (deep_lipschitz c) (And.intro (peak_lipschitz c) (exists_pair_le C))
  refine ⟨a + d * b, by positivity, fun ω i => ?_⟩
  obtain ⟨z, m, s, pos, e⟩ := red ω
  have := abs_le.1 ((hd _ i).trans (mul_le_mul_of_nonneg_left (hb z m ↑(split G E s)⁻¹) pd))
  rw [pair_sub, peak_split pos, pair_simple, show z • (↑(split G E s)⁻¹ : G.Space E) = ω from e] at this
  exact ⟨by linarith [show 0 ≤ s i from pos i], _, e, (ha z m i _ _ (deep_split G pos)).mono (by linarith)⟩

variable (E G r) in
theorem exists_core : ∃ Z : Set (G.Space E), IsCompact Z ∧ ∀ ω ∉ Z, ∃ i, ∃ g : G.points 𝔸[E], ↑g = ω ∧ Deep G i r g := by
  obtain ⟨Z, c, red⟩ := exists_reduced E G
  obtain ⟨a, -, ha⟩ := deep_lipschitz c
  refine ⟨_, (c.mul ((isCompact_Icc (a := 0) (b := fun _ => r + a)).image (continuous_split G E).inv)).image QuotientGroup.continuous_mk, fun ω no => ?_⟩
  obtain ⟨z, m, s, pos, e⟩ := red ω
  contrapose! no
  exact ⟨_, Set.mul_mem_mul m ⟨s, ⟨pos, fun i => le_of_not_gt fun lt => no i _ e ((ha z m i _ _ (deep_split G pos)).mono (by linarith))⟩, rfl⟩, e⟩

variable (C i) in
theorem face_pos : 0 < C.A i ⬝ᵥ face (node C i) := (face_cases (node C i) i).resolve_left fun ⟨j, e⟩ => j.2 e

variable (E G i) in
theorem exists_split_of_deep : ∃ Z c, IsCompact Z ∧ ∀ r > 0, ∀ g, Deep G i (r + c) g →
    ∃ z ∈ Z, ∃ s ≥ 0, r ≤ s i ∧ ∃ p ∈ rationalParabolic E G (node C i), g * p = z * (split G E s)⁻¹ := by
  obtain ⟨Z, c, red⟩ := exists_reduced E G
  obtain ⟨⟨a, pa, ha⟩, b, pb, hb⟩ := And.intro (deep_lipschitz c.inv) (alt_lipschitz (E := E) G (isCompact_singleton (x := weyl G (C.s i))))
  refine ⟨Z, a + b, c, fun r pr g h => ?_⟩
  obtain ⟨z, m, s, pos, e⟩ := red g
  replace h := ha _ (Set.inv_mem_inv.2 m) _ _ _ h
  replace e : (↑(z⁻¹ * g) : G.Space E) = ↑(split G E s)⁻¹ := inv_smul_eq_iff (g := z) (a := (g : G.Space E)).2 e.symm
  obtain ⟨p, q, f⟩ := h.mem e (by linarith [(deep_split G (i := i) pos).le (pos i) e.symm])
  refine ⟨z, m, s, pos, ?_, p, q, by simp [← f, mul_assoc]⟩
  have w : G.mapPoints (algebraMap E 𝔸[E]) (weyl G (C.s i)) = weyl G (C.s i) := Subtype.ext (G.map_lift ..)
  have := h.mul (Subgroup.mem_sup_right q) 1 (one_mem _) _ (map_mem_rational G (weyl G (C.s i))) fun m => by
    rw [map_mem_par (AdeleRing.algebraMap_injective (𝓞 E) E), par, Subgroup.mem_subgroupOf, coe_weyl] at m
    exact (face_pos C i).ne' (by simpa [Root.refl_co] using congrFun (co_eq_of_mem G _ m) i)
  have t (z : ι → Idele E) : toral G z * weyl G (C.s i) = weyl G (C.s i) * toral G (weylAct z (C.s i)⁻¹) := Subtype.ext (G.torus_mul_lift ..)
  rw [f, w, mul_one, alt_split, split_eq, ← map_inv, t] at this
  have l := (neg_le_sub_iff_le_add.1 (abs_le.1 (hb _ rfl _ i)).1).trans (add_le_add_left (le_sub_iff_add_le.2 this) b)
  rw [alt_toral, Pi.neg_apply, weylAct, map_inv, char_dilate, inv_inv, Root.refl_wt] at l
  simp [pair_simple] at l
  linarith

variable (G) in
theorem exists_contract [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [G.Generates R] {Y V} (c : IsCompact Y) (hV : V ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (0 : R), ∀ (u : G.points R) y, u.1.1 ∈ Y → (∀ a b, (u.1.1 - 1) a b ≠ 0 → (char (G.wt a - G.wt b) y).1 ∈ U) → toral G y * u * (toral G y)⁻¹ ∈ V := by
  obtain ⟨W, hW, sub⟩ := ((G.isClosedEmbedding_points (R := R)).nhds_eq_comap 1).ge hV
  let f (p : (n × n → R) × Matrix n n R) : Matrix n n R := 1 + of fun a b => p.1 (a, b) * (p.2 - 1) a b
  have cf : Continuous f := continuous_const.add (continuous_matrix fun a b => ((continuous_apply _).comp continuous_fst).mul ((continuous_snd.sub continuous_const).matrix_elem a b))
  have := c.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun y x => f (y, x) ∈ W) fun x _ => cf.tendsto' _ _ (by ext; simp [f]) hW
  rw [nhds_pi] at this
  obtain ⟨⟨_, U⟩, ⟨-, hU⟩, near⟩ := (𝓝 (0 : R)).basis_sets.pi_self.mem_iff.1 this
  refine ⟨U, hU, fun u y m h => sub ?_⟩
  have (a b : n) : ∃ c ∈ U, c * (u.1.1 - 1) a b = ((G.torus y * u.1 * (G.torus y)⁻¹).1 - 1) a b := by
    rw [conj_sub_one, ← map_inv, coe_torus, coe_torus, mul_diagonal, diagonal_mul]
    by_cases o : (u.1.1 - 1) a b = 0
    · exact ⟨0, mem_of_mem_nhds hU, by rw [o]; simp⟩
    exact ⟨_, h a b o, by rw [sub_eq_add_neg, char_add, char_neg, map_inv, Units.val_mul]; ring⟩
  choose c mc ec using this
  exact Set.mem_of_eq_of_mem (s := W) (eq_add_of_sub_eq' (Matrix.ext ec).symm) (near (a := fun p => c p.1 p.2) (fun _ _ => mc _ _) _ m)

theorem exists_char_mem {U} (hU : U ∈ 𝓝 (0 : 𝔸[E])) : ∃ x : Eˣ, ∃ r > 0, ∀ s : ι → ℝ, s ≥ 0 → r ≤ s i → ∀ y : ι → Idele E,
    (∀ j, char (C.A j) y = GaussianFoundations.Ideles.diag x ^ (C.A j ⬝ᵥ face (node C i)) * dilate E (-s j)) →
      ∀ μ ∈ AddSubsemigroup.closure (.range fun j => C.A j), μ ⬝ᵥ face (node C i) ≠ 0 → (char μ y).1 ∈ U := open GaussianFoundations.Ideles in by
  obtain ⟨N, ne, sub⟩ := exists_small_subset hU
  obtain ⟨d, e⟩ := Int.eq_succ_of_zero_lt (face_pos C i)
  obtain ⟨r, pos, lt⟩ := ((eventually_gt_atTop 0).and (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((N ^ d : ℕ) : ℝ)).const_mul (N : ℝ)).eventually_lt_const
    (u := (N : ℝ)⁻¹) (by simpa using Nat.pos_of_ne_zero ne))).exists
  refine ⟨.mk0 (N : E) (mod_cast ne), r, pos, fun s ps le y val μ m o => ?_⟩
  suffices (char μ y).1 ∈ cube E 1 ∧ (μ ⬝ᵥ face (node C i) = 0 ∨ (char μ y).1 ∈ small E N (N : ℝ)⁻¹) from sub (this.2.resolve_left o)
  refine AddSubsemigroup.closure_induction (Set.forall_mem_range.2 fun j => ?_) (fun μ μ' _ _ a b => ?_) m
  · obtain rfl | o := eq_or_ne j i
    · suffices (char (C.A j) y).1 ∈ small E N (N : ℝ)⁻¹ from ⟨cube_mono N.cast_inv_le_one (small_subset_cube this), .inr this⟩
      refine small_mono dvd_rfl (le_trans (by gcongr) lt.le) (Set.mem_of_eq_of_mem ?_
        (mul_mem_small (N := N) ⟨(nat_mem_cube N).1, by simp [GaussianFoundations.Ideles.multiples]⟩ (mul_mem_cube (nat_mem_cube (N ^ d)) (dilate_mem (-s j)))))
      rw [val, e, add_comm, _root_.zpow_one_add]; simp [diag_val, mul_assoc]
    have e : C.A j ⬝ᵥ face (node C i) = 0 := face_zero (node C i) ⟨j, o⟩
    simpa [val, e] using cube_mono (Real.exp_le_one_iff.2 (neg_nonpos.2 (ps j))) (dilate_mem (E := E) _)
  rw [char_add, Units.val_mul]
  refine ⟨by simpa using mul_mem_cube a.1 b.1, a.2.elim (fun e => b.2.imp (by simp +contextual [e]) fun h => ?_) fun h => .inr ?_⟩
  exacts [by simpa [mul_comm] using mul_mem_small h a.1, by simpa using mul_mem_small h b.1]

variable (G σ) in
theorem toral_mem_rationalParabolic (z : ι → Eˣ) : toral G (GaussianFoundations.Ideles.diag <| z ·) ∈ rationalParabolic E G σ :=
  Subgroup.mem_inf.2 ⟨(mem_rational' G).2 ⟨toral G z, map_toral ..⟩, toral_mem _ _ _⟩

variable (E G σ) in
theorem cocompact_rad : ∃ Y, IsCompact Y ∧ ∀ u ∈ rad _ G (face σ), ∃ γ ∈ rationalParabolic E G σ, γ * u ∈ rad _ G (face σ) ∧ (γ * u).1.1 ∈ Y := by
  refine (G.cocompact_U E (face σ)).imp fun Y h => ⟨h.1, fun u hu => ?_⟩
  obtain ⟨δ, p, q⟩ := h.2 _ (Subgroup.mem_subgroupOf.1 hu)
  have m : G.mapPoints (algebraMap E 𝔸[E]) ⟨δ, G.U_le_points _ p⟩ ∈ rad _ G (face σ) := Subgroup.mem_subgroupOf.2 (G.map_mem_U _ _ p)
  exact ⟨_, Subgroup.mem_inf.2 ⟨map_mem_rational _ _, rad_le G _ m⟩, mul_mem m hu, q⟩

variable (G i) in
theorem exists_small {V} (hV : V ∈ 𝓝 (1 : G.points 𝔸[E])) :
    ∃ r, ∀ g, Deep G i r g → ∀ p ∈ wide E G (node C i), ∃ v ∈ V, ∃ γ ∈ rationalParabolic E G (node C i), g * p = v * g * γ := by
  obtain ⟨Z, c, cZ, red⟩ := exists_split_of_deep E G i
  obtain ⟨Y, cY, unip⟩ := cocompact_rad E G (node C i)
  obtain ⟨U, hU, near⟩ := exists_contract G cY (eventually_conj cZ (inv_mem_nhds_one _ hV))
  obtain ⟨x, r, pos, key⟩ := exists_char_mem (C := C) (i := i) hU
  refine ⟨r + c, fun g h _ m => ?_⟩
  obtain ⟨u, hu, γ, hγ, rfl⟩ := exists_of_wide m
  obtain ⟨z, hz, s, ps, le, p, hp, f⟩ := red r pos g h
  obtain ⟨q, hq, y, e, val⟩ : ∃ q ∈ rationalParabolic E G (node C i), ∃ y, g * q = z * toral G y ∧
      ∀ j, char (C.A j) y = GaussianFoundations.Ideles.diag x ^ (C.A j ⬝ᵥ face (node C i)) * dilate E (-s j) :=
    ⟨_, mul_mem hp (toral_mem_rationalParabolic G _ (x ^ face (node C i) ·)), _, by rw [← mul_assoc, f, split_eq, mul_assoc, ← map_inv, ← map_mul],
      fun j => by simp [char_dilate, pair_simple, dilate_neg, mul_comm]⟩
  obtain ⟨δ, hδ, a, b⟩ := unip _ (conj_mem_rad G (Subgroup.mem_inf.1 (inv_mem hq)).2 (inv_mem hu))
  rw [rad, Subgroup.mem_subgroupOf] at a
  refine ⟨_, Set.mem_inv.1 (near _ y b (fun c d o => key s ps le y val _ ((G.isUnipotent_iff.2 (U_face_le G _ a)).2 c d o)
    fun e => o (((G.mem_U _).1 a).2 c d (by omega))) z hz), _, mul_mem (mul_mem (mul_mem hq hδ) (inv_mem hq)) hγ, ?_⟩
  rw [← inv_mul_eq_of_eq_mul e]; group

end ArthurParameters.Change.Cusp
