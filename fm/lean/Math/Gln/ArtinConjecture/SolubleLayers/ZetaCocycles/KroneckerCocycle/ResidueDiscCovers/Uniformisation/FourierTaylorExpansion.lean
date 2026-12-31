import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Uniformisation.TaylorSeries
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Uniformisation.Eigenfunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
noncomputable section
open NumberField Filter Topology
open scoped Matrix
open ArtinSoluble.C.Zeta.EisensteinKronecker (chr tower tower_basis)
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover.FT
open ResidueDiscFormalGroup (At)
open PowerSeries (coeff)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  [DecidableEq n] [DecidableEq n'] {L : Submodule ℤ (n × X.Φ → ℂ)} {F G : (n × X.Φ → ℂ) → ℂ} {N : ℕ} {y y' : n → k}
  {𝔾 : Grp k p} (Y : CoverType 𝔾 X.ι X.Φ X.conn) {x : n → 𝔾.G} {u v : ℂ_[p]} {ρ : ℝ} {f : 𝔾.G → ℂ_[p]}

theorem T_eq (x : n → 𝔾.G) (i j) : 𝔾.D.T (x i) j = (𝔾.ProductDisc n).T x ((ix k n).symm ⟨i, j⟩) :=
  (congrArg (fun s : Σ _ : n, _ => 𝔾.D.T (x s.1) s.2) ((ix k n).apply_symm_apply ⟨i, j⟩)).symm

theorem rad_le (x : n → 𝔾.G) (i) : 𝔾.D.rad (x i) ≤ (𝔾.ProductDisc n).rad x :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by rw [T_eq]; exact C.Rec.Ser.norm_T_le _ _

theorem hol_proj (h : f ∈ 𝔾.D.hol) (i : n) : (fun x => f (x i)) ∈ (𝔾.ProductDisc n).hol :=
  C.Rec.Disc.IsMor.comp_mem (φ := fun x : n → 𝔾.G => x i) (fun j a => by simp only [fun x => T_eq (𝔾 := 𝔾) x i j]; exact C.Rec.Disc.T_mem _ a) h

theorem cont_zero (h : f ∈ 𝔾.D.hol) : Tendsto f ((𝓝 0).comap 𝔾.D.rad) (𝓝 (f 0)) :=
  C.Rec.Disc.tendsto_of_T h (x := id) fun i a => by
    obtain rfl | a0 := eq_or_ne a 0
    · simpa only [AddChar.map_zero_eq_one] using tendsto_const_nhds
    have a0 : ((a : ℚ) : ℝ) ≠ 0 := by simpa
    have le (g) : ‖𝔾.D.T g i a‖ ≤ 𝔾.D.rad g ^ ((a : ℚ) : ℝ) :=
      (C.Rec.norm_addChar _ _).trans_le (Real.rpow_le_rpow (norm_nonneg _) (C.Rec.Ser.norm_T_le _ _) (C.Rec.Ser.exponent_nonneg₂ a))
    rw [norm_le_zero_iff.1 ((le 0).trans_eq (by rw [𝔾.rad_zero, Real.zero_rpow a0]))]
    exact squeeze_zero_norm le (by
      simpa only [Real.zero_rpow a0] using (tendsto_comap (f := 𝔾.D.rad) (x := 𝓝 0)).rpow_const (.inr (C.Rec.Ser.exponent_nonneg₂ a)))

theorem cont_proj (h : f ∈ 𝔾.D.hol) (i : n) : Tendsto (fun x => f (x i)) (𝔾.nhd n) (𝓝 (f 0)) :=
  (cont_zero h).comp (tendsto_comap_iff.2 (squeeze_zero (fun _ => norm_nonneg _) (rad_le · i) tendsto_comap))

theorem hol_E (a : Af k) : (fun g => Y.E (a • g)) ∈ 𝔾.D.hol := ((𝔾.smul_mor a).mono le_top).comp_mem (C.Rec.Disc.mem_hol Y.E_mem)

theorem zCoord_mem_hol (b : n × X.Φ) : (zco X Y · b) ∈ (𝔾.ProductDisc n).hol :=
  (𝔾.ProductDisc n).hol.mul_mem (C.Rec.Disc.const_mem trivial) (hol_proj (Y.q_mem b.2) b.1)

def ch (y : n → k) (x : n → 𝔾.G) : ℂ_[p] := ∏ i, Y.E ((X.b.val * algebraMap k (Af k) (y i)) • x i)

theorem coverCharacter_add : ch Y (y + y') x = ch Y y x * ch Y y' x := by
  simp only [ch, Pi.add_apply, map_add, mul_add, add_smul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
@[simp] theorem coverCharacter_zero : ch Y 0 x = 1 := by simp [ch]
theorem coverCharacter_mul_neg : ch Y y x * ch Y (-y) x = 1 := by simp [← coverCharacter_add]
@[simp] theorem omega_zero₂ : om X (0 : n → k) = 0 := by ext; simp [om]

abbrev tw (y : n → k) (ζ : n × X.Φ → ℂ_[p]) (G : (n × X.Φ → ℂ) → ℂ) := ser X.ι ζ G * es (p := p) (-(ζ ⬝ᵥ om X y))

def Val (x : n → 𝔾.G) (y : n → k) (G : (n × X.Φ → ℂ) → ℂ) (v : ℂ_[p]) : Prop := Has (tw y (zco X Y x) G) (v * ch Y y x)

def Good (x : n → 𝔾.G) (N : ℕ) : Prop :=
  (∀ ⦃y L G⦄, tors L = X.M n → At X.ι L 0 G → Eig X N y G → HasGeometricBound 2⁻¹ 1 (tw y (zco X Y x) G)) ∧ ∀ y, Eig X N y 1 → Val Y x y 1 1

variable {Y}

theorem Val.uniq (h : Val Y x y G u) (h' : Val Y x y G v) : u = v :=
  mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (coverCharacter_mul_neg Y)) (Has.uniq h h')

theorem val_const (a : ℂ) : Val Y x 0 (fun _ => a) (X.ι a) := by simpa [Val, tw, ser_const] using has_C (X.ι a)
theorem val_zero : Val Y x y 0 0 := by simp [Val, tw, Pi.zero_def, ser_const, Has, hasSum_zero]

theorem Val.add (h : Val Y x y F u) (h' : Val Y x y G v) (a : F ∈ A X n) (b : G ∈ A X n) : Val Y x y (F + G) (u + v) := by
  rw [Val, tw, ser_add (an a) (an b), add_mul, add_mul]; exact Has.add h h'

theorem Val.mul (h : Val Y x y F u) (h' : Val Y x y' G v) (a : F ∈ A X n) (b : G ∈ A X n) : Val Y x (y + y') (F * G) (u * v) := by
  rw [Val, tw, ser_mul (an a) (an b), coverCharacter_add, show om X (y + y') = om X y + om X y' by ext; simp [om, mul_add], dotProduct_add, neg_add, expSeries_add₄,
    mul_mul_mul_comm, mul_mul_mul_comm u]
  exact Has.mul h h'

theorem Val.smul (h : Val Y x y G v) (m : G ∈ A X n) (a : ℂ) : Val Y x y (a • G) (X.ι a * v) :=
  zero_add y ▸ (val_const a).mul h ((A X n).algebraMap_mem a) m

theorem val_one (h : ∀ i, Y.E ((X.b.val * algebraMap k (Af k) (y i)) • x i) ∈ {u : ℂ_[p] | Has (es (P.padicLogarithm u)) u}) : Val Y x y 1 1 := by
  choose f ef fa _ using exists_ringHom_padicEmb_idem_conn X
  have e : -(zco X Y x ⬝ᵥ om X y) = ∑ i, P.padicLogarithm (Y.E ((X.b.val * algebraMap k (Af k) (y i)) • x i)) := by
    simp only [dotProduct, ← Finset.sum_neg_distrib, Fintype.sum_prod_type, Y.E_log, ← X.Φ.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
    have := X.Ω_ne_zero σ
    simp only [zco, om, Y.q_smul, ef, map_mul, fa]; field_simp
  rw [Val, tw, Pi.one_def, ser_const, map_one, map_one, one_mul, one_mul, e, ch]
  induction (Finset.univ : Finset n) using Finset.cons_induction with
  | empty => simpa using has_C (1 : ℂ_[p])
  | cons i s _ ih => rw [Finset.sum_cons, Finset.prod_cons, expSeries_add₄]; exact Has.mul (h i) ih

variable (X n) in
theorem eventually_coeffBound_twist_of_eigen {d : ℝ} (d0 : 0 < d) : ∀ᶠ N in atTop, ∀ ζ ⦃y L G⦄, tors L = X.M n → At X.ι L 0 G → Eig X N y G → HasGeometricBound (‖ζ‖ * d) 1 (tw y ζ G) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  filter_upwards [der_at X n (div_pos d0 p0)] with N H ζ y L G t h e
  rw [show ‖ζ‖ * d = p * (‖ζ‖ * (d / p)) by field_simp]
  exact sm_taylorSeries_mul_es (S := {G | At X.ι L 0 G ∧ Eig X N y G}) _ (by positivity) (fun G h => ⟨an (mem_A t h.1), h.1.le⟩) (H t) ⟨h, e⟩

theorem exists_coeffBound_twist_of_eigen (m : G ∈ A X n) (e : Eig X N y G) : ∃ B, ∀ ⦃ρ ζ⦄,
    (∀ ⦃y L G⦄, tors L = X.M n → At X.ι L 0 G → Eig X N y G → HasGeometricBound ρ 1 (tw y ζ G)) → HasGeometricBound ρ B (tw y ζ G) := by
  obtain ⟨L, t, s, s0, -, h⟩ := id m
  exact ⟨‖X.ι s‖⁻¹, fun ρ ζ H r => (le_inv_mul_iff₀ (by simpa)).2 (by simpa [tw, ser_smul (an m), mul_assoc] using H t h (e.smul s) r)⟩

variable (Y n) in
theorem good (h : ρ < 1) : ∀ᶠ N in atTop, ∀ x, (𝔾.ProductDisc n).rad x ≤ ρ → Good Y x N := by
  choose B _ hB using fun b : n × X.Φ => C.Rec.Ser.approx_bound (C.Rec.Disc.mem_holIn.1 (zCoord_mem_hol Y b)) h
  obtain ⟨R, R0, hR⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun b => eventually_ge_atTop (B b))).exists
  have t := cont_zero (C.Rec.Disc.mem_hol Y.E_mem)
  rw [AddChar.map_zero_eq_one] at t
  obtain ⟨ε, ε0, hε⟩ := (Metric.nhds_basis_closedBall.comap _).eventually_iff.1 (t.eventually eventually_has_es_padicLog)
  obtain ⟨m, m0, hm⟩ := (hasBasis_box (0 : Unit → Af k)).eventually_iff.1 (((continuous_apply ()).tendsto 0).eventually (𝔾.small ρ h ε ε0))
  choose f ef fa _ using exists_ringHom_padicEmb_idem_conn X
  have b0 (σ) := norm_pos_iff.2 (X.b.isUnit.map (f σ)).ne_zero
  have o0 (σ) := norm_pos_iff.2 (X.Ω_ne_zero σ)
  filter_upwards [eventually_coeffBound_twist_of_eigen X n (d := R⁻¹ * 2⁻¹) (by positivity), eventually_all.2 fun σ : X.Φ =>
    der_le X n (mul_pos (o0 σ) (div_pos (a := ‖(m : ℂ_[p])‖) (by simpa) (b0 σ)))] with N h1 h2 x hx
  refine ⟨fun y L G t a e => (h1 _ t a e).mono (by positivity) ?_, fun y e => val_one fun i => hε ?_⟩
  · exact (mul_le_mul_of_nonneg_right ((pi_norm_le_iff_of_nonneg R0.le).2 fun b => (hB b x hx).trans (hR b)) (by positivity)).trans_eq
      (mul_inv_cancel_left₀ R0.ne' _)
  rw [← Y.supp (_ • _), smul_smul]
  refine mem_closedBall_zero_iff.2 ((norm_norm _).trans_le (@hm (fun _ => _) (Ad.mem_box.2 fun _ w _ => ?_) _ ((rad_le x i).trans hx)))
  rw [Pi.zero_apply, sub_zero, ← Ad.val_nat, Ad.val_eq, Ad.val_eq, map_mul, Ad.ev_idem]
  split_ifs with c
  swap; · simp
  obtain ⟨σ, hσ, ind⟩ := c
  obtain ⟨j, -, -, le, ej⟩ := padicEmb_spec ind
  have ej (a) : j (Ad.ev w a) = f σ a := (ej a).symm.trans (congrFun (ef σ) a)
  rw [one_mul, ← le, ej, ej, map_mul, fa, map_natCast, norm_mul, ← le_div_iff₀' (b0 σ)]
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h2 ⟨σ, hσ⟩ (i, ⟨σ, hσ⟩) X.isLevel_std.tors (ResidueDiscFormalGroup.at_const (δ := 1) ResidueDiscFormalGroup.zero_tors (by simp)) e)) (o0 _)
  simp [om]

variable (Y x) in
theorem good_at : ∀ᶠ N in atTop, Good Y x N := (good n Y ((𝔾.ProductDisc n).rad_lt x)).mono fun _ h => h x le_rfl

theorem Good.indep (gd : Good Y x N) {I : Type} {y : I → n → k} {g : I → _} {v : I → ℂ_[p]}
    (h : ∀ i, g i ∈ A X n ∧ Eig X N (y i) (g i) ∧ Val Y x (y i) (g i) (v i)) (s : Finset I) (c : I → ℂ) (e : ∑ i ∈ s, c i • g i = 0) :
    ∑ i ∈ s, X.ι (c i) * v i = 0 := by
  classical
  induction s using Finset.eraseInduction generalizing c with | _ s ih => ?_
  obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
  · rfl
  by_contra no
  have same (b) (hb : b ∈ s) : Val Y x (y a) (g b) (v b) := by
    suffices Eig X N (y a - y b) 1 by simpa using (gd.2 _ this).mul (h b).2.2 (one_mem _) (h b).1
    filter_upwards [s.eventually_all.2 fun i _ => (h i).2.1] with l hl _
    have key (j) (m : j ∈ s) : ∑ i ∈ s, X.ι ((chr (y j) l - chr (y i) l) * c i) * v i = 0 := by
      refine (Finset.sum_erase (a := j) _ (by simp)).symm.trans (ih j m _ ((Finset.sum_erase _ (by simp)).trans (funext fun z => ?_)))
      have e (z) : ∑ i ∈ s, c i * g i z = 0 := by simpa using congrFun e z
      have : chr (y j) l * ∑ i ∈ s, c i * g i z - ∑ i ∈ s, c i * g i (z + emb X.Φ l) = 0 := by simp [e]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at this
      exact (Finset.sum_apply ..).trans ((Finset.sum_congr rfl fun i m => by rw [hl i m, Pi.smul_apply, smul_eq_mul]; ring).trans this)
    simp only [map_mul, map_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sub_eq_zero] at key
    have := X.ι.injective (mul_right_cancel₀ no ((key a ha).trans (key b hb).symm))
    exact mul_right_cancel₀ (show chr (y b) l ≠ 0 from Complex.exp_ne_zero _) (by simp [← chr_add, this])
  have := Finset.sum_induction (s := s) (fun i => (c i • g i, X.ι (c i) * v i)) (fun t => t.1 ∈ A X n ∧ Val Y x (y a) t.1 t.2)
    (fun _ _ a b => ⟨add_mem a.1 b.1, a.2.add b.2 a.1 b.1⟩) ⟨zero_mem _, val_zero⟩
    fun i m => ⟨(A X n).smul_mem (h i).1 _, (same i m).smul (h i).1 _⟩
  rw [Prod.fst_sum, Prod.snd_sum, e] at this
  exact no (this.2.uniq val_zero)

variable (Y x) in
theorem exists_val : ∃ e : ((n × X.Φ → ℂ) → ℂ) →+ ℂ_[p], ∀ ⦃N y G⦄, Good Y x N → G ∈ A X n → Eig X N y G → Val Y x y G (e G) := by
  classical
  obtain ⟨N, gd, min⟩ := Nat.findX (good_at Y x).exists
  let _ : Module ℂ ℂ_[p] := X.ι.toModule
  let I := {t : _ × _ × _ // t.1 ∈ A X n ∧ Eig X N t.2.1 t.1 ∧ Val Y x t.2.1 t.1 t.2.2}
  have fac {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module ℂ U] [Module ℂ V] [Module ℂ W] (f : U →ₗ[ℂ] V)
      (g : U →ₗ[ℂ] W) (h : f.ker ≤ g.ker) : ∃ e : V →+ W, ∀ u, e (f u) = g u := by
    obtain ⟨r, hr⟩ := (f.ker.liftQ f le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    exact ⟨(f.ker.liftQ g h ∘ₗ r).toAddMonoidHom, fun u => congrArg (f.ker.liftQ g h) (LinearMap.congr_fun hr (f.ker.mkQ u))⟩
  obtain ⟨e, he⟩ := fac (Finsupp.linearCombination ℂ fun i : I => i.1.1) (Finsupp.linearCombination ℂ fun i : I => i.1.2.2)
    fun c => gd.indep (fun i : I => i.2) c.support c
  refine ⟨e, fun N' y G g m E => ?_⟩
  obtain ⟨u, hu⟩ := ((exists_coeffBound_twist_of_eigen m E).choose_spec g.1).has
  have v : Val Y x y G (u * ch Y (-y) x) := by rwa [Val, mul_right_comm u, mul_assoc u, coverCharacter_mul_neg, mul_one]
  have := he (.single ⟨(G, y, _), m, E.anti (not_lt.1 (min _ · g)), v⟩ 1)
  simp only [Finsupp.linearCombination_single, one_smul] at this
  rwa [this]

variable (Y x) in
def val : ((n × X.Φ → ℂ) → ℂ) →+ ℂ_[p] := (exists_val Y x).choose

theorem Good.val (g : Good Y x N) (m : G ∈ A X n) (e : Eig X N y G) : Val Y x y G (val Y x G) := (exists_val Y x).choose_spec g m e

theorem val_C (a : ℂ) : val Y x (fun _ => a) = X.ι a :=
  let ⟨_, g⟩ := (good_at Y x).exists; (g.val (G := fun _ => a) ((A X n).algebraMap_mem a) (eig_const a)).uniq (val_const a)

theorem val_mul (a : F ∈ A X n) (b : G ∈ A X n) : val Y x (F * G) = val Y x F * val Y x G := by
  obtain ⟨N, g⟩ := (good_at Y x).exists
  refine eig_ind N a (fun y F a e => ?_) (by simp +contextual [add_mul])
  refine eig_ind N b (fun y' G b e' => ?_) (by simp +contextual [mul_add])
  exact (g.val (mul_mem a b) (e.mul e')).uniq ((g.val a e).mul (g.val b e') a b)

theorem val_smul (m : G ∈ A X n) (a : ℂ) : val Y x (a • G) = X.ι a * val Y x G :=
  (val_mul (F := fun _ => a) ((A X n).algebraMap_mem a) m).trans (by rw [val_C])

theorem val_le (t : tors L = X.M n) (h : At X.ι L 0 G) : ‖val Y x G‖ ≤ 1 := not_lt.1 fun l => by
  obtain ⟨N, gd⟩ := (good_at Y x).exists
  obtain ⟨s, H⟩ := fourier t N
  have pow (m : ℕ) : ∃ F, At X.ι L 0 F ∧ val Y x G ^ m = val Y x F := by
    induction m with
    | zero => exact ⟨_, h.const (δ := 1) (by simp), by simp [val_C]⟩
    | succ m ih => obtain ⟨F, a, e⟩ := ih; exact ⟨F * G, a.mul h, by rw [pow_succ, e, val_mul (mem_A t a) (mem_A t h)]⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖X.ι s‖ l
  obtain ⟨F, a, e⟩ := pow m
  obtain ⟨I, _, y, g, hg, rfl⟩ := H F a
  rw [← norm_pow, e, map_sum] at hm
  refine hm.not_ge (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_)
  obtain ⟨a, e⟩ := hg i
  have c : ‖ch Y (-y i) x‖ ≤ 1 := (C.Rec.padicComplexIntegers₄ p).prod_mem fun _ _ => (C.Rec.Disc.mem_int.1 Y.E_mem).2 _
  rw [val_smul (mem_A t a), norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simpa [-norm_mul, mul_assoc, coverCharacter_mul_neg] using norm_mul_le_of_le ((gd.1 t a e).tail (by norm_num) (by norm_num) (gd.val (mem_A t a) e) 0) c

theorem val_hol (m : G ∈ A X n) : (val Y · G) ∈ (𝔾.ProductDisc n).hol := C.Rec.Disc.Approx.mem fun ρ h ε ε0 => by
  obtain ⟨N, gd⟩ := (good n Y h).exists
  have sum {I : Type} {s : Finset I} {f : I → (n → 𝔾.G) → ℂ_[p]} (h : ∀ i, f i ∈ (𝔾.ProductDisc n).hol) : (fun x => ∑ i ∈ s, f i x) ∈ (𝔾.ProductDisc n).hol :=
    Finset.sum_fn s f ▸ sum_mem fun i _ => h i
  have mul {f g} (h : f ∈ (𝔾.ProductDisc n).hol) (k : g ∈ (𝔾.ProductDisc n).hol) : (fun x => f x * g x) ∈ (𝔾.ProductDisc n).hol := mul_mem h k
  have const {c} : (fun _ => c) ∈ (𝔾.ProductDisc n).hol := C.Rec.Disc.const_mem trivial
  have hj (r G) : (fun x => jet X.ι (zco X Y x) r G) ∈ (𝔾.ProductDisc n).hol := by
    induction r generalizing G with
    | zero => simp only [jet]; exact const
    | succ r ih => simp only [jet]; exact mul const (sum fun b => mul (zCoord_mem_hol Y b) (ih _))
  refine eig_ind N m (fun y G m e => ?_) fun F _ G _ ⟨f, a, h⟩ ⟨g, b, k⟩ =>
    ⟨f + g, (𝔾.ProductDisc n).hol.add_mem a b, fun x l => CMTypeData.TowerAvatar.add_le (h x l) (k x l) _ (by simp; ring)⟩
  obtain ⟨B, hB⟩ := exists_coeffBound_twist_of_eigen m e
  obtain ⟨r, hr⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul B).eventually
    (ge_mem_nhds ((mul_zero B).trans_lt ε0))).exists
  refine ⟨fun x => (∑ m ∈ .range r, coeff m (tw y (zco X Y x) G)) * ch Y (-y) x, mul (sum fun m => ?_) ?_, fun x l => ?_⟩
  · simp only [tw, PowerSeries.coeff_mul, coeff_expSeries₃, ser, PowerSeries.coeff_mk]
    have : (fun x => zco X Y x ⬝ᵥ om X y) ∈ (𝔾.ProductDisc n).hol := sum fun b => mul (zCoord_mem_hol Y b) const
    exact sum fun i => mul (hj _ _) (mul const (pow_mem (neg_mem this) i.2))
  · unfold ch; rw [← Finset.prod_fn]; exact prod_mem fun i _ => hol_proj (hol_E Y _) i
  have c : ‖ch Y (-y) x‖ ≤ 1 := (C.Rec.padicComplexIntegers₄ p).prod_mem fun _ _ => (C.Rec.Disc.mem_int.1 Y.E_mem).2 _
  simpa only [sub_mul, mul_assoc, coverCharacter_mul_neg, mul_one] using
    norm_mul_le_of_le (((hB (gd x l).1).tail (by norm_num) (by norm_num) ((gd x l).val m e) r).trans hr) c

end ArtinSoluble.Z.K.ResidueDiscCover.FT
