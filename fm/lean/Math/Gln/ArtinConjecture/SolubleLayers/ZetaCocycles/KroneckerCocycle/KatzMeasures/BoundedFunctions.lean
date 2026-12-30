import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.IntegralDifferentials
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.ChartGluing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.IntegerAction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
open ResidueDiscFormalGroup (At Per Gd Den)
open WeilPairingLegendre (der)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]
variable {δ δ' : kˣ} {x y : n → k}

def sc (δ : k) : (n × X.Φ → ℂ) →ₗ[ℂ] n × X.Φ → ℂ := .mulLeft ℂ fun a => a.2.1 δ
theorem emb_apply (y : n → k) (a) : emb X.Φ y a = a.2.1 (y a.1) := rfl
theorem sc_emb (δ : k) (y : n → k) : sc X δ (emb X.Φ y) = emb X.Φ (δ • y) := by ext; simp [sc, emb_apply]
theorem sc_single (δ : k) (j : n × X.Φ) : sc X δ (Pi.single j 1) = j.2.1 δ • Pi.single j 1 := by ext; simp +contextual [sc, Pi.single_apply]

variable (n) in
def lat (δ : kˣ) : Submodule ℤ (n × X.Φ → ℂ) := (stdLat X.Φ n).comap ((sc X δ).restrictScalars ℤ)

theorem emb_mem : emb X.Φ y ∈ lat X n δ ↔ ∀ i, IsIntegral ℤ (δ * y i) := by simp [lat, sc_emb, WeilPairingLegendre.mem_std]

theorem lat_rat {z} (h : z ∈ lat X n δ) : ∃ y, emb X.Φ y = z := by
  obtain ⟨y, e⟩ := WeilPairingLegendre.forall_std X (P := fun z => ∃ y, emb X.Φ y = z) (fun y _ => ⟨y, rfl⟩) _ h
  exact ⟨δ.1⁻¹ • y, by rw [← sc_emb, e]; ext; simp [sc]⟩

theorem lat_le (h : IsIntegral ℤ (δ.1 / δ'.1)) : lat X n δ' ≤ lat X n δ := fun z m => by
  obtain ⟨y, rfl⟩ := lat_rat X m
  exact (emb_mem X).2 fun i => by simpa [← mul_assoc] using h.mul ((emb_mem X).1 m i)

variable (n) in
theorem level (δ : kˣ) : X.IsLevel (lat X n δ) := by
  have s := X.isLevel_std (n := n)
  have t : tors (lat X n δ) = X.M n := by
    ext z; constructor
    · rintro ⟨m, ne, h⟩
      obtain ⟨y, e⟩ := lat_rat X h
      exact ⟨(m : k)⁻¹ • y, by rw [← sc_emb, e]; ext; simp [sc, ne]⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨m, ne, h⟩ := s.tors.superset ⟨δ.1 • y, rfl⟩
      rw [← sc_emb, ← map_nsmul] at h; exact ⟨m, ne, h⟩
  obtain ⟨m, ne, i⟩ := WeilPairingLegendre.exists_den X δ.1⁻¹
  refine ⟨s.lat.of_nsmul ne (fun z h => ?_) fun z h => t ▸ s.tors.subset (mem_tors h), t, fun a y h => (emb_mem X).2 fun i => ?_⟩
  · obtain ⟨y, rfl⟩ := lat_rat X h
    rw [← map_nsmul, WeilPairingLegendre.mem_std]; intro j; simpa [mul_assoc] using i.mul ((emb_mem X).1 h j)
  · simpa [mul_left_comm] using a.isIntegral_coe.mul ((emb_mem X).1 h i)

instance : Gd X.ι (lat X n δ) := ResidueDiscFormalGroup.gd X (level X n δ).lat (level X n δ).tors

theorem emb_tors (y : n → k) : emb X.Φ y ∈ tors (lat X n δ) := (level X n δ).tors.superset ⟨y, rfl⟩

theorem conn_disc (h : emb X.Φ y ∈ ResidueDiscFormalGroup.conn X.ι (lat X n δ)) (i) : δ * y i ∈ WeilPairingLegendre.disc X := fun w hw =>
  ((ResidueDiscFormalGroup.conn_iff (X := X) (level X n δ)).1 h w hw).imp fun a h => ⟨h.1, (WeilPairingLegendre.mem_std X).2 fun _ => by simpa [mul_left_comm] using (emb_mem X).1 h.2 i⟩

variable {X} {F G : (n × X.Φ → ℂ) → ℂ} {Z : Set (n → Af k)} {c d : ℂ}

theorem der_le (hX : X.mixed = ∅) {s} (h : At X.ι (lat X n δ) s G) (j) : ‖X.ι (der (Pi.single j 1) G s)‖ ≤ ‖X.Ω j.2 * X.ι (j.2.1 δ)‖ := by
  obtain ⟨per, c, m, d⟩ := h.zero.pull (L₁ := stdLat X.Φ Unit) (sc X δ.1⁻¹ ∘ₗ WeilPairingLegendre.inj X j.1) (WeilPairingLegendre.forall_pt X fun y i => by
    rw [LinearMap.comp_apply, WeilPairingLegendre.inj_pt, sc_emb, emb_mem]; intro a
    by_cases e : a = j.1 <;> simp [e, i, isIntegral_zero])
  have : ‖X.ι (ResidueDiscFormalGroup.dd _ ((), j.2))‖ ≤ _ := der_le_one X hX (WeilPairingLegendre.Fn.of_isFn d.isFn (singleton_subset_iff.2 m)) per j.2
  rw [ResidueDiscFormalGroup.differentialAtZero_comp_linearMap h.zero, ← ResidueDiscFormalGroup.fderiv_eq, LinearMap.comp_apply, WeilPairingLegendre.inj_dir, sc_single, fderiv_comp_add_right] at this
  rw [norm_mul, ← inv_mul_le_iff₀' (by simp)]
  simpa using this

variable (X Z) in
def pts : Set (n × X.Φ → ℂ) := emb X.Φ '' (X.co ⁻¹' Z)

theorem isOpen_fin (hZ : X.IsFin Z) : IsOpen Z := by
  obtain ⟨Z₀, -, o, rfl⟩ := hZ
  refine isOpen_iff_eventually.2 fun x ⟨z, m, e⟩ => ?_
  filter_upwards [((continuous_sub_right (x - z)).tendsto' x z (by simp)).eventually (o.mem_nhds m)] with y h using ⟨_, h, by simpa⟩

theorem finMod (hZ : X.IsFin Z) (δ) : FinMod X.ι (lat X n δ) (pts X Z) := by
  classical
  obtain ⟨Z₀, c, o, e⟩ := hZ
  obtain ⟨S, sc, so, sm⟩ := CMTypeData.TowerAvatar.exists_sub (CMTypeData.TowerAvatar.small (level X n δ).tors)
  obtain ⟨L, -, l1, l2⟩ := X.exists_level S sc so
  obtain ⟨s, hs⟩ := c.elim_finite_subcover (fun x : X.co ⁻¹' Z => (· - X.co x.1) ⁻¹' S) (fun _ => so.preimage (continuous_sub_right _)) fun z m => by
    obtain ⟨x, a, b⟩ := (CMTypeData.TowerAvatar.dense_co (X := X)).exists_mem_open (o.inter (so.preimage (continuous_sub_left z))) ⟨z, m, by simp⟩
    exact mem_iUnion.2 ⟨⟨x, e.superset ⟨_, a, by rw [sub_self]; exact fun _ _ _ => rfl⟩⟩, b⟩
  refine ⟨s.image fun x => ⟨_, x.1, x.2, rfl⟩, forall_mem_image.2 fun y hy => ?_⟩
  obtain ⟨z, m, a⟩ := e.subset hy
  obtain ⟨x, hx, b⟩ := mem_iUnion₂.1 (hs m)
  refine ⟨_, Finset.mem_image_of_mem _ hx, ?_⟩
  rw [← map_sub, ResidueDiscFormalGroup.conn_iff (X := X) (level X n δ)]
  exact fun w hw => ((l2 (y - x)).2 ⟨_, b, by simpa⟩ w hw).imp fun a h => ⟨h.1, CMTypeData.TowerAvatar.at_co (P := (emb X.Φ · ∈ lat X n δ)) (sm _ ((l1 _).1 h.2))⟩

variable (X Z) in
structure ChartAround where
  {L : Submodule ℤ (n × X.Φ → ℂ)}
  tors : tors L = X.M n
  c : Chart X.ι L
  sub : Z ⊆ X.tube c

instance : Preorder (ChartAround X Z) := .lift fun N => (N.c.gen, X.tube N.c)

instance : IsDirected (ChartAround X Z) (· ≥ ·) := ⟨fun a b =>
  let ⟨d, t, g⟩ := CMTypeData.TowerAvatar.exists_inter a.tors b.tors a.c b.c
  ⟨⟨CMTypeData.TowerAvatar.tors_inf' a.tors b.tors, d, t ▸ subset_inter a.sub b.sub⟩, ⟨g.le.trans inf_le_left, t.ge.trans inf_le_left⟩,
    g.le.trans inf_le_right, t.ge.trans inf_le_right⟩⟩

theorem ChartAround.isTube (N : ChartAround X Z) : X.IsTube (X.tube N.c) := ⟨_, N.tors, _, rfl⟩
theorem ChartAround.gen (N : ChartAround X Z) (h : X.co y ∈ Z) : emb X.Φ y ∈ N.c.gen := N.c.tube_subset_gen ((CMTypeData.co_mem_tube N.tors _ _).1 (N.sub h))

theorem ChartAround.an (N : ChartAround X Z) (h : F ∈ natAlg (X.M n) N.c.gen) {z} (hz : z ∈ N.c.gen) : AnalyticAt ℂ F z := by
  have o := N.c.isAff.isOpen.mem_nhds hz
  induction h using Algebra.adjoin_induction with
  | mem G h =>
    obtain ⟨L, -, h | ⟨H, -, θ, t, v, e⟩⟩ := h
    · exact h.analyticAt o
    · exact ((WeilPairingLegendre.analyticAt_directionalDeriv₃ (t.1 z) v).div (t.1 z) (e z hz).1).congr (eventually_of_mem o fun y hy => (e y hy).2.symm)
  | algebraMap => exact analyticAt_const
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

theorem ChartAround.value (N : ChartAround X Z) (h : IsReg (lat X n δ) N.c.gen G) {x} (hx : x ∈ X.tube N.c) :
    ∀ᶠ y in CMTypeData.TowerAvatar.fl X x, emb X.Φ y ∈ N.c.tube ∧ X.padicAvatar₂ G x = X.ι (G (emb X.Φ y)) := by
  have t := (level X n δ).tors
  have ev := (CMTypeData.TowerAvatar.ev_tube N.tors).1 hx
  filter_upwards [ev, CMTypeData.TowerAvatar.cauchy t x] with y m c
  refine ⟨m, tendsto_nhds_unique_of_eventuallyEq ((CMTypeData.TowerAvatar.isNat N.tors (h.mem_natAlg t)).tendsto x hx) tendsto_const_nhds ?_⟩
  filter_upwards [ev, c] with z a b
  rw [← CMTypeData.avatar_co_eq_padicAvatarAtRational N.tors _ (h.mem_natAlg t) a, CMTypeData.avatar_co_eq_of_isReg N.tors _ t h a,
    ← h.periodic b (N.c.tube_subset_gen m) (by simpa using N.c.tube_subset_gen a)]; simp

variable (X Z) in
def SemilocalLevelRing (δ : kˣ) : Subring ((n × X.Φ → ℂ) → ℂ) :=
  (⨅ y : X.co ⁻¹' Z, (ResidueDiscFormalGroup.stalkAt X.ι (emb_tors X (δ := δ) y.1)).toSubring).copy {G | ∀ y, X.co y ∈ Z → At X.ι (lat X n δ) (emb X.Φ y) G}
    (by ext; rw [SetLike.mem_coe, Subring.mem_iInf, Subtype.forall]; rfl)

theorem const_mem_semilocalLevelRing (h : ‖X.ι c‖ ≤ 1) : (fun _ => c) ∈ SemilocalLevelRing X Z δ := fun y _ => ResidueDiscFormalGroup.at_const (emb_tors X y) h
theorem semilocalLevelRing_mono (i : IsIntegral ℤ (δ.1 / δ'.1)) (h : G ∈ SemilocalLevelRing X Z δ) : G ∈ SemilocalLevelRing X Z δ' := fun y m => At.comp .id (fun _ a => lat_le X i a) (h y m) (emb_tors X y)

variable (X) in
def Fits (d : ℂ) (δ : kˣ) : Prop := ∀ σ, ‖X.ι d‖ * ‖X.Ω σ * X.ι (σ.1 δ)‖ ≤ 1

theorem smul_der_mem_boundedRing (hX : X.mixed = ∅) (f : Fits X d δ) (h : G ∈ SemilocalLevelRing X Z δ) (j) : d • der (Pi.single j 1) G ∈ SemilocalLevelRing X Z δ := fun y m =>
  (at_der (v := d • Pi.single j 1) (fun s a => by
    rw [der, _root_.map_smul, smul_eq_mul, map_mul]; exact (norm_mul_le_of_le le_rfl (der_le hX a j)).trans (f _)) (h y m)).of_eq fun _ => _root_.map_smul ..

variable [hZ : Fact (X.IsFin Z)]

def nb (c : Chart X.ι (lat X n δ)) (h : pts X Z ⊆ c.tube) : ChartAround X Z := ⟨(level X n δ).tors, c, fun _ m => (CMTypeData.TowerAvatar.ev_tube (level X n δ).tors).2
  (eventually_of_mem (preimage_mem_comap ((isOpen_fin hZ.out).mem_nhds m)) fun y a => h ⟨y, a, rfl⟩)⟩

theorem ev_chart (c : Chart X.ι (lat X n δ)) (h : pts X Z ⊆ c.tube) : ∀ᶠ N : ChartAround X Z in atBot, N.c.gen ⊆ c.gen ∧ ∀ y, emb X.Φ y ∈ N.c.tube → emb X.Φ y ∈ c.tube :=
  (eventually_le_atBot (nb c h)).mono fun N le => ⟨le.1, fun y m => (CMTypeData.co_mem_tube (level X n δ).tors c y).1 (le.2 ((CMTypeData.co_mem_tube N.tors _ y).2 m))⟩

theorem exists_chart_of_mem_boundedRing (h : G ∈ SemilocalLevelRing X Z δ) : ∃ c : Chart X.ι (lat X n δ), pts X Z ⊆ c.tube ∧ Den c G :=
  (glue (Model.isGood X (level X n δ).tors) (finMod hZ.out δ) (Den · G) (forall_mem_image.2 fun y m => (h y m).ex)).imp fun _ a => ⟨a.1, a.2.2.2 G fun _ => id⟩

instance : Nonempty (ChartAround X Z) := let ⟨c, h, _⟩ := exists_chart_of_mem_boundedRing (SemilocalLevelRing X Z 1).one_mem; ⟨nb c h⟩

theorem eventually_isReg_of_mem_boundedRing (h : G ∈ SemilocalLevelRing X Z δ) : ∀ᶠ N : ChartAround X Z in atBot, IsReg (lat X n δ) N.c.gen G :=
  let ⟨c, s, d⟩ := exists_chart_of_mem_boundedRing h; (ev_chart c s).mono fun _ a => d.isFn.isReg.subset a.1

variable (X Z F) in
def Bd : Prop := ∀ᶠ N : ChartAround X Z in atBot, F ∈ natAlg (X.M n) N.c.gen ∧ ∀ x ∈ X.tube N.c, ‖X.padicAvatar₂ F x‖ ≤ 1

theorem bounded_of_mem_semilocalLevelRing (h : G ∈ SemilocalLevelRing X Z δ) : Bd X G Z := by
  obtain ⟨c, s, d⟩ := exists_chart_of_mem_boundedRing h
  filter_upwards [ev_chart c s, eventually_isReg_of_mem_boundedRing h] with N a r
  exact ⟨r.mem_natAlg (level X n δ).tors, fun x m => let ⟨y, t, e⟩ := (N.value r m).exists; e ▸ d.isFn.norm_le (a.2 y t)⟩

variable (X Z d) in
inductive HasBoundedDerivatives : ((n × X.Φ → ℂ) → ℂ) → Prop
  | rg {δ G : _} : Fits X d δ → G ∈ SemilocalLevelRing X Z δ → HasBoundedDerivatives G
  | add {F G : _} : HasBoundedDerivatives F → HasBoundedDerivatives G → HasBoundedDerivatives (F + G)
  | mul {F G : _} : HasBoundedDerivatives F → HasBoundedDerivatives G → HasBoundedDerivatives (F * G)
  | congr {F G : _} : HasBoundedDerivatives F → (∀ᶠ N : ChartAround X Z in atBot, EqOn F G N.c.gen) → HasBoundedDerivatives G
  | prim {F : _} : Bd X F Z → (∀ j, HasBoundedDerivatives (d • der (Pi.single j 1) F)) → HasBoundedDerivatives F

theorem HasBoundedDerivatives.bd (h : HasBoundedDerivatives X Z d F) : Bd X F Z := by
  induction h with
  | rg _ h => exact bounded_of_mem_semilocalLevelRing h
  | prim h => exact h
  | add _ _ a b =>
    filter_upwards [a, b] with N a b
    refine ⟨add_mem a.1 b.1, fun x m => ?_⟩
    obtain ⟨e, he, -⟩ := CMTypeData.exists_hom_eq_avatar N.tors _ m
    have := e.map_add ⟨_, a.1⟩ ⟨_, b.1⟩
    simp only [he] at this
    exact (congrArg norm this).trans_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a.2 x m) (b.2 x m)))
  | mul _ _ a b =>
    filter_upwards [a, b] with N a b
    refine ⟨mul_mem a.1 b.1, fun x m => ?_⟩
    obtain ⟨e, he, -⟩ := CMTypeData.exists_hom_eq_avatar N.tors _ m
    have := e.map_mul ⟨_, a.1⟩ ⟨_, b.1⟩
    simp only [he] at this
    exact (congrArg norm this).trans_le ((norm_mul_le_of_le (a.2 x m) (b.2 x m)).trans (one_mul _).le)
  | @congr F G _ b a =>
    filter_upwards [a, b] with N a b
    have z : EqOn (G - F) 0 N.c.gen := fun z h => sub_eq_zero.2 (b h).symm
    have g := add_mem (((N.c.isAff.isReg_const 0).congr z.symm).mem_natAlg N.tors) a.1
    rw [sub_add_cancel] at g
    refine ⟨g, fun x m => ?_⟩
    obtain ⟨e, he, -, e0⟩ := CMTypeData.exists_hom_eq_avatar N.tors _ m
    have := e0 (⟨G, g⟩ - ⟨F, a.1⟩) z
    rw [map_sub, he, he, sub_eq_zero] at this
    exact (congrArg norm this).trans_le (a.2 x m)

theorem HasBoundedDerivatives.deriv (hX : X.mixed = ∅) (h : HasBoundedDerivatives X Z d F) (j) : HasBoundedDerivatives X Z d (d • der (Pi.single j 1) F) := by
  induction h with
  | rg f h => exact .rg f (smul_der_mem_boundedRing hX f h j)
  | prim _ h => exact h j
  | add f g a b =>
    refine (a.add b).congr ?_
    filter_upwards [f.bd, g.bd] with N f g z m
    simp [der, fderiv_add (N.an f.1 m).differentiableAt (N.an g.1 m).differentiableAt, mul_add]
  | mul f g a b =>
    refine ((f.mul b).add (g.mul a)).congr ?_
    filter_upwards [f.bd, g.bd] with N f g z m
    simp [der, fderiv_mul (N.an f.1 m).differentiableAt (N.an g.1 m).differentiableAt, mul_add]
  | congr _ e a => exact a.congr (e.mono fun N e z m => by simp [der, (e.eventuallyEq_of_mem (N.c.isAff.isOpen.mem_nhds m)).fderiv_eq])

variable (X) in
def kappa (σ : X.Φ) : ℂ_[p] := X.Ω σ / X.ι (2 * π * Complex.I)

omit hZ in
variable (X) in
theorem zeta_std (j : n × X.Φ) : ∃ q : ℂ, q ≠ 0 ∧ ∀ s : Finset (n → k), ∃ (c : Chart X.ι (stdLat X.Φ n)) (v : _), (∀ y ∈ s, emb X.Φ y ∈ c.tube) ∧
    (∀ l, π * herm c.H v l = q * star (l j)) ∧ (∀ z ∈ c.tube, ‖X.ι (der v c.θ z / c.θ z) + (kappa X j.2 - 1) * X.ι (q * star (z j))‖ ≤ 1) ∧
    ∀ i, c.IsFn (der (Pi.single i 1) (der v c.θ / c.θ)) := by
  have st := X.isLevel_std (n := n)
  obtain ⟨H, pol⟩ := X.exists_pol st.lat st.tors
  obtain ⟨c₀, h₀, z⟩ := X.exists_unit_two st.tors pol {0}
  obtain ⟨v, hv⟩ : ∃ v, v ᵥ* c₀.H = Pi.single j 1 := vecMul_surjective_iff_isUnit.2 c₀.pol.pos.isUnit _
  obtain ⟨C, hC⟩ := WeilPairingLegendre.bounded X st.tors c₀ (by simpa using z) v
  obtain ⟨N, n1, n2⟩ := (((WeilPairingLegendre.geom p (‖X.ι 2‖ * C)).eventually_le_const one_pos).and
    (eventually_all.2 fun i => hess_int (Model.isGood X st.tors) c₀.pol v (Pi.single i 1))).exists
  refine ⟨2 * p ^ N * π, by simp [hp.out.ne_zero], fun s => ?_⟩
  obtain ⟨c, h, m⟩ := X.exists_unit_two st.tors pol s
  rw [h₀, ← h] at hv hC n2
  refine ⟨c, (2 * p ^ N : ℂ) • v, m, fun l => ?_, fun z t => ?_, fun i => ⟨2, _, (two_nsmul c.H).symm ▸ n2 i _ c.int, fun z (g : c.θ z ≠ 0) => ?_⟩⟩
  · rw [herm_smul_left, herm, dotProduct_mulVec, hv]; simp; ring
  · have := hC _ c.int z t.1
    rw [WeilPairingLegendre.lam, hv, Fintype.sum_eq_single j fun i e => by simp [e], ← div_mul_cancel₀ (normalisedValue _ (der v c.θ) z) (ResidueDiscFormalGroup.ne_of_norm t.2), normalizedValue_div,
      map_mul, ← add_mul, norm_mul, t.2, mul_one, ← kappa] at this
    refine le_trans (le_of_eq_of_le (congrArg norm ?_) (norm_mul_le_of_le (norm_mul_le_of_le (le_refl ‖X.ι 2‖) this)
      (show ‖(p : ℂ_[p]) ^ N‖ ≤ _ by rw [norm_pow, WeilPairingLegendre.norm_p]))) n1
    simp [der]; ring
  · have an := c.int.mem.1 z
    rw [WeilPairingLegendre.der_div (WeilPairingLegendre.analyticAt_directionalDeriv₃ an _) an g, show der ((2 * p ^ N : ℂ) • v) c.θ = (2 * p ^ N : ℂ) • der v c.θ from funext fun _ => _root_.map_smul ..,
      der, fderiv_const_smul (WeilPairingLegendre.analyticAt_directionalDeriv₃ an v).differentiableAt]
    simp [hess, der]; ring

theorem exists_reps (δ : kˣ) : ∃ s : Finset (n → k), ∀ y, X.co y ∈ Z → ∃ x ∈ s, emb X.Φ y - emb X.Φ x ∈ ResidueDiscFormalGroup.conn X.ι (lat X n δ) := by
  classical
  obtain ⟨s, hs⟩ := finMod hZ.out δ
  choose f _ hf using fun z : pts X Z => z.2
  exact ⟨s.image f, fun y m => let ⟨x, a, b⟩ := hs _ ⟨y, m, rfl⟩; ⟨_, Finset.mem_image_of_mem f a, by rwa [hf]⟩⟩

variable (X Z) in
theorem exists_zeta (j : n × X.Φ) : ∃ q : ℂ, q ≠ 0 ∧ ∀ d δ, Fits X d δ → (∀ σ : X.Φ, ‖X.ι (d * σ.1 δ)‖ ≤ 1) → ∃ F, HasBoundedDerivatives X Z d F ∧ ∀ z ∈ pts X Z,
    (∀ l ∈ lat X n δ, F (z + l) = F z + q * star (j.2.1 δ) * star (l j)) ∧ ‖X.ι (F z) + (kappa X j.2 - 1) * X.ι (q * star (j.2.1 δ) * star (z j))‖ ≤ 1 := by
  classical
  obtain ⟨q, q0, H⟩ := zeta_std X j
  refine ⟨q, q0, fun d δ f le => ?_⟩
  obtain ⟨s, hs⟩ := exists_reps (X := X) (Z := Z) δ
  obtain ⟨c, v, m, per, bd, fn⟩ := H (s.image (δ.1 • ·))
  obtain ⟨e, eθ, et⟩ : ∃ e : Chart X.ι (lat X n δ), e.θ = c.θ ∘ sc X δ ∧ ∀ y, emb X.Φ y ∈ e.tube ↔ sc X δ (emb X.Φ y) ∈ c.tube := by
    refine ⟨c.comap (sc X δ).toMatrix' (fun a b h => by simpa [sc, funext_iff] using h) (level X n δ).lat (by simp [lat]), by ext; simp [Chart.comap],
      fun y => and_congr (iff_of_true (emb_tors X y) (X.isLevel_std.tors.superset ⟨_, (sc_emb X δ y).symm⟩)) ?_⟩
    unfold Chart.comap; dsimp only; rw [normalizedValue_comp_mulVec, LinearMap.toMatrix'_mulVec]
  have sub : pts X Z ⊆ e.tube := forall_mem_image.2 fun y hy => by
    obtain ⟨x, a, b⟩ := hs y hy
    simpa using ResidueDiscFormalGroup.add_tube ((et x).2 (sc_emb X δ x ▸ m _ (Finset.mem_image_of_mem _ a))) b
  let F := (der v c.θ / c.θ) ∘ sc X δ
  have key (y) (t : emb X.Φ y ∈ e.tube) : (∀ l ∈ lat X n δ, F (emb X.Φ y + l) = F (emb X.Φ y) + q * star (j.2.1 δ) * star (l j)) ∧
      ‖X.ι (F (emb X.Φ y)) + (kappa X j.2 - 1) * X.ι (q * star (j.2.1 δ) * star (emb X.Φ y j))‖ ≤ 1 := by
    have a (l : n × X.Φ → ℂ) : q * star (j.2.1 δ) * star (l j) = q * star (sc X δ l j) := by simp [sc, mul_assoc]
    simp only [a]
    rw [et] at t
    refine ⟨fun l (hl : sc X δ l ∈ stdLat X.Φ n) => ?_, bd _ t⟩
    have := congrArg₂ (fun f g : _ → ℂ => f (sc X δ (emb X.Φ y)) / g (sc X δ (emb X.Φ y))) (WeilPairingLegendre.shift_der (v := v) c.int.mem hl) (c.int.mem.2 _ hl)
    simp only [shift_apply, mul_div_mul_left _ _ (Complex.exp_ne_zero _), per] at this
    simpa [F, add_div, show c.θ _ ≠ 0 from c.tube_subset_gen t] using this
  refine ⟨F, .prim ((ev_chart e sub).mono fun N a => ?_) fun i => ?_, forall_mem_image.2 fun y h => key y (sub ⟨y, h, rfl⟩)⟩
  · have mem : F ∈ natAlg (X.M n) N.c.gen := Algebra.subset_adjoin ⟨_, (level X n δ).tors, .inr ⟨_, e.pol, _, e.int.mem, sc X δ.1⁻¹ v, fun z h => ⟨a.1 h, by
      rw [eθ, ← der, WeilPairingLegendre.der_comp _ (c.int.mem.1 _), show sc X δ (sc X δ.1⁻¹ v) = v by ext; simp [sc]]; rfl⟩⟩⟩
    clear_value F
    refine ⟨mem, fun x hx => le_of_tendsto ((CMTypeData.TowerAvatar.isNat N.tors mem).tendsto x hx).norm (((CMTypeData.TowerAvatar.ev_tube N.tors).1 hx).mono fun y t => ?_)⟩
    obtain ⟨k1, k2⟩ := key y (a.2 y t)
    rw [CMTypeData.TowerAvatar.IsPoly.padicAvatarAtRational_eq_eval (L := lat X n δ) (P := .C (F (emb X.Φ y)) + .C (q * star (j.2.1 δ)) * (.X j - .C (star (emb X.Φ y j))))
      (fun l hl => by simp [k1 l hl]) (level X n δ).tors]
    refine le_of_eq_of_le (congrArg norm ?_) k2
    simp [CMTypeData.TowerAvatar.pt, kappa]; ring
  · refine (HasBoundedDerivatives.rg f fun y h => (At.comp (sc X δ) (fun _ => id) (ResidueDiscFormalGroup.at_ind (fn i) ((et y).1 (sub ⟨y, h, rfl⟩))) (emb_tors X y)).smul (le i.2)).congr
      ((ev_chart e sub).mono fun N a z h => ?_)
    have g : sc X δ z ∈ c.gen := (congrFun eθ z).symm.trans_ne (a.1 h)
    have an := c.int.mem.1 (sc X δ z)
    rw [Pi.smul_apply, WeilPairingLegendre.der_comp _ ((WeilPairingLegendre.analyticAt_directionalDeriv₃ an v).div an g), sc_single]
    simp [g, der, mul_assoc]

end ArtinSoluble.Z.K.Katz
