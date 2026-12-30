import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.BoundedFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.TeichmullerCharacters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
open ResidueDiscFormalGroup (At Per Gd Den)
open WeilPairingLegendre (der etr)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]
variable {δ : kˣ} {x y : n → k} {F G : (n × X.Φ → ℂ) → ℂ} (Z : Set (n → Af k)) {r : ℕ} {a b a' b' : ℂ_[p]} {ε : ℝ}

theorem ule (h : ‖a‖ ≤ ε) (h' : ‖b‖ ≤ ε) : ‖a + b‖ ≤ ε := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
theorem ultrametric_norm_sub_trans (h : ‖a - b‖ ≤ ε) (h' : ‖b - a'‖ ≤ ε) : ‖a - a'‖ ≤ ε := by simpa using ule h h'
theorem ultrametric_norm_le_of_norm_sub_le (h : ‖a - b‖ ≤ ε) (h' : ‖b‖ ≤ ε) : ‖a‖ ≤ ε := by simpa using ule h h'
theorem umul (h : ‖a‖ ≤ 1) (h' : ‖b‖ ≤ ε) : ‖a * b‖ ≤ ε := by simpa using norm_mul_le_of_le h h'
theorem ultrametric_norm_mul_sub_mul_le (l : ε ≤ 1) (ha : ‖a'‖ ≤ 1) (hb : ‖b'‖ ≤ 1) (h : ‖a - a'‖ ≤ ε) (h' : ‖b - b'‖ ≤ ε) : ‖a * b - a' * b'‖ ≤ ε :=
  (congrArg norm (by ring)).trans_le (ule (umul (ultrametric_norm_le_of_norm_sub_le (h.trans l) ha) h') (umul hb h))
theorem rad_le : (p : ℝ)⁻¹ ^ r ≤ 1 := pow_le_one₀ (by positivity) WeilPairingLegendre.inv_p_lt.le
theorem witt_le (h : a ∈ Witt p) : ‖a‖ ≤ 1 := wittSubring_le_integers h

variable (p r) in
def WittNeighbourhood : Subring ℂ_[p] where
  carrier := {z | ∃ w ∈ Witt p, ‖z - w‖ ≤ (p : ℝ)⁻¹ ^ r}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  one_mem' := ⟨1, one_mem _, by simp⟩
  neg_mem' := fun ⟨w, m, h⟩ => ⟨-w, neg_mem m, by rwa [neg_sub_neg, norm_sub_rev]⟩
  add_mem' := fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => ⟨_, add_mem m m', by rw [add_sub_add_comm]; exact ule h h'⟩
  mul_mem' := fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => ⟨_, mul_mem m m', ultrametric_norm_mul_sub_mul_le rad_le (witt_le m) (witt_le m') h h'⟩

theorem pow_near (l : ε ≤ 1) (g : (p : ℝ)⁻¹ ≤ ε) (hb : b ∈ Witt p) (h : ‖a - b‖ ≤ ε) (N : ℕ) : ‖a ^ p ^ N - b ^ p ^ N‖ ≤ ε * ε ^ N := by
  have e0 := (norm_nonneg _).trans h
  induction N with
  | zero => simpa
  | succ N ih =>
    have s := ih.trans (mul_le_of_le_one_right e0 (pow_le_one₀ e0 l))
    obtain ⟨⟨c, w, m, hc⟩, e⟩ := exists_add_pow_prime_eq (R := WittNeighbourhood p 0) hp.out ⟨a ^ p ^ N - b ^ p ^ N, 0, zero_mem _, by simpa using s.trans l⟩
      ⟨b ^ p ^ N, _, pow_mem hb (p ^ N), by simp⟩
    replace e : (a ^ p ^ N - b ^ p ^ N + b ^ p ^ N) ^ p = (a ^ p ^ N - b ^ p ^ N) ^ p + (b ^ p ^ N) ^ p + p * (a ^ p ^ N - b ^ p ^ N) * b ^ p ^ N * c :=
      congrArg Subtype.val e
    have : ‖(a ^ p ^ N - b ^ p ^ N) ^ p‖ ≤ ε * (ε * ε ^ N) := by
      rw [norm_pow]; exact (pow_le_pow_of_le_one (norm_nonneg _) (s.trans l) hp.out.two_le).trans (by rw [sq]; gcongr)
    rw [pow_succ' ε]
    exact (congrArg norm (by linear_combination e)).trans_le (ule this (umul (ultrametric_norm_le_of_norm_sub_le (hc.trans rad_le) (witt_le m))
      (umul (witt_le (pow_mem hb (p ^ N))) (norm_mul_le_of_le (WeilPairingLegendre.norm_p.trans_le g) ih))))

def nf : Filter (n → Af k) := (atBot : Filter (ChartAround X Z)).bind fun N => 𝓟 (X.tube N.c)
def et : Filter (n → k) := (nf X Z ⊓ 𝓟 (zeroAt X.conn)).bind (CMTypeData.TowerAvatar.fl X)

def NearWittFunctions (δ : kˣ) (P : Prop) (r : ℕ) : Subring ((n × X.Φ → ℂ) → ℂ) where
  carrier := {G | G ∈ SemilocalLevelRing X Z δ ∧ (P → ∀ᶠ y in et X Z, G (emb X.Φ y) ∈ (WittNeighbourhood p r).comap X.ι)}
  zero_mem' := ⟨zero_mem _, fun _ => .of_forall fun _ => zero_mem _⟩
  one_mem' := ⟨one_mem _, fun _ => .of_forall fun _ => one_mem _⟩
  neg_mem' h := ⟨neg_mem h.1, fun e => (h.2 e).mono fun _ => neg_mem⟩
  add_mem' h g := ⟨add_mem h.1 g.1, fun e => (g.2 e).mp ((h.2 e).mono fun _ => add_mem)⟩
  mul_mem' h g := ⟨mul_mem h.1 g.1, fun e => (g.2 e).mp ((h.2 e).mono fun _ => mul_mem)⟩

def Etale (δ : k) (x : n → k) : Prop := ∀ i, ∀ σ ∈ X.Φ, ‖X.ι (σ (δ * x i))‖ ≤ 1

variable {X Z}

theorem core_eq (hX : X.mixed = ∅) (U : Set (n → Af k)) : X.core U = U := by simp [CMTypeData.core, hX, zeroAt]
theorem ChartAround.mem (N : ChartAround X Z) : X.tube N.c ∈ nf X Z := eventually_bind.2 ((eventually_le_atBot N).mono fun _ h => h.2)

theorem ChartAround.of_et (N : ChartAround X Z) {P : (n → k) → Prop} (h : ∀ x ∈ X.tube N.c, x ∈ zeroAt X.conn → ∀ᶠ y in CMTypeData.TowerAvatar.fl X x, P y) : ∀ᶠ y in et X Z, P y :=
  eventually_bind.2 (eventually_inf_principal.2 (eventually_of_mem N.mem h))

theorem ev_etale (δ : k) {x : n → Af k} (z : x ∈ zeroAt X.conn) : ∀ᶠ y in CMTypeData.TowerAvatar.fl X x, Etale X δ y := by
  refine eventually_all.2 fun i => (eventually_all_finset _).2 fun σ m => ?_
  obtain ⟨w, hw, -⟩ := Ad.existsUnique_induces X.ι σ
  obtain ⟨e, -, e1, -, e2⟩ := Ad.padicEmb_spec hw
  have := (((Ad.continuous_padicEmb X.ι σ).comp ((continuous_apply i).const_mul (algebraMap k _ δ * X.b.1))).tendsto' x 0
    ((e2 _).trans ((map_eq_zero e).2 (mul_eq_zero_of_right _ (z i w ⟨σ, m, hw⟩))))).comp (tendsto_comap (f := X.co))
  filter_upwards [this.norm.eventually_le_const (u := 1) (by simp)] with y h
  simp only [Function.comp, show algebraMap k _ δ * X.b.1 * X.co y i = algebraMap k _ (δ * y i) by simp [CMTypeData.co, mul_assoc], e2] at h
  rwa [← e1]

theorem at_sub (h : At X.ι (lat X n δ) (emb X.Φ (y - x)) G) : At X.ι (lat X n δ) (emb X.Φ y) fun z => G (z - emb X.Φ x) := by
  rw [map_sub] at h; exact At.move (y := -emb X.Φ x) h (emb_tors X y)

theorem at_conn {s t} (h : At X.ι (lat X n δ) s G) (c : t - s ∈ ResidueDiscFormalGroup.conn X.ι (lat X n δ)) : At X.ι (lat X n δ) t G := add_sub_cancel s t ▸ ResidueDiscFormalGroup.at_add c h

variable (Z) [hZ : Fact (X.IsFin Z)] (hX : X.mixed = ∅)
include hX

theorem exists_chi (δ : kˣ) (x : n → k) (i : n) : ∃ χ : ℕ → (n × X.Φ → ℂ) → ℂ, (∀ r, χ r ∈ NearWittFunctions X Z δ (Etale X δ x) r) ∧
    ∀ y : n → k, δ * (y i - x i) ∈ WeilPairingLegendre.disc X → (∀ᶠ r in atTop, χ r (emb X.Φ y) = etr (δ * (y i - x i))) ∧ ∀ j,
      Tendsto (fun r => X.ι (der (Pi.single j 1) (χ r) (emb X.Φ y))) atTop
        (𝓝 (X.ι (if i = j.1 then j.2.1 δ else 0) * (X.ι (etr (δ * (y i - x i))) * X.Ω j.2))) := by
  classical
  obtain ⟨s, hs⟩ := exists_reps (X := X) (Z := Z) δ
  choose c G fn mem val w using fun r => exists_char_witt X hX r (insert 0 (s.image fun y => δ * (y i - x i)))
    (pow_pos (inv_pos.2 (Nat.cast_pos.2 hp.out.pos)) r)
  obtain ⟨A, eA, sA⟩ : ∃ A : (n × X.Φ → ℂ) →ₗ[ℂ] Unit × X.Φ → ℂ, (∀ y, A (emb X.Φ y) = WeilPairingLegendre.pt X (δ * y i)) ∧
      ∀ j, A (Pi.single j 1) = (if i = j.1 then j.2.1 δ else 0) • WeilPairingLegendre.dir X j.2 :=
    ⟨.funLeft ℂ ℂ (fun a => (i, a.2)) ∘ₗ sc X δ, fun y => by ext; simp [sc, emb_apply, WeilPairingLegendre.pt_apply], fun j => by
      ext; by_cases e : i = j.1 <;> simp [sc_single, Pi.single_apply, Prod.ext_iff, e]⟩
  have lA : ∀ l ∈ lat X n δ, A l ∈ stdLat X.Φ Unit := fun l h => by
    obtain ⟨y, rfl⟩ := lat_rat X h
    rw [eA, WeilPairingLegendre.pt_mem]; exact (emb_mem X).1 h i
  have tube (r y) (m : X.co y ∈ Z) : A (emb X.Φ (y - x)) ∈ (c r).tube := by
    obtain ⟨z, a, b⟩ := hs y m
    simpa [eA, mul_sub] using ResidueDiscFormalGroup.add_tube (mem r _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ a))) (ResidueDiscFormalGroup.conn_map A lA b)
  have dt (r) {y} (h : y ∈ WeilPairingLegendre.disc X) := WeilPairingLegendre.disc_tube (c := c r) (by simpa using mem r 0 (by simp)) h
  have ind (r) {z} (h : z ∈ (c r).tube) := indicator_of_mem ((c r).tube_subset_gen h) (G r)
  have eA' (y) : A (emb X.Φ y - emb X.Φ x) = WeilPairingLegendre.pt X (δ * (y i - x i)) := by rw [← map_sub, eA]; rfl
  replace val (r y) (h : y ∈ WeilPairingLegendre.tor X r) := (ind r (dt r h.1)).trans (val r y h)
  refine ⟨fun r z => ((c r).gen.indicator (G r) ∘ A) (z - emb X.Φ x),
    fun r => ⟨fun y m => at_sub ((ResidueDiscFormalGroup.at_ind (fn r) (tube r y m)).comp A lA (emb_tors X _)), fun ex => ?_⟩,
    fun y h => ⟨(disc_tor X h).mono fun r t => by simp only [Function.comp, eA', val r _ t], fun j => ?_⟩⟩
  · obtain ⟨d, d1, -, d2, -⟩ := glue (Model.isGood X (level X n δ).tors) (finMod hZ.out δ) (fun d => ∀ y, emb X.Φ y ∈ d.tube → A (emb X.Φ (y - x)) ∈ (c r).tube)
      (forall_mem_image.2 fun y m => by
        obtain ⟨c₀, h₀⟩ := ResidueDiscFormalGroup.exists_tube X.ι (emb_tors X (δ := δ) (y - x))
        obtain ⟨d, d1, d2, d3, -⟩ := WeilPairingLegendre.exists_pull c₀ (c r) A lA
        obtain ⟨q, -, hq, -⟩ := Model.exists_translate d (emb_tors X (-x))
        use q
        simp only [hq, ← map_add, ← sub_eq_add_neg]
        refine ⟨d3 _ h₀ (tube r y m), fun y t => ?_⟩
        have tr : A (emb X.Φ (y - x)) ∈ tors (stdLat X.Φ Unit) := eA _ ▸ WeilPairingLegendre.pt_tors X _
        have e (z) : normalisedValue d.H d.θ z = normalisedValue c₀.H c₀.θ z * normalisedValue (c r).H (c r).θ (A z) := by
          simp only [normalisedValue, d1, d2, mul_add, add_div, neg_add, Complex.exp_add, Pi.mul_apply, Function.comp]; ring
        exact ⟨tr, ((c r).int.le _ tr).antisymm (t.2.ge.trans (e _ ▸ ResidueDiscFormalGroup.mul_le (c₀.int.le _ t.1)))⟩)
    refine (nb d d1).of_et fun z m e => ?_
    filter_upwards [(CMTypeData.TowerAvatar.ev_tube (level X n δ).tors).1 m, ev_etale δ.1 e] with y t ey
    obtain ⟨q, a, b⟩ := d2 _ t
    have t := a y b
    rw [map_sub, eA'] at t
    rw [Function.comp, eA', ind r t]
    exact w r _ t fun σ m => by rw [mul_sub, map_sub]; exact (complexPadicIntegers X.ι).sub_mem (ey i σ m) (ex i σ m)
  obtain ⟨C, hC⟩ := WeilPairingLegendre.der_near X j.2
  have a (r) := ResidueDiscFormalGroup.at_ind (fn r) (dt r h)
  have : Tendsto (fun r => X.ι (der (WeilPairingLegendre.dir X j.2) ((c r).gen.indicator (G r)) (WeilPairingLegendre.pt X (δ * (y i - x i))))) atTop (𝓝 (X.ι (etr (δ * (y i - x i))) * X.Ω j.2)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ((disc_tor X h).mono fun r t => ?_) (WeilPairingLegendre.geom p C))
    obtain ⟨q, m, d⟩ := (a r).zero.ex
    have := hC r _ 1 (.of_isFn d.isFn (singleton_subset_iff.2 m)) isIntegral_one fun z hz => by
      rw [zero_add, ← map_add, val r _ t, val r _ (add_mem hz t), one_mul, AddChar.map_add_eq_mul, mul_comm]
    rwa [der, fderiv_comp_add_right, zero_add, val r _ t, map_one, map_one, mul_one] at this
  refine (this.const_mul _).congr fun r => ?_
  have := (HasFDerivAt.comp (f := A) (emb X.Φ y - emb X.Φ x) (eA' y ▸ a r).diff.hasFDerivAt A.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [← map_mul, der, der, fderiv_comp_sub, this, eA', ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', sA, _root_.map_smul, smul_eq_mul]

theorem pow_mem_gr (h : G ∈ SemilocalLevelRing X Z δ) (P r) : ∃ N : ℕ, G ^ p ^ N ∈ NearWittFunctions X Z δ P r := by
  obtain ⟨N, reg, nat, bd⟩ := ((eventually_isReg_of_mem_boundedRing h).and (bounded_of_mem_semilocalLevelRing h)).exists
  obtain ⟨T, hT, ε, lt, e⟩ := N.isTube.exists_teich ⟨(core_eq hX (X.tube N.c)).symm ▸ CMTypeData.isLimit_tube_avatar N.tors _ nat, fun _ _ => trivial⟩ fun x m => bd x m.1
  have l := max_lt lt (WeilPairingLegendre.inv_p_lt (p := p))
  obtain ⟨M, hM⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) l).const_mul (max ε (p : ℝ)⁻¹)).eventually_le_const
    (u := (p : ℝ)⁻¹ ^ r) (by simp [hp.out.pos])).exists
  refine ⟨M, pow_mem h _, fun _ => N.of_et fun x m z => (N.value reg m).mono fun y v => ⟨_, pow_mem ((hT 0).1.2 x ⟨m, z⟩) (p ^ M), ?_⟩⟩
  rw [core_eq hX] at e
  rw [Pi.pow_apply, map_pow, ← v.2]
  exact (pow_near l.le le_sup_right ((hT 0).1.2 x ⟨m, z⟩) ((e x m).trans le_sup_left) M).trans hM

theorem exists_hole (δ : kˣ) (x : n → k) (P r) : ∃ h ∈ NearWittFunctions X Z δ P r, h (emb X.Φ x) = 0 ∧
    ∀ y, X.co y ∈ Z → emb X.Φ y - emb X.Φ x ∉ ResidueDiscFormalGroup.conn X.ι (lat X n δ) → ‖X.ι (1 - h (emb X.Φ y))‖ < 1 := by
  obtain ⟨s, hs⟩ := exists_reps (X := X) (Z := Z) δ
  obtain ⟨h, h0, H⟩ := ResidueDiscFormalGroup.exists_bump (ι := X.ι) (s.finite_toSet.image fun y => emb X.Φ (y - x)) (forall_mem_image.2 fun _ _ => emb_tors X (δ := δ) _)
  rw [forall_mem_image] at H
  have rg : 1 - (fun z => h (z - emb X.Φ x)) ∈ SemilocalLevelRing X Z δ := sub_mem (one_mem _) fun y m => let ⟨_, a, b⟩ := hs y m; at_conn (at_sub (H a).1) b
  obtain ⟨N, m⟩ := pow_mem_gr Z hX rg P r
  refine ⟨_, m, by simp [h0, hp.out.ne_zero], fun y m ne => ?_⟩
  obtain ⟨z, a, b⟩ := hs y m
  have := (H a).1.close b
  rw [(H a).2 fun c => ne (by simpa using add_mem b c)] at this
  rw [Pi.pow_apply, ← geom_sum_mul_neg]
  exact (ResidueDiscFormalGroup.mul_le ((complexPadicIntegers X.ι).sum_mem fun _ _ => (complexPadicIntegers X.ι).pow_mem (rg y m).le _)).trans_lt (by simpa using this)

end ArtinSoluble.Z.K.Katz
