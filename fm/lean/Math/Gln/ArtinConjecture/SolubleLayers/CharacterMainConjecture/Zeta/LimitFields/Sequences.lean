import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitDistribution
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Distribution
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
noncomputable section
namespace ArtinSoluble.C.Zeta.LimitFieldCharacters
open Z Filter Topology Ultra
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {N : ℕ}
  {G : ℕ → Subgroup GQ} {S : ℕ → Set QPlace} {f : K.toSubgroup → Ultra ℂ_[p]} {f' : ℕ → GQ → ℂ_[p]}

theorem exists_fields (K : LimitField p) : ∃ (F : ℕ → IntermediateField ℚ Qb) (_ : ∀ m, NumberField (F m)), IsFieldSeq K.toSubgroup fun m => grp (F m) := by
  obtain ⟨P, lc, e⟩ := exists_locallyConstant_seq (L := (⊤ : LimitField p)) (f := fun g => (K : Set (𝔾 p)).boolIndicator g)
    ((IsLocallyConstant.iff_continuous _).2 (((continuous_boolIndicator_iff_isClopen _).2 K.isClopen).comp continuous_subtype_val))
  have k : ∀ s, ofSeq p s ∈ K ↔ ∀ᶠ m in NatHyperfilter, P m (s m) = true := fun s =>
    eventually_const.symm.trans (eventually_congr ((e s trivial).mono fun m h => by rw [h]; exact Set.mem_iff_boolIndicator _ _))
  have one := (k 1).1 (by simp)
  have inv : ∀ᶠ m in NatHyperfilter, ∀ a, P m a = true → P m a⁻¹ = true := los_eventually_forall fun s h => (k s⁻¹).1 (by simpa using (k s).2 h)
  have mul : ∀ᶠ m in NatHyperfilter, ∀ a, P m a = true → ∀ b, P m b = true → P m (a * b) = true := los_eventually_forall fun a h => los_eventually_forall fun b h' =>
    (k (a * b)).1 (by rw [map_mul]; exact mul_mem ((k a).2 h) ((k b).2 h'))
  have : ∀ᶠ m in NatHyperfilter, ∃ F : {F : IntermediateField ℚ Qb // NumberField F}, ∀ a, P m a = true ↔ a ∈ grp F.1 := by
    filter_upwards [one, inv, mul] with m a b c
    obtain ⟨F, n, e⟩ := exists_field (G := ⟨⟨⟨{a | P m a = true}, fun x y => c _ x _ y⟩, a⟩, b _⟩) ((lc m).isOpen_fiber true)
    exact ⟨⟨F, n⟩, fun a => (SetLike.ext_iff.1 e a).symm⟩
  obtain ⟨F, hF⟩ := this.choice
  exact ⟨fun m => (F m).1, fun m => (F m).2, fun s => (k s).trans (eventually_congr (hF.mono fun m h => h _))⟩

theorem smul_mem_above {V : Set QPlace} {g : 𝔾 p} {v} : g • Place.ofQ p v ∈ above p V ↔ toAbsoluteGalois p g • v ∈ V := by
  constructor
  · rintro ⟨u, m, x, x1, e⟩
    have := Place.toGQ_smul_eq_of_smul_ofQ_eq (a := x⁻¹ * g) (v := v) (v' := u) (by rw [mul_smul, e, inv_smul_smul])
    rw [map_mul, map_inv, x1, inv_one, one_mul] at this; rwa [this]
  · exact fun m => ⟨_, m, g * (ofAbsGaloisRat p (toAbsoluteGalois p g))⁻¹, by simp, by rw [← Place.ofAbsGaloisRat_smul_ofQ, mul_smul, inv_smul_smul]⟩

theorem setSeq_above {V : Set QPlace} (k : OpenSubgroup GQ) (ch : ∀ v ∈ V, v.char = p) (st : ∀ g ∈ k, ∀ v ∈ V, g • v ∈ V) : IsSetSeq (above p V) fun _ => V := by
  intro v
  have key : ∀ u : QPlace, (∀ᶠ m in NatHyperfilter, u.char = (v m).char) → (Place.ofSeq p v ∈ above p V ↔ ∀ᶠ m in NatHyperfilter, v m ∈ V) := fun u h => by
    obtain ⟨s, hs⟩ := (h.mono fun _ => QPlace.exists_smul_eq).choice
    rw [← show ofSeq p s • Place.ofQ p u = _ from (Place.ofSeq_smul _ _).trans (Place.ofSeq_congr hs), smul_mem_above]
    refine eventually_const.symm.trans (eventually_congr ?_)
    filter_upwards [hs, (toGQ_ofSeq_mem_iff_eventually (p := p) k (s * fun _ => (toAbsoluteGalois p (ofSeq p s))⁻¹)).1 (by
      rw [map_mul]; change toAbsoluteGalois p (_ * ofAbsGaloisRat p (toAbsoluteGalois p (ofSeq p s))⁻¹) ∈ k; simp)] with m e n
    exact ⟨fun h => by simpa [mul_smul, e] using st _ n _ h, fun h => by simpa [mul_smul, ← e] using st _ (inv_mem n) _ h⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have ⟨u, _, g, _, e⟩ := h
    exact (key u (Germ.coe_eq.1 (by simpa [Place.ofQ, Place.char_ofSeq] using congrArg Place.char e.symm))).1 h
  · obtain ⟨n, hn⟩ := h.exists
    exact (key (v n) (h.mono fun m hm => (ch _ hn).trans (ch _ hm).symm)).2 h

theorem conn_smul (h : t.Good) : ∀ g ∈ t.k, ∀ v ∈ t.conn, g • v ∈ t.conn := fun _ k _ m => smul_mem_placesOf m fun x => (h.mul_mem x _ (inv_mem k)).2
theorem setSeq_conn (h : t.Good) : IsSetSeq (above p t.conn) fun _ => t.conn := setSeq_above t.k (fun _ => char_of_mem_placesOf) (conn_smul h)
theorem setSeq_mixed (h : t.Good) : IsSetSeq (above p t.mixed) fun _ => t.mixed := setSeq_above t.k (fun _ m => char_of_mem_placesOf m.1)
  fun g k v m => ⟨conn_smul h g k v m.1, smul_mem_placesOf m.2 fun x => mt (h.mul_mem x _ (inv_mem k)).1⟩

theorem _root_.ArtinSoluble.C.Zeta.IsStep.map₂ {G S f k} {M L : ℕ} (a : IsStep t G S N f) (b : IsStep t G S M k) (d : N ∣ L) (d' : M ∣ L) (F : ℂ_[p] → ℂ_[p] → ℂ_[p]) :
    IsStep t G S L fun g => F (f g) (k g) := by
  have lc : ∀ {N f}, IsStep t G S N f → ∀ x ∈ G, ∀ᶠ y in 𝓝[G] x, f y = f x := fun {N f} a x m => by
    filter_upwards [a.cont x m ((a.finite.subset (Set.diff_subset (t := {f x}))).isClosed.compl_mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin] with y h k
    exact by_contra fun n => h ⟨⟨y, k, rfl⟩, n⟩
  have cd : ∀ {N f}, IsStep t G S N f → N ∣ L → ∀ v ∈ t.mixed, ∀ g ∈ G, ∀ i ∈ v.I ⊓ G, f (g * i ^ L) = f g := by
    rintro N f a ⟨n, rfl⟩ v hv g hg i hi; rw [pow_mul', a.cond v hv g hg _ (pow_mem hi n)]
  exact ⟨⟨fun x m => tendsto_const_nhds.congr' (by filter_upwards [lc a x m, lc b x m] with y h k; rw [h, k]),
    fun g hg x hx y hy => by rw [a.comm g hg x hx y hy, b.comm g hg x hx y hy], fun v n g hg i hi m => by rw [a.unr v n g hg i hi m, b.unr v n g hg i hi m]⟩,
    (a.finite.image2 F b.finite).subset (by rintro _ ⟨g, m, rfl⟩; exact ⟨_, ⟨g, m, rfl⟩, _, ⟨g, m, rfl⟩, rfl⟩),
    fun v hv g hg i hi => by rw [cd a d v hv g hg i hi, cd b d' v hv g hg i hi]⟩

variable (t G S N f f') in
structure Steps : Prop where
  lim : IsFnSeq f f'
  step : ∀ᶠ m in NatHyperfilter, IsStep t (G m) (S m) N (f' m)

variable (hG : IsFieldSeq K.toSubgroup G)
include hG

theorem ae_le (hK : t.Over K) : ∀ᶠ m in NatHyperfilter, G m ≤ t.k := los_eventually_forall fun s hs => (toGQ_ofSeq_mem_iff_eventually _ s).1 (hK _ ((hG s).2 hs))
theorem ae_open : ∀ᶠ m in NatHyperfilter, IsOpen (G m : Set GQ) := by
  obtain ⟨F, _, hF⟩ := exists_fields K
  exact (hF.unique hG).mono fun m e => e ▸ (F m).fixingSubgroup_isOpen

theorem exists_lim {C} {θ : ℕ → (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (d : ∀ᶠ m in NatHyperfilter, IsDist t (G m) (S m) C (θ m)) : ∃ Θ : (K.toSubgroup → Ultra ℂ_[p]) →ₗ[Ultra ℂ_[p]] Ultra ℂ_[p],
    ∀ {N f f'}, 0 < N → Steps t N G S f f' → HasLim (fun m => θ m (f' m)) (Θ f) ∧ ∀ r : ℝ, (∀ g, ‖f g‖ ≤ r) → ‖Θ f‖ ≤ C N * r := by
  have bd : ∀ {N} {f : K.toSubgroup → _} {f' z}, 0 < N → Steps t N G S f f' → HasLim (fun m => θ m (f' m)) z → ∀ r : ℝ, (∀ g, ‖f g‖ ≤ r) → ‖z‖ ≤ C N * r := by
    intro N f f' z pos s l r b
    refine ge_of_tendsto ((continuous_const.mul continuous_id).continuousWithinAt (s := .Ioi r) (x := r)) (eventually_nhdsWithin_of_forall fun r' lt => l.norm_le ?_)
    have : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, ‖f' m g‖ < r' := los_eventually_forall fun g h => (s.lim g ((hG g).2 h)).eventually_lt ((b _).trans_lt lt)
    filter_upwards [d, s.step, this] with m d s b using d.bound N pos _ s r' fun g h => (b g h).le
  let Γ : Submodule (Ultra ℂ_[p]) ((K.toSubgroup → Ultra ℂ_[p]) × Ultra ℂ_[p]) := {
    carrier := {x | ∃ N f', 0 < N ∧ Steps t N G S x.1 f' ∧ HasLim (fun m => θ m (f' m)) x.2}
    zero_mem' := ⟨1, 0, one_pos, ⟨fun _ _ => .zero, .of_forall fun m => ⟨⟨continuousOn_const, by simp, by simp⟩,
      (Set.finite_singleton 0).subset (by rintro _ ⟨_, _, rfl⟩; rfl), by simp⟩⟩, by simpa using HasLim.zero⟩
    add_mem' := fun ⟨N, f, n, s, l⟩ ⟨M, k, m, s', l'⟩ => ⟨N * M, f + k, mul_pos n m, ⟨fun g h => (s.lim g h).add (s'.lim g h),
      (s.step.and s'.step).mono fun _ h => h.1.map₂ h.2 (by simp) (by simp) (· + ·)⟩, by simpa using l.add l'⟩
    smul_mem' := fun z _ ⟨N, f, n, s, l⟩ => have ⟨a, ha⟩ := Ultra.exists_seq z
      ⟨N, fun m => a m • f m, n, ⟨fun g h => ha.mul (s.lim g h), s.step.mono fun m h => h.map₂ h dvd_rfl dvd_rfl fun x _ => a m * x⟩, by simpa using ha.mul l⟩ }
  have gr := Γ.toLinearPMap_graph_eq fun x ⟨N, f, n, s, l⟩ z => by simpa using bd n s l 0 (by simp [z])
  obtain ⟨Θ, e⟩ := Γ.toLinearPMap.toFun.exists_extend
  refine ⟨Θ, fun {N f f'} pos s => ?_⟩
  have : ∀ᶠ m in NatHyperfilter, ∃ g ∈ G m, ∀ x ∈ G m, ‖f' m x‖ ≤ ‖f' m g‖ := s.step.mono fun m s => by
    obtain ⟨_, ⟨g, h, rfl⟩, mx⟩ := Set.exists_max_image _ norm s.finite ⟨_, 1, one_mem _, rfl⟩
    exact ⟨g, h, fun x h => mx _ ⟨x, h, rfl⟩⟩
  obtain ⟨g, hg⟩ := this.choice
  have mem := (hG g).2 (hg.mono fun _ => And.left)
  obtain ⟨z, l⟩ := exists_hasLim (a := fun m => θ m (f' m)) (C := C N * (‖f ⟨_, mem⟩‖ + 1)) (by
    filter_upwards [d, s.step, hg, (s.lim g mem).eventually_lt (lt_add_one _)] with m d s a b using d.bound N pos _ s _ fun x h => (a.2 x h).trans b.le)
  obtain ⟨y, a, b⟩ := Γ.toLinearPMap.mem_graph_iff.1 (gr.ge (x := (f, z)) ⟨N, f', pos, s, l⟩)
  obtain rfl : Θ f = z := (congrArg Θ a).symm.trans ((DFunLike.congr_fun e y).trans b)
  exact ⟨l, bd pos s l⟩

variable (hS : IsSetSeq T S)
include hS

theorem ae_lev (hT : IsLevel K T) : ∀ᶠ m in NatHyperfilter, IsLev p (G m) (S m) := by
  have : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → v ∈ S m := los_eventually_forall fun v hv => (hS v).1 (hT.pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 hv)))
  filter_upwards [this, hS.isFinPl hG hT.1] with m a b using ⟨b, a⟩

theorem exists_etale (h : t.Good) (hK : t.Over K) (hT : IsLevel K T) (et : ¬ T ⊆ above p t.conn) : ∃ (r : ℕ) (v : Fin (r + 1) → ℕ → QPlace),
    t.IsEtale K T (fun i => Place.ofSeq p (v i)) ∧ ∀ᶠ m in NatHyperfilter, (∀ i, v i m ∈ S m \ t.conn) ∧ ∀ w ∈ S m \ t.conn, ∃! i, w ∈ primeOf (G m) (v i m) := by
  have ps : IsPrimeSet K (T \ above p t.conn) := hT.1.diff (by
    rintro g k _ ⟨v, m, x, e, rfl⟩
    rw [smul_smul, smul_mem_above, map_mul, e, mul_one]; exact conn_smul h _ (hK g k) v m)
  have ss : IsSetSeq (T \ above p t.conn) fun m => S m \ t.conn := fun v => ((hS v).and ((setSeq_conn h).not_mem v)).trans eventually_and.symm
  obtain ⟨_ | r, w, hw⟩ := ps.exists_reps
  · obtain ⟨x, m⟩ := Set.not_subset.1 et
    exact (hw.surj x m).elim fun i => i.elim0
  choose v hv using fun i => exists_ofSeq_mem_prime K (w i)
  have E : t.IsEtale K T fun i => Place.ofSeq p (v i) := ⟨fun i => have ⟨g, k, e⟩ := hv i; e ▸ ps.stable g k _ (hw.mem i), fun x m => by
    simp only [Place.prime_eq_of_mem (hv _)]
    obtain ⟨i, g, k, rfl⟩ := hw.surj x m
    exact ⟨i, ⟨g, k, rfl⟩, fun j ⟨y, l, e⟩ => hw.inj j i (g⁻¹ * y) (mul_mem (inv_mem k) l) (by rw [mul_smul, e, inv_smul_smul])⟩⟩
  refine ⟨r, v, E, (eventually_all.2 fun i => (ss _).1 (E.mem i)).and ?_⟩
  have : Nonempty QPlace := ⟨v 0 0⟩
  refine los_eventually_forall fun x m => ?_
  obtain ⟨i, a, u⟩ := E.bij _ ((ss x).2 m)
  have : ∀ᶠ m in NatHyperfilter, ∀ j, x m ∈ primeOf (G m) (v j m) → j = i := eventually_all.2 fun j => los_eventually_imp fun k => .of_forall fun _ => u j ((hG.prime _ x).2 k)
  filter_upwards [(hG.prime _ x).1 a, this] with m a b using ⟨i, a, b⟩

theorem ae_step (h : t.Good) {X : Type} {k : K.toSubgroup → X} (ab : IsAb T k) (c : t.Cond N k) (lc : IsLocallyConstant k) {k' : ℕ → GQ → X}
    (hl : ∀ m, IsLocallyConstant (k' m)) (e : ∀ s (h : ofSeq p s ∈ K.toSubgroup), ∀ᶠ m in NatHyperfilter, k' m (s m) = k ⟨_, h⟩) :
    ∀ᶠ m in NatHyperfilter, ∀ F : X → ℂ_[p], IsStep t (G m) (S m) N fun a => F (k' m a) := by
  have : ∀ᶠ m in NatHyperfilter, ∀ v ∈ t.mixed, ∀ g ∈ G m, ∀ i ∈ v.I ⊓ G m, k' m (g * i ^ N) = k' m g := los_eventually_forall fun v hv => los_eventually_forall fun g hg => los_eventually_forall fun i hi => by
    have a := (hG g).2 hg
    have b := (hG i).2 (hi.mono fun _ => And.right)
    filter_upwards [e g a, e (g * i ^ N) (by rw [map_mul, map_pow]; exact mul_mem a (pow_mem b N))] with m x y
    rw [x, ← c _ ((setSeq_mixed h v).2 hv) _ ⟨_, b⟩ (ofSeq_mem_I (hi.mono fun _ => And.left))]
    exact y.trans (congrArg k (by simp))
  filter_upwards [this, ab.isFn (Y := ℂ_[p]) hG hS hl e] with m a b F
  exact ⟨b F, ((hl m).comp F).range_finite.subset (Set.image_subset_range _ _), fun v hv g hg i hi => congrArg F (a v hv g hg i hi)⟩

theorem exists_steps (h : t.Good) (hf : IsLimFn T f) (cd : t.Cond N f) : ∃ f', Steps t N G S f f' := by
  choose c hc using Ultra.exists_seq (F := ℂ_[p])
  obtain ⟨k, hk, -⟩ := hf.exists_seq hG hS
  let r (n : ℕ) (z : Ultra ℂ_[p]) := Classical.epsilon (· ∈ Metric.ball z ((1 / 2) ^ n))
  have hr : ∀ n z, ‖r n z - z‖ < (1 / 2) ^ n := fun n z => mem_ball_iff_norm.1 <|
    Classical.epsilon_spec (p := (· ∈ Metric.ball z ((1 / 2) ^ n))) ⟨z, Metric.mem_ball_self (by positivity)⟩
  have hl : ∀ n, IsLocallyConstant (r n ∘ f) := fun n => .comp_continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    filter_upwards [Metric.ball_mem_nhds z (ε := (1 / 2) ^ n) (by positivity)] with y hy
    simp only [r, IsUltrametricDist.ball_eq_of_mem hy]) hf.cont
  choose F hF e using fun n => exists_locallyConstant_seq (hl n)
  have lim : ∀ n s hs, HasLim (fun m => c (F n m (s m)) m) (r n (f ⟨ofSeq p s, hs⟩)) := fun n s hs => (hc _).congr ((e n s hs).mono fun m h => by rw [h]; rfl)
  obtain ⟨j, hj⟩ := exists_diag (P := fun n m => IsStep t (G m) (S m) N (fun a => c (F n m a) m) ∧ ∀ a ∈ G m, ‖c (F n m a) m - k m a‖ < (1 / 2) ^ n) fun n =>
    ((ae_step hG hS h (hf.toIsAb.comp (r n)) (fun w m g i k => congrArg (r n) (cd w m g i k)) (hl n) (hF n) (e n)).mono fun m h => h (c · m)).and
      (los_eventually_forall fun s hs => ((lim n s ((hG s).2 hs)).sub (hk s ((hG s).2 hs))).eventually_lt (hr _ _))
  refine ⟨fun m a => c (F (j m) m a) m, fun s hs => (hk s hs).of_sub (Metric.tendsto_nhds.2 fun d hd => ?_), (hj 0).mono fun _ h => h.2.1⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (one_half_lt_one (α := ℝ))
  filter_upwards [hj n, (hG s).1 hs] with m a b
  rw [dist_zero_right]
  exact (a.2.2 _ b).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) a.1).trans_lt hn)

theorem char_steps (h : t.Good) {χ : K.toSubgroup →* ℂ_[p]} (c : IsFinChar T χ) (e : ∀ s (g : K.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, f' m (s m) = χ g) :
    (∀ᶠ m in NatHyperfilter, Z.IsChar (G m) (S m) (f' m)) ∧ ∃ N > 0, Steps t N G S (up χ) f' ∧ ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, f' m g ^ N = 1 := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 K.isClosed.isCompact
  obtain ⟨k, ch, e'⟩ := exists_charSeq χ c.lc c.unr hG hS
  have := χ.ker.quotient_finite_of_isOpen (c.lc.isOpen_fiber 1)
  have eq : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, f' m g = k m g ∧ f' m g ∈ Set.range χ ∧ f' m g ^ χ.ker.index = 1 := los_eventually_forall fun s hs => by
    filter_upwards [e s ⟨_, (hG s).2 hs⟩ rfl, e' s ⟨_, (hG s).2 hs⟩ rfl] with m a b
    exact ⟨a.trans b.symm, ⟨_, a.symm⟩, by rw [a, ← map_pow]; exact χ.ker.pow_index_mem _⟩
  have ch : ∀ᶠ m in NatHyperfilter, Z.IsChar (G m) (S m) (f' m) := by
    filter_upwards [eq, ch] with m e ⟨a, b, c, d⟩
    have e := fun g h => (e g h).1
    exact ⟨a.congr e, (e 1 (one_mem _)).trans b, fun x hx y hy => by rw [e x hx, e y hy, e _ (mul_mem hx hy), c x hx y hy], by grind⟩
  refine ⟨ch, χ.ker.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, ⟨.of_exact e, ?_⟩, eq.mono fun m h g k => (h g k).2.2⟩
  filter_upwards [eq, ch] with m e ch
  refine ⟨ch.isFn, c.lc.range_finite.subset (Set.image_subset_iff.2 fun g k => (e g k).2.1), fun v _ g k i l => ?_⟩
  have : f' m (i ^ χ.ker.index) = f' m i ^ χ.ker.index := map_pow (⟨⟨fun g => f' m g, ch.one⟩, fun a b => ch.mul a a.2 b b.2⟩ : G m →* ℂ_[p]) ⟨i, l.2⟩ _
  rw [ch.mul g k _ ((G m).pow_mem l.2 _), this, (e i l.2).2.2, mul_one]

end ArtinSoluble.C.Zeta.LimitFieldCharacters
