import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.WideRingLatticeAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Set Seeds PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _

theorem sum_gauge_shift {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {U : ℕ → Submodule R V} (mono : Monotone U) (n j : ℕ) :
    ∑ k ∈ .range n, G (U (k + j)) (U k) ≤ j * G (U (n + j)) ⊥ := by
  induction j with
  | zero => simp
  | succ j i =>
    refine (Finset.sum_le_sum fun k _ => G.triangle _ (U (k + j)) _).trans ?_
    have e := G.sum_chain' (mono.comp (monotone_id.add_const j)) n
    simp only [Function.comp_apply, id, add_right_comm _ 1 j, add_assoc] at e
    grw [Finset.sum_add_distrib, e, i, Nat.cast_succ, add_one_mul, add_comm, mono (show n + j ≤ n + (j + 1) by lia), ← bot_le (a := U (0 + j))]

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d}

namespace MatrixSequenceModule
variable (A : MatrixSequenceModule X)

abbrev even : MatrixSequenceModule X := { A with y := A.y.comp ev }

def Moves (τ : ℝ) (Z : ℝ × ℝ → A.Sub) (e : ℝ) (s : UltraPower X.F tripleUltrafilter) : Prop :=
  ∀ ⦃a b c⦄, a ∈ Icc 0 τ → 0 ≤ b → b + e < c → c ≤ τ → 𝔤 ((Z (a, b)).map (A.y s)) (Z (a, c)) = 0

def low (Z : ℝ × ℝ → A.Sub) (a : ℝ × ℝ) : A.Sub := (𝔤).closure (⨆ b : Ico 0 a.2, Z (a.1, b))

variable {A} {Z Z' : A.Sub}

theorem Full.closure (h : A.Full Z) : A.Full ((𝔤).closure Z) := fun c => (Gauge.closure_mono _ (h c)).trans (Gauge.closure_comap ..).le

theorem Full.iSup {ι : Sort*} {Z : ι → A.Sub} (h : ∀ i, A.Full (Z i)) : A.Full (⨆ i, Z i) := fun c => iSup_le fun i => (h i c).trans (Submodule.comap_mono (le_iSup Z i))

theorem Full.gauge_copy (h : A.Full Z) (k : A.Full Z') (γ : 𝔖) (s) : 𝔤 (Z.map (A.y (γ • s))) Z' ≤ 𝔤 (Z.map (A.y s)) Z' := by
  obtain ⟨θ, κ, -, e⟩ := exists_swap (UltraPower X.k tripleUltrafilter) γ⁻¹ (countable_singleton (γ • s)) countable_empty nofun
  rw [e _ rfl, inv_smul_smul]
  simp only [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
  grw [Gauge.map_left, ← k κ, Submodule.map_le_iff_le_comap.2 (h θ)]

theorem Moves.low {τ Z e s a b} (h : A.Moves τ Z e s) (m : a ∈ Icc 0 τ) (z : 0 ≤ e) (l : b + e ≤ τ) : 𝔤 ((A.low Z (a, b)).map (A.y s)) (A.low Z (a, b + e)) = 0 := by
  unfold MatrixSequenceModule.low
  refine Gauge.eq_zero _ (PartialClassEmbedding.map_closure ?_)
  rw [Submodule.map_iSup, Gauge.iSup_eq_zero]
  rintro ⟨x, p, q⟩
  obtain ⟨c, u, v⟩ := exists_between (add_lt_add_left q e)
  exact nonpos_iff_eq_zero.1 ((Gauge.anti_right _ (le_iSup (fun x : Ico 0 (b + e) => Z (a, x)) ⟨c, by linarith, v⟩)).trans (h m p u (v.le.trans l)).le)

variable (A) in
theorem exists_mean (n : ℕ) : ∃ mean : (Fin (n + 1) → A.Sub) → A.Sub, Monotone mean ∧ (∀ Z, A.Full Z → mean (fun _ => Z) = Z) ∧
    (∀ U s, (mean U).map (A.y (ev s)) = mean fun k => (U k).map (A.y (ev s))) ∧
    ∀ U V s, (∀ k, A.Full (U k)) → (∀ k, A.Full (V k)) → 𝔤 ((mean U).map (A.y (ev s))) (mean V) ≤ (∑ k, 𝔤 ((U k).map (A.y s)) (V k)) / (n + 1) := by
  obtain ⟨c, mul, one, -⟩ := exists_matrix_units (UltraPower X.k tripleUltrafilter) (Fin (n + 1))
  obtain ⟨E, units, keeps, comm⟩ : ∃ E : _ → Fin (n + 1) → Module.End A.R A.N, Hall.IsUnits E ∧ (∀ {Z}, A.Full Z → ∀ i j, Z ≤ Z.comap (E i j)) ∧
      ∀ i j s (Z : A.Sub), (Z.map (E i j)).map (A.y (ev s)) = (Z.map (A.y (ev s))).map (E i j) :=
    ⟨_, Hall.IsUnits.map ⟨mul, one⟩ (A.y.comp ((emb _ (UltraPower X.F tripleUltrafilter)).toRingHom.comp od)), fun h _ _ => h _, fun i j s Z => by
      simp only [← Submodule.map_comp]; exact congrArg Z.map ((map_oddEmbedding (emb _ (UltraPower X.F tripleUltrafilter)) (c i j) ▸ commute_evenEmbedding_oddEmbedding s _).map A.y)⟩
  have image (U : Fin (n + 1) → A.Sub) (s) : (⨆ k, ((U k).map (E 0 0)).map (E k 0)).map (A.y (ev s)) = ⨆ k, (((U k).map (A.y (ev s))).map (E 0 0)).map (E k 0) := by
    simp only [Submodule.map_iSup, comm]
  refine ⟨fun U => ⨆ k, ((U k).map (E 0 0)).map (E k 0), fun _ _ l => iSup_mono fun k => by grw [l k], fun Z h => le_antisymm
    (iSup_le fun k => by simp only [Submodule.map_le_iff_le_comap]; exact fun _ m => keeps h _ _ (keeps h _ _ m)) fun v m => ?_, image, fun U V s u v => ?_⟩
  · convert Submodule.sum_mem_iSup fun k => Submodule.mem_map_of_mem (f := E k 0) (Submodule.mem_map_of_mem (f := E 0 0) (show E 0 k v ∈ Z from keeps h 0 k m))
    simp [← Module.End.mul_apply, units.mul, ← LinearMap.sum_apply, units.sum, -LinearMap.coe_sum]
  rw [image, div_eq_mul_inv, Finset.sum_mul]
  refine (Gauge.iSup_le_sum ..).trans (Finset.sum_le_sum fun k _ => (Gauge.anti_right _ (le_iSup _ k)).trans ((Gauge.map_le ..).trans ?_))
  grw [← show 𝔤 ((U k).map (A.y (ev s))) (V k) ≤ _ from (u k).gauge_copy (v k) _ s, ← gauge_corner (Z := (U k).map (A.y (ev s))) units
    (fun i j => Submodule.map_le_iff_le_comap.1 (comm i j s _ ▸ Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (keeps (u k) i j)))) (keeps (v k))]
  rw [mul_right_comm, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

end MatrixSequenceModule

namespace Deep
variable {I : Type} {B : Base X} (wide : ℕ → Set (UltraPower X.F tripleUltrafilter)) {H : P → ℝ} {l : Filter I} (S : Deep B H l)

abbrev even : Deep B H l := { S with A i := (S.A i).even }

structure Loose (τ m : ℝ) (Z : ∀ i, ℝ × ℝ → (S.A i).Sub) : Prop where
  mono (i) : Monotone (Z i)
  full (i a) : (S.A i).Full (Z i a)
  bounded : ∀ᶠ i in l, 𝔤 (Z i (τ, τ)) ⊥ ≤ .ofReal m
  base : ∀ᶠ i in l, ∀ e ≥ 0, ∀ s ∈ B.secs (e • (S.E i).1), (S.A i).Moves τ (Z i) e (raise s)
  spread (n) : ∀ e > 0, ∀ᶠ i in l, ∀ s ∈ wide n, (S.A i).Moves τ (Z i) e s
  takes {a t θ} : 0 ≤ a → 0 ≤ t → 0 < θ → a + (t + θ, θ) ≤ (τ, τ) → ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ s, IsSlow X η (t • H) s →
    ∀ᶠ i in l, 𝔤 ((Z i a).map ((S.A i).y (raise s))) (Z i (a + (t + θ, θ))) ≤ ε

variable {wide S} {τ m δ : ℝ}

set_option maxHeartbeats 800000 in
theorem Loose.exists_rows {Z} (h : S.Loose wide (τ + 5) m Z) {n : I → ℕ} (top : Tendsto n l atTop) (zm : 0 ≤ m) (pos : 0 < δ) (narrow : δ ≤ 1) :
    ∃ W, S.even.Rows wide τ m (2 * m / δ * ·) W ∧ ∀ᶠ i in l, ∀ a ≥ 0, Z i a ≤ W a i ∧ W a i ≤ (𝔤).closure (Z i (a + (δ, δ))) := by
  classical
  choose mean mono const image gauge using fun i => (S.A i).exists_mean (n i)
  obtain ⟨u, eu⟩ : ∃ u : I → ℕ → ℝ, ∀ i k, u i k = (k + 1) * (δ / (n i + 1)) := ⟨_, fun _ _ => rfl⟩
  have step (i) (k : Fin (n i + 1)) : 0 < u i k ∧ u i k ≤ δ := eu i k ▸ ⟨by positivity, by grw [k.is_le, mul_div_cancel₀ _ (by positivity)]⟩
  let V (i) (a : ℝ × ℝ) (t : ℝ) := (S.A i).low (Z i) (a + (t, t))
  have below {i} {a b : ℝ × ℝ} {t : ℝ} (l : a + (t, t) ≤ b) : V i a t ≤ (𝔤).closure (Z i b) := Gauge.closure_mono _ (iSup_le fun x => h.mono i ⟨l.1, x.2.2.le.trans l.2⟩)
  have above {i a t b} (z : 0 ≤ b.2) (x : b.1 ≤ a.1 + t) (y : b.2 < a.2 + t) : Z i b ≤ V i a t := (le_iSup_of_le (f := fun x : Ico 0 (a.2 + t) => Z i (a.1 + t, x))
    ⟨b.2, z, y⟩ (h.mono i ⟨x, le_rfl⟩)).trans (Gauge.le_closure ..)
  have rise {i} {a b : ℝ × ℝ} {t s : ℝ} (l : a + (t, t) ≤ b + (s, s)) : V i a t ≤ V i b s := Gauge.closure_mono _ (iSup_mono' fun x => ⟨⟨x, x.2.1, x.2.2.trans_le l.2⟩, h.mono i ⟨l.1, le_rfl⟩⟩)
  have full (i a t) : (S.A i).Full (V i a t) := (MatrixSequenceModule.Full.iSup fun _ => h.full _ _).closure
  let W (a i) := mean i fun k => V i a (u i k)
  have upper {i} {a b : ℝ × ℝ} (l : a + (δ, δ) ≤ b) : W a i ≤ (𝔤).closure (Z i b) :=
    (mono i fun k => below (l.trans' (by have := (step i k).2; gcongr))).trans (const i _ (h.full _ _).closure).le
  have maps {i a b s} (k : ∀ k : Fin (n i + 1), 𝔤 ((V i a (u i k)).map ((S.A i).y s)) (V i b (u i k)) = 0) : W a i ≤ (W b i).comap ((S.A i).y (ev s)) :=
    Submodule.map_le_iff_le_comap.1 ((image ..).trans_le (mono i fun j => Gauge.closed_closure _ _ (nonpos_iff_eq_zero.1 (((full _ _ _).gauge_copy (full _ _ _) _ s).trans (k j).le))))
  have moves {i a b e s} (k : (S.A i).Moves (τ + 5) (Z i) e s) (x : a ∈ Icc 0 τ) (z : 0 ≤ e) (l : b + e ≤ τ) : W (a, b) i ≤ (W (a, b + e) i).comap ((S.A i).y (ev s)) :=
    maps fun j => by have := step i j; simp only [V, Prod.mk_add_mk, add_right_comm b e]; exact k.low ⟨by linarith [x.1], by linarith [x.2]⟩ z (by linarith)
  have key {θ} (z : 0 < θ) (one : θ ≤ 2) : ∀ᶠ i in l, ∀ a ≤ (τ, τ), (∑ k : Fin (n i + 1), 𝔤 (V i a (u i k + θ)) (V i a (u i k))) / (n i + 1) ≤ .ofReal (2 * m / δ * θ) := by
    filter_upwards [h.bounded, (tendsto_natCast_atTop_atTop.comp top).eventually_ge_atTop (δ / θ)] with i bound many a l
    have p : 0 < δ / (n i + 1) := by positivity
    have fine : δ / (n i + 1) ≤ θ := (div_le_comm₀ (by positivity) z).2 (many.trans (by simp))
    obtain ⟨j, x, y⟩ : ∃ j : ℕ, θ ≤ j * (δ / (n i + 1)) ∧ j * (δ / (n i + 1)) ≤ θ + δ / (n i + 1) :=
      ⟨_, (div_le_iff₀ p).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity), add_one_mul, div_mul_cancel₀ _ p.ne']⟩
    have := div_le_self pos.le (le_add_of_nonneg_left (n i).cast_nonneg)
    refine ENNReal.div_le_of_le_mul (((Finset.sum_range fun k => 𝔤 (V i a (u i k + θ)) (V i a (u i k))).ge.trans (Finset.sum_le_sum fun k _ => Gauge.mono_left _ (rise ?_))).trans
      ((sum_gauge_shift 𝔤 (U := fun k => V i a (u i k)) (fun _ _ _ => rise (by simp only [eu]; gcongr)) _ j).trans ?_))
    · gcongr <;> simp only [eu, Nat.cast_add] <;> linarith
    have : u i (n i + 1 + j) ≤ 5 := by rw [eu]; push_cast; linarith [mul_div_cancel₀ δ (n i).cast_add_one_ne_zero]
    grw [below (b := (τ + 5, τ + 5)) ⟨add_le_add l.1 this, add_le_add l.2 this⟩, Gauge.closure_left, bound]
    rw [← Nat.cast_add_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' zm, ← ENNReal.ofReal_mul' (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    grw [(le_div_iff₀ p).2 (y.trans (add_le_add le_rfl fine))]; exact le_of_eq (by push_cast; field_simp; ring)
  let good (i) := ∀ e ≥ 0, ∀ s ∈ B.secs (e • (S.E i).1), (S.A i).Moves (τ + 5) (Z i) e (raise s)
  have same : ∀ᶠ i in l, ∀ a, (if good i then W a i else ⊥) = W a i := h.base.mono fun i k _ => ite_eq_left k
  have bounded {a} (k : a ≤ (τ, τ)) : ∀ᶠ i in l, 𝔤 (W a i) ⊥ ≤ .ofReal m := h.bounded.mono fun i b => by
    grw [upper (b := (τ + 5, τ + 5)) ⟨add_le_add k.1 (by linarith), add_le_add k.2 (by linarith)⟩, Gauge.closure_left, b]
  refine ⟨fun a i => if good i then W a i else ⊥, ⟨fun i _ c => ?_, fun k => (same.and (bounded k.2)).mono fun _ e => (e.1 _).symm ▸ e.2, fun {a b θ} _ x y k z => ?_,
    fun i x _ z l s k => ?_, fun j x _ z l => (same.and (h.spread j _ z)).mono fun i e s k => by rw [e.1, e.1]; exact moves (e.2 s k) x z.le l, fun {a b e} y z x lt ε p => ?_⟩,
    same.mono fun i e a z => ?_⟩
  · split; exacts [maps fun _ => Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (full _ _ _ c)), bot_le]
  · obtain big | small := le_total 2 θ
    · filter_upwards [same, bounded y] with i e l
      rw [e]; refine (Gauge.anti_right _ bot_le).trans (l.trans (ENNReal.ofReal_le_ofReal ?_))
      grw [narrow, ← big]; linarith
    filter_upwards [same, key z small] with i e l
    have g := gauge i (V i b <| u i ·) (V i a <| u i ·) 1 (fun _ => full _ _ _) fun _ => full _ _ _
    simp only [map_one, Module.End.one_eq_id, Submodule.map_id] at g
    rw [e, e]; refine g.trans (le_trans ?_ (l a (x.trans y)))
    gcongr; exact rise (by grw [k, add_assoc]; simp [add_comm])
  · split; exacts [moves (‹good i› _ z s k) x z l, bot_le]
  · have half := ENNReal.half_pos p.ne'
    obtain ⟨θ, q, small, one⟩ := ((((ENNReal.continuous_ofReal.comp ((continuous_const_mul (2 * m / δ)).comp (continuous_const_mul 3))).tendsto' 0 0 (by simp)).eventually_le_const
      half).and (eventually_le_nhds one_half_pos)).exists_gt
    obtain ⟨η, near, z⟩ := (((finite_le_nat ⌈δ / θ⌉₊).eventually_all.2 fun j (o : j ≤ _) =>
      have : j * θ ≤ δ + θ := by grw [o, Nat.ceil_lt_add_one (by positivity), add_one_mul, div_mul_cancel₀ _ q.ne']
      h.takes (a := (a + j * θ, b + j * θ)) ⟨add_nonneg z (by positivity), add_nonneg y.1 (by positivity)⟩ (sub_nonneg.2 x) q
        ⟨by dsimp; linarith, by dsimp; linarith [y.2]⟩ _ half).and eventually_mem_nhdsWithin).exists
    refine ⟨η, z, fun s slow => ?_⟩
    filter_upwards [same, key (θ := 3 * θ) (by positivity) (by linarith), (finite_le_nat _).eventually_all.2 fun j o => near j o s slow] with i eq gap near
    rw [eq, eq]
    refine (gauge i _ _ _ (fun _ => full _ _ _) fun _ => full _ _ _).trans (le_trans ?_ ((add_le_add le_rfl ((gap (e, b) ⟨lt.le, y.2⟩).trans small)).trans (ENNReal.add_halves ε).le))
    grw [Finset.sum_le_sum fun k _ => Gauge.triangle _ _ (V i (e, b) (u i k.1 + 3 * θ)) _, Finset.sum_add_distrib, ENNReal.add_div]
    refine add_le_add_left (ENNReal.div_le_of_le_mul' ((Finset.sum_le_card_nsmul _ _ (ε / 2) fun k _ => ?_).trans (by simp))) _
    obtain ⟨z, l⟩ := step i k
    have low := (div_le_iff₀ q).1 (Nat.le_ceil (u i k / θ))
    have high : ⌈u i k / θ⌉₊ * θ ≤ u i k + θ := by grw [Nat.ceil_lt_add_one (by positivity), add_one_mul, div_mul_cancel₀ _ q.ne']
    refine le_trans ?_ (near ⌈u i k / θ⌉₊ (Nat.ceil_mono (by gcongr)))
    rw [Gauge.map_left, Gauge.map_left, ← Gauge.closure_left _ (Z i _)]
    gcongr; exacts [below ⟨add_le_add le_rfl low, add_le_add le_rfl low⟩, above (by dsimp; linarith [y.1]) (by dsimp; linarith) (by dsimp; linarith)]
  · dsimp only; rw [e]
    exact ⟨(const i _ (h.full _ _)).ge.trans (mono i fun k => above z.2 (by linarith [(step i k).1]) (by linarith [(step i k).1])), upper le_rfl⟩

end Deep

end FormsAsCovers.Summit.Diagonal
