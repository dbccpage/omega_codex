import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitFields.Sequences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitFields.Dense
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumberFormula
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocity
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Tate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Measure
noncomputable section
namespace ArtinSoluble.C.Zeta.LimitFieldCharacters
open Z Filter Topology Ultra
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {N : ℕ}
  {G : ℕ → Subgroup GQ} {S : ℕ → Set QPlace} {f : K.toSubgroup → Ultra ℂ_[p]} {f' : ℕ → GQ → ℂ_[p]}

theorem unique {Θ Θ'} (a : t.IsZero K T Θ) (b : t.IsZero K T Θ') (hT : IsLevel K T) (pos : 0 < N) (hf : IsLimFn T f) (c : t.Cond N f) : Θ f = Θ' f := by
  obtain ⟨C, hC⟩ := a.bound N pos
  obtain ⟨C', hC'⟩ := b.bound N pos
  obtain ⟨F, _, hF⟩ := exists_fields K
  obtain ⟨S, hS⟩ := hF.exists_setSeq hT.1
  refine sub_eq_zero.1 (vanish (C := C + C') (Θ - Θ') (fun _ _ _ _ => map_add (Θ - Θ') _ _) (fun _ _ _ => map_smul (Θ - Θ') _ _)
    (fun f h c r k => add_mul C C' r ▸ norm_sub_le_of_le (hC f h c r k) (hC' f h c r k)) (fun χ h _ => ?_) hf c)
  obtain ⟨k, -, e⟩ := exists_charSeq χ h.lc h.unr hF hS
  exact sub_eq_zero.2 ((a.val χ _ S k h hF hS e).unique (b.val χ _ S k h hF hS e))

theorem lead_iff {A : Type} [CommRing A] {r} {x : PowerSeries A} {c} : Expansion.Lead r x c ↔ ∀ j ≤ r, x.coeff j = if j = r then c else 0 := by
  refine ⟨fun h j le => ?_, fun h => ?_⟩
  · split_ifs with e
    exacts [e ▸ h.coeff, PowerSeries.X_pow_dvd_iff.1 (h.imp fun _ => And.left) j (le.lt_of_ne e)]
  · obtain ⟨b, rfl⟩ := (PowerSeries.X_pow_dvd_iff (n := r)).2 fun j lt => (h j lt.le).trans (if_neg lt.ne)
    exact ⟨b, rfl, by simpa [PowerSeries.coeff_X_pow_mul'] using h r le_rfl⟩

theorem lim_diff {E : K.toSubgroup → PowerSeries ℤ_[p]} (mul : ∀ a b, E (a * b) = E a * E b) {j} (l : IsFnSeq (fun g => ofZp p ((E g).coeff j)) f') (r)
    (a : Fin r → ℕ → GQ) (ha : ∀ i, ofSeq p (a i) ∈ K.toSubgroup) (b) (g : K.toSubgroup) (e : ofSeq p b = g) :
    HasLim (fun m => diff (f' m) r (a · m) (b m)) (ofZp p ((E g * ∏ i, (E ⟨_, ha i⟩ - 1)).coeff j)) := by
  induction r generalizing b g with
  | zero => simpa [diff] using l.of_eq b g e
  | succ r ih =>
    rw [Fin.prod_univ_succ, ← mul_assoc, mul_sub_one, ← mul, sub_mul, map_sub, map_sub]
    exact (ih (a ·.succ) (fun _ => ha _) (b * a 0) _ (by simp [e])).sub (ih (a ·.succ) (fun _ => ha _) b g e)

theorem Steps.exact (s : Steps t N G S f f') {ι : Type} [Finite ι] (a : ι → ℕ → GQ) (c : ι → ℂ_[p]) (l : ∀ i, HasLim (fun m => f' m (a i m)) (algebraMap _ _ (c i))) :
    ∃ k, Steps t N G S f k ∧ ∀ᶠ m in NatHyperfilter, ∀ i, k m (a i m) = c i := by
  have fa : ∀ᶠ m in NatHyperfilter, c.FactorsThrough fun i => f' m (a i m) := eventually_all.2 fun i => eventually_all.2 fun j => los_eventually_imp fun e =>
    .of_forall fun _ => (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective (((l i).congr e).unique (l j))
  refine ⟨fun m g => Function.extend (fun i => f' m (a i m)) c id (f' m g), ⟨fun g h => ?_,
    s.step.mono fun m h => h.map₂ h dvd_rfl dvd_rfl fun x _ => Function.extend (fun i => f' m (a i m)) c id x⟩, fa.mono fun m h => h.extend_apply _⟩
  by_cases e : ∃ i, ∀ᶠ m in NatHyperfilter, f' m (a i m) = f' m (g m)
  · obtain ⟨i, e⟩ := e
    rw [← ((l i).congr e).unique (s.lim g h)]
    exact (HasLim.const _).congr (by filter_upwards [e, fa] with m e h; rw [← e, h.extend_apply])
  · exact (s.lim g h).congr ((eventually_all.2 fun i => Ultrafilter.eventually_not.2 (not_exists.1 e i)).mono fun m n => (Function.extend_apply' c id _ (not_exists.2 n)).symm)

theorem main (H : HasCochains t) (h : t.Good) (hK : t.Over K) (hT : IsLevel K T) (et : ¬ T ⊆ above p t.conn) : t.IsZero K T (t.zero K T) ∧ t.HasPole K T := by
  obtain ⟨F, _, hF⟩ := exists_fields K
  obtain ⟨S, hS⟩ := hF.exists_setSeq hT.1
  obtain ⟨r, v, E, hv⟩ := exists_etale hF hS h hK hT et
  obtain ⟨n, en⟩ : ∃ n, ∀ᶠ m in NatHyperfilter, ∃ σ : Fin (n + 1) → GQ, t.IsEnum (grp (F m)) σ := ⟨K.toSubgroup.relIndex (⊤ : LimitField p) / 2 - 1, by
    filter_upwards [ae_le hF hK, ae_open hF, IsFieldSeq.relIndex (L := ⊤) (G := fun _ => ⊤) (fun _ => by simp) hF] with m a b c
    obtain ⟨n, σ, i, e⟩ := h.exists_enum a b
    rw [← c, Subgroup.relIndex_top_right, i, show 2 * (n + 1) / 2 - 1 = n by omega]; exact ⟨σ, e⟩⟩
  obtain ⟨σ, hσ⟩ := en.choice
  obtain ⟨C, hC⟩ := H.exists_dist h n r
  obtain ⟨θ, d⟩ := ((((ae_le hF hK).and hσ).and ((ae_lev hF hS hT).and hv)).mono fun m a => hC (F m) (σ m) a.1.1 a.1.2 (S m) a.2.1 (v · m) a.2.2.1 a.2.2.2).choice
  obtain ⟨x, d⟩ := Filter.skolem.1 d
  obtain ⟨s, d⟩ := Ultrafilter.eventually_exists_iff.1 d
  obtain ⟨Θ, lim⟩ := exists_lim hF (d.mono fun _ h => h.1)
  have z : t.IsZero K T Θ := by
    refine ⟨fun N pos => ⟨C N, fun f a c => (exists_steps hF hS h a c).elim fun _ s => (lim pos s).2⟩, fun χ G S' k c hG hS' e => ?_⟩
    obtain ⟨ch, N, pos, s, -⟩ := char_steps hF hS h c e
    refine (lim pos s).1.congr ?_
    filter_upwards [hF.unique hG, hS'.unique hS, d, ch, s.step] with m a b d ch s
    rw [a, b]; exact (d.1.val _ ch s.finite).limUnder_eq.symm
  have z' : t.IsZero K T (t.zero K T) := Classical.epsilon_spec ⟨Θ, z⟩
  obtain ⟨P, u, u1, hP⟩ := exists_pres h hK hT F hF σ hσ v E x (d.mono fun _ h => h.2.1)
  refine ⟨z', r, _, P, (s : ℤ) * u, E, by rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using u1, fun l c => lead_iff.2 fun j le => ?_⟩
  let a := fun g : K.toSubgroup => (l (toCl _ T g)).toAdd
  have la : IsLimFn T a := (UnrOut.isLimFn (γ := toCl K.toSubgroup T) fun w n g i => (cl_coe g).symm.trans (cl_eq_one_of_mem_I n i)).comp (continuous_toAdd.comp l.continuous)
  have cd : ∀ k : ℤ_[p] → Ultra ℂ_[p], t.Cond 1 fun g => k (a g) := fun k w m g i n => congrArg k (c w m g i n)
  have lj : IsLimFn T fun g => ofZp p (Ring.choose (a g) j) := (la.comp (PadicInt.continuous_choose j)).comp continuous_ofPadicInt
  have cj := cd fun y => ofZp p (Ring.choose y j)
  obtain ⟨f, sf⟩ := exists_steps hF hS h lj cj
  obtain ⟨ℓ₀, s0⟩ := exists_steps hF hS h (la.comp continuous_ofPadicInt) (cd _)
  obtain ⟨ℓ, sl, ex⟩ := s0.exact (fun (i : (Fin (n + 1) ⊕ Fin r) × Fin r) m => art (F m) (v i.2.succ m) (x m i.1))
    (fun i => a (Lines.inK _ (ofSeq p fun m => art (F m) (v i.2.succ m) (x m i.1))) • 1) fun i => by
      have e : ∀ y : ℤ_[p], y • (1 : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] y := fun y => by
        have : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) := ⟨fun c => uniformContinuous_const_smul (c : ℚ_[p])⟩
        rw [← UniformSpace.Completion.coe_one, ← UniformSpace.Completion.coe_smul, ← Algebra.algebraMap_eq_smul_one]; rfl
      rw [e, Lines.inK_of_mem ((hF _).2 (.of_forall fun m => ((isArt (F m)).mem _ _).2))]
      exact s0.lim _ _
  let e : ℂ_[p] := if j = r then 1 else 0
  have near : ∀ δ > 0, ∀ᶠ m in NatHyperfilter, ∀ y : Fin r → GQ, (∀ i, y i ∈ grp (F m)) → ∀ b ∈ grp (F m), ‖diff (f m) r y b - e * ∏ i, ℓ m (y i)‖ < δ := by
    refine fun δ pos => los_eventually_forall fun y hy => los_eventually_forall fun b hb => ?_
    have my := fun i => (hF (y · i)).2 (hy.mono fun _ h => h i)
    let E := fun g => PowerSeries.binomialSeries ℤ_[p] (a g)
    have ld := (Expansion.Lead.zero (E ⟨_, (hF b).2 hb⟩)).mul (.prod .univ fun i _ => Expansion.Lead.one (a := E ⟨_, my i⟩ - 1) (by simp [E]))
    refine ((lim_diff (E := E) (j := j) (f' := f) (by simp [E, a]) (by simpa [E] using sf.lim) r _ my b ⟨_, (hF b).2 hb⟩ rfl).sub
      ((HasLim.const e).mul (.prod .univ fun i _ => sl.lim _ (my i)))).eventually_lt ?_
    rw [lead_iff.1 ld j (by simpa)]
    by_cases q : j = r <;> simpa [e, q, E] using pos
  have := (((HasLim.const (e * (s : ℤ))).mul (hP l)).of_sub (b := fun m => θ m (f m)) (Metric.tendsto_nhds.2 fun ε pos => by
    obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt pos (C 1)
    filter_upwards [d, sf.step, sl.step, near δ pos, ex] with m d a b c ex
    have := d.2.2 _ _ e δ a b fun y h b k => (c y h b k).le
    simp only [Prod.forall] at ex
    simp only [ex] at this
    rw [dist_zero_right]; exact this.trans_lt lt)).unique (lim one_pos sf).1
  simp only [Typ.thetaZeroSeries, PowerSeries.coeff_mk, Pi.one_apply, one_mul]
  rw [unique z' z hT one_pos lj cj, ← this]
  by_cases q : j = r <;> simp [e, q, mul_assoc]

theorem tendsto_pow_factorial {x : ℂ_[p]} (h : ‖x - 1‖ < 1) : Tendsto (fun j : ℕ => x ^ j.factorial) atTop (𝓝 1) := by
  have le : ∀ y : ℂ_[p], ‖y - 1‖ < 1 → ∀ n : ℕ, ‖y ^ n - 1‖ ≤ ‖y - 1‖ := fun y h n => by
    have : ‖y‖ ≤ 1 := by simpa [h.le] using IsUltrametricDist.norm_add_le_max (y - 1) 1
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) this)
  have key : ∀ n : ℕ, ‖x ^ p ^ n - 1‖ ≤ max ‖(p : ℂ_[p])‖ ‖x - 1‖ ^ n := fun n => by
    induction n with
    | zero => simpa using h.le
    | succ n ih =>
      rw [pow_succ, pow_mul, ← geom_sum_mul, norm_mul, pow_succ', show ∑ i ∈ .range p, (x ^ p ^ n) ^ i = p + ∑ i ∈ .range p, (x ^ (p ^ n * i) - 1) by simp [pow_mul]]
      exact mul_le_mul ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => le x h _))) ih (norm_nonneg _) (by positivity)
  refine Metric.tendsto_atTop.2 fun ε pos => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (max_lt (Z.norm_p_lt_one (p := p)) h)
  refine ⟨p ^ n, fun j k => ?_⟩
  obtain ⟨m, e⟩ := Nat.dvd_factorial (NeZero.pos _) k
  rw [dist_eq_norm, e, pow_mul]
  exact ((le _ ((le x h _).trans_lt h) m).trans (key n)).trans_lt hn

theorem val₀_norm (H : HasCochains t) (h : t.Good) {G : Subgroup GQ} (hG : IsOpen (G : Set GQ)) (le : G ≤ t.k) {S} (hS : IsLev p G S) (et : ¬ S ⊆ t.conn)
    {χ : GQ → ℂ_[p]} (c : Z.IsChar G S χ) (fin : (χ '' G).Finite) (pos : 0 < N) (pw : ∀ g ∈ G, χ g ^ N = 1) {v} (hv : v ∉ S) {φ} (hφ : Z.IsFrob G v φ) (m : φ ∈ G) :
    t.val₀ G (S ∪ primeOf G v) χ = (1 - χ φ) * t.val₀ G S χ := by
  have η := h.isEta
  have := (((tendsto_pow_factorial (η.pro φ (le m))).const_mul (χ φ)).const_sub 1).mul (H.tendsto_val₀ h hG le hS et c fin)
  rw [mul_one] at this
  refine (this.congr fun j => ?_).limUnder_eq
  have a := (IsAlg.of_finite (B := B) hG ⟨c.1, c.2, c.3, by simp⟩ pos pw).mul ((η.alg.res le hG).zpow j.factorial)
  rw [zpow_natCast] at a
  have cη : Z.IsChar G S t.eta := ⟨η.char.1.mono le, η.char.2, fun a k b l => η.char.3 a (le k) b (le l), fun v n g k => η.char.4 v (mt (hS.above v) n) g (le k)⟩
  refine (h.val_norm a (fun g => ?_) hS ?_ (fun v m => hS.above v (char_of_mem_placesOf m)) hv hφ).symm
  · by_cases m : g ∈ t.Φ <;> simp [m, Nat.succ_le_iff, j.factorial_pos]
  · induction j.factorial with
    | zero => simpa
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact ih.mul' cη

end ArtinSoluble.C.Zeta.LimitFieldCharacters
