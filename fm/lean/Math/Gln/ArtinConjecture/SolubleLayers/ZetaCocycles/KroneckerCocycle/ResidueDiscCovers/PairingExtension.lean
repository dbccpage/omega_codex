import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
noncomputable section
open Filter Topology
namespace ArtinSoluble.Z.K.ResidueDiscCover.Pair
variable {p : ℕ} [Fact p.Prime] {T : Type} {x y : ℂ_[p]} {r : ℝ}

theorem ultrametric_norm_add_le₈ (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem ultrametric_norm_sub_le₈ (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by rw [sub_eq_add_neg]; exact ultrametric_norm_add_le₈ h (by simpa)
theorem norm_le_iff_of_norm_sub_le (h : ‖x - y‖ ≤ r) : ‖x‖ ≤ r ↔ ‖y‖ ≤ r := ⟨fun k => by simpa using ultrametric_norm_sub_le₈ k h, fun k => by simpa using ultrametric_norm_add_le₈ h k⟩

def uniformClosure (V : Submodule ℂ_[p] (T → ℂ_[p])) : Submodule ℂ_[p] (T → ℂ_[p]) where
  carrier := {f | ∀ ε > (0 : ℝ), ∃ g ∈ V, ∀ t, ‖f t - g t‖ ≤ ε}
  zero_mem' ε h := ⟨0, V.zero_mem, by simp [h.le]⟩
  add_mem' a b ε h := by
    obtain ⟨g, hg, e⟩ := a ε h
    obtain ⟨g', hg', e'⟩ := b ε h
    exact ⟨_, V.add_mem hg hg', fun t => by rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact ultrametric_norm_add_le₈ (e t) (e' t)⟩
  smul_mem' c f a ε h := by
    obtain ⟨δ, hδ, k⟩ := exists_pos_mul_lt h ‖c‖
    obtain ⟨g, hg, e⟩ := a δ hδ
    exact ⟨_, V.smul_mem c hg, fun t => by simpa [← mul_sub] using (norm_mul_le_of_le le_rfl (e t)).trans k.le⟩

def Dom (q : Option T → ℂ_[p]) : Prop := ∀ r ≥ (0 : ℝ), (∀ t, ‖q (some t)‖ ≤ r) → ‖q none‖ ≤ r

theorem exists_dvd {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Nonempty T] (f : T → O) :
    ∃ (s : T) (g : T → O), f = f s • g := by
  obtain ⟨s, -, h⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True) (fun t => IsDiscreteValuationRing.addVal O (f t)) (by simp)
  choose g hg using fun t => IsDiscreteValuationRing.addVal_le_iff_dvd.1 ((le_total _ _).elim id (h (j := t) trivial))
  exact ⟨s, g, funext hg⟩

theorem sum_le (l : (T → Witt p) →ₗ[Witt p] Witt p) (r0 : 0 ≤ r) {n : ℕ} (c : Fin n → ℂ_[p]) (f : Fin n → T → Witt p)
    (h : ∀ t, ‖∑ i, c i * (f i t).1‖ ≤ r) : ‖∑ i, c i * (l (f i)).1‖ ≤ r := by
  obtain _ | _ := isEmpty_or_nonempty T
  · simpa [Subsingleton.elim f 0]
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨s, g, hg⟩ := exists_dvd (f 0)
    have key (l : (T → Witt p) →ₗ[Witt p] Witt p) :
        ‖∑ i, c i * (l (f i)).1‖ ≤ r ↔ ‖∑ i : Fin n, c i.succ * (l (f i.succ - f i.succ s • g)).1‖ ≤ r := by
      have e := Fin.sum_univ_succ fun i => c i * (l (f i - f i s • g)).1
      rw [← hg, sub_self, l.map_zero, Subring.coe_zero, mul_zero, zero_add] at e
      refine norm_le_iff_of_norm_sub_le (le_of_eq_of_le (congrArg norm ?_) ((norm_mul_le_of_le (h s) (Witt.norm_le (l g))).trans (mul_one r).le))
      rw [← e]; simp [mul_sub, Finset.sum_mul, mul_assoc]
    exact (key l).2 (ih _ _ fun t => (key (.proj t)).1 (h t))

theorem exists_ext (Γ : Submodule ℂ_[p] (Option T → ℂ_[p])) (h : ∀ q ∈ Γ, Dom q) : ∃ Λ : (T → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    (∀ f, TotallyBounded (Set.range f) → ∀ r ≥ (0 : ℝ), (∀ t, ‖f t‖ ≤ r) → ‖Λ f‖ ≤ r) ∧ (∀ f, (∀ t, f t ∈ Witt p) → Λ f ∈ Witt p) ∧
    ∀ q ∈ uniformClosure (.span ℂ_[p] {q | q ∈ Γ ∧ ∀ t, q t ∈ Witt p}), q none = Λ (q ∘ some) := by
  classical
  let j : (T → Witt p) × Witt p →ₗ[Witt p] Option T → ℂ_[p] :=
    ⟨⟨fun g t => (t.elim g.2 g.1).1, fun _ _ => funext (Option.rec rfl fun _ => rfl)⟩, fun _ _ => funext (Option.rec rfl fun _ => rfl)⟩
  obtain ⟨l, hl⟩ := Witt.ingleton ((Γ.restrictScalars (Witt p)).comap j) fun b x w m =>
    Witt.dvd_iff.2 (h _ m _ (norm_nonneg _) fun t => Witt.dvd_iff.1 (dvd_mul_right b (x t)))
  let V := Submodule.span ℂ_[p] (Set.range fun f => j (f, l f))
  have dV (q) (hq : q ∈ V) : Dom q := by
    obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 hq
    choose f hf using fun i => (g i).2
    simp only [Dom, Finset.sum_apply, ← hf]
    exact fun r r0 => sum_le l r0 c f
  have dC (q) (hq : q ∈ uniformClosure V) : Dom q := fun r r0 k => le_of_forall_gt_imp_ge_of_dense fun ε hε => by
    obtain ⟨g, hg, e⟩ := hq ε (r0.trans_lt hε)
    exact (norm_le_iff_of_norm_sub_le (e _)).2 (dV g hg ε (r0.trans hε.le) fun t => (norm_le_iff_of_norm_sub_le (e _)).1 ((k t).trans hε.le))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (T → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ q ∈ uniformClosure V, q none = Λ (q ∘ some) := by
    obtain ⟨s, hs⟩ := (LinearMap.funLeft ℂ_[p] ℂ_[p] some ∘ₗ (uniformClosure V).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun q e => Subtype.ext (funext (Option.rec
        (norm_le_zero_iff.1 (dC q q.2 0 le_rfl fun t => norm_le_zero_iff.2 (congrFun e t))) (congrFun e))))
    exact ⟨.proj none ∘ₗ (uniformClosure V).subtype ∘ₗ s, fun q k => (congrArg (·.1 none) (LinearMap.congr_fun hs ⟨q, k⟩)).symm⟩
  have mV f : j (f, l f) ∈ V := Submodule.subset_span ⟨f, rfl⟩
  refine ⟨Λ, fun f hf => ?_, fun f hf => ?_, fun q hq => hΛ q fun ε hε => (hq ε hε).imp fun g => .imp_left fun m => Submodule.span_le.2 ?_ m⟩
  · obtain ⟨u, hu, u0, ul⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have ap n : ∃ g ∈ V, ∀ t, ‖f t - g (some t)‖ ≤ u n := by
      obtain ⟨s, hs, k⟩ := Metric.totallyBounded_iff.1 hf _ (u0 n)
      choose c hc e using fun t => Set.mem_iUnion₂.1 (k ⟨t, rfl⟩)
      refine ⟨_, V.sum_mem (t := hs.toFinset) fun a _ => V.smul_mem a (mV fun t => if c t = a then 1 else 0), fun t => ?_⟩
      simpa [j, apply_ite Subtype.val, hc] using (mem_ball_iff_norm.1 (e t)).le
    choose g hg e using ap
    have cl (n m) (k : n ≤ m) : ‖g m none - g n none‖ ≤ u n := dV _ (V.sub_mem (hg m) (hg n)) _ (u0 n).le fun t => by
      simpa using ultrametric_norm_sub_le₈ (e n t) ((e m t).trans (hu.antitone k))
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (u := (g · none))
      (cauchySeq_of_le_tendsto_0' u (by simpa only [dist_eq_norm'] using cl) ul)
    have m : (fun t : Option T => t.elim v f) ∈ uniformClosure V := fun ε hε => by
      obtain ⟨n, hn⟩ := (ul.eventually (ge_mem_nhds hε)).exists
      exact ⟨g n, hg n, Option.rec ((le_of_tendsto (hv.sub_const _).norm (eventually_atTop.2 ⟨n, cl n⟩)).trans hn)
        fun t => (e n t).trans hn⟩
    rw [← show v = Λ f from hΛ _ m]; exact dC _ m
  · rw [← show (l fun t => ⟨_, hf t⟩).1 = Λ f from hΛ (j (fun t => ⟨_, hf t⟩, _)) fun ε hε =>
      ⟨_, mV fun t => ⟨_, hf t⟩, by simp [hε.le]⟩]
    exact Subtype.prop _
  · rintro q ⟨m, w⟩
    have e : j (fun t => ⟨_, w (some t)⟩, ⟨_, w none⟩) = q := funext (Option.rec rfl fun _ => rfl)
    have := mV fun t => ⟨_, w (some t)⟩
    rwa [hl (_, ⟨_, w none⟩) (by rw [Submodule.mem_comap, e]; exact m), e] at this

end ArtinSoluble.Z.K.ResidueDiscCover.Pair
