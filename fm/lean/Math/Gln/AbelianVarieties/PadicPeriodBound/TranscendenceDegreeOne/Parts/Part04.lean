import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Chain
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.Part02

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open JetTheory (NameSampleSpace Ren variableMap₂ pair FZ)
open PeriodBoundConeSystems.EG PeriodBoundGradedLattices.Ar JetTheory.FiniteVariables
theorem unif_iff {Γ : Type} [Fintype Γ] {V : NameSampleSpace → Γ} {𝓘 : Finset Name} (d : DependsOn V (𝓘 : Set Name)) :
    JetTheory.Unif V ↔ HeightLimitLattices.Unif fun x : HeightLimitLattices.Wd 𝓘 => V (extend 𝓘 x) := by
  refine ⟨fun u a a' => ?_, fun u => ⟨⟨𝓘, d⟩, fun a => (prob_eq_finite_prob_extend d (· = a)).trans ?_⟩⟩
  · have := ((prob_eq_finite_prob_extend d (· = a)).symm.trans ((u.2 a).trans (u.2 a').symm)).trans (prob_eq_finite_prob_extend d (· = a'))
    rw [FiniteEntropy₂.pr, FiniteEntropy₂.pr, div_left_inj' (Nat.cast_ne_zero.2 card_ne_zero), Nat.cast_inj] at this
    convert this
  · haveI : Nonempty Γ := ⟨a⟩
    rw [FiniteEntropy₂.pr, div_eq_div_iff (Nat.cast_ne_zero.2 card_ne_zero) (Nat.cast_ne_zero.2 card_ne_zero), one_mul, ← Nat.cast_mul, Nat.cast_inj, mul_comm]
    convert (u.card_eq a).symm
theorem unif_comp {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {V : NameSampleSpace → Γ} (u : JetTheory.Unif V) {f : Γ → Δ} (h : HeightLimitLattices.Unif f) : JetTheory.Unif fun ω => f (V ω) :=
  let ⟨_, d⟩ := u.1; (unif_iff fun _ _ e => congrArg f (d e)).2 (((unif_iff d).1 u).compP h)
variable {F : Type} [Field F] (W : LeveledPartitionPartyModel F)
theorem plus_ker {Γ : Type} {Y : NameSampleSpace → Γ} (l : JetTheory.Loc Y) : (LeveledPartitionParty.F (Setoid.ker Y)).Plus := l.imp fun _ d => LeveledPartitionParty.isOn_F (JetTheory.dependsOn_iff_on.1 d)
theorem mv_FZ {Γ : Type} (g) {Y : NameSampleSpace → Γ} (l : JetTheory.Loc Y) : W.mv g (FZ W Y) = FZ W (variableMap₂ g Y) := (W.mv_F g (plus_ker l)).trans (congrArg W.F (funext fun t => by
  simp only [LeveledPartitionParty.move, LeveledPartitionParty.F]; split_ifs
  exacts [Setoid.ext fun _ _ => g.1.symm.injective.eq_iff, rfl, rfl]))
theorem FZ_unit : FZ W (fun _ => ()) = 0 :=
  (congrArg (fun Y => W.F (LeveledPartitionParty.F Y)) (Setoid.ext fun _ _ => by simp [Setoid.ker_def] : _ = ⊤)).trans W.F_zero
variable {l I : ℕ} {T : Type} [Fintype T] [DecidableEq T] (V : NameSampleSpace → T → ZMod (l ^ I))
def Sel (u : Matrix T T (ZMod (l ^ I))) (s : Set T) {Γ : Type} (Y : NameSampleSpace → Γ) : Prop :=
  IsUnit u ∧ ∀ a b, Y a = Y b ↔ ∀ i ∈ s, (u *ᵥ V a) i = (u *ᵥ V b) i
def nd (s s' : Set T) : ℝ := ∑ k, if k ∈ s ↔ k ∈ s' then 0 else 1
omit [DecidableEq T] in
theorem sd_nd (l I : ℕ) [NeZero l] (s s' : Set T) : sd (I := I) (fun _ : T => ZMod l) {p | p.2 ∈ s} {p | p.2 ∈ s'} = I * Real.log l * nd s s' := by
  rw [sd, nd, sum_prod_type, mul_assoc, Finset.mul_sum, Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl
    (g := fun k => Real.log l * if k ∈ s ↔ k ∈ s' then 0 else 1) fun k _ => by simp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
structure Flg (x : LeveledPartitionParty Name) (C : ℝ) : Prop where
  stb : ∀ g u, IsUnit u → (variableMap₂ g V = fun ω => u *ᵥ V ω) → W.mv g (W.F x) = W.F x
  flat : ∀ {u s s'} {Γ Γ' : Type} {Y : NameSampleSpace → Γ} {Y' : NameSampleSpace → Γ'}, Sel V u s Y → Sel V u s' Y' → dist (FZ W Y) (FZ W Y') ^ 2 = I * Real.log l * nd s s' ∧
    PeriodBoundGradedLattices.dG (PeriodBoundGradedLattices.chn (W.F x) ((I + 1) ^ 3)) (2 * (I + 1) ^ 3) (FZ W Y) (FZ W Y') = dist (FZ W Y) (FZ W Y') ∧
    ∀ {Γ'' : Type} {Y'' : NameSampleSpace → Γ''}, Disjoint s s' → Sel V u (s ∪ s') Y'' → FZ W Y'' = FZ W Y ⊞₂ FZ W Y'
  near : ∀ {u u' s} {Γ Γ' : Type} {Y : NameSampleSpace → Γ} {Y' : NameSampleSpace → Γ'}, Sel V u s Y → Sel V u' s Y' → (∀ i ∈ s, ∀ k, (l : ZMod (l ^ I)) ∣ u i k - u' i k) →
    PeriodBoundGradedLattices.dG (PeriodBoundGradedLattices.chn (W.F x) ((I + 1) ^ 3)) (2 * (I + 1) ^ 3) (FZ W Y) (FZ W Y') ≤ C
theorem exists_flg (l : ℕ) [NeZero l] (T : Type) [Fintype T] [DecidableEq T] : ∃ C, ∀ (I : ℕ) (V : NameSampleSpace → T → ZMod (l ^ I)), ∃ x : LeveledPartitionParty Name, x.Plus ∧
    (JetTheory.Unif V → Flg W V x C) := by
  obtain ⟨m, m0, hm⟩ := near_le
  refine ⟨2 * ((∑ _k : T, Real.log (card (ZMod l))) * m + 1), fun I V => ?_⟩
  by_cases u : JetTheory.Unif V
  swap; · exact ⟨_, plus_ker (Y := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩, fun h => absurd h u⟩
  obtain ⟨𝓘, d⟩ := u.1
  obtain ⟨π, hπ⟩ := exists_hom (Equiv.refl (HeightLimitLattices.Wd 𝓘))
  let ν : UniformizingLabelling (HeightLimitLattices.Wd 𝓘) 0 := ⟨𝓘, (Equiv.prodUnique _ (Fin 1)).symm, π, fun g ω => Prod.ext (hπ g ω) rfl⟩
  let Z := fun x : HeightLimitLattices.Wd 𝓘 => V (extend 𝓘 x)
  have eZ : ∀ ω, Z (rs 𝓘 ω) = V ω := fun ω => d fun n k => by simp [extend, rs, Finset.mem_coe.1 k]
  have g := fun {v : Matrix T T (ZMod (l ^ I))} (h : IsUnit v) => coneSystems_lemma6 (q := l) rfl ((unif_iff d).1 u) h
  have is : ∀ {v s} {Γ : Type} {Y : NameSampleSpace → Γ}, Sel V v s Y → ∃ Y₀, FZ W Y = W.F (ν.par Y₀) ∧
      Is (fun x (n : Fin I) r => dig l n ((v *ᵥ Z x) r)) {p | p.2 ∈ s} Y₀ := fun {v s Γ Y} h =>
    ⟨Setoid.ker fun x => Y (extend 𝓘 x), congrArg (fun Y => W.F (LeveledPartitionParty.F Y)) (Setoid.ext fun a b => (h.2 a b).trans (by
      rw [← eZ a, ← eZ b]; exact (h.2 _ _).symm)), fun a b => (h.2 _ _).trans ⟨fun e p k => congrArg _ (e _ k), fun e i k => by
        simpa [ZMod.val_injective _ |>.eq_iff] using (hi_iff (q := l) rfl (Nat.zero_le _) _ _).2 fun n _ => e (n, i) k⟩⟩
  have p : 0 < (I + 1) ^ 3 := by positivity
  refine ⟨TP ν (FlZ l Z) I, coneSystems_lemma2 _ _ _, fun _ => ⟨fun γ v h e => ?_, fun {_ s s' _ _ _ _} h h' => ?_, fun {v v' s _ _ _ _} h h' e => ?_⟩⟩
  · rw [W.mv_F _ (coneSystems_lemma2 _ _ _)]
    refine congrArg _ (funext fun t => ?_)
    simp only [LeveledPartitionParty.move, TP, wp]
    split_ifs
    · exact le_antisymm (fun _ _ x => γ.1.symm.injective x) bot_le
    · refine Setoid.ext fun x y => (inf_iff _ _ _ _).trans (Iff.trans (forall₂_congr fun i _ => ?_) (inf_iff _ _ _ _).symm)
      have k : ∀ x y, FlZ l Z (i + 1) (rs 𝓘 x) (rs 𝓘 y) ↔ FlZ l V (i + 1) x y := fun x y => by
        rw [FlZ_iff rfl i.2, FlZ_iff rfl i.2, eZ, eZ]
      refine (k _ _).trans (Iff.trans ?_ ((FlZ_lin rfl i.2 V h x y).trans (k _ _).symm))
      rw [← e]; rfl
  · obtain ⟨_, a, b⟩ := is h
    obtain ⟨_, a', b'⟩ := is h'
    obtain ⟨k, k', k''⟩ := (g h.1).flat ν W b b'
    rw [a, a']
    refine ⟨k.trans ?_, k' _ p, fun o h'' => ?_⟩
    · exact sd_nd l I s s'
    · obtain ⟨_, a'', b''⟩ := is h''
      exact a''.trans (k'' _ (o.preimage Prod.snd) b'')
  · obtain ⟨_, a, b⟩ := is h
    obtain ⟨_, a', b'⟩ := is h'
    rw [a, a']
    refine (hm _ _ _ _ _ _ (coneSystems_lemma2 _ _ _) p ((g h.1).near ν W (g h'.1) b b' fun n x y f => forall₂_congr fun i k => ?_)).trans ?_
    · have q : l ∣ l ^ I := dvd_pow_self _ n.pos.ne'
      refine (coneSystems_lemma7 rfl q n f _).trans (Iff.trans (congrArg (fun v => v ⬝ᵥ _ = v ⬝ᵥ _) (funext fun y => ?_)).to_iff (coneSystems_lemma7 rfl q n f _).symm)
      have := map_dvd (ZMod.castHom q (ZMod l)) (e i k y)
      rwa [map_natCast, ZMod.natCast_self, zero_dvd_iff, map_sub, sub_eq_zero] at this
    · have s0 : 0 ≤ ∑ _k : T, Real.log (card (ZMod l)) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
      have := (div_le_iff₀' (Nat.cast_pos.2 p)).2 (((g h.1).nrm ν W).trans (mul_le_mul_of_nonneg_right
        (show (I : ℝ) ^ 3 ≤ ((I + 1) ^ 3 : ℕ) by exact_mod_cast Nat.pow_le_pow_left I.le_succ 3) s0))
      nlinarith [mul_le_mul_of_nonneg_right this m0]

end TranscendenceDegreeOne.E
