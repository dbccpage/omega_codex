import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology.OneRelation
noncomputable section
namespace ArtinSoluble.FoxCalculus₃
open Function Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {G C V W M X : Type} [AddCommGroup M]

section Euler
variable {H : Subgroup (PadicHodge.Γ p)} (hH : IsOpen (H : Set (PadicHodge.Γ p))) {x : Fin (H.index + 2) → H} [Module (MonoidAlgebra ℤ H) M]

def eps (g : H) : ℤ_[p] := cyclotomicCharacter (PadicAlgCl p) p g.1.toRingEquiv

omit [Module (MonoidAlgebra ℤ H) M] in
theorem mem_Z (τ : LocEuler.Act H M) (h : H → M) : h ∈ LocEuler.Z τ ↔ (∀ a b, h (a * b) = h a + τ a (h b)) ∧ IsLocallyConstant h := and_congr_right fun c => by
  have h1 : h 1 = 0 := by simpa [τ.one] using c 1 1
  refine ⟨fun l => (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun l => h1 ▸ l.eventually_eq 1⟩
  rw [← map_mul_left_nhds_one, eventually_map]
  exact l.mono fun a e => by rw [c, e]; simp

theorem Good.tors [Finite M] (o : Good p H M) : IsTorsionKilledByPow p M := (eventually_all.2 fun m => (o m).1).exists

include hH

theorem exists_gens : ∃ x : Fin (H.index + 2) → H, Gens p x := by
  let τ : LocEuler.Act H (ZMod p) := ⟨fun _ => .id _, fun _ => rfl, fun _ _ _ => rfl⟩
  let V := AddSubgroup.toZModSubmodule p (LocEuler.Z τ)
  have E : Nat.card V = _ := LocEuler.card_Z_padic hH (τ := τ) ⟨inferInstance, ⟨1, by simp⟩, Eventually.of_forall fun _ _ => rfl⟩
  have : Finite V := Nat.finite_of_card_ne_zero (E.trans_ne (mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') AddSubgroup.index_ne_zero_of_finite))
  have le := E.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (AddSubgroup.index_dvd_card _)))
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), ← pow_succ, Nat.pow_le_pow_iff_right Finite.one_lt_card] at le
  obtain ⟨x, -, k⟩ := Demushkin.exists_points (V := V) (fun g : H => LinearMap.proj g ∘ₗ V.subtype) (fun z hz => Subtype.ext (funext hz)) rfl
  exact ⟨extend (Fin.castLE le) x 1, fun h a b z => congrArg Subtype.val (k ⟨h, (mem_Z τ h).2 ⟨a, b⟩⟩ fun i =>
    (congrArg h ((Fin.castLE_injective le).extend_apply x 1 i)).symm.trans (z _))⟩

theorem card_sol [Finite M] (D : Gens p x) (o : Good p H M) : Nat.card (sol M x) =
    Nat.card M ^ (H.index + 1) * (AddSubgroup.closure (.range fun a : H × M => σ a.1 • a.2 - pmul (eps a.1) a.2)).index := by
  let τ : LocEuler.Act H M := ⟨fun g => smulAddHom _ M (σ g), by simp, by simp [mul_smul]⟩
  exact (D.card o).trans ((Nat.card_congr (Equiv.subtypeEquivRight (mem_Z τ))).symm.trans
    (LocEuler.card_Z_padic hH ⟨‹_›, o.tors, eventually_all.2 fun m => by simpa [τ] using (o m).2.1 1⟩))

theorem bound (D : Gens p x) : Bound p x := fun M _ _ _ o T => by
  have := Finite.of_surjective _ T.mkQ_surjective
  rw [card_sol hH D o, card_sol hH D (o.quot T), T.card_eq_card_quotient_mul_card, mul_pow, ← mul_rotate,
    ← AddSubgroup.index_comap_of_surjective _ (f := T.mkQ.toAddMonoidHom) T.mkQ_surjective]
  refine Nat.mul_le_mul_left _ (AddSubgroup.index_antitone ((AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun a =>
    AddSubgroup.subset_closure ⟨(a.1, T.mkQ a.2), ?_⟩)))
  rw [map_sub, map_pmul o.tors (o.quot T).tors]; rfl

theorem all_sol [CompactSpace H] (D : Gens p x) (o : Good p H M) : (∀ y, y ∈ sol M x) ↔ ∀ (g : H) (m : M), ∀ᶠ k in atTop, σ g • m = (eps g).appr k • m := by
  have key (T : Submodule (MonoidAlgebra ℤ H) M) [Finite T] : (∀ y, y ∈ sol T x) ↔ ∀ (g : H) (m : T), ∀ᶠ k in atTop, σ g • m.1 = (eps g).appr k • m.1 := by
    have b (N : AddSubgroup T) : N.index = Nat.card T ↔ N = ⊥ := by
      rw [← N.card_mul_index, right_eq_mul₀ AddSubgroup.index_ne_zero_of_finite, AddSubgroup.card_eq_one]
    rw [← AddSubgroup.eq_top_iff', ← AddSubgroup.card_eq_iff_eq_top, card_sol hH D (o.sub T), Nat.card_fun, Nat.card_fin, pow_succ _ (_ + 1),
      mul_right_inj' (pow_ne_zero _ Nat.card_pos.ne'), b, AddSubgroup.closure_eq_bot_iff, Set.range_subset_iff, Prod.forall]
    refine forall₂_congr fun g m => eventually_const.symm.trans (eventually_congr ((eventually_all.2 fun m => (o.sub T m).1).mono fun k h => ?_))
    rw [pmul_eq_of_cast (k := (eps g).appr k) h (u := eps g) rfl]; exact sub_eq_zero.trans Subtype.ext_iff
  refine ⟨fun h g m => ?_, fun h y => ?_⟩
  · obtain ⟨T, _, z, e⟩ := o.lift (fun _ : Unit => m) (Set.finite_range _)
    rw [← show (z ()).1 = m from congrFun e ()]
    refine (key T).1 (fun y => ?_) g _
    obtain ⟨k, c, e⟩ := h (T.subtype ∘ y)
    have m : ∀ g, k g ∈ T := by
      obtain ⟨T', _, k, rfl⟩ := o.lift k c.2.range_finite
      exact D.mem (o.sub T') (c.comap T'.injective_subtype) (T.comap T'.subtype) fun i => (congrArg (· i ∈ T) e).mpr (y i).2
    exact ⟨fun g => ⟨k g, m g⟩, .comap (f := T.subtype) c T.injective_subtype, T.injective_subtype.comp_left e⟩
  · obtain ⟨T, _, y, rfl⟩ := o.lift y (Set.finite_range _)
    exact sol_map _ ((key T).2 (fun g m => h g m) y)
end Euler

def pair (a : MonoidAlgebra ℤ G) (f : G → M) : M := ∑ g ∈ a.coeff.support, a.coeff g • f g

theorem pair_smul [Group G] [Module (MonoidAlgebra ℤ G) M] (a : MonoidAlgebra ℤ G) (m : M) : pair a (σ · • m) = a • m := by
  simp only [pair, ← smul_assoc, ← Finset.sum_smul]
  exact congrArg (· • m) ((Finset.sum_congr rfl fun g _ => by rw [σ, MonoidAlgebra.smul_of]).trans a.sum_coeff_single)

structure Meas (p : ℕ) (C G : Type) where U : Ultrafilter (MonoidAlgebra ℤ G)

variable [NormedAddCommGroup V] [NormedAddCommGroup W]

def Meas.int (μ : Meas p C G) (f : G → V) : V := limUnder μ.U (pair · f)

variable [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [NormedSpace C V] [NormedSpace C W] [FiniteDimensional C V]

variable (p C) in
abbrev nontriv : NontriviallyNormedField C := ⟨let ⟨a, h⟩ := NormedField.exists_one_lt_norm ℚ_[p]; ⟨algebraMap _ C a, by rwa [norm_algebraMap']⟩⟩

variable (p C V) in
include p C in
theorem exists_open {ε : ℝ} (h : 0 < ε) : ∃ N : OpenAddSubgroup V, ∀ v ∈ N, ‖v‖ < ε := by
  let _ := nontriv p C
  have e := (Module.finBasis C V).equivFunL
  obtain ⟨N, h⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ (e.symm.continuous.tendsto' 0 0 (map_zero _) (Metric.ball_mem_nhds 0 h))
  exact ⟨N.comap e.toLinearMap.toAddMonoidHom e.continuous, fun v hv => by simpa using h hv⟩

variable (p C) in
include C in
theorem eventually_small {s : Set V} (h : s ∈ 𝓝 0) (R : ℝ) : ∀ᶠ k in atTop, ∀ v, ‖v‖ ≤ R → p ^ k • v ∈ s := by
  obtain ⟨δ, d, h⟩ := Metric.mem_nhds_iff.1 h
  refine (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))).mul_const R).eventually_lt_const
    (u := δ) (by simpa)).mono fun k l v b => h (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ l))
  rw [← Nat.cast_smul_eq_nsmul C, norm_smul, ← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap', Nat.cast_pow, norm_pow]; gcongr

variable [TopologicalSpace G] [CompactSpace G]

namespace Meas
variable (μ : Meas p C G) {f k : G → V} {ε : ℝ}

theorem cauchy {f : X → G → V} (e : Equicontinuous f) (b : ∀ g, ∃ R, ∀ x, ‖f x g‖ ≤ R) (h : 0 < ε) :
    ∃ a, ∀ᶠ b in μ.U, ∀ x, ‖pair b (f x) - pair a (f x)‖ < ε := by
  obtain ⟨N, hN⟩ := exists_open p C V h
  obtain ⟨δ, d, sub⟩ := Metric.mem_nhds_iff.1 N.mem_nhds_zero
  let F (g : G) (x : X) : V ⧸ N.toAddSubgroup := f x g
  have l : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).2 fun g => (Metric.equicontinuousAt_iff_right.1 (e g) δ d).mono fun _ h =>
    funext fun x => QuotientAddGroup.eq_iff_sub_mem.2 (sub (by rw [mem_ball_zero_iff, ← dist_eq_norm']; exact h x))
  obtain ⟨m, -, hm⟩ := (μ.U.eventually_exists_mem_iff (P := fun m a => pair a F = m) (finite_closure l.range_finite (Set.forall_mem_range.2 fun g => (b g).elim fun R hR =>
    finOrder (p := p) ((eventually_small p C N.mem_nhds_zero R).mono fun k h => funext fun x => (QuotientAddGroup.eq_zero_iff _).2 (h _ (hR x)))))).1
    (.of_forall fun a => ⟨pair a F, AddSubgroup.sum_mem _ fun g _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self g)) _, rfl⟩)
  exact hm.exists.imp fun a ha => hm.mono fun b hb x => hN _ ((QuotientAddGroup.eq_iff_sub_mem (N := N.toAddSubgroup)).1 (by
    simpa [pair, F] using congrFun (hb.trans ha.symm) x))

theorem tendsto (c : Continuous f) : Tendsto (pair · f) μ.U (𝓝 (μ.int f)) := by
  have : CompleteSpace V := let _ := nontriv p C; FiniteDimensional.complete C V
  refine tendsto_nhds_limUnder (CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε h => ?_⟩))
  obtain ⟨a, h⟩ := μ.cauchy (equicontinuous_finite.2 fun _ : Unit => c) (fun g => ⟨_, fun _ => le_rfl⟩) (half_pos h)
  exact ⟨Metric.ball (pair a f) (ε / 2), h.mono fun _ h => mem_ball_iff_norm.2 (h ()), fun _ a _ b =>
    (dist_triangle_right _ _ _).trans_lt ((add_lt_add a b).trans_eq (add_halves ε))⟩

theorem approx {f : X → G → V} (e : Equicontinuous f) (b : ∀ g, ∃ R, ∀ x, ‖f x g‖ ≤ R) (h : 0 < ε) : ∃ a, ∀ x, ‖μ.int (f x) - pair a (f x)‖ ≤ ε :=
  (μ.cauchy e b h).imp fun _ h x => le_of_tendsto ((μ.tendsto (e.continuous x)).sub_const _).norm (h.mono fun _ h => (h x).le)

theorem map (c : Continuous f) (L : V →ₗ[C] W) : μ.int (fun g => L (f g)) = L (μ.int f) := by
  let _ := nontriv p C
  exact (((L.continuous_of_finiteDimensional.tendsto _).comp (μ.tendsto c)).congr fun a => by simp [pair]).limUnder_eq

theorem add (c : Continuous f) (d : Continuous k) : μ.int (fun g => f g + k g) = μ.int f + μ.int k :=
  (((μ.tendsto c).add (μ.tendsto d)).congr fun a => by simp [pair, Finset.sum_add_distrib]).limUnder_eq

theorem sub (c : Continuous f) (d : Continuous k) : μ.int (fun g => f g - k g) = μ.int f - μ.int k :=
  (((μ.tendsto c).sub (μ.tendsto d)).congr fun a => by simp [pair, smul_sub]).limUnder_eq

theorem sum (s : Finset X) {f : X → G → V} (c : ∀ i, Continuous (f i)) : μ.int (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, μ.int (f i) :=
  ((tendsto_finset_sum s fun i _ => μ.tendsto (c i)).congr fun a => by simp only [pair, Finset.smul_sum]; exact Finset.sum_comm).limUnder_eq

theorem mul_const {R : Type} [NormedRing R] [NormedAlgebra C R] [FiniteDimensional C R] {f : G → R} (c : Continuous f) (a : R) :
    μ.int (f · * a) = μ.int f * a := μ.map c (.mulRight C a)

theorem norm_le [IsUltrametricDist V] (c : Continuous f) (h0 : 0 ≤ ε) (h : ∀ g, ‖f g‖ ≤ ε) : ‖μ.int f‖ ≤ ε := le_of_tendsto' (μ.tendsto c).norm fun _ =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun g _ => (IsUltrametricDist.norm_zsmul_le _ _).trans (h g)
end Meas

variable [Group G]

variable (p) in
structure IsRep (ρ : G → V →ₗ[C] V) : Prop where
  mul : ∀ a b v, ρ (a * b) v = ρ a (ρ b v)
  cont : Continuous fun x : V × G => ρ x.2 x.1
  lim : ∀ g v, Tendsto (fun k => ρ (g ^ p ^ k) v) atTop (𝓝 v)

def IsCoc (ρ : G → V →ₗ[C] V) (h : G → V) : Prop := Continuous h ∧ ∀ a b, h (a * b) = h a + ρ a (h b)

variable (p n) in
structure Pres (ε : G → C) where
  x : Fin (n + 2) → G
  r : Fin (n + 2) → Meas p C G
  u : G → Fin (n + 2) → Meas p C G
  spec : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace C V] [FiniteDimensional C V] {ρ : G → V →ₗ[C] V}, IsRep p ρ →
    (∀ h, IsCoc ρ h → ∑ i, (r i).int (ρ · (h (x i))) = 0 ∧ ∀ g, ∑ i, (u g i).int (ρ · (h (x i))) = h g) ∧
    (∀ y : _ → V, ∑ i, (r i).int (ρ · (y i)) = 0 → ∃ h, IsCoc ρ h ∧ ∀ i, h (x i) = y i) ∧
    ((∀ y : _ → V, ∑ i, (r i).int (ρ · (y i)) = 0) ↔ ∀ g v, ρ g v = ε g • v)

variable (C) in
theorem nonempty_pres {H : Subgroup (PadicHodge.Γ p)} (hH : IsOpen (H : Set (PadicHodge.Γ p))) : Nonempty (Pres p H.index fun g : H => algebraMap ℚ_[p] C (eps g)) := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  obtain ⟨x, D⟩ := exists_gens hH
  obtain ⟨U, hU⟩ := (bound hH D).exists_ultra D
  obtain ⟨μ, hμ⟩ : ∃ μ : (Word H H.index → MonoidAlgebra ℤ H) → Meas p C H, ∀ a, (μ a).U = U.map a := ⟨fun a => ⟨_⟩, fun _ => rfl⟩
  refine ⟨x, fun i => μ (·.1 i), fun g i => μ (·.2 g i), fun {V _ _ _ ρ} R => ?_⟩
  obtain ⟨_, act⟩ : ∃ _ : Module (MonoidAlgebra ℤ H) V, ∀ g v, σ g • v = ρ g v := by
    let φ : H →* Module.End C V := ⟨⟨ρ, LinearMap.ext fun v => by simpa using R.lim 1 v⟩, fun a b => LinearMap.ext (R.mul a b)⟩
    exact ⟨.compHom V (MonoidAlgebra.lift ℤ _ _ φ).toRingHom, fun g => LinearMap.congr_fun (MonoidAlgebra.lift_of φ g)⟩
  let 𝒩 := {N : Submodule (MonoidAlgebra ℤ H) V // (N : Set V) ∈ 𝓝 0}
  have basis {ε : ℝ} (h : 0 < ε) : ∃ N : 𝒩, ∀ a b, N.1.mkQ a = N.1.mkQ b → dist a b < ε := by
    obtain ⟨N, hN⟩ := exists_open p C V h
    refine ⟨⟨ofStable (⨅ g, N.toAddSubgroup.comap (ρ g).toAddMonoidHom) fun g v h => AddSubgroup.mem_iInf.2 fun a => by
      simpa [act, R.mul] using AddSubgroup.mem_iInf.1 h (a * g), ?_⟩, fun a b e => (dist_eq_norm _ _).trans_lt (hN _ ?_)⟩
    · exact (isCompact_univ.eventually_forall_of_forall_eventually (P := fun v g => ρ g v ∈ N) fun g _ =>
        (N.isOpen.preimage R.cont).mem_nhds (by simp)).mono fun v h => AddSubgroup.mem_iInf.2 fun g => h g trivial
    · simpa [← act] using AddSubgroup.mem_iInf.1 ((Submodule.Quotient.eq _).1 e) 1
  have sep {a b : V} (h : ∀ N : 𝒩, N.1.mkQ a = N.1.mkQ b) : a = b := eq_of_forall_dist_le fun _ e => (basis e).elim fun N k => (k _ _ (h N)).le
  have ev (N : 𝒩) {X : Type} {l : Filter X} {f : X → V} {v} (h : Tendsto f l (𝓝 v)) : ∀ᶠ x in l, N.1.mkQ (f x) = N.1.mkQ v :=
    ((tendsto_sub_nhds_zero_iff.2 h).eventually_mem N.2).mono fun _ => (Submodule.Quotient.eq _).2
  have qρ (N : 𝒩) (g : H) (v) : σ g • N.1.mkQ v = N.1.mkQ (ρ g v) := congrArg N.1.mkQ (act g v)
  have cont (v : V) : Continuous (ρ · v) := R.cont.comp (.prodMk_right v)
  have good (N : 𝒩) : Good p H (V ⧸ N.1) := N.1.mkQ_surjective.forall.2 fun v => by
    simp only [qρ]
    exact ⟨(eventually_small p C N.2 _).mono fun _ h => (Submodule.Quotient.mk_eq_zero _).2 (h v le_rfl), fun a => ev N ((cont v).tendsto a), fun g => ev N (R.lim g v)⟩
  have lim (N : 𝒩) (a : Word H H.index → Fin (H.index + 2) → MonoidAlgebra ℤ H) (y : _ → V) (m) :
      (∀ᶠ w in U, ∑ i, a w i • N.1.mkQ (y i) = m) ↔ N.1.mkQ (∑ i, (μ (a · i)).int (ρ · (y i))) = m :=
    (eventually_congr ((ev N (tendsto_finset_sum .univ fun i _ => ((μ (a · i)).tendsto (cont (y i))).comp (show Tendsto (a · i) U _ by rw [hμ]; exact le_rfl))).mono
      fun w e => by rw [← e]; simp only [Function.comp, ← act, pair_smul, map_sum, map_smul])).trans eventually_const
  have fw (N : 𝒩) (y : _ → V) {h : H → V ⧸ N.1} (c : Coc h) (e : h ∘ x = N.1.mkQ ∘ y) :
      N.1.mkQ (∑ i, (μ (·.1 i)).int (ρ · (y i))) = 0 ∧ ∀ g, N.1.mkQ (∑ i, (μ (·.2 g i)).int (ρ · (y i))) = h g := by
    have := (hU _ (good N)).1 h c
    simp only [Sol, show ∀ i, h (x i) = N.1.mkQ (y i) from congrFun e] at this
    exact ⟨(lim N (·.1) y _).1 (this.mono fun _ s => s.1), fun g => (lim N (·.2 g) y _).1 (this.mono fun _ s => s.2 g)⟩
  have bw (y : _ → V) (z : ∑ i, (μ (·.1 i)).int (ρ · (y i)) = 0) (N : 𝒩) : N.1.mkQ ∘ y ∈ sol _ x := (hU _ (good N)).2 _ ((lim N (·.1) y 0).2 (congrArg _ z))
  refine ⟨fun h c => ?_, fun y z => ?_, ?_⟩
  · have k (N : 𝒩) := fw N (h ∘ x) (h := fun g => N.1.mkQ (h g))
      ⟨fun a b => by simp only [c.2, map_add, qρ], (IsLocallyConstant.iff_eventually_eq _).2 fun g => ev N (c.1.tendsto g)⟩ rfl
    exact ⟨sep fun N => (k N).1, fun g => sep fun N => (k N).2 g⟩
  · choose h c e using bw y z
    obtain ⟨k, hk⟩ : ∃ k : H → V, ∀ (N : 𝒩) g, N.1.mkQ (k g) = h N g := ⟨_, fun N => (fw N y (c N) (e N)).2⟩
    exact ⟨k, ⟨Metric.continuous_iff'.2 fun g _ d => (basis d).elim fun N l => ((c N).2.eventually_eq g).mono fun _ e => l _ _ (by rw [hk, hk, e]),
      fun a b => sep fun N => by simp only [map_add, ← qρ, hk, (c N).1]⟩, fun i => sep fun N => (hk N _).trans (congrFun (e N) i)⟩
  have cyc (N : 𝒩) : (∀ y, N.1.mkQ ∘ y ∈ sol _ x) ↔ ∀ g v, N.1.mkQ (ρ g v) = N.1.mkQ (algebraMap ℚ_[p] C (eps g) • v) := by
    rw [← N.1.mkQ_surjective.comp_left.forall (p := (· ∈ sol _ x)), all_sol hH D (good N)]
    refine forall_congr' fun g => N.1.mkQ_surjective.forall.trans (forall_congr' fun v => ?_)
    have : Tendsto (fun k => ((eps g).appr k : ℤ_[p])) atTop (𝓝 (eps g)) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by simpa [norm_sub_rev] using (PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 ((eps g).appr_spec k))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))))
    have c : Continuous fun a : ℤ_[p] => algebraMap ℚ_[p] C a • v := ((continuous_algebraMap ℚ_[p] C).comp continuous_subtype_val).smul continuous_const
    exact (eventually_congr ((ev N ((c.tendsto _).comp this)).mono fun k e => by
      rw [← e, qρ, comp_apply, PadicInt.coe_natCast, map_natCast, Nat.cast_smul_eq_nsmul, map_nsmul])).trans eventually_const
  exact ⟨fun z g v => sep fun N => (cyc N).1 (fun y => bw y (z y) N) g v, fun e y => sep fun N =>
    let ⟨h, c, e⟩ := (cyc N).2 (fun g v => congrArg _ (e g v)) y; (fw N y c e).1⟩

end ArtinSoluble.FoxCalculus₃
