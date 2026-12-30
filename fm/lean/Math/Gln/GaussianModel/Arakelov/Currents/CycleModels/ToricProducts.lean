import Gln.GaussianModel.Arakelov.Currents.CycleModels.RegularityInWholeDegrees
import Gln.GaussianModel.Arakelov.Currents.CycleModels.PointEvaluationSample

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace Arakelov.Current.Infinite
open Filter Topology Function Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Locus Submodule
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs)
open Fintype (card)
variable {σ ι A σ' ι' A' σ'' ι'' A'' X F R E M : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Fintype σ'] [Fintype ι'] [DecidableEq ι']
  [Nonempty ι'] [CommRing A'] [Algebra ℂ A'] [Fintype σ''] [Fintype ι''] [DecidableEq ι''] [Nonempty ι''] [CommRing A''] [Algebra ℂ A''] [OpField F] [OpField R] [Algebra Qbar F]
  [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {Y' : Locus σ' ι' A'} {Y'' : Locus σ'' ι'' A''} {τ : Maass.Scale} [dvd : Divisible τ]
  (𝔓 : Infinite τ γ E) (P : Sample X Y τ) (U : Region X)

def Depends {β : Type} (S : Set Site) (g : ∀ i : τ, SiteConfiguration i → β) : Prop := ∃ T : Finset Site, 𝔓.owner ⁻¹' T ⊆ S ∧ ∀ i, DependsOn (g i) T

structure IsFamily (t : ℚ) (f : ∀ i : τ, SiteConfiguration i → Y.sphere → ℂ) : Prop where
  depends : 𝔓.Depends U.sitesᶜ f
  small : ∀ ε > 0, ∀ᶠ i in τ.𝒰, ∀ c, ∃ g, Y.Sec ((τ.N i * t) • .unit + .const (τ.N i * ε)) g ∧ ∀ v, Y.ev v g = f i c v

def value (f : ∀ i : τ, SiteConfiguration i → Y.sphere → ℂ) (x : ∀ i : τ, SiteConfiguration i → Y.sphere) : E := 𝔓.legs.op (diag fun i c => f i c (x i c))

def Spreads (t : ℚ) (v : X → E) (L : Lat X E) : Prop := ∃ (κ : Type) (_ : Fintype κ) (x : κ → _) (w : κ → X → E) (c : κ → 𝒪 E),
  (∀ k, 𝔓.Depends U.sites (x k) ∧ w k ∈ L ∧ w k ∈ U.ring E ∧ Lies U.sites (c k : E)) ∧
    ∀ f, 𝔓.IsFamily U t f → ∀ y, 𝔓.value f (P.pt y) * v y = ∑ k, w k y * (𝔓.value f (x k) * c k)

def IsOpen (L : ℚ → Lat X E) : Prop := ∀ a, L a ≤ span _ {v | v ∈ L a ∧ v ∈ U.ring E ∧ ∀ᶠ t in 𝓝[≥] 0, 𝔓.Spreads P U t v (L (a + t))}

structure IsToric (w : ℕ) (L : ℚ → Lat X E) : Prop where
  inside : 𝔓.Inside P U
  opens : 𝔓.IsOpen P U L
  bounded (a) : ∃ s : Set (X → E), s.Finite ∧ s ⊆ U.ring E ∧ L a ≤ span _ s
  stable : (𝔓.space P).Stable (Y.along τ ray) L
  exact (k : ℤ) : |k| ≤ w → IsExact (𝔓.space P).axis L 1 k

structure Model (w : ℕ) (L : ℚ → Lat X E) where
  inside : 𝔓.Inside P U
  toric : (𝔓.space P).Stable (Y.along τ ray) L
  obj : MetrisedLineBundle σ ι → Lat X E
  spans (D) : U.Spans (obj D)
  stable : (𝔓.space P).Stable (Y.singles τ) obj
  exact : ∀ D ∈ Y.ball w, IsExact (𝔓.space P).axis obj .unit D
  embeds : ∀ D ∈ Y.bounded, Embeds E (obj D)
  agree (k : ℤ) : |k| ≤ w → obj (k • .unit) = L k
  least {K} : (𝔓.space P).Stable (Y.singles τ) K → (∀ k : ℤ, L k ≤ K (k • .unit)) → obj ≤ K

def _root_.Arakelov.Current.Sample.Over (p : Y.Map Y') (Q : Sample X Y' τ) : Prop := ∀ x i c, p.pt (P.pt x i c) = Q.pt x i c

variable {𝔓 P U} {V : Region X} {p : Y.Map Y'} {q : Y.Map Y''} {P' : Sample X Y' τ} {P'' : Sample X Y'' τ} {L L' : ℚ → Lat X E} {w : ℕ}

theorem Depends.map₂ {α β δ : Type} {S T W} {f : ∀ i : τ, _ → α} {g : ∀ i : τ, _ → β} (φ : α → β → δ) (h : 𝔓.Depends S f) (k : 𝔓.Depends T g) (a : S ⊆ W) (b : T ⊆ W) :
    𝔓.Depends W fun i c => φ (f i c) (g i c) := open Classical in let ⟨s, p, h⟩ := h; let ⟨t, q, k⟩ := k
  ⟨s ∪ t, by simp [p.trans a, q.trans b], fun i _ _ e => congrArg₂ φ (h i (by simp +contextual [e])) (k i (by simp +contextual [e]))⟩

theorem _root_.Arakelov.Current.Sample.Over.act (h : P.Over p P') (f) : 𝔓.act P (p.single f) = 𝔓.act P' f :=
  f.inductionOn fun _ => funext fun x => congrArg (𝔓.legs.op <| diag ·) (funext₂ fun i c => h x i c ▸ p.ev ..)

theorem IsOpen.spans (h : 𝔓.IsOpen P U L) (a) : U.Spans (L a) := (h a).trans (span_mono fun _ h => ⟨h.1, h.2.1⟩)

theorem IsOpen.narrow (h : 𝔓.IsOpen P U L) {a v} (m : v ∈ L a) : ∀ᶠ t in 𝓝[≥] 0, ∀ f, Y.Small (t • .unit) f → 𝔓.act P (f : τ → A) * v ∈ L (a + t) := by
  refine span_induction (fun v m => m.2.2.mono fun t ⟨κ, _, x, w, c, h, e⟩ f s => ?_) (by simp) (fun _ _ _ _ a b => (a.and b).mono (by simp +contextual [mul_add, add_mem]))
    (fun _ _ _ a => a.mono fun _ h f s => by rw [mul_smul_comm]; exact smul_mem _ _ (h f s)) (h a m)
  have e := e (fun i _ v => Y.ev v (f i)) ⟨⟨∅, by simp, fun _ _ _ _ => rfl⟩, fun ε l => (s ε l).mono fun _ s _ => ⟨_, s.cast, fun _ => rfl⟩⟩
  refine span_le.2 (Set.range_subset_iff.2 (h · |>.2.1)) ((range_comb w).le ⟨fun k => 𝒪.mk (𝔓.value (fun i _ v => Y.ev v (f i)) (x k)) ?_ * c k, (funext e).symm⟩)
  obtain ⟨T, -, d⟩ := (h k).1
  exact 𝔓.le_v_diag (c := 0) (fun i _ _ e => congrArg (Y.ev · (f i)) (d i e)) fun ε l => (s ε l).mono fun _ s _ => (s.le _).trans (by simp [mul_comm])

theorem IsOpen.times (s : Splits p q) (d : U.Apart V) (a : P.Over p P') (b : P.Over q P'') (inside : 𝔓.Inside P'' V) (h : 𝔓.IsOpen P' U L) (k : 𝔓.IsOpen P'' V L') :
    𝔓.IsOpen P (U ⊔ V) fun a => U.times V (L a) (L' a) := fun e => by
  refine (Region.times_mono (h e) (k e)).trans ((d.times_span (fun _ h => h.2.1) fun _ h => h.2.1).trans_le (span_mono (Set.mul_subset_iff.2 fun v ⟨m, r, h⟩ v' ⟨m', r', k⟩ =>
    ⟨Region.mul_mem_times m r m' r', mul_mem (Region.le_left r) (Region.le_right r'), ?_⟩)))
  filter_upwards [h, k] with t ⟨κ, _, x, w, c, h, e⟩ ⟨ν, _, y, w', c', k, e'⟩
  refine ⟨κ × ν, inferInstance, fun j i n => s.glue (x j.1 i n) (y j.2 i n), fun j => w j.1 * w' j.2, fun j => c' j.2 * c j.1, fun j =>
    ⟨(h _).1.map₂ _ (k _).1 Set.subset_union_left Set.subset_union_right, Region.mul_mem_times (h _).2.1 (h _).2.2.1 (k _).2.1 (k _).2.2.1,
      mul_mem (Region.le_left (h _).2.2.1) (Region.le_right (k _).2.2.1),
      (lies_prod.2 ⟨(h j.1).2.2.2.mono Set.subset_union_left, (k j.2).2.2.2.mono Set.subset_union_right⟩).of (by simp +contextual)⟩, fun f F z => ?_⟩
  have e := e (fun i n v => f i n (s.glue v (P''.pt z i n))) ⟨F.1.map₂ (fun (f : _ → ℂ) w v => f (s.glue v w)) ⟨_, inside.1, P''.depends z⟩ (Set.compl_subset_compl.2 Set.subset_union_left)
    d.1.subset_compl_left, fun ε l => (F.2 ε l).mono fun _ h n => (h n).elim fun _ h => by simpa only [h.2] using s.restrict h.1 _⟩ z
  have e' j := e' (fun i n v => f i n (s.glue (x j i n) v)) ⟨F.1.map₂ (fun (f : _ → ℂ) w v => f (s.glue w v)) (h j).1 (Set.compl_subset_compl.2 Set.subset_union_right)
    d.1.subset_compl_right, fun ε l => (F.2 ε l).mono fun _ h n => (h n).elim fun _ h => by simpa only [h.2, s.glue_symm] using s.symm.restrict h.1 _⟩ z
  simp only [value, ← a _, ← b _, s.glue_pt] at e e' ⊢
  rw [Pi.mul_apply, ← mul_assoc, e, sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, (d.comm (h j).2.2.2 (r'.1.apply z)).right_comm, e']; simp [mul_sum, sum_mul, mul_assoc]

theorem _root_.Arakelov.Locus.Splits.multiple_left (s : Splits p q) : ∃ c > 0, ∀ j, Y.Multiple (fun _ => p.pull .unit) (c • .unit) (p.ring <| Y'.seq τ · ·) (Y.seq τ j ^ c) :=
  ⟨card σ' + 2, by simp, fun j => s.induction (t := (card σ' + 2 : ℕ)) (fun f g a b => by
    have := (p.multiple (multiple_seq le_rfl a.cast)).mul (q.small (D := (card σ' + 2) • .unit) b.cast)
    rwa [map_nsmul, map_nsmul, ← smul_add, s.unit] at this) (seq_pow j _).cast⟩

theorem _root_.Arakelov.Locus.Embeds.of_isLat [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [IsLat (𝒪 E) M] : Embeds E M :=
  let ⟨_, f, onto⟩ := (Bezout.eventually_surjective (A := 𝒪 E) (M := M)).exists
  let ⟨i, e⟩ := f.exists_rightInverse_of_surjective (f.range_eq_top.2 onto); ⟨_, inferInstance, i, LeftInverse.injective (g := f) (LinearMap.congr_fun e)⟩

theorem _root_.Arakelov.Current.Region.Apart.isExact {G : Type} [AddCommGroup G] {L : G → Lat X E} {r u a} {z : Fin r → X → E} (d : U.Apart V) (m : ∀ j, z j ∈ U.ring E) (s : ∀ a, U.Spans (L a))
    (M) (h : IsExact (LinearMap.mulLeft _ <| z ·) L u a) : IsExact (LinearMap.mulLeft _ <| z ·) (fun a => U.times V (L a) M) u a := by
  let D : Matrix _ _ (X → E) := .of fun S T => ∑ j ∈ S, if S.erase j = T then RamanujanBound.Koszul.sign j S • z j else 0
  have e c : GaussianVarieties.Jets.kos (LinearMap.mulLeft (𝒪 E)ᵐᵒᵖ <| z ·) c = D.mulVec c := funext fun S => by
    simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, sum_mul]; rw [sum_comm]; simp [GaussianVarieties.Jets.kos_apply, mul_assoc]
  simp only [isExact_iff, e] at h ⊢
  exact d.exact (fun _ => s _) D (fun _ _ => sum_mem fun j _ => ite_mem.2 ⟨fun _ => zsmul_mem (m j) _, fun _ => zero_mem _⟩) h

theorem IsToric.mem (h : 𝔓.IsToric P U w L) {f : τ → A} {t : ℚ} (s : Y.Small (t • .unit) f) (a) : ∀ v ∈ L a, 𝔓.act P f * v ∈ L (a + t) := h.stable.mem (s.mem (rat_mem t)) a

theorem IsToric.mono (h : 𝔓.IsToric P U w L) {n} (l : n ≤ w) : 𝔓.IsToric P U n L := { h with exact k _ := h.exact k (by omega) }

theorem eventually_times (𝔓 : Infinite τ γ E) (s : Splits p q) (w) : ∀ᶠ n in atTop, ∀ {X} {U V : Region X} {P : Sample X Y τ} {P' P'' L L'}, U.Apart V → P.Over p P' → P.Over q P'' →
    𝔓.IsToric P' U n L → 𝔓.IsToric P'' V n L' → 𝔓.Inside P (U ⊔ V) → 𝔓.IsToric P (U ⊔ V) w fun a => U.times V (L a) (L' a) := by
  obtain ⟨r, e, onto⟩ : ∃ (r : ℕ) (e : Fin (r + 1) → Fin (card σ' + 1) × Fin (card σ'' + 1)), Surjective e := ⟨(card σ' + 1) * card σ'' + card σ', _, finProdFinEquiv.symm.surjective⟩
  obtain ⟨N, segre⟩ := exists_segre (Fin (card σ' + 1)) (Fin (card σ'' + 1)) (r + 1)
  filter_upwards [eventually_ge_atTop (w + (card σ + 1) + Graded.Axes.reach r (card σ + 2) + N)] with n big X U V P P' P'' L L' d a b h k inside
  have opens := h.opens.times s d a b k.inside k.opens
  let Z (a : ℚ × ℚ) := U.times V (L a.1) (L' a.2)
  have left {f : τ → A'} {t : ℚ} (s : Y'.Small (t • .unit) f) : ⟨_, p.tame (s.mem (rat_mem t)).1⟩ ∈ (keeps Z (𝔓.space P).form).deg (t, 0) := fun e v m => by
    simpa [Z, a.act] using Region.mul_mem_left (h.inside.act s.mem.1) (h.mem s _) m
  have right {f : τ → A''} {t : ℚ} (s : Y''.Small (t • .unit) f) : ⟨_, q.tame (s.mem (rat_mem t)).1⟩ ∈ (keeps Z (𝔓.space P).form).deg (0, t) := fun e v m => by
    simpa [Z, b.act, d.times_comm] using Region.mul_mem_left (k.inside.act s.mem.1) (k.mem s _) (d.times_comm.le m)
  have both {f g t} (u : Y'.Small (t • .unit) f) (v : Y''.Small (t • .unit) g) : ⟨_, p.tame (u.mem (rat_mem t)).1⟩ * ⟨_, q.tame (v.mem (rat_mem t)).1⟩ ∈ (keeps (fun a => Z (a, a)) (𝔓.space P).form).deg t :=
    fun e _ m => by simpa using (Graded.mul_mem (left u) (right v) rfl) _ _ m
  have stable : (𝔓.space P).Stable (Y.along τ ray) fun a => Z (a, a) := by
    refine ⟨And.left, ?_⟩
    rintro t _ ⟨_, f, small : Y.Small (t • _) f, rfl⟩ e v m
    change 𝔓.act P f * v ∈ _
    obtain l | rfl | l := lt_trichotomy t 0
    · rw [show (f : Single A τ) = 0 from Germ.coe_eq.2 ((small 1 one_pos).mono fun i s => by_contra fun n => (exists_nat s.mem n).elim fun n e =>
        (mul_neg_of_pos_of_neg (Nat.cast_pos.2 (τ.N_pos i)) l).not_ge (le_of_le_of_eq (n (Classical.arbitrary _)).cast_nonneg (by simpa [mul_comm t] using congrFun e.symm _))),
        show 𝔓.act P 0 = 0 from (𝔓.acts P).map_zero]; simp
    · exact (opens.narrow m).self_of_nhdsWithin Set.self_mem_Ici f small
    obtain ⟨j, narrow, pos⟩ := (((tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat t, .of_forall fun n => div_nonneg l.le n.cast_nonneg⟩).eventually (opens.narrow m)).and
      (eventually_gt_atTop 0)).exists
    obtain ⟨K, K', K''⟩ : ∃ K, card σ' < K ∧ card σ'' < K := ⟨card σ' + card σ'' + 1, by omega⟩
    have K0 := K'.pos
    obtain ⟨u, u0, rfl⟩ : ∃ u > 0, (j * K : ℕ) * u = t := ⟨t / (j * K : ℕ), by positivity, by field_simp⟩
    have gen {σ ι A : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] (Y : Locus σ ι A) (l : card σ < K) :=
      exists_generators (Y := Y) (D := fun n => ((K + n + 1 : ℕ) * u) • .unit) dvd.out (Positive.unit.smul u0.le) (by simp [u0]) fun n =>
        (Positive.unit.smul (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (by omega : card σ + 1 ≤ K + n + 1))) u0.le)).cast
    obtain ⟨⟨x, hx, dx⟩, y, hy, dy⟩ := gen Y' K', gen Y'' K''
    obtain ⟨n, eq⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left K pos)
    rw [show (j * K : ℕ) * u / j = K * u by push_cast; field_simp] at narrow
    suffices ∀ n f, Y.Small (((K + n : ℕ) * u) • .unit) f → 𝔓.act P (f : τ → A) * v ∈ Z (e + (K + n : ℕ) * u, e + (K + n : ℕ) * u) from eq ▸ this n f (eq ▸ small)
    refine Nat.rec narrow fun n ih f small => ?_
    obtain ⟨g, sg, eq⟩ : Y.Multiple (fun _ => u • .unit) (((K + n + 1 : ℕ) * u) • .unit) (fun (j : _ × _) i => p.ring (x j.1 i) * q.ring (y j.2 i)) f := s.induction (fun _ _ a b =>
      let ⟨f, a, c⟩ := dx n _ a; let ⟨g, b, d⟩ := dy n _ b
      ⟨fun j i => p.ring (f j.1 i) * q.ring (g j.2 i), fun j => ((p.small (a _)).mul (q.small (b _))).cast (by simp only [← sub_smul, map_smul, ← smul_add, s.unit]),
        (c.and d).mono fun _ e => by simp [← e.1, ← e.2, Fintype.sum_prod_type, sum_mul_sum, mul_mul_mul_comm]⟩) small
    have sg j : Y.Small (((K + n : ℕ) * u) • .unit) (g j) := (sg j).cast
    have := sum_mem fun j (_ : j ∈ univ) => both (hx j.1) (hy j.2) _ _ (ih _ (sg j))
    refine Set.mem_of_eq_of_mem (s := Z _) ((𝔓.space P).form_sum (c := ⟨_, (small.mem (rat_mem _)).1⟩) ((map_sum (Germ.coeRingHom _) (fun j i => g j i * (p.ring (x j.1 i) * q.ring (y j.2 i))) _).symm.trans
      (Germ.coe_eq.2 (eq.mono fun _ e => by simp [← e, mul_comm (g _ _)]))) (fun j => ((sg j).mem (rat_mem _)).1)
      (fun j => mul_mem (p.tame ((hx j.1).mem (rat_mem _)).1) (q.tame ((hy j.2).mem (rat_mem _)).1)) v) ?_
    rwa [Nat.add_succ, Nat.cast_succ, add_one_mul, ← add_assoc]
  refine ⟨inside, opens, fun e => ?_, stable, fun j l => ?_⟩
  · obtain ⟨⟨s, a, b, c⟩, t, a', b', c'⟩ := h.bounded e, k.bounded e
    exact ⟨_, a.mul a', Set.mul_subset_iff.2 fun _ p _ q => mul_mem (Region.le_left (b p)) (Region.le_right (b' q)), (Region.times_mono c c').trans (d.times_span b b').le⟩
  have hx j : Y'.Small ((1 : ℚ) • .unit) (Y'.seq τ j) := ((Y'.isAxes_seq τ).small j).cast
  have hy j : Y''.Small ((1 : ℚ) • .unit) (Y''.seq τ j) := ((Y''.isAxes_seq τ).small j).cast
  have key := koszulHomologySize_le (.strict _) (c := card σ + 2) (a := (j : ℚ)) (ε := 0) (by simp) (fun i => both (hx (e i).1) (hy (e i).2)) (fun i => stable.mem ((Y.line τ).mem i)) (fun i => ?_) fun m lm n ln => ?_
  · exact bot_unique (key.trans (mul_zero _).le)
  · have t := ((p.small (hx (e i).1)).mul (q.small (hy (e i).2))).cast (E := .unit) (by simpa using s.unit)
    obtain ⟨g, m, eq⟩ := (multiple_seq (Y := Y) le_rfl ((Y.small τ).pow_mem t _)).mem (nsmul_mem unit_mem _) fun _ => unit_mem
    refine ⟨fun k => ⟨_, (m k).1⟩, fun k => stable.mem (Graded.cast (𝒜 := Y.singles τ) (m k) ?_), Subtype.ext ((AddSubmonoidClass.coe_finsetSum ..).trans eq)⟩
    change _ = ((card σ + 2) • 1 - 1 : ℚ) • (MetrisedLineBundle.unit : MetrisedLineBundle σ ι); module
  rw [Fintype.card_fin] at lm
  rw [abs_le] at l
  have key := segre (L := Z) (ρ := (𝔓.space P).form) (u := (1, 0)) (v := (0, 1)) (x := fun j => ⟨_, p.tame ((Y'.frame τ).mem j).1⟩) (y := fun j => ⟨_, q.tame ((Y''.frame τ).mem j).1⟩)
    (a := ((j + m + n, j + m + n) : ℚ × ℚ)) onto (fun i => left (hx i)) (fun i => right (hy i)) fun u lu v lv => ⟨?_, ?_⟩
  · rw [koszulHomologySize_congr _ (L := fun a => Z (a, a)) (u := 1) (a := j + m • (Y.line τ).unit + n • 1) (L' := Z) (u' := (1, 0) + (0, 1)) (a' := (j + m + n, j + m + n)) fun _ _ => congrArg Z (by simp)]; exact key.le
  · refine .trans ?_ (d.isExact (fun j => h.inside.act ((Y'.frame τ).mem j).1) h.opens.spans (L' (j + m + n + v)) (h.exact (j + m + n + u) (abs_le.2 (by omega))))
    simp only [← a.act]; exact koszulHomologySize_congr _ (by simp [Z])
  · refine .trans ?_ (d.symm.isExact (fun j => k.inside.act ((Y''.frame τ).mem j).1) k.opens.spans (L (j + m + n + u)) (k.exact (j + m + n + v) (abs_le.2 (by omega))))
    simp only [← b.act]; exact koszulHomologySize_congr _ (by simp [Z, d.times_comm])

variable (Y) in
theorem eventually_model (𝔓 : Infinite τ γ E) (w) : ∀ᶠ n in atTop, ∀ {X U} {P : Sample X Y τ} {L}, 𝔓.IsToric P U n L → Nonempty (𝔓.Model P U w L) := by
  have ball : (Y.frame τ).ball w = Y.ball w := (𝔓.tensorScalarPowerAction Y).ball_eq w
  obtain ⟨n, lt, H⟩ := ((eventually_gt_atTop w).and (eventually_regular (Λ := (𝒪 E)ᵐᵒᵖ) (Y.regular_frame τ) (w := w) (c := (card σ + 1) * (2 * w + 1)) (by positivity) fun a m j =>
    let ⟨t, h, k⟩ := exists_divide (τ := τ) (ball.le m); let ⟨g, k, e⟩ := k j; e ▸ AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.subset_closure (Set.mul_mem_mul (h i) (k i)))).exists
  filter_upwards [eventually_ge_atTop (n + card σ + 1)] with N big X U P L h
  let o : MetrisedLineBundle σ ι := (-n : ℤ) • .unit
  let K D : Lat X E := span _ {𝔓.act P f * v | (f ∈ (Y.singles τ).deg (D - o)) (v ∈ L (-n : ℤ))}
  have mul {f g} (a : f ∈ Y.tame τ) (b : g ∈ Y.tame τ) v : 𝔓.act P (f * g) * v = 𝔓.act P f * (𝔓.act P g * v) := congr($((𝔓.space P).form.map_mul ⟨f, a⟩ ⟨g, b⟩) v)
  have stable : (𝔓.space P).Stable (Y.singles τ) K := ⟨And.left, fun {e _} i a => (span_le (p := (K (a + e)).comap _)).2 fun _ ⟨g, j, v, m, eq⟩ =>
    subset_span ⟨_, Graded.mul_mem i j, v, m, eq ▸ mul i.1 j.1 v⟩⟩
  have le (k : ℤ) : K (k • .unit) ≤ L k := span_le.2 fun _ ⟨f, i, v, m, e⟩ => by
    have i : f ∈ (Y.singles τ).deg ((k + n : ℚ) • .unit) := Graded.cast i (by simp only [o]; module)
    simpa [e] using h.stable.mem (e := k + n) i _ v m
  have agree (k : ℤ) (l : -n ≤ k) : k ≤ N → K (k • .unit) = L k := by
    induction k, l using Int.leInduction with refine fun _ => (le _).antisymm fun v m => ?_
    | base => exact subset_span ⟨1, Graded.cast (Graded.one_mem _) (sub_self _).symm, v, m, (𝔓.space P).form_one (one_mem _) v⟩
    | succ k l ih =>
      obtain ⟨y, e⟩ := exists_sum (x := Y.line τ) (T := h.stable.base) (b := k) ((Graded.Mod.koszulExact_iff _).2 ((homology_eq _ (T := h.stable.base) (s := (Y.line τ).form) (z := (𝔓.space P).axis) (L · |>.subtype)
        (fun _ => Subtype.val_injective) (by simp) fun _ _ j _ e => h.stable.base_act ((Y.line τ).maps j e) _).trans (h.exact (k - card σ) (by grind)))) (by simp) (by simp) ⟨v, m⟩
      rw [show v = _ from congr(($e).1).symm.trans (Submodule.coe_sum ..), add_smul, one_smul]
      exact sum_mem fun j _ => by rw [h.stable.base_act ((Y.line τ).maps j)]; exact stable.mem ((Y.frame τ).mem j) _ _ ((ih (by omega)).ge (y j).2)
  refine ⟨h.inside, h.stable, K, fun D => span_le.2 fun _ ⟨f, i, v, m, e⟩ => e ▸ (h.opens.spans _).mul_mem (fun v m r => subset_span ⟨subset_span ⟨f, i, v, m, rfl⟩, mul_mem (h.inside.act i.1) r⟩) m, stable,
    fun D m => (stable.koszulHomologySize_base _).symm.trans ((H stable.base (fun b ⟨v, m⟩ => ?_) fun k l => (Graded.Mod.koszulExact_iff _).2 ?_).koszulDefect_eq_zero_of_regular _ (ball.ge m)), fun D m => ?_,
    fun k l => agree k (by grind) (by grind), fun s l D => span_le.2 fun _ ⟨f, i, v, m, e⟩ => by simpa [e, o] using s.mem i _ _ (l _ m)⟩
  · suffices ∀ c : (𝒪 E)ᵐᵒᵖ, c • ⟨v, m⟩ ∈ AddSubmonoid.closure {stable.base.act o b f z | (f) (z)} from one_smul (𝒪 E)ᵐᵒᵖ (⟨v, m⟩ : K b) ▸ this 1
    induction m using span_induction with intro c
    | mem _ k =>
      obtain ⟨f, i, v, m, rfl⟩ := k
      exact AddSubmonoid.subset_closure ⟨f, c • ⟨v, (agree _ le_rfl (by omega)).ge m⟩, (map_smul ..).trans (congrArg _ (Subtype.ext (stable.base_act i _)))⟩
    | zero => exact (smul_zero (A := K b) c).symm ▸ zero_mem _
    | add _ _ i j a b => exact (smul_add c (⟨_, i⟩ : K _) ⟨_, j⟩).symm ▸ add_mem (a c) (b c)
    | smul d _ i a => exact mul_smul c d (⟨_, i⟩ : K b) ▸ a _
  · refine (stable.koszulHomologySize_base _).trans ((koszulHomologySize_congr _ fun j i => ?_).trans (h.exact k (by omega)))
    rw [← natCast_zsmul, ← add_smul, agree _ (by grind) (by simp at i; grind)]; simp
  obtain ⟨k, b⟩ := (eventually_ball m).exists
  obtain ⟨κ, _, u, s, inj⟩ := 𝔓.exists_faithful P b.2
  obtain ⟨t, fin, -, l⟩ := h.bounded (k : ℤ)
  have := saturated_bot_pi_field.isLat_of_fg (fg_span fin : (span (𝒪 E)ᵐᵒᵖ t).FG)
  exact (Embeds.pi fun _ : κ => .of_isLat (M := span (𝒪 E)ᵐᵒᵖ t)).of (.pi fun j => (LinearMap.mulLeft _ (𝔓.act P (u j))).restrict fun v m =>
    l (le k ((congrArg K (by module)).le (stable.mem ((s j).mem' b.2.continuous) _ v m)))) ((injective_iff_map_eq_zero _).2 fun v z => Subtype.ext (inj _ fun j => congr(($z j).1)))

end Arakelov.Current.Infinite
