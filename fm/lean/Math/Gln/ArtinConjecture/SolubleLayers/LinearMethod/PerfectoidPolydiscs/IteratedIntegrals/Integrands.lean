import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.Defs
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open C.Rec Loc
open PuncturedDisc₂ (Fn)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} {Λ : Legs F}
  {J R S : Type} [NormedCommRing R] [NormedAlgebra ℂ_[p] R] [NormedCommRing S] [NormedAlgebra ℂ_[p] S]

variable (K J) in
inductive Kind | zero | root | line (i : J) (u : Kˣ) | out

def kind (i : Option J) (u : K) : Kind K J :=
  if h : ‖u‖ = 1 then i.elim .root (.line · (.mk0 u (norm_ne_zero_iff.1 (h ▸ one_ne_zero)))) else if ‖u‖ < 1 then .zero else .out

theorem kind_lt (i : Option J) {u : K} (h : ‖u‖ < 1) : kind i u = .zero := by rw [kind, dif_neg h.ne, if_pos h]
theorem kind_gt (i : Option J) {u : K} (h : 1 < ‖u‖) : kind i u = .out := by rw [kind, dif_neg h.ne', if_neg h.not_gt]
theorem kind_none {u : K} (h : ‖u‖ = 1) : kind (none : Option J) u = .root := by rw [kind, dif_pos h]; rfl
theorem kind_some (i : J) {u : Kˣ} (h : ‖(u : K)‖ = 1) : kind (some i) (u : K) = .line i u := by rw [kind, dif_pos h, Units.mk0_val]; rfl
theorem exists_unit {u : K} (h : ‖u‖ = 1) : ∃ v : Kˣ, v = u := ⟨.mk0 u (norm_ne_zero_iff.1 (h ▸ one_ne_zero)), rfl⟩

def Smooth {α : Type} (Ψ : Kind K J → α) : Prop := ∀ i, IsLocallyConstant fun u => Ψ (.line i u)

theorem Smooth.isContour {Ψ : Kind K J → ℂ_[p]} (h : Smooth Ψ) (o : Ψ .out = 0) : IsContour 2⁻¹ fun i u => Ψ (kind i u) := by
  have root (u u' : K) (e : ‖u‖ = ‖u'‖) : kind (none : Option J) u = kind none u' := by simp only [kind, Option.elim, dite_eq_ite, e]
  refine ⟨fun i => (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_, fun i u l => ?_, fun i u l => ?_, fun u u' e => by rw [root u u' e]⟩
  · rcases lt_trichotomy ‖u‖ 1 with l | l | l
    · exact ((continuous_norm.tendsto u).eventually_lt_const l).mono fun v m => by rw [kind_lt i l, kind_lt i m]
    · have n : ∀ᶠ v in 𝓝 u, ‖v‖ = 1 :=
        ((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).eventually_mem (mem_sphere_zero_iff_norm.2 l)).mono fun _ => mem_sphere_zero_iff_norm.1
      cases i with
      | none => exact n.mono fun v m => by rw [kind_none l, kind_none m]
      | some i =>
        obtain ⟨u, rfl⟩ := exists_unit l
        have := (h i).eventually_eq u
        rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at this
        filter_upwards [n, this] with v m e
        obtain ⟨v, rfl⟩ := exists_unit m
        rw [kind_some i l, kind_some i m, e v rfl]
    · exact ((continuous_norm.tendsto u).eventually_const_lt l).mono fun v m => by rw [kind_gt i l, kind_gt i m]
  · rw [kind_lt i (l.trans_lt (by norm_num)), kind_lt _ (norm_zero.trans_lt one_pos)]
  · rwa [kind_gt i (l.trans_lt' (by norm_num))]

variable [LinearOrder J]
namespace Node
variable (ω : Node Λ J) (j : J)
def tip : Kind K J := kind (ω.par j) (ω.u j)
def pt : PuncturedDisc₂.Pts Λ := ⟨ω.y j, fun h => ω.ne j (F.emb (true, 0)) (by rw [h, ← zero_smul K (0 : Λ.B1.X), Legs.l, Cover.q_smul, map_zero, zero_mul])⟩
@[simp] theorem smul_pt (γ : J → Kˣ) : (γ • ω).pt j = γ j • ω.pt j := rfl

theorem tip_trichotomy : ω.tip j = .zero ∧ ‖ω.u j‖ < 1 ∨ ω.tip j = .out ∧ 1 < ‖ω.u j‖ ∨ ω.tip j = .root ∧ ‖ω.u j‖ = 1 ∧ ω.par j = none ∨
    ∃ i u, ω.tip j = .line i u ∧ ‖ω.u j‖ = 1 ∧ ω.par j = some i ∧ u⁻¹ • ω.pt j = ω.pt i := by
  rcases lt_trichotomy ‖ω.u j‖ 1 with l | l | l
  · exact .inl ⟨kind_lt _ l, l⟩
  · refine .inr (.inr ?_)
    unfold tip
    cases h : ω.par j with
    | none => exact .inl ⟨kind_none l, l, rfl⟩
    | some i =>
      obtain ⟨u, e⟩ := exists_unit l
      have := ω.eq j i h
      rw [← e] at l this ⊢
      exact .inr ⟨i, u, kind_some i l, l, rfl, inv_smul_eq_iff.2 (Subtype.ext (this u.ne_zero))⟩
  · exact .inr (.inl ⟨kind_gt _ l, l⟩)

theorem tip_smul_eq {γ : J → Kˣ} (h : (ω.par j).elim 1 γ = γ j) : (γ • ω).tip j = ω.tip j := by
  rw [tip, smul_u, h, div_self', Units.val_one, one_mul]; rfl
end Node

variable [Fintype J] {r : ℝ}
variable (Λ J) in
def mons : Submonoid (Node Λ J → ℂ_[p]) where
  carrier := {m | ∃ (Ψ : J → Kind K J → ℂ_[p]) (g : J → PuncturedDisc₂.fracs Λ), (∀ j, Smooth (Ψ j)) ∧ ∀ ω, m ω = ∏ j, Ψ j (ω.tip j) * (g j).1 (ω.pt j)}
  one_mem' := ⟨1, 1, fun _ _ => .const _, by simp⟩
  mul_mem' := fun ⟨Ψ, g, a, b⟩ ⟨Ψ', g', c, d⟩ => ⟨Ψ * Ψ', g * g', fun j i => (a j i).mul (c j i), fun ω => by
    rw [Pi.mul_apply, b, d, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => mul_mul_mul_comm ..⟩

variable (Λ) in
theorem isAnn_box (h : 0 < r) (j : J) : PuncturedDisc₂.IsAnn Λ ((Node.pt · j) '' box Λ r) := ⟨r, h, 1 - r, sub_lt_self _ h, Set.forall_mem_image.2 fun _ m => (m j).1⟩

variable (K) in
theorem isCompact_units : IsCompact {u : Kˣ | ‖(u : K)‖ = 1} := by
  have := FiniteDimensional.proper ℚ_[p] K
  rw [Units.isEmbedding_val₀.isCompact_iff]
  refine (congrArg IsCompact (Set.ext fun u => ?_)).mpr (isCompact_sphere (0 : K) 1)
  rw [mem_sphere_zero_iff_norm]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => (exists_unit h).imp fun v e => ⟨by subst e; exact h, e⟩⟩

theorem tip_compact_induction (j : J) {P : Set (Kind K J) → Prop} (un : ∀ A B, P A → P B → P (A ∪ B)) (one : ∀ t, (∀ i u, Kind.line i u ≠ t) → P {t})
    (line : ∀ i u, ∃ W ∈ 𝓝 u, P (Kind.line i '' W)) : ∃ A, P A ∧ ∀ ω : Node Λ J, ω.tip j ∈ A := by
  have z := un _ _ (one .zero (by simp)) (un _ _ (one .root (by simp)) (one .out (by simp)))
  let : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  obtain ⟨A, a, h⟩ := ((isCompact_univ (X := J)).prod (isCompact_units K)).induction_on (p := fun W => ∃ A, P A ∧ ∀ q ∈ W, Kind.line q.1 q.2 ∈ A)
    ⟨_, z, by simp⟩ (fun _ _ l ⟨A, a, h⟩ => ⟨A, a, fun q m => h q (l m)⟩) (fun _ _ ⟨A, a, h⟩ ⟨B, b, k⟩ => ⟨_, un A B a b, fun q => Or.imp (h q) (k q)⟩)
    fun q _ => let ⟨W, w, h⟩ := line q.1 q.2
      ⟨{q.1} ×ˢ W, nhdsWithin_le_nhds (prod_mem_nhds (by simp) w), _, h, fun x m => ⟨_, m.2, by rw [m.1]⟩⟩
  refine ⟨_, un _ _ a z, fun ω => ?_⟩
  unfold Node.tip kind
  split_ifs with e
  · cases ω.par j with
    | none => simp
    | some i => exact .inl (h (i, _) ⟨trivial, e⟩)
  all_goals simp

theorem bdd_mons_box (h : 0 < r) : UnifLim.Bdd (mons Λ J) (box Λ r) := fun m ⟨Ψ, g, s, e⟩ => by
  choose B hB using fun j => (isAnn_box Λ h j).bdd _ (g j).2
  choose A a mem using fun j => tip_compact_induction (Λ := Λ) j (P := fun A => (Ψ j '' A).Finite) (fun _ _ a b => Set.image_union .. ▸ a.union b) (by simp)
    fun i u => ⟨_, (s j i).eventually_eq u, (Set.finite_singleton (Ψ j (.line i u))).subset (by rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact m)⟩
  choose C hC using fun j => (a j).isBounded.exists_norm_le
  refine ⟨∏ j, C j * B j, fun ω b => ?_⟩
  rw [e, norm_prod]
  gcongr with j
  exact norm_mul_le_of_le (hC j _ ⟨_, mem j ω, rfl⟩) (hB j _ ⟨ω, b, rfl⟩)

theorem lim_ev (h : 0 < r) (j : J) (f : Fn Λ R) : UnifLim (mons Λ J) (box Λ r) fun ω => f.ev (ω.pt j) :=
  (f.lim (isAnn_box Λ h j)).comp (bdd_mons_box h) _ (Set.mapsTo_image _ _) fun g m => .of_mem ⟨1, Pi.mulSingle j ⟨g, m⟩, fun _ _ => .const _, fun ω => by
    rw [Fintype.prod_eq_single j] <;> simp +contextual⟩

theorem unifLim_tip_ev (h : 0 < r) (j : J) {φ : Kind K J → Fn Λ R} (c : ∀ i, Continuous fun u => φ (.line i u)) :
    UnifLim (mons Λ J) (box Λ r) fun ω => (φ (ω.tip j)).ev (ω.pt j) := .of_approx 1 fun ε e => by
  classical
  rw [one_mul]
  refine (tip_compact_induction (Λ := Λ) j (P := fun A => Smooth (· ∈ A) ∧ ∃ g, UnifLim (mons Λ J) (box Λ r) g ∧
    ∀ ω ∈ box Λ r, ω.tip j ∈ A → ‖(φ (ω.tip j)).ev (ω.pt j) - g ω‖ ≤ ε) ?_ (fun t n => ?_) fun i u => ?_).elim
    fun A ⟨⟨_, g, a, b⟩, m⟩ => ⟨g, a, fun ω x => b ω x (m ω)⟩
  · rintro A B ⟨a, f, hf, x⟩ ⟨b, g, hg, y⟩
    have m : (fun ω : Node Λ J => if ω.tip j ∈ A then (1 : ℂ_[p]) else 0) ∈ mons Λ J :=
      ⟨fun k t => if k = j then if t ∈ A then 1 else 0 else 1, 1, fun k i => (a i).comp fun q => if k = j then if q then (1 : ℂ_[p]) else 0 else 1, by simp⟩
    refine ⟨fun i => (a i).comp₂ (b i) Or, _, ((UnifLim.of_mem m).smul (bdd_mons_box h) (hf.sub hg)).add hg, fun ω o t => ?_⟩
    by_cases q : ω.tip j ∈ A
    exacts [by simpa [q] using x ω o q, by simpa [q] using y ω o (t.resolve_left q)]
  · exact ⟨fun i => .of_constant _ (by simp [n]), _, lim_ev h j (φ t), by simp +contextual [e.le]⟩
  · have := PuncturedDisc₂.Fn.tendsto_iff.1 ((c i).tendsto u) _ (isAnn_box Λ h j) ε e
    rw [Units.isEmbedding_val₀.nhds_eq_comap] at this ⊢
    obtain ⟨d, d0, k⟩ := (Metric.nhds_basis_ball.comap _).eventually_iff.1 this
    refine ⟨_, preimage_mem_comap (Metric.ball_mem_nhds _ d0), fun i' => ?_, _, lim_ev h j (φ (.line i u)), fun ω o ⟨v, m, q⟩ => q ▸ (k m _ ⟨ω, o, rfl⟩).le⟩
    have cl := (IsUltrametricDist.isClopen_ball (u : K) d).preimage Units.continuous_val
    generalize Units.val ⁻¹' Metric.ball (u : K) d = W at cl
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    by_cases m : v ∈ W
    exacts [(cl.2.eventually_mem m).mono fun _ n => by simp [m, n], (cl.compl.2.eventually_mem m).mono fun _ (n : _ ∉ W) => by simp [m, n]]

structure Adm (s : Finset J) (Φ : Node Λ J → R) : Prop where
  lim : ∀ r > 0, UnifLim (mons Λ J) (box Λ r) Φ
  out : ∀ ω, ∀ j ∈ s, ω.tip j = .out → Φ ω = 0
  free : ∀ k, (∀ j ∈ s, j < k) → ∀ (u : Kˣ) ω, Φ ((Pi.mulSingle k u : J → Kˣ) • ω) = Φ ω

namespace Adm
variable {s : Finset J} {Φ Θ : Node Λ J → R} {j k : J}
theorem zero : Adm s fun _ : Node Λ J => (0 : R) := ⟨fun _ _ => .const _, by simp, by simp⟩
theorem one : Adm ∅ fun _ : Node Λ J => (1 : R) := ⟨fun _ _ => .const _, by simp, by simp⟩
theorem add (a : Adm s Φ) (b : Adm s Θ) : Adm s fun ω => Φ ω + Θ ω :=
  ⟨fun r h => (a.1 r h).add (b.1 r h), fun ω j m o => by rw [a.2 ω j m o, b.2 ω j m o, add_zero], fun k l u ω => by rw [a.3 k l, b.3 k l]⟩
theorem map (a : Adm s Φ) (f : R →L[ℂ_[p]] S) : Adm s fun ω => f (Φ ω) :=
  ⟨fun r h => (a.1 r h).map f, fun ω j m o => by rw [a.2 ω j m o, map_zero], fun k l u ω => by rw [a.3 k l]⟩
theorem sub (a : Adm s Φ) (b : Adm s Θ) : Adm s fun ω => Φ ω - Θ ω := by simpa [sub_eq_add_neg] using a.add (b.map (-.id _ R))
theorem sum {ι : Type} (t : Finset ι) {Φ : ι → Node Λ J → R} (h : ∀ i, Adm s (Φ i)) : Adm s fun ω => ∑ i ∈ t, Φ i ω := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction _ (Adm s) (fun _ _ => add) zero fun i _ => h i
theorem mul (a : Adm {k} Φ) (b : Adm s Θ) : Adm (insert k s) fun ω => Φ ω * Θ ω :=
  ⟨fun r h => (a.1 r h).mul (bdd_mons_box h) (b.1 r h),
    fun ω j m o => (Finset.mem_insert.1 m).elim (fun m => by rw [a.2 ω j (by simpa) o, zero_mul]) fun m => by rw [b.2 ω j m o, mul_zero],
    fun i l u ω => by rw [a.3 i (by simp [l]), b.3 i fun j m => l j (by simp [m])]⟩
theorem prod (s : Finset J) {φ : J → Node Λ J → R} (h : ∀ j, Adm {j} (φ j)) : Adm s fun ω => ∏ j ∈ s, φ j ω := by
  induction s using Finset.induction with
  | empty => exact one
  | insert k s n ih => simpa only [Finset.prod_insert n] using (h k).mul ih
theorem ev_mul (a : Adm {j} Φ) (f : Fn Λ R) : Adm {j} fun ω => f.ev (ω.pt j) * Φ ω :=
  ⟨fun r h => (lim_ev h j f).mul (bdd_mons_box h) (a.1 r h), fun ω j m o => by rw [a.2 ω j m o, mul_zero],
    fun k l u ω => by rw [a.3 k l, Node.smul_pt, Pi.mulSingle_eq_of_ne (l j (by simp)).ne, one_smul]⟩
theorem tip (j : J) (φ : Kind K J → Fn Λ R) (c : ∀ i, Continuous fun u => φ (.line i u)) (o : φ .out = 0) :
    Adm {j} fun ω : Node Λ J => (φ (ω.tip j)).ev (ω.pt j) := by
  refine ⟨fun r h => unifLim_tip_ev h j c, by simp +contextual [o], fun k l u ω => ?_⟩
  have l := l j (by simp)
  rw [Node.smul_pt, Pi.mulSingle_eq_of_ne l.ne, one_smul, ω.tip_smul_eq]
  cases h : ω.par j with
  | none => simp [l.ne]
  | some i => simp [l.ne, ((ω.lt j i h).trans l).ne]

theorem approx (a : Adm .univ Φ) (T : Set J) (hT : ∀ ω, ∀ j ∈ T, ω.tip j ≠ .root → Φ ω = 0) (h : 0 < r) {ε : ℝ} (e : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → Node Λ J → ℂ_[p]) (x : ι → R),
      (∀ a, ∃ Ψ f n, (∀ j, IsContour 2⁻¹ (Ψ j)) ∧ (∀ j ∈ T, ∀ i, Ψ j (some i) = 0) ∧ term Ψ f n = m a) ∧
      ∀ ω ∈ box Λ r, ‖Φ ω - ∑ a, m a ω • x a‖ ≤ ε := by
  classical
  obtain ⟨g, c, l⟩ := a.lim r h ε e
  let cut (j : J) (t : Kind K J) : ℂ_[p] := if t = .out ∨ j ∈ T ∧ t ≠ .root then 0 else 1
  suffices H : ∃ (ι : Type) (_ : Fintype ι) (m : ι → Node Λ J → ℂ_[p]) (x : ι → R), (∀ a, m a ∈ mons Λ J) ∧ ∀ ω, ∑ a, m a ω • x a = g ω by
    obtain ⟨ι, _, m, x, hm, q⟩ := H
    refine ⟨ι, ‹_›, fun a ω => (∏ j, cut j (ω.tip j)) * m a ω, x, fun a => ?_, fun ω b => ?_⟩
    · obtain ⟨Ψ, g, s, q⟩ := hm a
      choose f hf n q' using fun j => (g j).2
      refine ⟨_, fun j => ⟨f j, hf j⟩, n, fun j => Smooth.isContour (Ψ := fun t => cut j t * Ψ j t)
        (fun i => IsLocallyConstant.mul (.of_constant _ (by simp [cut])) (s j i)) (by simp [cut]), fun j t i => funext fun u => ?_, funext fun ω => ?_⟩
      · have : kind (some i) u ≠ .root := by unfold kind; split_ifs <;> simp
        simp [cut, t, this]
      · simp only [q, q', ← Finset.prod_mul_distrib, ← mul_assoc]; rfl
    · simp only [mul_smul, ← Finset.smul_sum, q]
      by_cases z : ∃ j, ω.tip j = .out ∨ j ∈ T ∧ ω.tip j ≠ .root
      · obtain ⟨j, z⟩ := z
        rw [Finset.prod_eq_zero (f := fun j => cut j (ω.tip j)) (Finset.mem_univ j) (if_pos z), z.elim (a.out ω j (by simp)) fun z => hT ω j z.1 z.2]; simpa using e.le
      · rw [Finset.prod_eq_one fun j _ => if_neg fun h => z ⟨j, h⟩, one_smul]; exact l ω b
  clear l
  induction c with
  | @single m h v => exact ⟨Unit, inferInstance, fun _ => m, fun _ => v, fun _ => h, by simp⟩
  | add _ _ a b =>
    obtain ⟨ι, _, m, x, a, q⟩ := a
    obtain ⟨κ, _, n, y, b, q'⟩ := b
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim m n, Sum.elim x y, Sum.rec a b, by simp [q, q']⟩
end Adm
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
