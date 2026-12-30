import Gln.GaussianModel.Cohomology.Field.Ultraproduct
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal
noncomputable section
namespace GaussianCohomology
open Filter Topology GaussianFoundations.Laurent
open GaussianFoundations (Site Unbounded)
variable {R ι V W J : Type} [OpField R]

inductive IsTerm : ((V → R) → R) → Prop
  | var (v : V) : IsTerm fun x => x v
  | const (a : R) : IsTerm fun _ => a
  | add {s t} : IsTerm s → IsTerm t → IsTerm fun x => s x + t x
  | mul {s t} : IsTerm s → IsTerm t → IsTerm fun x => s x * t x
  | copy (g : GaussianFoundations.Laurent.Sym) {t} : IsTerm t → IsTerm fun x => g • t x

namespace IsTerm
variable {s t : (V → R) → R}
theorem neg (h : IsTerm t) : IsTerm fun x => -t x := by simpa using (const (-1)).mul h
theorem sub (h : IsTerm s) (h' : IsTerm t) : IsTerm fun x => s x - t x := by simpa [sub_eq_add_neg] using h.add h'.neg
theorem smul {k : Type} [CommRing k] [Algebra k R] (c : k) (h : IsTerm t) : IsTerm fun x => c • t x := by
  simpa only [Algebra.smul_def] using (const _).mul h
theorem sum {s : Finset J} {t : J → (V → R) → R} (h : ∀ j, IsTerm (t j)) : IsTerm fun x => ∑ j ∈ s, t j x := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons j s _ e => simpa only [Finset.sum_cons] using (h j).add e
theorem comp (h : IsTerm t) {f : (W → R) → V → R} (e : ∀ v, IsTerm (f · v)) : IsTerm fun x => t (f x) := by
  induction h with
  | var v => exact e v
  | const a => exact const a
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | copy g _ a => exact a.copy g
end IsTerm

macro "is_term" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact IsTerm.const _ | exact IsTerm.var _ | apply IsTerm.add | apply IsTerm.sub | apply IsTerm.mul | apply IsTerm.neg
  | apply IsTerm.copy | apply IsTerm.smul | refine IsTerm.sum fun _ => ?_)

variable (R) in
def limits (U : Ultrafilter ι) : Filter ((ι → R) → R) := countableGenerate <| .range fun p : {t : ((ι → R) → R) → R // IsTerm t} × Set Site =>
  {L | Tendsto (fun i => ‖p.1.1 (· i)‖) U (𝓝 ‖p.1.1 L‖) ∧ ((∀ᶠ i in U, Lies p.2 (p.1.1 (· i))) → Lies p.2 (p.1.1 L))}

variable {U : Ultrafilter ι}

instance : CountableInterFilter (limits R U) := inferInstanceAs (CountableInterFilter (countableGenerate _))

variable (R) in
class Saturated : Prop where
  neBot {ι : Type} (U : Ultrafilter ι) : (limits R U).NeBot

attribute [instance] Saturated.neBot

namespace Limit
variable {s t : (V → R) → R} {S : Set Site}

theorem keeps (h : IsTerm t) (x : ι → V → R) (S) : ∀ᶠ L in limits R U, Tendsto (fun i => ‖t (x i)‖) U (𝓝 ‖t fun v => L (x · v)‖) ∧
    ((∀ᶠ i in U, Lies S (t (x i))) → Lies S (t fun v => L (x · v))) :=
  CountableGenerateSets.basic ⟨(⟨fun L => t fun v => L (x · v), h.comp fun _ => .var _⟩, S), rfl⟩

variable (U) in
theorem tendsto_term (h : IsTerm t) (x : ι → V → R) : ∀ᶠ L in limits R U, Tendsto (fun i => ‖t (x i)‖) U (𝓝 ‖t fun v => L (x · v)‖) :=
  (keeps h x ∅).mono fun _ => And.left

theorem eq_of_tendsto (h : IsTerm s) (h' : IsTerm t) (x : ι → V → R) (e : Tendsto (fun i => ‖s (x i) - t (x i)‖) U (𝓝 0)) :
    ∀ᶠ L in limits R U, (s fun v => L (x · v)) = t fun v => L (x · v) :=
  (tendsto_term U (h.sub h') x).mono fun _ h => norm_sub_eq_zero_iff.1 (tendsto_nhds_unique h e)

theorem eq_of_eventually {s t : ((ι → R) → R) → R} (e : ∀ᶠ i in U, s (· i) = t (· i)) (h : IsTerm s := by is_term) (h' : IsTerm t := by is_term) :
    ∀ᶠ L in limits R U, s L = t L :=
  eq_of_tendsto h h' (fun i x => x i) (tendsto_nhds_of_eventually_eq (e.mono fun _ => norm_sub_eq_zero_iff.2))

variable (U) (x y : ι → R)

theorem term (h : IsTerm t) (x : ι → V → R) : ∀ᶠ L in limits R U, (L fun i => t (x i)) = t fun v => L (x · v) :=
  eq_of_eventually (.of_forall fun _ => rfl) (.var _) (h.comp fun _ => .var _)
theorem tendsto : ∀ᶠ L in limits R U, Tendsto (‖x ·‖) U (𝓝 ‖L x‖) := tendsto_term U (.var ()) fun i _ => x i
theorem const (a : R) : ∀ᶠ L in limits R U, (L fun _ => a) = a := eq_of_eventually (.of_forall fun _ => rfl)
theorem add : ∀ᶠ L in limits R U, (L fun i => x i + y i) = L x + L y := eq_of_eventually (.of_forall fun _ => rfl)
theorem sub : ∀ᶠ L in limits R U, (L fun i => x i - y i) = L x - L y := eq_of_eventually (.of_forall fun _ => rfl)
theorem mul : ∀ᶠ L in limits R U, (L fun i => x i * y i) = L x * L y := eq_of_eventually (.of_forall fun _ => rfl)
theorem copy (g : GaussianFoundations.Laurent.Sym) : ∀ᶠ L in limits R U, (L fun i => g • x i) = g • L x := eq_of_eventually (.of_forall fun _ => rfl)

variable {U x y}

theorem congr (e : Tendsto (fun i => ‖x i - y i‖) U (𝓝 0)) : ∀ᶠ L in limits R U, L x = L y := eq_of_tendsto (.var x) (.var y) (fun i x => x i) e
theorem commute (e : ∀ᶠ i in U, Commute (x i) (y i)) : ∀ᶠ L in limits R U, Commute (L x) (L y) :=
  eq_of_eventually (s := fun L => L x * L y) (t := fun L => L y * L x) e
theorem lies (l : ∀ᶠ i in U, Lies S (x i)) : ∀ᶠ L in limits R U, Lies S (L x) := (keeps (.var ()) (fun i _ => x i) S).mono fun _ h => h.2 l

end Limit

namespace Saturated
variable [Saturated R] [Countable V] [Countable J] {t : J → (V → R) → R} {S : V → Set Site}

theorem exists_limit (U : Ultrafilter ι) (term : ∀ j, IsTerm (t j)) (x : ι → V → R) (l : ∀ v, ∀ᶠ i in U, Lies (S v) (x i v)) :
    ∃ y : V → R, (∀ v, Lies (S v) (y v)) ∧ ∀ j, Tendsto (fun i => ‖t j (x i)‖) U (𝓝 ‖t j y‖) :=
  let ⟨_, h⟩ := ((eventually_countable_forall.2 fun v => Limit.lies (l v)).and
    (eventually_countable_forall.2 fun j => Limit.tendsto_term U (term j) x)).exists
  ⟨_, h⟩

theorem exists_solution (term : ∀ j, IsTerm (t j)) {a b : J → ℝ}
    (near : ∀ s : Finset J, ∀ ε > 0, ∃ x : V → R, (∀ v, Lies (S v) (x v)) ∧ ∀ j ∈ s, a j - ε ≤ ‖t j x‖ ∧ ‖t j x‖ ≤ b j + ε) :
    ∃ x : V → R, (∀ v, Lies (S v) (x v)) ∧ ∀ j, a j ≤ ‖t j x‖ ∧ ‖t j x‖ ≤ b j := by
  choose x l h using fun p : Finset J × ℕ => near p.1 (1 / (p.2 + 1)) (by positivity)
  obtain ⟨U, le⟩ := exists_ultrafilter_le ((atTop : Filter (Finset J)) ×ˢ (atTop : Filter ℕ))
  obtain ⟨y, l, e⟩ := exists_limit U term x fun v => .of_forall (l · v)
  refine ⟨y, l, fun j => ?_⟩
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_snd.mono_left le)
  have m := ((tendsto_fst.mono_left le).eventually (eventually_ge_atTop {j})).mono fun p l => h p j (l (by simp))
  exact ⟨by simpa using le_of_tendsto_of_tendsto (z.const_sub (a j)) (e j) (m.mono fun _ => And.left),
    by simpa using le_of_tendsto_of_tendsto (e j) (z.const_add (b j)) (m.mono fun _ => And.right)⟩

end Saturated

namespace IsFieldProd
variable {F : ι → Type} [∀ i, OpField (F i)] {π : (∀ i, F i) →+* R} (h : IsFieldProd U π)
include h

theorem exists_term {t : (V → R) → R} (e : IsTerm t) : ∃ s : ∀ i, (V → F i) → F i, ∀ z : ∀ i, V → F i, (π fun i => s i (z i)) = t fun v => π (z · v) := by
  induction e with
  | var v => exact ⟨fun _ x => x v, fun _ => rfl⟩
  | const a => obtain ⟨a, rfl⟩ := h.surjective a; exact ⟨fun i _ => a i, fun _ => rfl⟩
  | add _ _ a b => obtain ⟨s, a⟩ := a; obtain ⟨t, b⟩ := b; exact ⟨s + t, fun z => (map_add π ..).trans (congrArg₂ _ (a z) (b z))⟩
  | mul _ _ a b => obtain ⟨s, a⟩ := a; obtain ⟨t, b⟩ := b; exact ⟨s * t, fun z => (map_mul π ..).trans (congrArg₂ _ (a z) (b z))⟩
  | copy g _ a => obtain ⟨s, a⟩ := a; exact ⟨fun i x => g • s i x, fun z => (h.map_copy ..).trans (congrArg _ (a z))⟩

variable [Unbounded (U : Filter ι)] [Countable J] {t : J → (V → R) → R} (term : ∀ j, IsTerm (t j)) {c : J → ℝ}
include term

theorem exists_diagonal (z : ℕ → ∀ i, V → F i) (e : ∀ j, Tendsto (fun n => ‖t j fun v => π (z n · v)‖) atTop (𝓝 (c j))) :
    ∃ n : ι → ℕ, ∀ j, ‖t j fun v => π fun i => z (n i) i v‖ = c j := by
  choose s eq using fun j => h.exists_term (term j)
  simp only [← eq] at e ⊢
  obtain ⟨n, d⟩ := GaussianFoundations.exists_diagonal (l := (U : Filter ι))
    (p := fun (p : J × ℕ) i (n : ℕ) => ‖s p.1 i (z n i)‖ ∈ Metric.ball (c p.1) (1 / (p.2 + 1))) fun u => by
      obtain ⟨n, m⟩ := (u.eventually_all.2 fun p _ => (e p.1).eventually_mem (Metric.ball_mem_nhds _ (Nat.one_div_pos_of_nat (n := p.2)))).exists
      exact (u.eventually_all.2 fun p a => (h.tendsto _).eventually_mem (Metric.isOpen_ball.mem_nhds (m p a))).mono fun _ h => ⟨n, h⟩
  exact ⟨n, fun j => tendsto_nhds_unique (h.tendsto _) (Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun m _ => d (j, m))⟩

variable [Countable ι]

theorem exists_limit (x : ℕ → V → R) {S : J → Set Site} (e : ∀ j, Tendsto (fun n => ‖t j (x n)‖) atTop (𝓝 (c j)))
    (l : ∀ j, ∀ᶠ n in atTop, Lies (S j) (t j (x n))) : ∃ y, ∀ j, ‖t j y‖ = c j ∧ Lies (S j) (t j y) := by
  obtain ⟨z, rfl⟩ : ∃ z : ℕ → ∀ i, V → F i, (fun n v => π (z n · v)) = x :=
    ⟨fun n i v => (h.surjective (x n v)).choose i, funext₂ fun n v => (h.surjective (x n v)).choose_spec⟩
  have (j : J) : ∃ g : GaussianFoundations.Laurent.Sym, (∀ᶠ n in atTop, g • (t j fun v => π (z n · v)) = t j fun v => π (z n · v)) ∧
      ∀ (n : ι → ℕ) y, y = (t j fun v => π fun i => z (n i) i v) → g • y = y → Lies (S j) y := by
    obtain ⟨s, eq⟩ := h.exists_term (term j)
    obtain ⟨T, le, ct, o⟩ := (lies_pi.2 fun n : {n // Lies (S j) (t j fun v => π (z n · v))} => n.2).exists_countable
    obtain ⟨A, -, ca, a⟩ := (lies_pi.2 fun n => FieldProd.lies_pi.2 fun i => Nominal.lies (s i (z n i))).exists_countable
    obtain ⟨g, f, d⟩ := Site.exists_move_off ct ca (ca.mono Set.sdiff_subset) Set.disjoint_sdiff_right
    refine ⟨g, (l j).mono fun n m => (o.apply ⟨n, m⟩).fixed f, fun n y e r => ?_⟩
    have b : Lies A y := by rw [e, ← eq]; exact h.lies fun i => FieldProd.lies_pi.1 (a.apply (n i)) i
    exact (b.inter (r ▸ b.image g)).mono fun u m => le (by_contra fun n => Set.disjoint_left.1 d ⟨m.1, n⟩ m.2)
  choose g fixed lies using this
  obtain ⟨n, r⟩ := h.exists_diagonal (t := Sum.elim t fun j x => g j • t j x - t j x) (c := Sum.elim c 0)
    (Sum.rec term fun j => ((term j).copy _).sub (term j)) z
    (Sum.rec e fun j => tendsto_nhds_of_eventually_eq ((fixed j).mono fun _ => norm_sub_eq_zero_iff.2))
  exact ⟨_, fun j => ⟨r (.inl j), lies j n _ rfl (norm_sub_eq_zero_iff.1 (r (.inr j)))⟩⟩

omit term in
theorem saturated : Saturated R := by
  classical
  refine ⟨fun {κ} 𝒱 => forall_mem_nonempty_iff_neBot.1 fun _ m => ?_⟩
  obtain ⟨J, sub, ct, le⟩ := mem_countableGenerate_iff.1 m
  have := ct.to_subtype
  choose p e using fun j : J => sub j.2
  let S (j) := if ∀ᶠ i in 𝒱, Lies (p j).2 ((p j).1.1 (· i)) then (p j).2 else .univ
  have l (j) : ∀ᶠ i in 𝒱, Lies (S j) ((p j).1.1 (· i)) := by simp only [S]; split; exacts [‹_›, .of_forall fun _ => Nominal.lies _]
  choose c r using fun j => Exists.intro (p := fun c => Tendsto (fun i => ‖(p j).1.1 (· i)‖) 𝒱 (𝓝 c)) _ (FieldProd.tendsto_limUnder 𝒱 _)
  have := neBot_of_le (le_iInf fun j => le_inf (r j).le_comap (le_principal_iff.2 (l j)))
  obtain ⟨a, u⟩ := @exists_seq_tendsto _ _ (by infer_instance) this
  simp only [tendsto_iInf, tendsto_inf, tendsto_comap_iff, tendsto_principal] at u
  obtain ⟨y, q⟩ := h.exists_limit (fun j => (p j).1.2) (fun n x => x (a n)) (fun j => (u j).1) fun j => (u j).2
  refine ⟨y, le fun j m => ?_⟩
  lift j to J using m
  exact e j ▸ ⟨(q j).1 ▸ r j, fun o => by simpa only [S, o, ite_true] using (q j).2⟩

end IsFieldProd

instance [Countable ι] [Unbounded (U : Filter ι)] : Saturated (UltraPower R U) := (isFieldProd_ultraPower U).saturated
instance [Countable ι] [Unbounded (U : Filter ι)] {F : ι → Type} [∀ i, OpField (F i)] : Saturated (FieldProd F U) :=
  (FieldProd.isFieldProd F U).saturated

end GaussianCohomology
