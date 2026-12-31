import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ChartCycle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.LargerDivisor

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Hecke NumberField Filter
open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)
open FormsAsCovers.Infinity.True (void void_mul void_move void_sum mem_void)
open FormsAsCovers.Summit.Exact (Pulls)
open MvPolynomial (X supported rename)

variable {n N : ℕ} {P Q ι : Type} [Divisors P] [Divisors Q] {Ω : Set P} {c c' : P → Chain n} {τ τ' : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N]
  {f F F' : Lattices n N → ℝ} {σ σ' : ℝ} {W W' D : P → ℝ} {S : Ω → ℝ} {x : frames n}

variable [NeZero n]

def AreCycles (pr : P → Pair n) (W : P → ℝ) (a : ι → ℝ) (e v : ι → P → ℝ) (Θ : ι → Tests.Poly P) (F : Lattices n N → ℝ) (σ : ℝ) : Prop :=
  ∃ g, Splits a g F σ ∧ ∀ Ω, Ω = sharp pr → ∀ i, ∃ C : Chart N Ω (fun p => (pr p).chain) fun p => graph (pr p).det, C.Carries W (e i) (v i) (Θ i) (g i)

namespace AreCycles
variable {pr pr' : P → Pair n} {Z : P → ℝ} {d : ℕ} [NeZero d]

section
variable {κ : Type} {a : ι → ℝ} {e v : ι → P → ℝ} {Θ : ι → Tests.Poly P} (h : AreCycles pr W a e v Θ F σ)
include h

theorem move (m : IsMoved (fun p => (pr p).chain) (fun p => (pr' p).chain) (fun p => graph (pr p).det) (fun p => graph (pr' p).det) x) :
    AreCycles pr' W a e v Θ (moved x F) (σ - spot (span N x.1)) := by
  obtain ⟨g, s, k⟩ := h
  refine ⟨_, ⟨fun i => (s.1 i).moved x, fun i => near_moved (s.2 i) x, fun _ => s.3 _, fun e => ?_⟩,
    fun Ω eq i => (k Ω (eq.trans (Set.ext fun p => by simp [m.1 p])) i).elim fun _ k => ⟨_, k.move m⟩⟩
  obtain ⟨K, s, f⟩ := s.4 e
  exact ⟨(size x.1⁻¹.1 ^ e * K ·), by simpa only [mul_left_comm] using s.mul_left (size x.1⁻¹.1 ^ e), fun i => (f i).moved x⟩

omit [NeZero n]

theorem pull {ρ : Q → P} (m : Pulls ρ) (U : Flat.IsUnits fun p => (pr (ρ p)).chain) :
    AreCycles (fun p => pr (ρ p)) (W ∘ ρ) a (e · ∘ ρ) (v · ∘ ρ) (fun i => (Θ i).rename (· ∘ ρ)) F σ :=
  h.imp fun _ => .imp_right (by rintro k _ rfl i; exact (k _ rfl i).elim fun _ k => ⟨_, k.pull ⟨m, fun p => p.2⟩ U⟩)

theorem equiv (s : κ ≃ ι) : AreCycles pr W (a ∘ s) (e ∘ s) (v ∘ s) (Θ ∘ s) F σ :=
  let ⟨g, h, k⟩ := h
  ⟨g ∘ s, ⟨fun _ => h.1 _, fun _ => h.2 _, fun z => s.hasSum_iff.2 (h.3 z), fun e => let ⟨K, a, b⟩ := h.4 e; ⟨K ∘ s, s.summable_iff.2 a, fun _ => b _⟩⟩, fun Ω eq _ => k Ω eq _⟩

theorem smul (r : ℝ) : AreCycles pr W (r • a) e v Θ (r • F) σ := h.imp fun _ => .imp_left fun h => ⟨h.1, h.2, fun z => by simpa [mul_assoc] using (h.3 z).mul_left r,
  fun e => (h.4 e).imp fun _ => .imp_left fun s => by simpa [mul_assoc] using s.mul_left |r|⟩

theorem sum {a' : κ → ℝ} {e' v' Θ'} (h' : AreCycles pr W a' e' v' Θ' F' σ) : AreCycles pr W (Sum.elim a a') (Sum.elim e e') (Sum.elim v v') (Sum.elim Θ Θ') (F + F') σ := by
  obtain ⟨⟨g, h, k⟩, g', h', k'⟩ := And.intro h h'
  refine ⟨Sum.elim g g', ⟨Sum.rec h.1 h'.1, Sum.rec h.2 h'.2, fun z => HasSum.sum (h.3 z) (h'.3 z), fun e => ?_⟩, fun Ω eq => Sum.rec (k Ω eq) (k' Ω eq)⟩
  obtain ⟨⟨K, s, f⟩, K', s', f'⟩ := And.intro (h.4 e) (h'.4 e)
  exact ⟨Sum.elim K K', .sum _ s s', Sum.rec f f'⟩

end

variable {a a' : ℕ → ℝ} {e e' v v' : ℕ → P → ℝ} {Θ Θ' : ℕ → Tests.Poly P} {L : P → ℝ} (h : AreCycles pr W a e v Θ F σ) (z : IsSpecial Z N pr) (w : IsShort F σ)
  (node : IsNode (sharp pr) L) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (meet : Below (L ⊓ D) Z) (le : D ≤ W ⊔ 0)

include z node div pos meet

theorem inner_res : ∀ᶠ I in inner (sharp pr) L d, I.T.LiesOn (on _ D) ≤ I.T.LiesOn (on _ Z) ∧ (∀ ⦃a t⦄, I.S.IsTest (I.S.LiesOn Z) a t → I.T.IsTest (I.T.LiesOn (on _ Z)) a (t ∘ I.ι)) ∧
    ∀ {ι : Type} {s : ι → I.T.Ob → ℝ} {t}, I.S.Additive (I.S.LiesOn Z) t → (∀ M, I.T.LiesOn (on _ Z) M → HasSum (s · M) (t (I.ι M))) →
      ∀ M, HasSum (fun i => I.T.res (on _ D) (s i) M) (I.S.res D t (I.ι M)) := by
  filter_upwards [inner_mem div, inner_mem z.1.div, eventually_inner_of_rich (eventually_div (on_div div)), inner_whole (eventually_theories_of_rich (eventually_inf node.div div))] with I mD mZ dD inf
  have sub M (o : I.T.LiesOn (on _ D) M) := (I.inside.liesOn mZ z.1.nonneg).2 ((inf _ (I.inside.mem M) ((I.inside.liesOn mD pos).1 o)).of_isBelow meet)
  refine ⟨sub, fun _ _ t => I.inside.isTest t fun _ => (I.inside.liesOn mZ z.1.nonneg).1, fun add sum M => ?_⟩
  rw [I.res mD dD pos (add.mono fun M o => (inf M o.1 o.2).of_isBelow meet)]
  exact (thick_liesOn _).hasSum_act sum _ (sub _ (liesOn_cone ⟨dD, fun _ => pos _⟩ M))

include h w le

theorem hasSum (mem : ∀ i, X (v i * (D ⊓ e i)) * Θ i ∈ supported ℝ (whole P).Div) : ∀ᶠ T in theories P d, ∀ ⦃b χ⦄, T.IsTest (T.LiesOn L) b χ → T.IsTest (T.LiesOn Z) b χ →
    ∀ M, T.LiesOn L M → HasSum (fun i => a i * T.op (X (v i * (D ⊓ e i)) * Θ i) χ M) (T.res D (test pr T F Z χ) M) := node.of_inner <| by
  obtain ⟨g, s, k⟩ := h
  choose C k using k _ rfl
  have B := ChartNet.of z.charts
  filter_upwards [z.inner_leg rfl B w.isRapid, eventually_inner_of_rich (s.hasSum w.isRapid.1 z.fibre B), inner_res z node div pos meet, inner_whole (z.isLocal w).bound,
    eventually_countable_forall.2 fun i => (inner_whole_op (mem i)).and (eventually_inner_of_rich (((k i).res_inf (s.1 i) (s.2 i) z.fibre B (on_div div) (pos ·) (le ·)).and
      ((k i).res_eq (s.1 i) (s.2 i) z.fibre B (inf_div (on_div div) (k i).div) (le_inf (pos ·) ((k i).mem · |>.1)) inf_le_right)))]
    with I same ⟨_, _, sum⟩ ⟨sub, down, res⟩ ⟨_, bound⟩ k b χ t t'
  refine I.forall_iff.2 fun M => (res (s := fun i => a i • _) (bound t').1 (fun M o => same t' M o ▸ (sum (down t')).2 M o) M).congr_fun fun i => ?_
  rw [map_smul, (k i).2.1 sub (down t'), (k i).2.2 (fun M o => sub M (o.mono (by simp))) (I.inside.isTest t fun M _ => I.inside.mem M), (k i).1 t.1, map_mul (rename _),
    MvPolynomial.rename_X]; rfl

theorem hasSum_mul (h' : AreCycles pr' W' a' e' v' Θ' F' σ') (z' : IsSpecial Z N pr') (w' : IsShort F' σ') (le' : D ≤ W' ⊔ 0) (same : sharp pr = sharp pr')
    (mem : ∀ i j, X (v i * v' j * (D ⊓ (e i ⊓ e' j))) * (Θ i * Θ' j) ∈ supported ℝ (whole P).Div) :
    ∀ᶠ T in theories P d, ∀ ⦃b χ⦄, T.IsTest (T.LiesOn L) b χ → T.IsTest (T.LiesOn Z) b χ → ∀ M, T.LiesOn L M →
      HasSum (fun x : ℕ × ℕ => a x.1 * a' x.2 * T.op (X (v x.1 * v' x.2 * (D ⊓ (e x.1 ⊓ e' x.2))) * (Θ x.1 * Θ' x.2)) χ M)
        (T.res D (test pr' T F' Z (test pr T F Z χ)) M) := node.of_inner <| by
  obtain ⟨⟨g, s, k⟩, g', s', k'⟩ := And.intro h h'
  choose C k using k _ rfl
  choose C' k' using k' _ same
  have fib : IsFibre N (fun p => (pr' p).chain) (fun p => graph (pr' p).det) (on (sharp pr) Z) := by rw [same]; exact z'.fibre
  have B := ChartNet.of z.charts; have B' := ChartNet.of fib.charts
  obtain ⟨⟨_, adm⟩, _, _, bdd⟩ := And.intro (admits_atlas fib σ') B'.bounded
  have r := B'.rapid w'.isRapid
  filter_upwards [z.inner_leg rfl B w.isRapid, z'.inner_leg same B' w'.isRapid, eventually_inner_of_rich (s.hasSum w.isRapid.1 z.fibre B), eventually_inner_of_rich (s'.hasSum w'.isRapid.1 fib B'),
    eventually_inner_of_rich (B'.net.isTest bdd adm fib.convexOn r), eventually_inner_of_rich (B'.net.linear_chi bdd adm fib.convexOn r), inner_res z node div pos meet,
    inner_whole ((z.isLocal w).bound.and (z'.isLocal w').bound), eventually_countable_forall.2 fun x : ℕ × ℕ => (inner_whole_op (mem x.1 x.2)).and
      (eventually_inner_of_rich ((k x.1).res_square (s.1 _) (s.2 _) z.fibre B (on_div div) (pos ·) (k' x.2) (s'.1 _) (s'.2 _) fib B' (le ·) (le' ·)))]
    with I eq eq' ⟨E, sE, sum⟩ ⟨E', sE', sum'⟩ ⟨A, bound⟩ linear ⟨sub, down, res⟩ ⟨⟨_, one⟩, _, two⟩ k b χ t t'
  obtain ⟨tests, sum⟩ := sum (down t')
  refine I.forall_iff.2 fun M => (res (s := fun x : ℕ × ℕ => a' x.2 • B'.net.test I.T (g' x.2) (on _ Z) (a x.1 • B.net.test I.T (g x.1) (on _ Z) (χ ∘ I.ι))) (two (one t')).1
    (fun M o => ?_) M).congr_fun fun x => ?_
  · have all := Summable.of_norm_bounded (g := fun x : ℕ × ℕ => E' x.2 * (E x.1 * b) * I.T.mass M)
      (((summable_mul_of_summable_norm sE.norm sE'.norm).mul_right (b * I.T.mass M)).congr fun _ => by ring) fun x => (Real.norm_eq_abs _).trans_le (((sum' (tests x.1)).1 x.2).le o)
    have total := (all.hasSum.prod_fiberwise fun i => (sum' (tests i)).2 M o).unique (hasSum_map_tsum_of_bounded_linear (Φ := (B'.net.test I.T F' (on _ Z) · M)) (E := A * I.T.mass M)
      (fun a χ t => ((bound a χ t).2.le o).trans_eq (by ring)) (fun a a' χ χ' t t' => by simpa using linear a a' χ χ' 1 1 t t' M o) tests (sE.mul_right b))
    have t₁ := (Objects.IsTest.tsum tests (sE.mul_right b)).2
    have zero := (bound 0 _ ⟨(((down (one t')).smul 1).add (t₁.smul (-1))).1, le_rfl, fun o => by simp [eq t' _ o, (sum _ o).tsum_eq]⟩).2.le o
    rw [linear _ _ _ _ _ _ (down (one t')) t₁ M o, ← total, ← eq' (one t') M o, mul_zero, zero_mul, abs_nonpos_iff, one_mul, neg_one_mul, add_neg_eq_zero] at zero
    exact zero ▸ all.hasSum
  rw [map_smul, (k x).2 sub (I.inside.isTest t fun M _ => I.inside.mem M) (tests x.1), (k x).1 t.1, map_mul (rename _), map_mul (rename _), MvPolynomial.rename_X, mul_comm (a x.1),
    mul_assoc (a' x.2)]; rfl

end AreCycles
end FormsAsCovers.Summit.Fibres
