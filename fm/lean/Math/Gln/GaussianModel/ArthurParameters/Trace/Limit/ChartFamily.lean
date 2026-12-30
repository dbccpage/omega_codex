import Gln.GaussianModel.ArthurParameters.Trace.Limit.InitialIdeal
import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.SeshadriJets

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Function IsLocalRing RamanujanBound Variety Cut Filter
variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {X : Variety k} [X.Projective] [X.Integral] [IsDomain X.A] {T : Cone k}
  (ψ : Chart X T) {g : X.G} {m n : ℤ} {τ : K}

structure HasEnoughLeadingTerms : Prop where
  lead : ∃ L, ∀ g n, ∀ᶠ j : ℕ in atTop, ∀ u ∈ T.sec (ψ.deg g, n), ∃ f ∈ sec X (g + j • L), f ∈ ψ.fil n ∧ ψ.coeff n f = u
  unit (y : T.Pt) (γ) : ∃ g n, ∃ u ∈ T.sec (ψ.deg g - γ, n), u ∉ y.ideal

variable (T) in
structure Clears where
  deg : T.B.G × ℤ
  val : T.B.A
  mem : val ∈ T.part deg
  dvd : T.unitForm.val ∣ val
  clears (u : T.Sec) : ∀ᶠ m : ℕ in atTop, ∃ b, T.toSec b = T.toSec val ^ m * u

theorem exists_clears {y : T.B.Point} (h : T.unitForm.val ∉ y.ideal) : ∃ t : Clears T, t.val ∉ y.ideal := by
  obtain ⟨⟨d, (s : T.B.A), mem⟩, irr, no⟩ := (T.forget.pt y).exists_form
  refine ⟨⟨_, T.unitForm.val * s, T.stack.mul_mem T.θ.mem mem rfl, dvd_mul_right .., fun u => ?_⟩, y.isPrime.mul_notMem h (mt (T.forget.mem_pt mem).2 no)⟩
  obtain ⟨n, a, e⟩ : ∃ (n : ℕ) (a : T.B.A), T.toSec ((T.unitForm.val * s) ^ n) * u = T.toSec a := Sat.exists_pow (θ := T.θ) u irr
  exact eventually_atTop.2 ⟨n, fun m l => ⟨(T.unitForm.val * s) ^ (m - n) * a, by rw [map_mul, ← e, ← mul_assoc, ← map_mul, pow_sub_mul_pow _ l, map_pow]⟩⟩

def Clears.pt (t : Clears T) {y : T.B.Point} (h : t.val ∉ y.ideal) : T.Pt := .of y (mt (Ideal.mem_of_dvd _ t.dvd) h)

theorem mem_part {b d} (h : T.toSec b ∈ T.sec d) : b ∈ T.part d := (Sat.of_mem_iff (θ := T.θ)).1 h

theorem Clears.mem_part (t : Clears T) {b u d j} (h : u ∈ T.sec d) (e : T.toSec b = T.toSec t.val ^ j * u) : b ∈ T.part (j • t.deg + d) :=
  Limit.mem_part (e ▸ SetLike.mul_mem_graded (SetLike.pow_mem_graded j (Cone.toSec_mem t.mem)) h)

theorem Clears.mem_iff (t : Clears T) {y : T.B.Point} (n : t.val ∉ y.ideal) {b u d} {j : ℕ} (h : u ∈ T.sec d) (e : T.toSec b = T.toSec t.val ^ j * u) :
    u ∈ (t.pt n).ideal ↔ b ∈ y.ideal :=
  (Cone.Pt.mem_iff (s := t.val ^ j) (fun m => n ((Cone.Pt.mem_of t.mem).1 ((t.pt n).base.isPrime.mem_of_pow_mem j m))) (by rw [map_pow, e])).trans (Cone.Pt.mem_of (t.mem_part h e))

include ψ in
theorem exists_coeff (gen : X.Generated g) (y : T.Pt) : ∃ n, ∃ u ∈ T.sec (ψ.deg g, n), u ∉ y.ideal := by
  obtain ⟨z, l, c, -⟩ := y.exists_core
  obtain ⟨a, m, no⟩ := gen (ψ.pt z.base)
  contrapose! no
  exact (Sat.of_mem_ideal (θ := 1) (Ideal.one_notMem _)).1 ((ψ.mem_van_iff c (Sat.of_mem m)).2 fun n => Cone.Pt.ideal_mono l (no n _ (ψ.coeff_mem (Sat.of_mem m) n)))

variable (t : Clears T)

def germs (d : (X.G × ℕ) × ℤ) : Submodule k (Sec X × T.B.A) where
  carrier := {a | a.1 ∈ sec X d.1.1 ∧ a.1 ∈ ψ.fil d.2 ∧ T.toSec a.2 = T.toSec t.val ^ d.1.2 * ψ.coeff d.2 a.1}
  zero_mem' := by simp
  add_mem' p q := ⟨add_mem p.1 q.1, add_mem p.2.1 q.2.1, by simp [p.2.2, q.2.2, mul_add]⟩
  smul_mem' c _ p := ⟨Submodule.smul_mem _ c p.1, Submodule.smul_mem _ c p.2.1, by simp [p.2.2]⟩

theorem pow_mem_germs (j : ℕ) : (1, t.val ^ j) ∈ germs ψ t ((0, j), 0) := ⟨SetLike.one_mem_graded _, ψ.one_mem_fil, by simp⟩

instance : SetLike.GradedMonoid (germs ψ t) where
  one_mem := Set.mem_of_eq_of_mem (by simp [Prod.mk_one_one]) (pow_mem_germs ψ t 0)
  mul_mem _ _ _ _ p q := ⟨SetLike.mul_mem_graded p.1 q.1, Chart.fil_mul p.2.1 q.2.1, by simp [p.2.2, q.2.2, Chart.coeff_mul p.2.1 q.2.1]; ring⟩

variable {ψ}

theorem HasEnoughLeadingTerms.exists_germ (h : HasEnoughLeadingTerms ψ) : ∃ L, ∀ {g n u}, u ∈ T.sec (ψ.deg g, n) → ∀ l, ∀ᶠ j : ℕ in atTop,
    ∃ a ∈ germs ψ t ((j • L, j) + (g, l), n), T.toSec a.2 = T.toSec t.val ^ (j + l) * u := h.lead.imp fun L h g n u m l => by
  filter_upwards [h g n, (tendsto_add_atTop_nat l).eventually (t.clears u)] with j h ⟨b, e⟩
  obtain ⟨f, p, q, rfl⟩ := h u m
  exact ⟨(f, b), ⟨show f ∈ sec X (j • L + g) from add_comm g _ ▸ p, q, e⟩, e⟩

def HasEnoughLeadingTerms.leading (h : HasEnoughLeadingTerms ψ) : Leading (Sec X) T.B where
  ι := X.G × ℕ
  M := germs ψ t
  deg i := i.2 • t.deg.1 + ψ.deg i.1
  mem m := T.part_le _ (t.mem_part (ψ.coeff_mem m.1 _) m.2.2)
  one := ⟨SetLike.one_mem_graded _, Chart.fil_mono ψ.one_mem_fil (by simp), by simp [Chart.mem_fil.1 ψ.one_mem_fil (-1)]⟩
  indep i n := ⟨T.stack.O.proj (i.2 • t.deg + (ψ.deg i.1, n) : T.B.G × ℤ), fun m a p => by
    have := t.mem_part (ψ.coeff_mem p.1 _) p.2.2
    split_ifs with e
    exacts [e ▸ T.stack.O.proj_of_mem this, T.stack.O.proj_of_ne this fun z => e (add_left_cancel (congrArg Prod.snd z))]⟩
  U := {y | t.val ∉ y.ideal}
  lower _ _ l := mt (@l _)
  div {y i n f} u m := by
    obtain ⟨j, b, e⟩ := (t.clears (ψ.coeff (n + 1) f)).exists
    refine ⟨_, _, pow_mem_germs ψ t j, mt (y.isPrime.mem_of_pow_mem j) u, b * t.val ^ i.2, by simpa using m.1, ?_, by simp [e]; ring⟩
    simpa using Chart.fil_succ m.2.1 (by simpa [Cone.toSec_ne (ne_zero_of_notMem u)] using m.2.2)
  ample {y z} := fun ⟨g, l⟩ p q => by
    obtain ⟨L, h⟩ := h.exists_germ t
    obtain ⟨a, b, -, ha, -, hb, rfl⟩ := X.exists_ample.choose_spec.exists_sub g
    have key {y : T.B.Point} (p : t.val ∉ y.ideal) {g} (gen : X.Generated g) (l : ℕ) : ∀ᶠ j : ℕ in atTop, ∃ n, ∃ u ∈ germs ψ t ((j • L, j) + (g, l), n), u.2 ∉ y.ideal :=
      have ⟨n, u, m, no⟩ := exists_coeff ψ gen (t.pt p); (h m l).mono fun _ ⟨a, q, e⟩ => ⟨n, a, q, mt (t.mem_iff p m e).2 no⟩
    obtain ⟨j, h⟩ := (((key p hb 0).and (key p ha l)).and ((key q hb 0).and (key q ha l))).exists
    exact ⟨(j • L, j) + (b, 0), by simpa only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, Prod.mk_add_mk, add_add_sub_cancel, add_zero] using h⟩
  enough {y} γ p := by
    obtain ⟨⟨g, n, u, m, no⟩, L, h⟩ := And.intro (h.unit (t.pt p) γ) (h.exists_germ t)
    let M (j : ℕ) := (⨆ n, (germs ψ t ((j • L, j) + (g, 0), n)).map (.snd k (Sec X) T.B.A)).map T.toSec.toLinearMap
      |>.comap (LinearMap.mulLeft k (T.toSec t.val ^ j * u) ∘ₗ T.toSec.toLinearMap)
    have all (s) (mem : s ∈ T.B.deg γ) : ∀ᶠ j in atTop, s ∈ M j := Cone.deg_induction mem
      (fun w s q => (h (g := g) (n := n + w) (by simpa using SetLike.mul_mem_graded m (Cone.toSec_mem q)) 0).mono fun j ⟨a, q, e⟩ =>
        ⟨a.2, Submodule.mem_iSup_of_mem _ ⟨a, q, rfl⟩, e.trans (mul_assoc ..).symm⟩) fun _ _ p q => (p.and q).mono fun _ h => add_mem h.1 h.2
    obtain ⟨S, span⟩ : (T.B.deg γ).FG := Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite k (T.B.O.deg γ)))
    obtain ⟨j, all, c, e⟩ := ((S.eventually_all.2 fun s m => all s (span.le (Submodule.subset_span m))).and (t.clears u)).exists
    refine ⟨(j • L, j) + (g, 0), c, mt (t.mem_iff p m e).2 no, fun s q => ?_⟩
    obtain ⟨b, q, f⟩ := (Submodule.span_le (p := M j)).2 all (span.ge q)
    exact T.toSec_injective (f.trans (by simp [e, mul_assoc]) : _ = T.toSec (c * s)) ▸ q

variable (h : HasEnoughLeadingTerms ψ) {x : X.Coords K} {v : Sec X →ₐ[k] K} (ne : τ ≠ 0) {V : ValuationSubring K} {y : T.B.Point}

theorem exists_quot (hv : ∀ a, v (toSec X a) = x.eval a) {f} (m : f ∈ sec X g) : ∃ s : X.Form, x.eval s.val ≠ 0 ∧
    ∃ a ∈ X.deg (s.deg + g), v f = x.eval a / x.eval s.val ∧ (f ∈ van x.pt ↔ x.eval a = 0) := by
  obtain ⟨s, n, a, e⟩ := Sat.exists_den f (x := x.pt) (Ideal.one_notMem _)
  have d := Sat.num_mem s.mem m e; have ne := mt (x.mem_pt s.mem).2 n
  exact ⟨s, ne, a, d, eq_div_of_mul_eq ne (by rw [← hv, ← hv, ← e, map_mul, mul_comm]), (Sat.mem_ideal (Ideal.one_notMem _) n e).trans (x.mem_pt d)⟩

theorem HasEnoughLeadingTerms.ratios (hv : ∀ a, v (toSec X a) = x.eval a) : ((h.leading t).family v ne).ratios = field x ⊔ .adjoin k {τ} := by
  refine Leading.ratios_family _ _ ne (fun i _ _ _ p _ q => ?_) ?_
  · obtain ⟨⟨s, -, a, p, e, -⟩, t, -, b, q, f, -⟩ := And.intro (exists_quot hv p.1) (exists_quot hv q.1)
    simpa [e, f, div_div_div_eq] using Chow.div_mem_field x (X.mul_mem p t.mem rfl) (X.mul_mem s.mem q (by dsimp only; abel))
  rintro _ ⟨g, a, p, b, q, -, rfl⟩
  obtain ⟨j, ⟨a', e⟩, b', f⟩ := ((t.clears (ψ.coeff (T.low (ψ.deg g)) (toSec X a))).and (t.clears (ψ.coeff (T.low (ψ.deg g)) (toSec X b)))).exists
  exact ⟨(g, j), _, _, (_, a'), ⟨Sat.of_mem p, ψ.fil_low (Sat.of_mem p), e⟩, (_, b'), ⟨Sat.of_mem q, ψ.fil_low (Sat.of_mem q), f⟩, by rw [← hv, ← hv]⟩

theorem HasEnoughLeadingTerms.map_ideal (hv : ∀ a, v (toSec X a) = x.eval a) {E : IntermediateField k K} (tr : Transcendental E τ) (m : ∀ f, v f ∈ E) (u : t.val ∉ y.ideal) :
    ((h.leading t).family v ne).ideal.map (algebraMap _ y.Ring) = (ψ.initial x.pt).map (algebraMap _ _) := by
  have zero {g f} (m : f ∈ sec X g) : f ∈ van x.pt ↔ v f = 0 := have ⟨_, ne, _, _, e⟩ := exists_quot hv m; by simp [e, ne]
  rw [Leading.ideal_family _ _ ne tr m]
  refine le_antisymm (Ideal.map_mono (Ideal.span_mono fun b ⟨i, f, p, z⟩ => ⟨_, t.mem_part (ψ.coeff_mem p.1 _) p.2.2,
    Set.mem_of_eq_of_mem p.2.2 (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, _, f, p.1, (zero p.1).2 z, p.2.1, rfl⟩))⟩)) ?_
  generalize e : Ideal.span (α := T.B.A) _ = I
  have (u) (m : u ∈ ψ.leads x.pt) : ∃ j : ℕ, ∃ b ∈ I, T.toSec b = T.toSec t.val ^ j * u := by
    induction m using Submodule.span_induction with
    | mem u m =>
      obtain ⟨⟨g, n, f, p, z, q, rfl⟩, j, b, r⟩ := And.intro m (t.clears u).exists
      exact ⟨j, b, e.le (Ideal.subset_span ⟨((g, j), n), f, ⟨p, q, r⟩, (zero p).1 z⟩), r⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨⟨i, a, p, e⟩, j, b, q, f⟩ := And.intro p q
      exact ⟨i + j, _, add_mem (I.mul_mem_left (t.val ^ j) p) (I.mul_mem_left (t.val ^ i) q), by simp [e, f]; ring⟩
    | smul c _ _ q =>
      obtain ⟨⟨i, a, e⟩, j, b, q, f⟩ := And.intro (t.clears c).exists q
      exact ⟨i + j, _, I.mul_mem_left a q, by simp [e, f]; ring⟩
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ⟨_, _, m⟩ => ?_)
  obtain ⟨j, b, m, e⟩ := this _ m
  obtain rfl : b = t.val ^ j * a := T.toSec_injective (by simpa using e)
  exact ((I.map (algebraMap _ y.Ring)).unit_mul_mem_iff_mem ((y.isUnit_ring_iff.2 u).pow j)).1 (by simpa using Ideal.mem_map_of_mem (algebraMap _ y.Ring) m)

theorem HasEnoughLeadingTerms.mult (hv : ∀ a, v (toSec X a) = x.eval a) {E : IntermediateField k K} (tr : Transcendental E τ) (m : ∀ f, v f ∈ E) (u : t.val ∉ y.ideal) :
    y.mult (T.B.A ⧸ ((h.leading t).family v ne).ideal) = y.mult (T.B.A ⧸ ψ.initial x.pt) := by
  simp only [Point.mult, y.length_quot]; rw [h.map_ideal t ne hv tr m u]

variable (ψ v τ V) in
def Centred (y : T.Pt) : Prop := ∀ {g m n f f'}, f ∈ sec X g → f ∈ ψ.fil m → f' ∈ sec X g → f' ∈ ψ.fil n → ψ.coeff n f' ∉ y.ideal →
  v f' ≠ 0 ∧ V.valuation (τ ^ (-m) * v f) ≤ V.valuation (τ ^ (-n) * v f')

variable (ψ v τ V) in
def Converges (w : T.Sec →+* ResidueField V) : Prop := ∀ {g m n f f'}, f ∈ sec X g → f ∈ ψ.fil m → f' ∈ sec X g → f' ∈ ψ.fil n → ∃ c ≠ 0,
  (∃ r : V, v f = τ ^ m * (c * r) ∧ w (ψ.coeff m f) = residue V r) ∧ ∃ r : V, v f' = τ ^ n * (c * r) ∧ w (ψ.coeff n f') = residue V r

theorem HasEnoughLeadingTerms.centred (u : t.val ∉ y.ideal) (o : ((h.leading t).family v ne).Over y V) : Centred ψ τ v V (t.pt u) := by
  intro g m n f f' p q p' q' no
  obtain ⟨j, ⟨a, e⟩, b, e'⟩ := ((t.clears (ψ.coeff m f)).and (t.clears (ψ.coeff n f'))).exists
  have (a : K × T.B.A) (p : a ∈ _) := o (g, j) a p _ ((h.leading t).mem_pairs (a := (f', b)) (n := n) v ⟨p', q', e'⟩) (mt (t.mem_iff u (ψ.coeff_mem p' n) e').2 no)
  exact ⟨fun z => by simpa [z] using (this 0 (zero_mem _)).2, (this _ ((h.leading t).mem_pairs (a := (f, a)) (n := m) v ⟨p, q, e⟩)).1⟩

variable [Algebra k (ResidueField V)] {z : T.B.Coords (ResidueField V)} {w : T.Sec →+* ResidueField V}

theorem HasEnoughLeadingTerms.tends (hw : ∀ a, w (T.toSec a) = z.eval a) (c : Converges ψ τ v V w) : ((h.leading t).family v ne).Tends V (.id _) z :=
  Leading.tends_of_pairs _ _ ne fun i _ _ _ p _ q => have ⟨c, ne, ⟨r, e⟩, s, f⟩ := c p.1 p.2.1 q.1 q.2.1
    ⟨c, ne, w (T.toSec t.val) ^ i.2, ⟨r, e.1, by simp [← hw, p.2.2, ← e.2]⟩, s, f.1, by simp [← hw, q.2.2, ← f.2]⟩

include h ne in
theorem HasEnoughLeadingTerms.notMem (hw : ∀ a, w (T.toSec a) = z.eval a) (c : Converges ψ τ v V w) (u : t.val ∉ y.ideal) (o : Centred ψ τ v V (t.pt u)) : t.val ∉ z.pt.ideal := by
  have off : T.unitForm.val ∉ z.pt.ideal := mt (z.mem_pt T.unitForm.mem).1 (hw _ ▸ (T.isUnit_unitForm.map w).ne_zero)
  obtain ⟨⟨g, l, r, mr, nr⟩, L, h⟩ := And.intro (h.unit (t.pt u) t.deg.1) h.lead
  obtain ⟨a, b, -, ha, -, hb, rfl⟩ := X.exists_ample.choose_spec.exists_sub g
  obtain ⟨⟨m, e, me, no⟩, n, s, ms, ns⟩ := And.intro (exists_coeff ψ ha (.of _ off)) (exists_coeff ψ hb (t.pt u))
  obtain ⟨j, p, q⟩ := ((h a m).and (h a (t.deg.2 + l + n))).exists
  obtain ⟨⟨f, p, p', rfl⟩, f', q, q', e⟩ := And.intro (p e me) <| q (T.toSec t.val * r * s) <| by
    convert SetLike.mul_mem_graded (SetLike.mul_mem_graded (Cone.toSec_mem t.mem) mr) ms using 2; ext <;> simp
  obtain ⟨nz, le⟩ := o p p' q q' (e ▸ (t.pt u).isPrime.mul_notMem ((t.pt u).isPrime.mul_notMem (by simpa [Clears.pt, Cone.Pt.mem_of t.mem]) nr) ns)
  obtain ⟨c, hc, ⟨i, hi, ri⟩, i', hi', ri'⟩ := c p p' q q'
  obtain ⟨d, eq⟩ := (V.valuation_le_iff i i').1 <| (mul_le_mul_iff_right₀ (V.valuation.pos_iff.2 hc)).1 <| by
    rwa [hi, hi', zpow_neg, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ ne), inv_mul_cancel_left₀ (zpow_ne_zero _ ne), map_mul, map_mul] at le
  obtain ⟨_, x, -, nx, y, my, frac⟩ := (Cone.Pt.of _ off).exists_den me
  refine fun m => no ((Cone.Pt.mem_iff nx frac).2 ((Cone.Pt.mem_of my).2 ((z.mem_pt (T.part_le _ my)).2 ?_)))
  rw [← hw, ← frac, map_mul, ri, ← show d * i' = i from Subtype.ext eq, map_mul, ← ri', e]
  simp [hw, (z.mem_pt (T.part_le _ t.mem)).1 m]

end ArthurParameters.Limit
