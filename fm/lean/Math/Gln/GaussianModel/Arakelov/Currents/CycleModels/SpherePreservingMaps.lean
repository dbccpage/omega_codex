import Gln.GaussianModel.Arakelov.Currents.CycleModels.FormRing

noncomputable section
namespace Arakelov.Locus
open Filter Finset Real
open Fintype (card)
variable {σ ι A σ' ι' A' σ'' ι'' A'' : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Fintype σ'] [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
  [CommRing A'] [Algebra ℂ A'] [Fintype σ''] [Fintype ι''] [DecidableEq ι''] [Nonempty ι''] [CommRing A''] [Algebra ℂ A''] {Y : Locus σ ι A} {Y' : Locus σ' ι' A'}
  {Y'' : Locus σ'' ι'' A''} {τ : Maass.Scale}

theorem deg_le_span {a} {n : ℕ} (l : ∀ i, a i ≤ (n : ℚ)) : Y.deg a ≤ .span ℂ (.range fun m : σ → Fin (n + 1) => Y.reduce (.monomial (Finsupp.equivFunOnFinite.symm (m ·)) 1)) := by
  rintro _ ⟨p, h, rfl⟩
  rw [p.as_sum, map_sum]
  refine sum_mem fun m i => ?_
  rw [← mul_one (p.coeff m), ← smul_eq_mul, map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun s => ⟨m s, Nat.lt_succ_of_le ?_⟩, by simp⟩)
  have := l (Y.block s)
  rw [← h (MvPolynomial.mem_support_iff.1 i), weight_apply] at this
  exact (single_le_sum (by simp) (by simp)).trans (Nat.cast_le.1 this)

instance (a) : FiniteDimensional ℂ (Y.deg a) := (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (a i)).exists.elim fun _ l =>
  @Submodule.finiteDimensional_of_le _ _ _ _ _ _ _ (.span_of_finite ℂ (Set.finite_range _)) (deg_le_span l)

theorem finrank_le {a} {n : ℕ} (l : ∀ i, a i ≤ (n : ℚ)) : Module.finrank ℂ (Y.deg a) ≤ (n + 1) ^ card σ := by
  classical exact (@Submodule.finrank_mono _ _ _ _ _ _ _ _ (.span_of_finite ℂ (Set.finite_range _)) (deg_le_span l)).trans ((finrank_range_le_card _).trans (by simp))

variable (Y Y') in
structure Map where
  fn : (σ → ℂ) → σ' → ℂ
  maps (v : Y.sphere) : fn v ∈ Y'.sphere
  ring : A' →ₐ[ℂ] A
  ev' (v f) : Y.ev v (ring f) = Y'.ev ⟨_, maps v⟩ f
  deg : (ι' → ℚ) →ₗ[ℚ] ι → ℚ
  nonneg {a} : 0 ≤ a → 0 ≤ deg a
  le : deg 1 ≤ 1
  mem {a f} : f ∈ Y'.deg a → ring f ∈ Y.deg (deg a)

namespace Map
variable (p : Y.Map Y') {D : MetrisedLineBundle σ' ι'}

@[simps] def pt (v : Y.sphere) : Y'.sphere := ⟨_, p.maps v⟩

@[simp] theorem ev (v f) : Y.ev v (p.ring f) = Y'.ev (p.pt v) f := p.ev' v f

def pull : MetrisedLineBundle σ' ι' →ₗ[ℚ] MetrisedLineBundle σ ι := p.deg.prodMap (.funLeft ℚ ℝ p.fn)

theorem pull_eq : p.pull D = (p.deg D.1, D.2 ∘ p.fn) := rfl

@[simp] theorem pull_const (c) : p.pull (.const c) = .const c := Prod.ext (map_zero p.deg) rfl

theorem sec {f} (h : Y'.Sec D f) : Y.Sec (p.pull D) (p.ring f) := ⟨p.mem h.mem, fun v => p.ev v f ▸ h.le (p.pt v)⟩

theorem small {f : τ → A'} (h : Y'.Small D f) : Y.Small (p.pull D) (p.ring <| f ·) := fun ε l => (h ε l).mono fun _ h => (p.sec h).cast (by rw [map_nsmul, map_add, pull_const])

theorem positive (h : Y'.Positive D) : Y.Positive (p.pull D) := ⟨p.nonneg h.nonneg, fun ε l =>
  let ⟨m, pos, κ, f, s, h⟩ := h.base ε l; ⟨m, pos, κ, f, (p.ring <| s ·), fun k => (p.sec (h.sec k)).cast (map_nsmul ..), fun v => by simpa [pull_eq] using! h.large (p.pt v)⟩⟩

theorem ball {t} (l : 0 ≤ t) (h : D ∈ Y'.ball t) : p.pull D ∈ Y.ball t :=
  have k : Y.Positive (t • (.unit - p.pull .unit)) := .smul ((positive_degree (sub_nonneg.2 p.le)).cast (E := .unit - p.pull .unit) (Prod.ext rfl (funext fun _ => (sub_self (0 : ℝ)).symm))) l
  ⟨((p.positive h.1).add k).cast (by simp only [map_sub, map_add, map_smul]; module), ((p.positive h.2).add k).cast (by simp only [map_sub, map_add, map_smul]; module)⟩

theorem bounded (h : D ∈ Y'.bounded) : p.pull D ∈ Y.bounded := h.elim fun _ h => ⟨_, p.ball (abs_nonneg _) (ball_mono h (le_abs_self _))⟩

def single : Single A' τ →+* Single A τ where
  toFun := Germ.map p.ring
  map_one' := congrArg Germ.const (map_one p.ring)
  map_zero' := congrArg Germ.const (map_zero p.ring)
  map_add' := by rintro ⟨⟩ ⟨⟩; exact congrArg Germ.ofFun (funext fun _ => map_add ..)
  map_mul' := by rintro ⟨⟩ ⟨⟩; exact congrArg Germ.ofFun (funext fun _ => map_mul ..)

theorem tame {f} : f ∈ Y'.tame τ → p.single f ∈ Y.tame τ | ⟨g, c, h, e⟩ => ⟨(p.ring <| g ·), c, h.mono fun _ h _ => p.ev .. ▸ h _, congrArg p.single e⟩

theorem single_mem {f} : f ∈ (Y'.singles τ).deg D → p.single f ∈ (Y.singles τ).deg (p.pull D) | ⟨t, _, h, e⟩ => ⟨p.tame t, _, p.small h, congrArg p.single e⟩

theorem multiple {κ : Type} [Fintype κ] {E : κ → _} {t} {f : τ → A'} (h : Y'.Multiple E D t f) : Y.Multiple (p.pull <| E ·) (p.pull D) (p.ring <| t · ·) (p.ring <| f ·) :=
  let ⟨_, s, e⟩ := h; ⟨_, fun k => (p.small (s k)).cast (map_sub ..), e.mono fun _ e => by simp [← e]⟩

end Map

structure Splits (p : Y.Map Y') (q : Y.Map Y'') : Prop where
  bijective (a b) : ∃! v, p.pt v = a ∧ q.pt v = b
  one : p.deg 1 + q.deg 1 = 1
  onto (c) : ∃ a b, p.deg a + q.deg b = c
  span (a b) : Y.deg (p.deg a + q.deg b) ≤ (Y'.deg a).map p.ring.toLinearMap * (Y''.deg b).map q.ring.toLinearMap

namespace Splits
variable {p : Y.Map Y'} {q : Y.Map Y''} (h : Splits p q)
include h

theorem symm : Splits q p := ⟨fun a b => by simpa only [and_comm] using h.1 b a, (add_comm ..).trans h.2, fun c => exists_comm.1 (by simpa only [add_comm] using h.onto c),
  fun a b => by rw [add_comm, mul_comm]; exact h.span b a⟩

def glue (a : Y'.sphere) (b : Y''.sphere) : Y.sphere := (h.bijective a b).choose

@[simp] theorem glue_pt (v) : h.glue (p.pt v) (q.pt v) = v := ((h.bijective ..).choose_spec.2 v ⟨rfl, rfl⟩).symm

@[simp] theorem pt_glue (a b) : p.pt (h.glue a b) = a ∧ q.pt (h.glue a b) = b := (h.bijective a b).choose_spec.1

theorem glue_symm (a b) : h.symm.glue b a = h.glue a b := (h.bijective a b).unique (h.symm.pt_glue ..).symm (h.pt_glue ..)

theorem unit : p.pull .unit + q.pull .unit = .unit := Prod.ext h.one (add_zero _)

theorem restrict_deg {a b f} (m : f ∈ Y.deg (p.deg a + q.deg b)) (w) : ∃ g ∈ Y'.deg a, ∀ v, Y'.ev v g = Y.ev (h.glue v w) f := by
  refine Submodule.mul_induction_on (h.span a b m) (C := fun f => ∃ g ∈ Y'.deg a, ∀ v, Y'.ev v g = Y.ev (h.glue v w) f) ?_
    fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, fun v => by rw [map_add, map_add, b, d]⟩
  rintro _ ⟨f, m, rfl⟩ _ ⟨g, -, rfl⟩
  exact ⟨_, Submodule.smul_mem _ (Y''.ev w g) m, by simp [mul_comm]⟩

theorem restrict {t : ℚ} {c f} (s : Y.Sec (t • .unit + .const c) f) (w) : ∃ g, Y'.Sec (t • .unit + .const c) g ∧ ∀ v, Y'.ev v g = Y.ev (h.glue v w) f := by
  obtain ⟨g, m, e⟩ := h.restrict_deg (a := t • 1) (b := t • 1) (by simpa [← smul_add, h.one] using! s.mem) w
  exact ⟨g, ⟨by simpa using! m, fun v => e v ▸ s.le _⟩, e⟩

theorem induction {P : (τ → A) → Prop} [SumClosed P] {t : ℚ} (k : ∀ f g, Y'.Small (t • .unit) f → Y''.Small (t • .unit) g → P fun i => p.ring (f i) * q.ring (g i)) {f}
    (s : Y.Small (t • .unit) f) : P f := by
  have eq {σ ι : Type} (i : τ) ε : τ.N i • (t • .unit + .const ε : MetrisedLineBundle σ ι) = (τ.N i * t) • .unit + .const (τ.N i * ε) := by bundles
  choose x g le sum using fun i : τ => Y''.exists_fekete isCompact_univ (Y''.deg fun _ => τ.N i * t) fun f m z => eq_zero_of_ev m (z · trivial)
  obtain ⟨u, e⟩ := skolem.1 ((s 1 one_pos).mono fun i s => Classical.skolem.1 fun j => h.restrict (s.cast (eq ..)) (x i j))
  refine SumClosed.congr (SumClosed.long_sum (x := fun i j => p.ring (u i j) * q.ring (g i j)) ?_ fun y m => ?_) ((e.and (s 1 one_pos)).mono fun i ⟨e, s⟩ => ?_)
  · refine .mono (.pow (.add (.mul .N (.const ⌈t⌉₊)) (.const 1)) (card σ'')) (.of_forall fun i => ?_)
    exact (Fintype.card_fin _).trans_le (finrank_le fun _ => by push_cast; gcongr; exact Nat.le_ceil t)
  · obtain ⟨z, m⟩ := (skolem (P := fun i (z : A' × A'') => ∃ j, u i j = z.1 ∧ g i j = z.2 ∧ p.ring z.1 * q.ring z.2 = y i)).1 (m.mono fun _ ⟨j, e⟩ => ⟨(_, _), j, rfl, rfl, e⟩)
    refine SumClosed.congr (k (z · |>.1) (z · |>.2) (fun ε l => ?_) (.of_sec (m.mono fun i ⟨j, _, e, _⟩ => e ▸ ⟨by simp [Pi.smul_def, mul_comm t],
      fun v => by simpa using le i j v trivial⟩))) (m.mono fun _ ⟨_, e⟩ => e.2.2)
    filter_upwards [m, e, s ε l] with i ⟨j, a, _⟩ e s
    exact a ▸ ⟨by simpa [Pi.smul_def, mul_comm t] using (e j).1.mem, fun v => (e j).2 v ▸ s.le _⟩
  have s := s.cast (eq ..)
  refine sub_eq_zero.1 (eq_zero_of_ev (sub_mem (sum_mem fun j _ => ?_) s.mem) fun v => ?_)
  · simpa [← smul_add, h.one] using! mul_mem (p.mem (a := (τ.N i * t) • 1) (by simpa using! (e j).1.mem)) (q.mem (a := (τ.N i * t) • 1) (f := g i j) (by simp [Pi.smul_def]))
  obtain ⟨w, a, b⟩ := h.symm.restrict s (p.pt v)
  simpa [sub_eq_zero, (e _).2, b, h.glue_symm] using congr(Y''.ev (q.pt v) $(sum i w (by simpa [Pi.smul_def] using a.mem)))

end Splits
end Arakelov.Locus
