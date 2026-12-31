import Gln.GaussianModel.ArthurParameters.BaseChange.Comparison
import Gln.GaussianModel.ArthurParameters.BaseChange.HasseNorm.FieldTower
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open GaussianFoundations.Ideles (Place arch)
open scoped AdeleRing Pointwise
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [Algebra E F] {v : Place E} {w : Place F} (c : Convenient v w) {θ : Gal(F/E)} {m : ℕ}

theorem exists_others (ne : θ ≠ 1) (prime : (finrank E F).Prime) (levi : ∀ i, Descends (omitNode G i) θ) :
    ∃ (J : Type) (_ : Fintype J) (P : J → _), (∀ i, Option.elim' (principal G E F) P i = principal G E F ∨ (Option.elim' (principal G E F) P i).IsCompact) ∧
      Set.BijOn (fun p : Σ i, _ ⧸ (Option.elim' (principal G E F) P i).Λ => (Option.elim' (principal G E F) P p.1).emb p.2) .univ {x | spin G θ x = x} := by
  obtain ⟨s, Z, k, cover⟩ := exists_orbits G θ prime ne levi
  obtain ⟨J, _, P, compact, bij⟩ := (principal G E F).exists_others (Y := {x | spin G θ x = x}) (isClosedEmbedding_extend G).continuous (isClosedEmbedding_extend G).injective
    (QuotientGroup.forall_mk.2 fun a => QuotientGroup.forall_mk.2 fun b e => QuotientGroup.eq.2 ((extend_mem_rational G (F := F)).1 (by
      rw [map_mul, map_inv]; exact QuotientGroup.eq.1 e))) (by simp [spin_smul])
    (QuotientGroup.forall_mk.2 fun g => congrArg QuotientGroup.mk (twist_extend G θ g)) k fun y e => (cover y e).imp_left fun ⟨g, e⟩ => ⟨g, e⟩
  exact ⟨J, ‹_›, P, Option.rec (.inl rfl) fun i => .inr (compact i), bij⟩

variable {G c} {S : Splitting G θ m}

set_option maxHeartbeats 800000 in
theorem Lifts.descends {L L'} (h : Lifts G c S L L') (ne : θ ≠ 1) (levi : ∀ i, Descends (omitNode G i) θ) : Descends G θ := fun x fix => by
  obtain ⟨J, _, P, others, bij⟩ := exists_others G ne c.prime levi
  obtain ⟨ρ, _, _⟩ : ∃ ρ : Measure (RealGroup G E), ρ.IsHaarMeasure ∧ ρ.IsMulRightInvariant := ⟨h.ascent.S.push (G.haar E), inferInstance, inferInstance⟩
  obtain ⟨ψ, d, one⟩ := exists_density ρ
  have big : 1 ≤ ‖(v.asIdeal.absNorm : ℂ) ^ c.tame.d‖ := mod_cast Nat.one_le_pow _ _ (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  obtain ⟨χ, e⟩ : ∃ χ : ι → ℂˣ, ∀ i, (χ i).1 = v.asIdeal.absNorm ^ c.tame.d := ⟨fun _ => .mk0 _ (norm_pos_iff.1 (one_pos.trans_le big)), fun _ => rfl⟩
  have e' (i) := (e i).trans c.absNorm_pow
  have := h.compare _ ρ bij others d (fun i => e i ▸ big) (not_escapes G _ e) (not_escapes G _ e') 1 le_rfl (by
    rw [Nat.cast_one]
    refine le_antisymm (fun φ m => ?_) ((Submodule.span_singleton_le_iff_mem ..).2 (mem_trivial G _ _ _ e' (regular_const _ 1)
      (ψ := tensor _ ψ) ((integral_fintype_prod_eq_pow (μ := ρ) ψ).trans (by rw [one, one_pow]))))
    obtain ⟨c, rfl⟩ := exists_const G _ e' m.2
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg (Lp.const 2 (G.measure F)) (mul_one c)⟩)
  have seen (O : Orbit (extend G E F) (G.rational F)) := (Submodule.ne_bot_iff _).2
    ⟨_, mem_trivial G _ h.ascent.S ρ e (regular_const O.μ 1) one, norm_ne_zero_iff.1 (by simp [Lp.norm_const'])⟩
  obtain ⟨⟨i, y⟩, -, rfl⟩ := bij.surjOn fix
  obtain rfl : i = none := (Set.ncard_le_one (Set.toFinite _)).1 this _ (seen _) _ (seen _)
  induction y using QuotientGroup.induction_on with | H g => exact ⟨g, rfl⟩

set_option maxHeartbeats 800000 in
theorem Occurs.lift {χ} (h : Occurs G c.tame χ) (dom : Dominant χ) (tight : ¬Escapes G c.tame χ) (ne : θ ≠ 1) (levi : ∀ i, Descends (omitNode G i) θ)
    (lifts : ∀ V ∈ 𝓝 (1 : G.points 𝔸[E]), ∃ L L', Lifts G c S L L' ∧ ∀ g ∈ L, toReal G E g = 1 → G.component v g = 1 → g ∈ V) : Occurs G (.whole w) χ := by
  by_contra no
  obtain ⟨J, _, P, others, bij⟩ := exists_others G ne c.prime levi
  obtain ⟨φ, smooth, eigen⟩ := h
  obtain ⟨x, ne, exact⟩ := exists_exact eigen.1 fun null => tight ⟨φ, smooth, eigen, null⟩
  obtain ⟨L, L', h, small⟩ := lifts _ (isSmooth_const (automorphic G E) x _ (half_pos (norm_pos_iff.2 ne)))
  obtain ⟨ρ, _, _⟩ : ∃ ρ : Measure (RealGroup G E), ρ.IsHaarMeasure ∧ ρ.IsMulRightInvariant := ⟨h.ascent.S.push (G.haar E), inferInstance, inferInstance⟩
  obtain ⟨ψ, φ, d, eigen, acts⟩ := h.tamed.exists_test c.tame (automorphic G E) ρ ne (fun μ p => exact _ _ (eigen.2 μ p)) fun g m => small g m.1.1 m.1.2 m.2 0
  obtain ⟨x, ne, exact⟩ := exists_exact eigen.1 ((h.tamed.isolated d (fun φ a b c => tight ⟨φ, a, b, c⟩) (exists_thin G c.tame)).tight φ eigen acts)
  refine ((Set.ncard_pos (Set.toFinite _)).2 ⟨none, ?_⟩).not_ge (h.compare _ ρ bij others d dom tight (fun ⟨φ, a, b, _⟩ => no ⟨φ, a, b⟩) 0 zero_le_one ?_)
  · exact (Submodule.ne_bot_iff _).2 ⟨x, ⟨(exact _ _ acts).trans (one_smul ..), fun μ p => exact _ _ (eigen.2 μ p)⟩, ne⟩
  rw [Nat.cast_zero, map_zero, Submodule.span_zero_singleton, Submodule.eq_bot_iff]
  exact fun y m => by_contra fun ne => no ⟨_, isSmooth_const _ _, fun _ => norm_smul_inv_norm (𝕜 := ℂ) ne, fun μ p =>
    tendsto_const_nhds_iff.2 (sub_eq_zero.2 ((Submodule.smul_mem _ _ m).2 μ p))⟩

variable (G) in
theorem eventually_transfers : ∀ᶠ N in atTop, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (v : Place E) (w : Place F)
    (c : Convenient v w), finrank E F = N → (∀ θ : Gal(F/E), θ ≠ 1 → Descends G θ) ∧ ∀ χ, Dominant χ → Occurs G c.tame χ → G.InSpectrum w χ := by
  induction e : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ r ih
  obtain ⟨N, lifts⟩ := exists_lifts G
  filter_upwards [eventually_gt_atTop N, eventually_all.2 fun i => ih _ (e ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (by simp)) (omitNode G i) rfl]
  rintro _ lt ih E F _ _ _ _ _ v w c rfl
  choose levi ih using fun i => ih i E F v w c rfl
  refine ⟨fun θ ne => ?_, fun χ dom h => ?_⟩
  · obtain ⟨m, ⟨S⟩⟩ := exists_splitting G θ c.prime c.odd ne
    obtain ⟨L, L', h, -⟩ := lifts E F v w c θ m S lt ne _ univ_mem
    exact h.descends ne (levi · θ ne)
  by_cases escapes : Escapes G c.tame χ
  · obtain ⟨i, u, pos, h, a, e⟩ := escapes.levi
    refine (inSpectrum_turn u).1 (InSpectrum.induce (σ := C.inclusion (· ≠ i)) (ih i _ (fun j => ?_) h) a e)
    refine le_of_le_of_eq ?_ (norm_char _ χ).symm
    exact Real.one_le_exp (Finset.sum_nonneg fun k _ => mul_nonneg (Int.cast_nonneg (Cartan.Root.pos_iff_co.1 (pos j j.2) k)) (Real.log_nonneg (dom k)))
  have := c.galois
  obtain ⟨θ, ne⟩ := @exists_ne _ (Finite.one_lt_card_iff_nontrivial.1 (IsGalois.card_aut_eq_finrank E F ▸ c.prime.one_lt)) 1
  obtain ⟨m, ⟨S⟩⟩ := exists_splitting G θ c.prime c.odd ne
  exact (h.lift dom escapes ne (levi · θ ne) (lifts E F v w c θ m S lt ne)).inSpectrum dom rfl fun _ => Tame.mem_whole.2

variable (G) in
theorem baseChange : G.BaseChange :=
  (eventually_atTop.1 (eventually_transfers G)).imp fun _ h E F _ _ _ _ _ v w c lt g mem => by
    obtain ⟨u, m⟩ := mem_closure_occurs mem
    rw [← inSpectrum_turn u, show turn (g ^ w.asIdeal.inertiaDeg (𝓞 E)) u = turn g u ^ c.tame.d from funext fun _ => map_pow ..]
    exact closure_minimal (fun χ k => (h _ lt.le E F v w c rfl).2 _ (fun i => by simpa using one_le_pow₀ (k.1 i)) (k.2 c.tame))
      ((isClosed_spectrum G w).preimage (continuous_pow c.tame.d)) m

end ArthurParameters.Change
