import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open AutomorphicRepresentationsGL (RecFun rec' WeilGroupTheorems LocalLanglandsGL reidx SCusp IsDual rhoB)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {r : RecFun x}
abbrev pt (a : BoundedIrreducibleWeilCharacter x.k x.P) (t : ℝ) : Sg x := ((a, 0), t)
abbrev IsQuotientOfInduced₃ (r : RecFun x) : Par x → List (Par x) → Prop := InducedParameterRelation r fun β π ρ => Quo (ParabolicInducedSpace β π 0) ρ
variable {φ φ' : Par x} {L : List (Par x)} {a : BoundedIrreducibleWeilCharacter x.k x.P} {y : ℝ}
theorem card_cuspidalSupport_segment (a : BoundedIrreducibleWeilCharacter x.k x.P) (y k) : Multiset.card (sup (l := locOf x) {sg a y k}) = k + 1 := by rw [cuspidalSupport_segment]; simp [dec]
theorem sup_ne (h : φ ≠ 0) : 0 < Multiset.card (sup φ) := by
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨φ, rfl⟩ := Multiset.exists_cons_of_mem hb
  obtain ⟨a, y, k, rfl⟩ := exists_eq_segment b
  rw [← Multiset.singleton_add, sup_add, Multiset.card_add, card_cuspidalSupport_segment]; omega
theorem sup_pt (a : BoundedIrreducibleWeilCharacter x.k x.P) (t) : sup (s1 (pt a t)) = s1 (pt a t) := by
  have := cuspidalSupport_segment a t 0
  simp only [sg, dec, Nat.cast_zero, zero_div, sub_zero, zero_add, List.range_one, List.map_singleton] at this; exact this
theorem sup_one (h : Multiset.card (sup φ) = 1) : ∃ a t, φ = s1 (pt a t) := by
  induction φ using Multiset.induction_on with
  | empty => simp [sup] at h
  | cons b φ =>
    obtain ⟨a, y, k, rfl⟩ := exists_eq_segment b
    rw [← Multiset.singleton_add, sup_add, Multiset.card_add, card_cuspidalSupport_segment] at h
    obtain rfl : φ = 0 := by_contra fun z => by have := sup_ne z; omega
    obtain rfl : k = 0 := by omega
    exact ⟨a, _, rfl⟩
theorem split2 {p q : Sg x} (h : sup φ + sup φ' = ml [p, q]) (h1 : φ ≠ 0) (h2 : φ' ≠ 0) :
    φ = s1 p ∧ φ' = s1 q ∨ φ = s1 q ∧ φ' = s1 p := by
  have c := congrArg Multiset.card h
  have := sup_ne h1; have := sup_ne h2
  simp only [Multiset.card_add, Multiset.coe_card, List.length_cons, List.length_nil] at c
  obtain ⟨a, t, rfl⟩ := sup_one (φ := φ) (by omega)
  obtain ⟨a', t', rfl⟩ := sup_one (φ := φ') (by omega)
  rw [sup_pt, sup_pt] at h
  have h := Multiset.coe_eq_coe.1 (show ml [pt a t, pt a' t'] = ml [p, q] from h)
  rcases List.perm_pair.1 h with e | e <;> simp only [List.cons.injEq] at e <;> simp [← e.1, ← e.2.1]
theorem sup_two {p q : Sg x} (h : sup φ = ml [p, q]) : φ = ml [p, q] ∨ ∃ a y, φ = s1 (sg a y 1) := by
  induction φ using Multiset.induction_on with
  | empty => exact absurd (congrArg Multiset.card h) (by simp [sup])
  | cons b φ =>
    by_cases z : φ = 0
    · obtain ⟨a, y, k, rfl⟩ := exists_eq_segment b
      subst z
      obtain rfl : k = 1 := by simpa using (card_cuspidalSupport_segment a y k).symm.trans (congrArg Multiset.card h)
      exact .inr ⟨a, y, rfl⟩
    · rw [← Multiset.singleton_add, sup_add] at h
      rcases split2 h (Multiset.singleton_ne_zero _) z with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> obtain rfl := Multiset.singleton_inj.1 e
      exacts [.inl rfl, .inl (Multiset.cons_swap _ _ 0)]
theorem decreasingList_two (a : BoundedIrreducibleWeilCharacter x.k x.P) (y) : dec a y 2 = [pt a y, pt a (y - 1)] := by simp [dec, List.range_succ]
theorem ne0 (h : 0 < parameterDim φ) : φ ≠ 0 := by rintro rfl; simp [parameterDim] at h
theorem Cu.ex (h : Cu L) : ∃ l : List (Sg x), l.map s1 = L ∧ (∀ c ∈ l, c.1.2 = 0) ∧ (L.map sup).sum = L.sum := by
  induction L with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons c L ih =>
    obtain ⟨l, rfl, a, b⟩ := ih fun c hc => h c (by simp [hc])
    obtain ⟨u, t, rfl⟩ := h c (by simp)
    exact ⟨pt u t :: l, rfl, List.forall_mem_cons.2 ⟨rfl, a⟩, by
      rw [List.map_cons, List.sum_cons, List.sum_cons, b]; exact congrArg (· + _) (sup_pt u t)⟩
variable (W : WeilGroupTheorems) (P : Rc x r)
include W P
theorem exists_isCentralExponent_cuspidal (a : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ κ : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)) t, ρ.Good →
    r _ ρ = s1 (pt a t) → IsCentralExponent ρ (Fintype.card ι * (κ + t)) := by
  obtain ⟨σ, g, e⟩ := P.surj (Fin (parameterDim (s1 (pt a 0)))) (s1 (pt a 0)) (by simp)
  obtain ⟨e0, h⟩ := exists_isCentralExponent g
  refine ⟨e0 / parameterDim (s1 (pt a 0)), fun ι _ _ ρ t g' e' => ?_⟩
  have e2 : r _ (σ.tw t) = s1 (pt a t) := by rw [tw_eq_singleton_add_of_good W P g e, zero_add]; rfl
  have c := (dim_reciprocity_eq_card P g').symm.trans ((congrArg parameterDim (e'.trans e2.symm)).trans (dim_reciprocity_eq_card P (good_tw g _)))
  have := ((h.tw t).rx (Fintype.equivOfCardEq c)).iso (iso_of_reciprocity_eq P (good_reidx _ (good_tw g _)) g'
    ((P.rx _ (good_tw g _)).trans (e2.trans e'.symm)))
  have p : (parameterDim (s1 (pt a 0)) : ℝ) ≠ 0 := by exact_mod_cast (dim_segmentParameter_pos W _).ne'
  rw [c, Fintype.card_fin, mul_add, mul_div_cancel₀ _ p]; simpa using this
theorem EmbedsInInducedParameters.parameter_eq_of_embed_socle {G : Par x} {M} (hM : EmbedsInInducedParameters r G M) (h : ∀ c ∈ M, ∃ t < y, c = s1 (pt a t)) (e : EmbedsInInducedParameters r φ [s1 (pt a y), G])
    (e' : EmbedsInInducedParameters r φ' [s1 (pt a y), G]) : φ = φ' := by
  obtain ⟨n, ρ, β, π, g, rfl, d, e⟩ := e
  obtain ⟨m, ρ', β', π', g', rfl, d', -⟩ := id e'
  obtain rfl : m = n := (d'.sum P).symm.trans (d.sum P)
  have hr : β.r = 2 := by simpa using congrArg List.length d.2
  obtain ⟨β1, σ, d1, e1⟩ := fam P d.1 (M := fun i => if i.val = 0 then [s1 (pt a y)] else M) fun i => by
    have := congrArg (·[i.val]?) d.2
    split_ifs with c
    · rw [show r _ (π i) = s1 (pt a y) by obtain rfl : i = Fin.cast hr.symm 0 := Fin.ext c; simpa [hr] using this]; exact (self_aux P (dim_segmentParameter_pos W _)).1
    · rw [show r _ (π i) = G by obtain rfl : i = Fin.cast hr.symm 1 := Fin.ext (show i.val = 1 by omega); simpa [hr] using this]; exact hM
  have : ∀ i j, ∃ t, r _ (σ i j) = s1 (pt a t) ∧ (i.val = 0 → t = y) ∧ (i.val ≠ 0 → t < y) := fun i j => by
    have := (d1 i).2 ▸ List.mem_ofFn.2 ⟨j, rfl⟩
    split_ifs at this with c
    · exact ⟨y, by simpa using this, fun _ => rfl, fun k => (k c).elim⟩
    · obtain ⟨t, a, b⟩ := h _ this; exact ⟨t, b, fun k => (c k).elim, fun _ => a⟩
  choose t t1 t2 t3 using this
  obtain ⟨κ, hκ⟩ := exists_isCentralExponent_cuspidal W P a
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β1
  exact P.reciprocity_eq_of_iso g (R.isomorphic_of_embed_induced hr (fun i j => ⟨(d1 i).1 j, (P.sc _ _ (ne_B _ j) ((d1 i).1 j)).2 ⟨_, _, t1 i j⟩⟩) (fun i j => κ + t i j)
    (fun i j => hκ _ _ _ ((d1 i).1 j) (t1 i j)) (κ + y) (fun i j => ⟨fun c => by rw [t2 i j c], fun c => by linarith [t3 i j c]⟩)
    d.1 e1 g g' e (e'.any P g' d))
theorem ex2 {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (e : r _ ρ = s1 (sg a y 1)) {c : Fin n} (h : 1 ≤ (c : ℕ)) {l} (H : Ex ρ.π c l) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (α : Rp (GLv ι x.v)) (u : ℝ), α.Good ∧ r _ α = s1 (pt a u) ∧ Fintype.card ι = c ∧
      (u = y ∨ u = y - 1 ∧ EmbedsInInducedParameters r (s1 (sg a y 1)) ([pt a (y - 1), pt a y].map s1)) ∧
      ∀ e, IsCentralExponent α e → ‖l‖ = qv x.v ^ (-(e + c * (n - c : ℝ) / 2)) := by
  obtain ⟨α, gα, em, c1, h2⟩ := ex_emb g h H
  have el : EmbedsInInducedParameters r (s1 (sg a y 1)) [r _ (α (0 : Fin 2)), r _ (α (1 : Fin 2))] := ⟨n, ρ, _, α, g, e, ⟨gα, rfl⟩, em⟩
  have s := (el.sq.supp W P).symm.trans ((cuspidalSupport_segment a y 1).trans (congrArg ml (decreasingList_two a y)))
  have p := (el.dim P).2
  rw [List.map_cons, List.sum_cons, List.map_singleton, List.sum_singleton] at s
  rcases split2 s (ne0 (p _ (by simp))) (ne0 (p _ (by simp))) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨_, _, _, _, _, gα _, e1, c1, .inl rfl, h2⟩
  · exact ⟨_, _, _, _, _, gα _, e1, c1, .inr ⟨rfl, by rwa [e1, e2] at el⟩, h2⟩
theorem EmbedsInInducedParameters.dual : EmbedsInInducedParameters r φ L → IsQuotientOfInduced₃ r (dualP φ) (L.map dualP) := by
  rintro ⟨n, ρ, β, π, g, rfl, ⟨d, rfl⟩, e⟩
  obtain ⟨π', ρ', h1, h2, h3, h4⟩ := exists_dual_quotient_of_embedding W P g d e
  exact ⟨n, ρ', β, π', h2, by rw [h4, dual_dual W], ⟨fun i => (h1 i).1, by simp only [(h1 _).2, List.map_ofFn]; rfl⟩, h3⟩
variable {ψ : AddChar x.K Circle} (G : GoodPsi x ψ)
include G
theorem isGenericParameter_segment_length_two : IsGenericParameter r ψ (s1 (sg a y 1)) := by
  obtain ⟨ρ, g, e⟩ := P.surj (Fin (parameterDim (s1 (sg a y 1)))) (s1 (sg a y 1)) (by simp)
  obtain ⟨ρ', g', d⟩ := exists_dual g
  have e' : r _ ρ' = s1 (sg (du0 a) (1 - y) 1) := by
    rw [P.dual _ _ _ g g' d, e]; exact congrArg s1 (Prod.ext rfl (by simp [sg]; ring))
  obtain ⟨B, b0, hB⟩ := dual_symm d
  rcases generic G.1 G.2 g'.1 g'.2 g.1 b0 hB with ⟨c, l, l', c1, h, x1, x2⟩ | ⟨l, l0, hl⟩
  swap; · exact ⟨_, ρ, g, e, l, l0, hl⟩
  obtain ⟨_, _, _, α, u, gα, eα, k, h1, h2⟩ := ex2 W P g e c1 x1
  obtain ⟨_, _, _, α', u', gα', eα', k', h1', h2'⟩ := ex2 W P g' e' c1 x2
  obtain ⟨δ, gδ, dδ⟩ := exists_dual gα'
  obtain ⟨κ, hκ⟩ := exists_isCentralExponent_cuspidal W P a
  have n1 := h2 _ (hκ _ _ _ gα eα)
  have n2 := h2' _ ((hκ _ _ (-u') gδ (by
    rw [P.dual _ _ _ gα' gδ dδ, eα']; exact congrArg s1 (Prod.ext (Prod.ext (irreducibleDual_irreducibleDual W a) rfl) rfl))).dual gα' (dual_symm dδ))
  have h := congrArg norm h
  have q := residueCard_pos₃ x.v
  rw [norm_mul, n1, n2, k, k', Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg q.le, ← Real.rpow_add q, Real.rpow_right_inj q (one_lt_residueCard₇ x.v).ne', Nat.cast_mul, Nat.cast_sub c.2] at h
  have c0 : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c1
  have : u + u' = -1 := mul_left_cancel₀ c0.ne' (by push_cast at h; linarith)
  rcases h1 with rfl | ⟨-, el⟩
  · rcases h1' with rfl | ⟨rfl, -⟩ <;> linarith
  have := congrArg Multiset.card (el.lang W P (List.pairwise_pair.2 fun k => by have := prec_lt k; simp at this; linarith))
  simp [s1] at this
theorem comp_ne {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} (d : Dat r β π L) {ρ ρ' : Rp (GLv (Fin n) x.v)} (a : IsGenericRepresentation ψ ρ.π)
    (a' : IsGenericRepresentation ψ ρ'.π) {T T'} (t1 : EqOn ρ.π (BlockInducedRepresentation π) ⊤ T) (t2 : Function.Injective T) (e : EqOn (BlockInducedRepresentation π) ρ'.π ⊤ T')
    (t3 : (⊤ : Submodule ℂ _).map T' = ⊤) : T' ∘ₗ T ≠ 0 := fun z => by
  obtain ⟨l, l0, hl⟩ := a
  obtain ⟨l', l0', hl'⟩ := a'
  obtain ⟨Λ, a1, a2⟩ := exists_whittakerFunctional_extend_of_injective G.1 smooth_induced_rep t1 t2 hl
  obtain ⟨c, rfl⟩ := d.w1 W P G _ _ (hl'.comp e) a1 fun z => l0' (LinearMap.ext fun y => by
    obtain ⟨f, -, rfl⟩ := t3.ge (Submodule.mem_top (x := y)); exact LinearMap.congr_fun z f)
  refine l0 (LinearMap.ext fun y => ?_)
  rw [← a2, LinearMap.smul_apply, LinearMap.comp_apply, ← LinearMap.comp_apply _ T, z]; simp
theorem sub_quo (h' : IsQuotientOfInduced₃ r φ' L) (h : EmbedsInInducedParameters r φ L) (a : IsGenericParameter r ψ φ) (a' : IsGenericParameter r ψ φ') : φ = φ' := by
  obtain ⟨n, ρ', β, π, g', rfl, d, T', t3, t4⟩ := h'
  obtain ⟨m, ρ, β', π', g, rfl, d', -⟩ := id h
  obtain rfl : m = n := (d'.sum P).symm.trans (d.sum P)
  obtain ⟨T, t1, t2⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 (h.any P g d)
  have e : EqOn (BlockInducedRepresentation π) ρ'.π ⊤ (T' ∘ₗ Submodule.subtype _) := fun g f _ => t4 g f.1 f.2
  exact P.reciprocity_eq_of_iso g (repIso_of_intertwiner_ne_zero g g' (fun k y _ => (congrArg _ (t1 k y trivial)).trans (e k _ trivial))
    (comp_ne W P G d ((generic_iff_isGenericParameter P g).2 a) ((generic_iff_isGenericParameter P g').2 a') t1 t2 e (by rw [Submodule.map_comp]; simpa using t3)))
variable (gφ : IsGenericParameter r ψ φ)
include gφ
theorem EmbedsInInducedParameters.swap {A B} {c d : Sg x} (c0 : c.1.2 = 0) (d0 : d.1.2 = 0) (h : ¬ SegmentPrecedes c d) (e : EmbedsInInducedParameters r φ (A ++ s1 d :: s1 c :: B)) :
    EmbedsInInducedParameters r φ (A ++ s1 c :: s1 d :: B) := by
  obtain ⟨⟨a, _⟩, s⟩ := c; obtain ⟨⟨b, _⟩, t⟩ := d; obtain rfl := c0; obtain rfl := d0
  obtain ⟨α, s1', s2⟩ := EmbedsInInducedParameters.grp P (φ := φ) (A := A) (B := B) (M := [s1 (pt b t), s1 (pt a s)]) (by simpa using e) (by simp)
  have gα := s2.sq.gp P G gφ α (by simp)
  have sp : sup α = ml [pt b t, pt a s] := (s1'.supp W P).trans (by simp [sup_pt]; rfl)
  suffices k : EmbedsInInducedParameters r α ([pt a s, pt b t].map s1) by simpa using s2.ins P k
  rcases sup_two sp with rfl | ⟨u, y, rfl⟩
  · by_cases k : SegmentPrecedes (pt b t) (pt a s)
    · obtain ⟨rfl, m, m1, m2, m3, -⟩ := segmentPrecedes_iff_exponents.1 k
      obtain rfl : m = 1 := by omega
      obtain rfl : t = s - 1 := by simp at m3; linarith
      have q := (segment_embedsInInduced_decreasing W P (du0 b) (1 - s) 1).dual W P
      rw [decreasingList_two, show dualP (s1 (sg (du0 b) (1 - s) 1)) = s1 (sg b s 1) from
        congrArg s1 (Prod.ext (Prod.ext (irreducibleDual_irreducibleDual W b) rfl) (by simp [sg]; ring)),
        show List.map dualP ([pt (du0 b) (1 - s), pt (du0 b) (1 - s - 1)].map s1) = [pt b (s - 1), pt b s].map s1 from
          congrArg₂ (fun u w => [s1 u, s1 w]) (Prod.ext (Prod.ext (irreducibleDual_irreducibleDual W b) rfl) (by simp))
            (Prod.ext (Prod.ext (irreducibleDual_irreducibleDual W b) rfl) (by simp))] at q
      have := congrArg Multiset.card (sub_quo W P G q (langlands_embedsInInduced_of_pairwise_not_precedes W P (List.pairwise_pair.2 h)) gα (isGenericParameter_segment_length_two W P G))
      simp [s1] at this
    · exact (show ml [pt a s, pt b t] = ml [pt b t, pt a s] from Multiset.cons_swap _ _ 0) ▸ langlands_embedsInInduced_of_pairwise_not_precedes W P (List.pairwise_pair.2 k)
  · have := segment_embedsInInduced_decreasing W P u y 1
    rw [decreasingList_two] at this
    rcases List.perm_pair.1 (Multiset.coe_eq_coe.1 (sp.symm.trans ((cuspidalSupport_segment u y 1).trans (congrArg ml (decreasingList_two u y))))) with k | k <;>
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at k <;> obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := k
    · exact (h (segmentPrecedes_iff_exponents.2 ⟨rfl, 1, by simp⟩)).elim
    · exact this
theorem EmbedsInInducedParameters.move {c : Sg x} {u w : List (Sg x)} (c0 : c.1.2 = 0) (h : ∀ d ∈ u, d.1.2 = 0 ∧ ¬ SegmentPrecedes c d) :
    ∀ A, EmbedsInInducedParameters r φ (A ++ (u ++ c :: w).map s1) → EmbedsInInducedParameters r φ (A ++ (c :: (u ++ w)).map s1) := by
  induction u with
  | nil => exact fun _ => id
  | cons d u ih =>
    intro A e
    exact EmbedsInInducedParameters.swap W P G gφ c0 (h d (by simp)).1 (h d (by simp)).2 (by
      simpa using ih (fun d hd => h d (by simp [hd])) (A ++ [s1 d]) (by simpa using e))
theorem EmbedsInInducedParameters.sort {l' : List (Sg x)} (h : l'.Pairwise fun a b => ¬ SegmentPrecedes a b) : ∀ A (l : List (Sg x)), (∀ c ∈ l, c.1.2 = 0) → l.Perm l' →
    EmbedsInInducedParameters r φ (A ++ l.map s1) → EmbedsInInducedParameters r φ (A ++ l'.map s1) := by
  induction l' with
  | nil => intro A l _ p; rw [p.eq_nil]; exact id
  | cons c t ih =>
    intro A l c0 p e
    obtain ⟨u, w, rfl⟩ := List.append_of_mem (p.mem_iff.2 List.mem_cons_self)
    have := EmbedsInInducedParameters.move W P G gφ (c0 c (by simp)) (fun d hd => ⟨c0 d (by simp [hd]), by
      rcases List.mem_cons.1 (p.mem_iff.1 (List.mem_append_left _ hd)) with rfl | k
      exacts [fun k => (prec_lt k).false, (List.pairwise_cons.1 h).1 d k]⟩) A e
    simpa using ih (List.pairwise_cons.1 h).2 (A ++ [s1 c]) (u ++ w) (fun d hd => c0 d (by grind))
      (List.perm_middle.symm.trans p).cons_inv (by simpa using this)
theorem EL_map_of_pairwise {l : List (Sg x)} (h : l.Pairwise fun a b => ¬ SegmentPrecedes a b) (e : sup φ = ml l) : EmbedsInInducedParameters r φ (l.map s1) := by
  obtain ⟨M, a, b, c⟩ := cs W P φ
  obtain ⟨l0, rfl, d, -⟩ := a.ex
  exact EmbedsInInducedParameters.sort W P G gφ h [] l0 d (Multiset.coe_eq_coe.1 ((sum_s1 _).symm.trans (c.trans e))) b
theorem isGenericParameter_eq_of_cuspidalSupport_eq (g' : IsGenericParameter r ψ φ') (e : sup φ = sup φ') : φ = φ' := by
  obtain ⟨l, a, b⟩ := sorted (sup φ)
  have h : l.reverse.Pairwise fun a b => ¬ SegmentPrecedes a b := List.pairwise_reverse.2 (b.imp fun h k => (prec_lt k).not_ge h)
  have a : sup φ = ml l.reverse := a.trans (Multiset.coe_reverse _).symm
  exact isGenericParameter_unique_of_embedsInInduced W P G (EL_map_of_pairwise W P G gφ h a) (EL_map_of_pairwise W P G g' h (e ▸ a)) gφ g'
omit gφ
theorem exists_isGenericParameter_cuspidalSupport_eq (φ : Par x) : ∃ φ', IsGenericParameter r ψ φ' ∧ sup φ' = sup φ := by
  obtain ⟨M, a, b, c⟩ := cs W P φ
  obtain ⟨φ', d, e⟩ := exists_isGenericParameter_subquotient P G (b.dim P).2 (GP_of_mem_of_Cu W P G a)
  exact ⟨φ', d, (e.supp W P).trans (a.ex.choose_spec.2.2.trans c)⟩
omit W P G in
theorem pairwise_decreasingList (a : BoundedIrreducibleWeilCharacter x.k x.P) (y k) : (dec a y k).Pairwise fun a b => b.2 < a.2 :=
  List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by simpa using h)
theorem isGenericParameter_segment (c : Sg x) : IsGenericParameter r ψ (s1 c) := by
  obtain ⟨a, y, k, rfl⟩ := exists_eq_segment c
  obtain ⟨φ, g, e⟩ := exists_isGenericParameter_cuspidalSupport_eq W P G (s1 (sg a y k))
  obtain rfl := (EL_map_of_pairwise W P G g ((pairwise_decreasingList a y (k + 1)).imp fun h k => (prec_lt k).not_gt h) (e.trans (cuspidalSupport_segment a y k))).seg W P
  exact g
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open AutomorphicRepresentationsGL (RecFun rec' WeilGroupTheorems LocalLanglandsGL reidx SCusp IsDual rhoB)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {r : RecFun x}
variable {φ φ' : Par x} {L : List (Par x)} {a b : BoundedIrreducibleWeilCharacter x.k x.P} {y z : ℝ} {j k : ℕ}
theorem segmentPrecedes_segment_iff : SegmentPrecedes (sg a y j) (sg b z k) ↔ a = b ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ j + 1 ∧ z - k = y - j + m ∧ j < m + k := by
  simp only [sg, segmentPrecedes_iff_exponents, sub_sub, add_halves]
theorem mem_dec {c : Sg x} : c ∈ dec a y k ↔ ∃ i < k, c = pt a (y - i) := by simp [dec, eq_comm]
theorem dec_add (a : BoundedIrreducibleWeilCharacter x.k x.P) (y p q) : dec a y (p + q) = dec a y p ++ dec a (y - p) q := by
  simp [dec, List.range_add, sub_sub]
theorem mem_sup {p : Sg x} : p ∈ sup φ ↔ ∃ c ∈ φ, p ∈ sup (s1 c) := by simp [sup, s1]
theorem cover (u : Unlinked φ) (h : ∀ i ≤ j, pt a (y - i) ∈ sup φ) : ∃ i k : ℕ, j + i ≤ k ∧ sg a (y + i) k ∈ φ := by
  have pt1 : ∀ i ≤ j, ∃ i' k : ℕ, i' ≤ k ∧ sg a (y - i + i') k ∈ φ := fun i hi => by
    obtain ⟨c, hc, m⟩ := mem_sup.1 (h i hi)
    obtain ⟨b, z, k, rfl⟩ := exists_eq_segment c
    obtain ⟨i', l, e⟩ := mem_dec.1 (Multiset.mem_coe.1 ((cuspidalSupport_segment b z k) ▸ m :))
    simp only [Prod.mk.injEq, and_true] at e
    exact ⟨i', k, by omega, by rw [e.1, e.2]; simpa using hc⟩
  clear h
  induction j with
  | zero => simpa using pt1 0 le_rfl
  | succ j ih =>
    obtain ⟨i, k, h1, h2⟩ := ih fun i hi => pt1 i (by omega)
    by_cases c : j + 1 + i ≤ k
    · exact ⟨i, k, c, h2⟩
    obtain ⟨i', k', h3, h4⟩ := pt1 (j + 1) le_rfl
    obtain rfl : k = j + i := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    have : j + 1 + i ≤ i' := not_lt.1 fun l => u _ h4 _ h2 (segmentPrecedes_segment_iff.2 ⟨rfl, d + 1, by omega, by omega, by push_cast; ring, by omega⟩)
    obtain ⟨e, rfl⟩ : ∃ e, i' = j + 1 + e := ⟨i' - (j + 1), by omega⟩
    exact ⟨e, _, by omega, by convert h4 using 2; push_cast; ring⟩
theorem unlinked_eq_of_cuspidalSupport_eq (N : ℕ) : ∀ φ φ' : Par x, Multiset.card φ = N → Unlinked φ → Unlinked φ' → sup φ = sup φ' → φ = φ' := by
  have st : ∀ {φ φ' : Par x} {c : Sg x}, Unlinked φ' → sup φ = sup φ' → c ∈ φ → (∀ d ∈ φ', d.1.2 ≤ c.1.2) → c ∈ φ' := fun {φ φ' c} u e m h => by
    obtain ⟨a, y, j, rfl⟩ := exists_eq_segment c
    obtain ⟨i, k, h1, h2⟩ := cover (a := a) (y := y) (j := j) u fun i hi => e ▸ mem_sup.2 ⟨_, m,
      (cuspidalSupport_segment a y j).symm ▸ Multiset.mem_coe.2 (mem_dec.2 ⟨i, by omega, rfl⟩)⟩
    have : k ≤ j := h _ h2
    obtain rfl : i = 0 := by omega
    obtain rfl : k = j := by omega
    simpa using h2
  induction N with
  | zero =>
    intro φ φ' h _ _ e
    obtain rfl := Multiset.card_eq_zero.1 h
    exact (by_contra fun z => by have := sup_ne z; rw [← e] at this; simp [sup] at this : φ' = 0).symm
  | succ N ih =>
    intro φ φ' h u u' e
    obtain ⟨c, hc, m⟩ := Multiset.exists_max_image (s := φ + φ') (fun c => c.1.2) (by
      intro z; have := congrArg Multiset.card z; simp only [Multiset.card_add, Multiset.card_zero] at this; omega)
    have : c ∈ φ ∧ c ∈ φ' := (Multiset.mem_add.1 hc).elim (fun k => ⟨k, st u' e k fun d hd => m d (by simp [hd])⟩)
      fun k => ⟨st u e.symm k fun d hd => m d (by simp [hd]), k⟩
    obtain ⟨φ, rfl⟩ := Multiset.exists_cons_of_mem this.1
    obtain ⟨φ', rfl⟩ := Multiset.exists_cons_of_mem this.2
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, sup_add, sup_add] at e
    rw [ih φ φ' (by simpa using h) (fun a p b q => u a (by simp [p]) b (by simp [q]))
      (fun a p b q => u' a (by simp [p]) b (by simp [q])) (add_left_cancel e)]
theorem adj (h : ¬ Unlinked φ) : ∃ (A B : List (Sg x)) (c d : Sg x), SegmentPrecedes c d ∧ φ = ml (A ++ [c, d] ++ B) ∧
    (A ++ [c, d] ++ B).Pairwise fun a b => ¬ SegmentPrecedes b a := by
  classical
  obtain ⟨⟨c, d⟩, hc, m⟩ := Multiset.exists_min_image (s := (φ ×ˢ φ).filter fun p => SegmentPrecedes p.1 p.2) (fun p => p.2.2 - p.1.2) fun z =>
    h fun a p b q k => by simpa [z] using (Multiset.mem_filter.2 ⟨Multiset.mem_product.2 ⟨p, q⟩, k⟩ :
      (a, b) ∈ (φ ×ˢ φ).filter fun p => SegmentPrecedes p.1 p.2)
  obtain ⟨hc, k⟩ := Multiset.mem_filter.1 hc
  obtain ⟨h1, h2⟩ := Multiset.mem_product.1 hc
  have lt := prec_lt k
  obtain ⟨φ, rfl⟩ := Multiset.exists_cons_of_mem h1
  obtain ⟨φ, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 h2).resolve_left fun e => lt.ne (congrArg Prod.snd e).symm)
  obtain ⟨l, rfl, s⟩ := sorted φ
  have s : l.Pairwise fun a b => ¬ SegmentPrecedes b a := s.imp fun h k => (prec_lt k).not_ge h
  refine ⟨l.filter (·.2 < d.2), l.filter (fun a => !decide (a.2 < d.2)), c, d, k, Multiset.coe_eq_coe.2 ?_, ?_⟩
  · refine ((List.filter_append_perm (fun a => decide (a.2 < d.2)) l).symm.append_left [c, d]).trans ?_
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
  simp only [List.pairwise_append, List.mem_append, List.mem_filter, List.pairwise_pair, List.mem_cons, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.not_mem_nil, or_false]
  refine ⟨⟨s.filter _, fun k => (prec_lt k).not_gt lt, ?_⟩, s.filter _, ?_⟩
  · rintro a ⟨ha, l⟩ b (rfl | rfl) k
    · have := m (b, a) (Multiset.mem_filter.2 ⟨Multiset.mem_product.2 ⟨h1, by simp [ha]⟩, k⟩)
      simp only at this; linarith
    · exact (prec_lt k).not_gt l
  · rintro a (⟨-, l⟩ | rfl | rfl) b ⟨-, l'⟩ k <;> linarith [prec_lt k]
variable (W : WeilGroupTheorems) (P : Rc x r) {ψ : AddChar x.K Circle} (G : GoodPsi x ψ)
include W P G
theorem Dat.irr {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {l : List (Sg x)} (d : Dat r β π (l.map s1)) (u : Unlinked (ml l))
    (g : IsGenericParameter r ψ (ml l)) : Irred (BlockInducedRepresentation π) := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 (ind_ne d.1), fun I hI => by_contra fun z => ?_⟩
  obtain ⟨ρ, g1, T, t1, t2, t3⟩ := sub_irr (admissible_IX_of_good d.1) hI (not_or.1 z).1
  obtain ⟨ρ', g2, T', t4, t5, t6⟩ := exists_quo d.1 hI (not_or.1 z).2
  have e := EmbedsInInducedParameters.lang W P (List.pairwise_of_forall_mem_list fun a p b q => u b q a p) ⟨n, ρ, β, π, g1, rfl, d, (emb_of _).2 ⟨T, t1, t2⟩⟩
  obtain ⟨a, rfl, ha⟩ := d.fn
  have e' := (P.lang n β π a ρ' (fun i => ⟨d.1 i, ha i⟩) (fun i j _ => u _ (by simp) _ (by simp)) g2 (quo_of _ t4 t5)).trans
    ((AutomorphicComparison.sum_sing a).trans (Fin.univ_val_map a))
  exact comp_ne W P G d ((generic_iff_isGenericParameter P g1).2 (e ▸ g)) ((generic_iff_isGenericParameter P g2).2 (e' ▸ g)) t1 t2 t4 t5 (LinearMap.ext fun y => t6 _ (t3 y))
theorem SubquotientOfInducedParameters.eq {l : List (Sg x)} (u : Unlinked (ml l)) (g : IsGenericParameter r ψ (ml l)) : SubquotientOfInducedParameters r φ (l.map s1) → φ = ml l := by
  rintro ⟨n, ρ, β, π, g1, rfl, d, s⟩
  have gi : (AutomorphicRepresentationsGL.parabolicProduct β π).Good := ⟨smooth_induced_rep, d.irr W P G u g⟩
  rw [← P.reciprocity_eq_of_iso gi (sq_iso gi g1 ((sq_iff _).1 s))]
  exact EmbedsInInducedParameters.lang W P (List.pairwise_of_forall_mem_list fun a p b q => u b q a p)
    ⟨n, _, β, π, gi, rfl, d, (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0)).2 ⟨LinearMap.id, fun _ _ _ => rfl, Function.injective_id⟩⟩
theorem GP_of_unlinked (u : Unlinked φ) (h : ∀ φ', sup φ' = sup φ → IsGenericParameter r ψ φ' → Unlinked φ') : IsGenericParameter r ψ φ :=
  let ⟨φ', a, b⟩ := exists_isGenericParameter_cuspidalSupport_eq W P G φ; unlinked_eq_of_cuspidalSupport_eq _ φ' φ rfl (h φ' b a) u b ▸ a
theorem not_isGenericParameter_segment_pair {c d : Sg x} (h : SegmentPrecedes c d)
    (ih : ∀ φ', Multiset.card (sup φ') < Multiset.card (sup (ml [c, d])) → IsGenericParameter r ψ φ' → Unlinked φ') : ¬ IsGenericParameter r ψ (ml [c, d]) := fun g => by
  obtain ⟨a, y, j, rfl⟩ := exists_eq_segment c
  obtain ⟨b, z, k, rfl⟩ := exists_eq_segment d
  obtain ⟨rfl, m, m1, m2, m3, m4⟩ := segmentPrecedes_segment_iff.1 h
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have s2 : ∀ c d : Sg x, sup (ml [c, d]) = sup (s1 c) + sup (s1 d) := fun c d => sup_add (s1 c) (s1 d)
  have ss : ∀ y k, sup (s1 (sg a y k)) = ml (dec a y (k + 1)) := cuspidalSupport_segment a
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' m2
  have hl' : (j : ℝ) = l + m := by exact_mod_cast (show j = l + m by omega)
  have sp : sup (ml [sg a y j, sg a z k]) = ml (dec a z (k + (m + 1) + 1) ++ dec a y l) := by
    rw [s2, ss, ss, hl, dec_add, add_right_comm k, dec_add _ _ (k + 1), show z - (k + 1 : ℕ) = y - l by push_cast at *; linarith]
    exact Multiset.coe_eq_coe.2 (List.perm_append_comm.trans (by rw [List.append_assoc]; exact List.perm_append_comm.append_left _))
  rcases l with _ | l
  · have := congrArg Multiset.card (isGenericParameter_eq_of_cuspidalSupport_eq W P G g (isGenericParameter_segment W P G (sg a z (k + (m + 1)))) (by rw [sp, ss]; simp [dec]))
    simp [s1] at this
  have yz : y ≤ z - 1 := by
    have : (j : ℝ) + 1 ≤ (m + 1 + k : ℕ) := by exact_mod_cast m4
    push_cast at *; linarith
  have dz : dec a z (k + (m + 1) + 1) = pt a z :: dec a (z - 1) (k + m + 1) := by
    rw [add_comm _ 1, dec_add]; simp [dec, add_assoc]
  have n1 : ∀ (w : ℝ) (p : ℕ), w - p = y - j → y ≤ w → ¬ SegmentPrecedes (sg a w p) (sg a y l) ∧ ¬ SegmentPrecedes (sg a y l) (sg a w p) := fun w p e le =>
    ⟨fun h => by
      obtain ⟨-, q, -, -, q3, q4⟩ := segmentPrecedes_segment_iff.1 h
      have : (p : ℝ) < (q + l : ℕ) := by exact_mod_cast q4
      push_cast at *; linarith, fun h => by
      obtain ⟨-, q, -, -, q3, -⟩ := segmentPrecedes_segment_iff.1 h
      push_cast at *; linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) m]⟩
  have u : Unlinked (ml [sg a (z - 1) (k + m), sg a y l]) := fun c p d q => by
    have := n1 (z - 1) (k + m) (by push_cast at *; linarith) yz
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at p q
    rcases p with rfl | rfl <;> rcases q with rfl | rfl
    exacts [fun k => (prec_lt k).false, this.1, this.2, fun k => (prec_lt k).false]
  have sm : sup (ml [sg a (z - 1) (k + m), sg a y l]) = ml (dec a (z - 1) (k + m + 1) ++ dec a y (l + 1)) := by rw [s2, ss, ss]; rfl
  have gm := GP_of_unlinked W P G u fun φ' e => ih φ' (by rw [e, sm, sp, dz]; simp)
  obtain ⟨M, e1, e2⟩ := sorted (sup (ml [sg a (z - 1) (k + m), sg a y l]))
  have e1 := e1.trans (Multiset.coe_reverse _).symm
  have e2 : M.reverse.Pairwise fun a b => ¬ SegmentPrecedes a b := List.pairwise_reverse.2 (e2.imp fun h k => (prec_lt k).not_ge h)
  have hM : ∀ c ∈ M.reverse, ∃ t < z, c = pt a t := fun c hc => by
    rcases List.mem_append.1 ((Multiset.coe_eq_coe.1 (sm.symm.trans e1)).mem_iff.2 hc) with h | h <;>
      obtain ⟨i, -, rfl⟩ := mem_dec.1 h <;> exact ⟨_, by linarith [Nat.cast_nonneg (α := ℝ) i], rfl⟩
  have ne : M.reverse.map s1 ≠ [] := fun z => by
    have := congrArg Multiset.card (sm.symm.trans e1); simp [dec, List.map_eq_nil_iff.1 z] at this
  obtain ⟨α, a1, a2⟩ := EmbedsInInducedParameters.grp P (A := [s1 (pt a z)]) (B := []) (M := M.reverse.map s1) (by
    simpa using EL_map_of_pairwise W P G g (l := pt a z :: M.reverse) (List.pairwise_cons.2 ⟨fun c hc k => by
      obtain ⟨t, l, rfl⟩ := hM c hc; exact (prec_lt k).not_gt l, e2⟩) (by
        rw [sp, dz]; exact congrArg (Multiset.cons _) (sm.symm.trans e1))) ne
  have cu : Cu (M.reverse.map s1) := List.forall_mem_map.2 fun c hc => by obtain ⟨t, -, rfl⟩ := hM c hc; exact ⟨_, _, rfl⟩
  obtain rfl := isGenericParameter_eq_of_cuspidalSupport_eq W P G (a2.sq.gp P G g α (by simp)) gm
    ((a1.supp W P).trans (cu.ex.choose_spec.2.2.trans ((sum_s1 _).trans e1.symm)))
  obtain ⟨U, hU⟩ := exists_embedsInInduced P (dims W [pt a z, sg a (z - 1) (k + m)])
  obtain rfl := EmbedsInInducedParameters.seg W P (a := a) (y := z) (k := k + (m + 1)) (by
    simpa [dz] using EmbedsInInducedParameters.ins P (A := [s1 (pt a z)]) (B := []) hU (segment_embedsInInduced_decreasing W P a (z - 1) (k + m)))
  have l1 := langlands_embedsInInduced_of_pairwise_not_precedes W P (l := [sg a z (k + (m + 1)), sg a y l])
    (List.pairwise_pair.2 (n1 z (k + (m + 1)) (by push_cast at *; linarith) (by linarith)).2)
  obtain ⟨α, b1, b2⟩ := EmbedsInInducedParameters.grp P (A := [s1 (pt a z)]) (B := []) (M := [sg a (z - 1) (k + m), sg a y l].map s1)
    (by simpa using EmbedsInInducedParameters.ins P (A := []) l1 hU) (by simp)
  obtain rfl := b1.eq W P G u gm
  have := EmbedsInInducedParameters.parameter_eq_of_embed_socle W P (EL_map_of_pairwise W P G gm e2 e1) (List.forall_mem_map.2 fun c hc => by
    obtain ⟨t, l, rfl⟩ := hM c hc; exact ⟨t, l, rfl⟩) a2 b2
  have := (Multiset.coe_eq_coe.1 this).mem_iff.2 List.mem_cons_self
  simp only [sg, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  omega
theorem unlinked_of_GP (N : ℕ) : ∀ φ, Multiset.card (sup φ) = N → IsGenericParameter r ψ φ → Unlinked φ := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rintro φ rfl g
    by_contra h
    obtain ⟨A, B, c, d, k, rfl, p⟩ := adj h
    have l2 := langlands_embedsInInduced_of_pairwise_not_precedes W P (l := [c, d]) (List.pairwise_pair.2 fun k' => (prec_lt k).not_gt (prec_lt k'))
    obtain ⟨φ, e⟩ := exists_embedsInInduced P (L := A.map s1 ++ ml [c, d] :: B.map s1) (List.forall_mem_append.2 ⟨dims W A,
      List.forall_mem_cons.2 ⟨by rw [(l2.dim P).1]; have := dim_segmentParameter_pos W c; simp only [List.map_cons, List.sum_cons]; omega, dims W B⟩⟩)
    obtain rfl := EmbedsInInducedParameters.lang W P p (by simpa using e.ins P l2)
    refine not_isGenericParameter_segment_pair W P G k (fun φ' l => ih _ (l.trans_le ?_) φ' rfl) (e.sq.gp P G g _ (by simp))
    rw [show ml (A ++ [c, d] ++ B) = ml A + ml [c, d] + ml B from rfl, sup_add, sup_add]
    simp only [Multiset.card_add]; omega
theorem GP_iff_unlinked : IsGenericParameter r ψ φ ↔ Unlinked φ :=
  ⟨unlinked_of_GP W P G _ φ rfl, fun u => GP_of_unlinked W P G u fun φ' _ => unlinked_of_GP W P G _ φ' rfl⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
