import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.LowDegrees

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Finset MvPolynomial
variable {ι τ R R' C : Type} [Fintype ι] [CommRing R] [CommRing R'] [Field C]

lemma ex_proj {L : Type} [CommRing L] (φ : L →+* C) (h : (RingHom.ker φ).IsMaximal) :
    ∃ p : C →+ C, p 1 = 1 ∧ (∀ l c, p (φ l * c) = φ l * p c) ∧ ∀ c, ∃ l, φ l = p c := by
  letI := Ideal.Quotient.field (RingHom.ker φ)
  letI := (RingHom.kerLift φ).toAlgebra
  obtain ⟨q, hq⟩ := (Algebra.linearMap (L ⧸ RingHom.ker φ) C).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (RingHom.kerLift_injective φ))
  refine ⟨(RingHom.kerLift φ).toAddMonoidHom.comp q.toAddMonoidHom, ?_, fun l c => ?_, fun c => ?_⟩
  · have := LinearMap.congr_fun hq 1
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, LinearMap.id_apply] at this
    show RingHom.kerLift φ (q 1) = 1
    rw [this, map_one]
  · show RingHom.kerLift φ (q (Ideal.Quotient.mk (RingHom.ker φ) l • c)) = φ l * RingHom.kerLift φ (q c)
    rw [q.map_smul, smul_eq_mul, map_mul]; rfl
  · obtain ⟨l, e⟩ := Ideal.Quotient.mk_surjective (q c)
    exact ⟨l, show RingHom.kerLift φ (Ideal.Quotient.mk _ l) = RingHom.kerLift φ (q c) by rw [e]⟩

lemma aeval_mono {L : Type} [CommRing L] [Algebra L R] (x : ι → Rˣ) (d : ι →₀ ℕ) (l : L) :
    aeval (fun i => (x i : R)) (monomial d l) = l • mo x fun i => d i := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Algebra.smul_def]
  simp [mo]
abbrev xm (ρ : R →+* R') (x : ι → Rˣ) : ι → R'ˣ := fun i => Units.map ρ.toMonoidHom (x i)
lemma map_laurentMonomial (ρ : R →+* R') (x : ι → Rˣ) (α : ι → ℤ) : ρ (mo x α) = mo (xm ρ x) α := by
  simp only [mo, xm, ← map_zpow, ← map_prod]; rfl
lemma map_mem_chartRing (ρ : R →+* R') {L : Subring R} {L' : Subring R'} (h : ∀ l ∈ L, ρ l ∈ L') {x : ι → Rˣ} {s : Finset ι} {b : R} (hb : b ∈ ChartSubmodule L x s) :
    ρ b ∈ ChartSubmodule L' (xm ρ x) s := by
  induction hb using Submodule.span_induction with
  | mem _ h => obtain ⟨a, α, h, rfl⟩ := h; exact Submodule.subset_span ⟨a, α, h, by simp [map_laurentMonomial]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a c => rw [map_add]; exact add_mem a c
  | smul c _ _ a => rw [Subring.smul_def, smul_eq_mul, map_mul]; exact Submodule.smul_mem _ (⟨_, h c c.2⟩ : L') a

variable [Algebra C R'] {L : Subring R} (x : ι → Rˣ) (ρ : R →+* R') (φ : L →+* C) (p : C →+ C)
def FibreRelationSubgroup (s : Finset ι) : AddSubgroup (R' × R) :=
  AddSubgroup.closure {z | ∃ (α : _) (c : C) (l : L), adm s 0 α ∧ φ l = p c ∧ z = (c • mo (xm ρ x) α, l • mo x α)}
def Rel2 : Prop := ∀ r (F : MP ι C), F.IsHomogeneous (2 ^ r) → aeval (fun i => (xm ρ x i : R')) F = 0 →
  F ∈ Submodule.span C {F' | ∃ H : MP ι L, H.IsHomogeneous (2 ^ r) ∧ aeval (fun i => (x i : R)) H = 0 ∧ F' = MvPolynomial.map φ H}
lemma fibreRelation_mono {s t : Finset ι} (h : s ⊆ t) : FibreRelationSubgroup x ρ φ p s ≤ FibreRelationSubgroup x ρ φ p t :=
  AddSubgroup.closure_mono fun _ ⟨α, c, l, a, b⟩ => ⟨α, c, l, a.mono h, b⟩
variable {x ρ φ p} {s : Finset ι}
lemma laurentMonomial_mem_chartRing {α} (h : adm s 0 α) : mo x α ∈ ChartSubmodule L x s := Submodule.subset_span ⟨(), α, h, by rw [smul_eq_mul, mul_one]⟩
lemma exists_fibreRelation_lift (h3 : ∀ c, ∃ l, φ l = p c) {L' : Subring R'} (hL : ∀ l ∈ L', ∃ c, l = algebraMap C R' c) {b' : R'} (hb : b' ∈ ChartSubmodule L' (xm ρ x) s) :
    ∀ c : C, ∃ b ∈ ChartSubmodule L x s, (c • b', b) ∈ FibreRelationSubgroup x ρ φ p s := by
  induction hb using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, α, h, rfl⟩ := h
    intro c
    obtain ⟨l, e⟩ := h3 c
    exact ⟨_, Submodule.smul_mem _ l (laurentMonomial_mem_chartRing h), AddSubgroup.subset_closure ⟨α, c, l, h, e, by rw [smul_eq_mul, mul_one]⟩⟩
  | zero => exact fun c => ⟨0, zero_mem _, by rw [smul_zero]; exact zero_mem _⟩
  | add _ _ _ _ a b =>
    intro c
    obtain ⟨y, a1, a2⟩ := a c
    obtain ⟨z, b1, b2⟩ := b c
    exact ⟨y + z, add_mem a1 b1, by rw [smul_add]; exact add_mem a2 b2⟩
  | smul l _ _ a =>
    intro c
    obtain ⟨c', e⟩ := hL l l.2
    rw [Subring.smul_def, e, algebraMap_smul, smul_smul]
    exact a _
lemma map_mem_fibreRelation (hρ : ∀ l : L, ρ l = algebraMap C R' (φ l)) (h2 : ∀ l c, p (φ l * c) = φ l * p c) {b : R} (hb : b ∈ ChartSubmodule L x s) :
    ∀ (c : C) (l : L), φ l = p c → (c • ρ b, l • b) ∈ FibreRelationSubgroup x ρ φ p s := by
  induction hb using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, α, h, rfl⟩ := h
    exact fun c l e => AddSubgroup.subset_closure ⟨α, c, l, h, e, by rw [smul_eq_mul (mo x α), mul_one, map_laurentMonomial]⟩
  | zero => intro c l _; rw [map_zero, smul_zero, smul_zero]; exact zero_mem _
  | add _ _ _ _ a b => intro c l e; rw [map_add, smul_add, smul_add]; exact add_mem (a c l e) (b c l e)
  | smul l' y _ a =>
    intro c l e
    rw [smul_smul, show ρ (l' • y) = φ l' • ρ y by rw [Algebra.smul_def (φ l'), ← hρ, ← map_mul]; rfl, smul_smul, mul_comm c, mul_comm l]
    exact a _ _ (by rw [map_mul, h2, e])
lemma eventually_exists_aeval_representation {z : R' × R} (hz : z ∈ FibreRelationSubgroup x ρ φ p s) : ∀ᶠ k : ℕ in Filter.atTop, ∀ (β : ι → ℤ) (D : ℕ), (∀ i ∈ s, k ≤ β i) → (∀ i, 0 ≤ β i) → ∑ i, β i = D →
    ∃ (F : MP ι C) (G : MP ι L), F.IsHomogeneous D ∧ G.IsHomogeneous D ∧ (∀ d, φ (G.coeff d) = p (F.coeff d)) ∧
      aeval (fun i => (xm ρ x i : R')) F = mo (xm ρ x) β * z.1 ∧ aeval (fun i => (x i : R)) G = mo x β * z.2 := by
  classical
  induction hz using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨α, c, l, h, e, rfl⟩ := h
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop (α i).natAbs] with k hk β D h1 h2 h3
    let d : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (β i + α i).toNat
    have hd : (fun i => (d i : ℤ)) = β + α := funext fun i => Int.toNat_of_nonneg (by
      by_cases c : i ∈ s
      · have := h1 i c; have := hk i; omega
      · exact add_nonneg (h2 i) (h.2.2 i c))
    have hD : d.degree = D := by
      have : ((∑ i, d i : ℕ) : ℤ) = D := by
        rw [Nat.cast_sum, show ∑ i, (d i : ℤ) = ∑ i, (β + α) i by rw [← hd]]
        simp only [Pi.add_apply, sum_add_distrib, h3, h.2.1, add_zero]
      rw [Finsupp.degree_eq_sum]; exact_mod_cast this
    refine ⟨monomial d c, monomial d l, isHomogeneous_monomial _ hD, isHomogeneous_monomial _ hD, fun d' => ?_, ?_, ?_⟩
    · rw [coeff_monomial, coeff_monomial]
      split_ifs
      exacts [e, by rw [map_zero, map_zero]]
    · rw [aeval_mono, hd, monomial_exponent_add, mul_smul_comm]
    · rw [aeval_mono, hd, monomial_exponent_add, mul_smul_comm]
  | zero => exact .of_forall fun k β D _ _ _ => ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by simp, by simp, by simp⟩
  | add _ _ _ _ a b =>
    filter_upwards [a, b] with k a b β D h1 h2 h3
    obtain ⟨F, G, a1, a2, a3, a4, a5⟩ := a β D h1 h2 h3
    obtain ⟨F', G', b1, b2, b3, b4, b5⟩ := b β D h1 h2 h3
    exact ⟨F + F', G + G', a1.add b1, a2.add b2, fun d => by simp [a3, b3],
      by rw [map_add, a4, b4, Prod.fst_add, mul_add], by rw [map_add, a5, b5, Prod.snd_add, mul_add]⟩
  | neg _ _ a =>
    filter_upwards [a] with k a β D h1 h2 h3
    obtain ⟨F, G, a1, a2, a3, a4, a5⟩ := a β D h1 h2 h3
    exact ⟨-F, -G, a1.neg, a2.neg, fun d => by rw [coeff_neg, coeff_neg, map_neg, map_neg, a3],
      by rw [map_neg, a4, Prod.fst_neg, mul_neg], by rw [map_neg, a5, Prod.snd_neg, mul_neg]⟩
lemma mem_ker_smul_of_zero_mem_relation (h2 : ∀ l c, p (φ l * c) = φ l * p c) (h3 : ∀ c, ∃ l, φ l = p c) (hR : Rel2 x ρ φ) (hs : s.Nonempty) {b : R}
    (hb : ((0 : R'), b) ∈ FibreRelationSubgroup x ρ φ p s) : b ∈ RingHom.ker φ • ChartSubmodule L x s := by
  classical
  obtain ⟨k, hk⟩ := (eventually_exists_aeval_representation hb).exists
  obtain ⟨i, hi⟩ := hs
  have h0 : ((s.card * k : ℕ) : ℤ) ≤ (2 ^ (s.card * k) : ℕ) := by exact_mod_cast Nat.lt_two_pow_self.le
  let β : ι → ℤ := fun j => (if j ∈ s then (k : ℤ) else 0) + if j = i then ((2 ^ (s.card * k) : ℕ) : ℤ) - (s.card * k : ℕ) else 0
  have hβ : ∑ j, β j = (2 ^ (s.card * k) : ℕ) := by simp [β, sum_add_distrib]
  obtain ⟨F, G, a1, a2, a3, a4, a5⟩ := hk β _ (fun j hj => by dsimp only [β]; split_ifs <;> omega)
    (fun j => by dsimp only [β]; split_ifs <;> omega) hβ
  have h4 := hR _ F a1 (a4.trans (mul_zero _))
  have h5 : ∀ c : C, ∃ G' : MP ι L, G'.IsHomogeneous (2 ^ (s.card * k)) ∧ aeval (fun i => (x i : R)) G' = 0 ∧ ∀ d, φ (G'.coeff d) = p (F.coeff d * c) := by
    clear a1 a3 a4
    induction h4 using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨H, b1, b2, rfl⟩ := h
      intro c
      obtain ⟨l, e⟩ := h3 c
      exact ⟨l • H, (homogeneousSubmodule _ _ _).smul_mem l b1, by rw [map_smul, b2, smul_zero], fun d => by
        rw [coeff_smul, coeff_map, h2, smul_eq_mul, map_mul, e, mul_comm]⟩
    | zero => exact fun c => ⟨0, isHomogeneous_zero _ _ _, by simp, by simp⟩
    | add _ _ _ _ a b =>
      intro c
      obtain ⟨G, a1, a2, a3⟩ := a c
      obtain ⟨G', b1, b2, b3⟩ := b c
      exact ⟨G + G', a1.add b1, by rw [map_add, a2, b2, add_zero], fun d => by simp [add_mul, a3, b3]⟩
    | smul c' _ _ a =>
      intro c
      obtain ⟨G, a1, a2, a3⟩ := a (c' * c)
      exact ⟨G, a1, a2, fun d => by rw [a3, coeff_smul, smul_eq_mul]; congr 1; ring⟩
  obtain ⟨G', b1, b2, b3⟩ := h5 1
  have h6 : b = mo x (-β) * aeval (fun i => (x i : R)) (G - G') := by
    rw [map_sub, b2, a5, sub_zero, ← mul_assoc, ← monomial_exponent_add, neg_add_cancel, unitMonomial_zero, one_mul]
  rw [h6, (G - G').as_sum, map_sum, mul_sum]
  refine sum_mem fun d hd => ?_
  rw [aeval_mono, mul_smul_comm, ← monomial_exponent_add]
  refine Submodule.smul_mem_smul ?_ (laurentMonomial_mem_chartRing ⟨⟨i, hi⟩, ?_, fun j hj => ?_⟩)
  · rw [RingHom.mem_ker, coeff_sub, map_sub, a3, b3, mul_one, sub_self]
  · have : d.degree = 2 ^ (s.card * k) := by_contra fun c => mem_support_iff.1 hd ((a2.sub b1).coeff_eq_zero c)
    rw [Finsupp.degree_eq_sum] at this
    simp only [Pi.add_apply, Pi.neg_apply, sum_add_distrib, sum_neg_distrib, hβ, ← Nat.cast_sum, this, neg_add_cancel]
  · simp [β, hj, show j ≠ i from fun c => hj (c ▸ hi)]

variable [LinearOrder ι] [Fintype τ] [Nonempty ι]
omit [Fintype ι] [Nonempty ι] in
lemma degreeCoboundary_map_ringHom (ρ : R →+* R') (r : ℕ) (F : Finset ι → R) (s : Finset ι) : LowDegreeCochainOperator r (fun t => ρ (F t)) s = ρ (LowDegreeCochainOperator r F s) := by
  refine Eq.trans ?_ (congrFun (coboundary_map_addMonoidHom ρ.toAddMonoidHom (trc r F)) s)
  unfold LowDegreeCochainOperator
  congr 1
  funext t
  simp [trc, apply_ite ρ]
theorem fibre (hρ : ∀ l : L, ρ l = algebraMap C R' (φ l)) (hm : (RingHom.ker φ).IsMaximal) (hR : Rel2 x ρ φ) {L' : Subring R'}
    (hL : ∀ l, l ∈ L' ↔ ∃ c, l = algebraMap C R' c) {r : ℕ} {η : τ → Finset ι → R} (hη : ∀ k, Up L x r (η k))
    (h : Sp L' (xm ρ x) r fun k s => ρ (η k s)) : CocyclesModIdealComeFrom (ChartSubmodule L x) r (LowDegreeSpanSubmodule L x r η) (RingHom.ker φ) := by
  obtain ⟨p, h1, h2, h3⟩ := ex_proj φ hm
  rintro f ⟨hf, hd⟩
  have hf := mem_Co.1 hf
  have h4 : dd (fun s => ρ (f s)) = 0 := by
    refine (coboundary_map_addMonoidHom ρ.toAddMonoidHom f).trans (funext fun s => ?_)
    refine Submodule.smul_induction_on (p := fun y => ρ y = 0) (mem_Co.1 hd s).1 (fun l hl y _ => ?_) fun y z a b => ?_
    · rw [Subring.smul_def, smul_eq_mul, map_mul, hρ, show φ l = 0 from hl, map_zero, zero_mul]
    · rw [map_add, a, b, add_zero]
  obtain ⟨a', h', hh, e⟩ := mem_span_add_coboundary_iff.1 (spans_iff_cocycles_le.1 h ⟨mem_Co.2 fun s => ⟨map_mem_chartRing ρ (fun l hl => (hL _).2 ⟨_, hρ ⟨l, hl⟩⟩) (hf s).1, fun c => by
    rw [(hf s).2 c, map_zero]⟩, h4⟩)
  choose c hc using fun k => (hL _).1 (a' k).2
  choose a ha using fun k => h3 (c k)
  have : ∀ s, ∃ b, (b ∈ ChartSubmodule L x s ∧ (s.card ≠ r → b = 0)) ∧ (h' s, b) ∈ FibreRelationSubgroup x ρ φ p s := fun s => by
    by_cases k : s.card = r
    · obtain ⟨b, b1, b2⟩ := exists_fibreRelation_lift h3 (fun l => (hL l).1) (mem_Co.1 hh s).1 1
      exact ⟨b, ⟨b1, fun c => (c k).elim⟩, by rwa [one_smul] at b2⟩
    · exact ⟨0, ⟨zero_mem _, fun _ => rfl⟩, by rw [(mem_Co.1 hh s).2 k]; exact zero_mem _⟩
  choose b b1 b2 using this
  have h5 : ∀ s, s.card ≠ r + 1 → f s - (∑ k, a k * LowDegreeCochainOperator r (η k) s + dd b s) = 0 := fun s k => by
    simp [(hf s).2 k, degreeCoboundary_eq_zero_of_card_ne _ k, coboundary_eq_zero_of_card_ne (fun s => (b1 s).2) s k]
  refine Submodule.mem_sup.2 ⟨_, mem_span_add_coboundary_iff.2 ⟨a, b, mem_Co.2 b1, fun _ => rfl⟩, fun s => f s - (∑ k, a k * LowDegreeCochainOperator r (η k) s + dd b s),
    mem_Co.2 fun s => ⟨?_, h5 s⟩, funext fun s => add_sub_cancel _ _⟩
  by_cases k : s.card = r + 1
  swap
  · rw [h5 s k]; exact zero_mem _
  refine mem_ker_smul_of_zero_mem_relation h2 h3 hR (card_pos.1 (by omega)) ?_
  have := sub_mem (map_mem_fibreRelation hρ h2 (hf s).1 1 1 (by rw [map_one, h1])) (add_mem
    (sum_mem (t := univ) fun k _ => map_mem_fibreRelation hρ h2 (mem_Co.1 (up_iff.1 (hη k)) s).1 _ _ (ha k))
    (sum_mem (t := s) fun j _ => zsmul_mem (fibreRelation_mono x ρ φ p (erase_subset j s) (b2 _)) (ep j s)))
  convert this using 1
  refine Prod.ext ?_ ?_
  · have e := e s
    simp only [hc, degreeCoboundary_map_ringHom, ← Algebra.smul_def] at e
    simp [Prod.fst_sum, e, dd]
  · simp [Prod.snd_sum, dd, Subring.smul_def]

end MumfordTateTateForms.LG.LevelRing.P
