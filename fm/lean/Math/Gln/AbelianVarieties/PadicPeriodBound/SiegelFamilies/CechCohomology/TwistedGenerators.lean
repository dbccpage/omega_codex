import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.Cochains

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Finset Module
variable {ι : Type} [Fintype ι] {L A W σ : Type} [CommRing L] [CommRing A] [AddCommGroup W] [Module L W]

def mo (x : ι → Aˣ) (α : ι → ℤ) : A := ((∏ i, x i ^ α i : Aˣ) : A)
lemma monomial_exponent_add (x : ι → Aˣ) (α β : ι → ℤ) : mo x (α + β) = mo x α * mo x β := by
  simp only [mo, Pi.add_apply, zpow_add, prod_mul_distrib, Units.val_mul]
lemma unitMonomial_zero (x : ι → Aˣ) : mo x 0 = 1 := by simp [mo]
lemma laurentMonomial_single₂ [DecidableEq ι] (x : ι → Aˣ) (i : ι) (e : ℤ) : mo x (Pi.single i e) = ((x i ^ e : Aˣ) : A) := by
  unfold mo
  rw [prod_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h, zpow_zero]) (by simp), Pi.single_eq_same]
lemma laurentMonomial_mem {S : Type} [SetLike S A] [SubmonoidClass S A] (P : S) (x : ι → Aˣ) {α : ι → ℤ}
    (h : ∀ i, (x i : A) ∈ P ∧ (0 ≤ α i ∨ ((x i)⁻¹ : Aˣ).1 ∈ P)) : mo x α ∈ P := by
  rw [mo, Units.coe_prod]
  refine prod_mem fun i _ => ?_
  obtain ⟨k, e | e⟩ := Int.eq_nat_or_neg (α i)
  · rw [e, zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem (h i).1 _
  · rcases (h i).2 with h1 | h1
    · rw [show α i = 0 by omega, zpow_zero]; exact one_mem _
    · rw [e, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; exact pow_mem h1 _
def adm (s : Finset ι) (e : ℤ) (α : ι → ℤ) : Prop := s.Nonempty ∧ ∑ i, α i = e ∧ ∀ j ∉ s, 0 ≤ α j
lemma adm.mono {s t : Finset ι} (h : s ⊆ t) {e α} (H : adm s e α) : adm t e α := ⟨H.1.mono h, H.2.1, fun j hj => H.2.2 j fun c => hj (h c)⟩
lemma adm.add {s : Finset ι} {e e' α β} (H : adm s e α) (H' : adm s e' β) : adm s (e + e') (α + β) :=
  ⟨H.1, by simp only [Pi.add_apply, sum_add_distrib, H.2.1, H'.2.1], fun j hj => add_nonneg (H.2.2 j hj) (H'.2.2 j hj)⟩

open Classical in
def prj {τ : Type} (b : Basis τ L W) (Q : τ → Prop) : W →ₗ[L] W := b.constr L fun p => if Q p then b p else 0
lemma prj_mem {τ : Type} (b : Basis τ L W) (Q : τ → Prop) {S : Set τ} {T : Submodule L W} (h : ∀ p ∈ S, Q p → b p ∈ T) {v : W}
    (hv : v ∈ Submodule.span L (b '' S)) : prj b Q v ∈ T := by
  refine (Submodule.span_le (p := T.comap (prj b Q))).2 ?_ hv
  rintro _ ⟨p, hp, rfl⟩
  show prj b Q (b p) ∈ T
  rw [prj, Basis.constr_basis]
  split_ifs with c
  exacts [h p hp c, zero_mem _]
lemma prj_self {τ : Type} (b : Basis τ L W) (Q : τ → Prop) {S : Set τ} (h : ∀ p ∈ S, Q p) {v : W}
    (hv : v ∈ Submodule.span L (b '' S)) : prj b Q v = v := by
  refine LinearMap.eqOn_span' (g := LinearMap.id) ?_ hv
  rintro _ ⟨p, hp, rfl⟩
  rw [prj, Basis.constr_basis, if_pos (h p hp)]; rfl

def BasisSpanSubmodule (b : Basis (σ × (ι → ℤ)) L W) (e : σ → ℤ) (s : Finset ι) : Submodule L W := Submodule.span L (b '' {p | adm s (e p.1) p.2})
lemma Fs_mono (b : Basis (σ × (ι → ℤ)) L W) (e : σ → ℤ) : Monotone (BasisSpanSubmodule b e) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono fun _ hp => adm.mono h hp)

lemma bad_fin [Finite σ] (e : σ → ℤ) : {p : σ × (ι → ℤ) | ∑ i, p.2 i = e p.1 ∧ ¬∃ v, 0 ≤ p.2 v ∧ ∃ j, p.2 j < 0}.Finite := by
  refine (Set.finite_iUnion fun a : σ => (Set.Finite.pi' fun _ : ι => Set.finite_Icc (-|e a|) |e a|).image (Prod.mk a)).subset ?_
  rintro ⟨a, α⟩ ⟨h1, h2⟩
  refine Set.mem_iUnion.2 ⟨a, α, fun i => ?_, rfl⟩
  dsimp only at h1 h2
  have h3 := le_abs_self (e a)
  have h4 := neg_abs_le (e a)
  have h0 := abs_nonneg (e a)
  by_cases c : 0 ≤ α i
  · have := single_le_sum (f := α) (fun j _ => not_lt.1 fun h => h2 ⟨i, c, j, h⟩) (mem_univ i)
    constructor <;> omega
  · have := single_le_sum (f := fun j => -α j) (fun j _ => neg_nonneg.2 (not_le.1 fun h => h2 ⟨j, h, i, not_le.1 c⟩).le) (mem_univ i)
    rw [sum_neg_distrib] at this
    constructor <;> omega

lemma free_fin [LinearOrder ι] [Finite σ] (b : Basis (σ × (ι → ℤ)) L W) (e : σ → ℤ) (r : ℕ) : HasFiniteCechGroup (BasisSpanSubmodule b e) r := by
  classical
  have : ∀ α : ι → ℤ, ∃ c : Option ι, (c = none → ¬∃ v, 0 ≤ α v ∧ ∃ j, α j < 0) ∧ ∀ v, c = some v → 0 ≤ α v ∧ ∃ j, α j < 0 := fun α => by
    by_cases h : ∃ v, 0 ≤ α v ∧ ∃ j, α j < 0
    · obtain ⟨v, h⟩ := h
      exact ⟨some v, by simp, fun _ e => Option.some.inj e ▸ h⟩
    · exact ⟨none, fun _ => h, by simp⟩
  choose cl h0 h1 using this
  have hs : ∑ c, prj b (fun p => cl p.2 = c) = LinearMap.id := b.ext fun p => by
    simp only [prj, LinearMap.sum_apply, Basis.constr_basis]
    exact (sum_eq_single (cl p.2) (fun c _ h => if_neg h.symm) (by simp)).trans (if_pos rfl)
  refine ⟨Submodule.pi Set.univ fun _ => Submodule.span L (b '' _), Submodule.fg_pi fun _ => Submodule.fg_span ((bad_fin e).image _), ?_⟩
  rintro F ⟨hF, hz⟩
  have hF := mem_Co.1 hF
  have hz : dd F = 0 := hz
  have : F = ∑ c, fun s => prj b (fun p => cl p.2 = c) (F s) := by
    funext s
    rw [Finset.sum_apply, ← LinearMap.sum_apply, hs]; rfl
  rw [this]
  refine sum_mem fun c _ => ?_
  cases c with
  | none =>
    refine Submodule.mem_sup_left fun s _ => prj_mem b _ (fun p hp c => ?_) (hF s).1
    exact Submodule.subset_span ⟨p, ⟨hp.2.1, h0 _ c⟩, rfl⟩
  | some v =>
    refine Submodule.mem_sup_right ⟨ct v _, mem_Co.2 fun s => ⟨?_, contraction_eq_zero_of_card_ne v (fun s hs => by rw [(hF s).2 hs, map_zero]) s⟩, coboundary_contraction v ?_⟩
    · unfold ct
      split_ifs with hv
      · exact zero_mem _
      · refine zsmul_mem (prj_mem b _ (fun p hp c => ?_) (hF _).1) _
        refine Submodule.subset_span ⟨p, ?_, rfl⟩
        obtain ⟨a1, j, a2⟩ := h1 _ _ c
        have : ∀ j ∉ s, 0 ≤ p.2 j := fun j hj => by
          by_cases e : j = v
          · exact e ▸ a1
          · exact hp.2.2 j (by simp [e, hj])
        exact ⟨⟨j, by_contra fun h => (this j h).not_gt a2⟩, hp.2.1, this⟩
    · refine (coboundary_map_addMonoidHom (prj b _).toAddMonoidHom F).trans ?_
      rw [hz]; funext s; exact map_zero _

variable [Algebra L A] [Module A W] [IsScalarTower L A W]
variable (L) in
def TwistedGeneratorSubmodule (x : ι → Aˣ) (w : σ → W) (e : σ → ℤ) (s : Finset ι) : Submodule L W :=
  Submodule.span L {v | ∃ a α, adm s (e a) α ∧ v = mo x α • w a}

lemma unitMonomial_smul_mem_span {x : ι → Aˣ} {b : Basis (σ × (ι → ℤ)) L W} (hb : ∀ α p, mo x α • b p = b (p.1, α + p.2)) (α : ι → ℤ) {S S' : Set (σ × (ι → ℤ))}
    (h : ∀ p ∈ S, (p.1, α + p.2) ∈ S') {v : W} (hv : v ∈ Submodule.span L (b '' S)) : mo x α • v ∈ Submodule.span L (b '' S') := by
  induction hv using Submodule.span_induction with
  | mem _ h1 => obtain ⟨p, hp, rfl⟩ := h1; rw [hb]; exact Submodule.subset_span ⟨_, h p hp, rfl⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add _ _ _ _ a c => rw [smul_add]; exact add_mem a c
  | smul c _ _ a => rw [smul_comm]; exact Submodule.smul_mem _ _ a

lemma adj_span (x : ι → Aˣ) {c : A} (hc : c ∈ Algebra.adjoin L (Set.range fun i => (x i : A))) : c ∈ Submodule.span L (mo x '' {α | 0 ≤ α}) := by
  classical
  have : c ∈ Subalgebra.toSubmodule (Algebra.adjoin L (Set.range fun i => (x i : A))) := hc
  rw [Algebra.adjoin_eq_span] at this
  refine Submodule.span_mono (fun y hy => ?_) this
  induction hy using Submonoid.closure_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨Pi.single i 1, Pi.single_nonneg.2 zero_le_one, by rw [laurentMonomial_single₂, zpow_one]⟩
  | one => exact ⟨0, le_refl (0 : ι → ℤ), unitMonomial_zero x⟩
  | mul _ _ _ _ a c => obtain ⟨α, a, rfl⟩ := a; obtain ⟨β, c, rfl⟩ := c; exact ⟨α + β, fun i => add_nonneg (a i) (c i), monomial_exponent_add x α β⟩

lemma ker_gen [IsNoetherianRing L] [Finite σ] {x : ι → Aˣ} {b : Basis (σ × (ι → ℤ)) L W} (hb : ∀ α p, mo x α • b p = b (p.1, α + p.2))
    (e : σ → ℤ) (K : Submodule L W) (hK : ∀ α, ∀ v ∈ K, mo x α • v ∈ K) :
    ∃ (t : Finset W) (d : t → ℤ), ∀ s, BasisSpanSubmodule b e s ⊓ K = TwistedGeneratorSubmodule L x (fun a : t => a.1) d s := by
  classical
  let P := Algebra.adjoin L (Set.range fun i => (x i : A))
  haveI : IsNoetherianRing P := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  let G : ℤ → Submodule L W := fun d => Submodule.span L (b '' {p | 0 ≤ p.2 ∧ ∑ i, p.2 i = e p.1 + d})
  let T : Set W := {v | v ∈ K ∧ ∃ d, v ∈ G d}
  have h1 : (Submodule.span P T).FG := by
    refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range fun a => b (a, 0))) (Submodule.span_le.2 ?_)
    rintro v ⟨-, d, hv⟩
    refine (Submodule.span_le (p := (Submodule.span P _).restrictScalars L)).2 ?_ hv
    rintro _ ⟨p, hp, rfl⟩
    have : b p = (⟨mo x p.2, laurentMonomial_mem P x fun i => ⟨Algebra.subset_adjoin ⟨i, rfl⟩, .inl (hp.1 i)⟩⟩ : P) • b (p.1, 0) := by
      show _ = mo x p.2 • b (p.1, 0)
      rw [hb, add_zero]
    rw [this]
    exact Submodule.smul_mem (Submodule.span P _) _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨t, ht, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).1 h1
  choose d hd using fun a : t => (ht a.2).2
  refine ⟨t, fun a => -d a, fun s => le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
  · rintro f ⟨hf, hfK⟩
    let β : ℕ → ι → ℤ := fun k i => if i ∈ s then k else 0
    have h2 : ∀ᶠ k in Filter.atTop, (s.Nonempty ∨ f = 0) ∧ mo x (β k) • f ∈ G (∑ i, β k i) := by
      clear hfK
      induction hf using Submodule.span_induction with
      | mem _ h1 =>
        obtain ⟨p, hp, rfl⟩ := h1
        filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop (p.2 i).natAbs] with k hk
        rw [hb]
        refine ⟨.inl hp.1, Submodule.subset_span ⟨_, ⟨fun i => ?_, ?_⟩, rfl⟩⟩
        · have := hk i
          have := hp.2.2 i
          show 0 ≤ (if i ∈ s then (k : ℤ) else 0) + p.2 i
          split_ifs with c
          · omega
          · simpa using this c
        · simp only [Pi.add_apply, sum_add_distrib, hp.2.1, add_comm]
      | zero => exact Filter.Eventually.of_forall fun k => ⟨.inr rfl, by rw [smul_zero]; exact zero_mem _⟩
      | add _ _ _ _ a c =>
        filter_upwards [a, c] with k a c
        exact ⟨a.1.elim .inl fun a => c.1.imp_right fun c => by rw [a, c, add_zero], by rw [smul_add]; exact add_mem a.2 c.2⟩
      | smul c _ _ a =>
        filter_upwards [a] with k a
        exact ⟨a.1.imp_right fun a => by rw [a, smul_zero], by rw [smul_comm]; exact Submodule.smul_mem _ _ a.2⟩
    obtain ⟨k, hne | rfl, hk⟩ := h2.exists
    swap
    · exact zero_mem _
    have h3 : mo x (β k) • f ∈ Submodule.span P (t : Set W) := hs ▸ Submodule.subset_span ⟨hK _ _ hfK, _, hk⟩
    rw [← Subtype.range_val (s := (t : Set W))] at h3
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun P).1 h3
    have h4 : f = mo x (-β k) • prj b (fun p => ∑ i, p.2 i = e p.1 + ∑ i, β k i) (mo x (β k) • f) := by
      rw [prj_self b _ (fun p hp => hp.2) hk, smul_smul, ← monomial_exponent_add, neg_add_cancel, unitMonomial_zero, one_smul]
    rw [h4, ← hc, map_sum, smul_sum]
    refine sum_mem fun a _ => ?_
    have h5 := adj_span x (c a).2
    show mo x (-β k) • prj b _ ((c a).1 • a.1) ∈ _
    generalize (c a).1 = y at h5
    induction h5 using Submodule.span_induction with
    | mem _ h1 =>
      obtain ⟨α, hα, rfl⟩ := h1
      have h6 : mo x α • a.1 ∈ G (∑ i, α i + d a) := by
        refine unitMonomial_smul_mem_span hb α (fun p hp => ?_) (hd a)
        refine ⟨fun i => add_nonneg (hα i) (hp.1 i), ?_⟩
        simp only [Pi.add_apply, sum_add_distrib, hp.2]; ring
      by_cases c : ∑ i, α i + d a = ∑ i, β k i
      · rw [prj_self b _ (fun p hp => c ▸ hp.2) h6, smul_smul, ← monomial_exponent_add]
        refine Submodule.subset_span ⟨a, _, ⟨hne, ?_, fun j hj => ?_⟩, rfl⟩
        · simp only [Pi.add_apply, Pi.neg_apply, sum_add_distrib, sum_neg_distrib, ← c]; ring
        · simpa [β, hj] using hα j
      · rw [(Submodule.mem_bot L).1 (prj_mem b _ (fun p hp q => (c (add_left_cancel (hp.2.symm.trans q))).elim) h6), smul_zero]
        exact zero_mem _
    | zero => rw [zero_smul, map_zero, smul_zero]; exact zero_mem _
    | add _ _ _ _ a c => rw [add_smul, map_add, smul_add]; exact add_mem a c
    | smul c _ _ a => rw [smul_assoc, map_smul, smul_comm]; exact Submodule.smul_mem _ _ a
  · rintro _ ⟨a, α, hα, rfl⟩
    refine ⟨unitMonomial_smul_mem_span hb α (fun p hp => ?_) (hd a), hK _ _ (ht a.2).1⟩
    refine ⟨hα.1, ?_, fun j hj => add_nonneg (hα.2.2 j hj) (hp.1 j)⟩
    simp only [Pi.add_apply, sum_add_distrib, hp.2, hα.2.1]; ring

end MumfordTateTateForms.LG.LevelRing.P
