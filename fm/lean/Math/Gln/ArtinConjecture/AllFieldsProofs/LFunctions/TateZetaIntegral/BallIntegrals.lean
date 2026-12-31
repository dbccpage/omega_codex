import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LocalTateIntegrals
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part02
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical
namespace ArtinAllFieldsLemmas.TateBallIntegrals
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K] (w : FinitePlaceType K)

def B (n : ℕ) : AddSubgroup (w.adicCompletion K) where
  carrier := {x | Valued.v x ≤ exp (-(n : ℤ))}
  add_mem' := fun {a b} hx hy => Valuation.map_add_le (Valued.v (R := w.adicCompletion K)) (x := a) (y := b) hx hy
  zero_mem' := by simp
  neg_mem' hx := by simpa [Valuation.map_neg] using hx

theorem mem_B {n : ℕ} {x : w.adicCompletion K} : x ∈ B w n ↔ Valued.v x ≤ exp (-(n : ℤ)) := Iff.rfl

theorem mem_shell {n : ℤ} {x : w.adicCompletion K} : x ∈ shell w n ↔ Valued.v x = exp (-n) := Iff.rfl

theorem B_succ_iff {n : ℕ} {x : w.adicCompletion K} : x ∈ B w (n + 1) ↔ Valued.v x < exp (-(n : ℤ)) := by
  rw [mem_B, ← WithZero.lt_mul_exp_iff_le exp_ne_zero, ← exp_add]
  push_cast
  ring_nf

theorem B_anti {m n : ℕ} (h : n ≤ m) : B w m ≤ B w n := fun x hx =>
  le_trans hx (exp_le_exp.2 (by omega))

theorem B_zero : B w 0 = (w.adicCompletionIntegers K).toAddSubgroup := by
  ext x
  simp [mem_B, HeightOneSpectrum.mem_adicCompletionIntegers]

theorem exists_pow (n : ℕ) : ∃ p : w.adicCompletion K, Valued.v p = exp (-(n : ℤ)) :=
  w.valuedAdicCompletion_surjective K _

theorem relIndex_succ (n : ℕ) : (B w (n + 1)).relIndex (B w n) = nrm K w := by
  obtain ⟨p, hp⟩ := exists_pow w n
  have hp0 : p ≠ 0 := by intro h; rw [h, map_zero] at hp; exact exp_ne_zero hp.symm
  let f : B w n →+ IsLocalRing.ResidueField (w.adicCompletionIntegers K) :=
    { toFun := fun y => IsLocalRing.residue _ ⟨(y : w.adicCompletion K) / p,
        show Valued.v ((y : w.adicCompletion K) / p) ≤ 1 by
          rw [map_div₀, hp]; exact div_le_one_of_le₀ y.2 zero_le⟩
      map_zero' := by rw [← map_zero (IsLocalRing.residue _)]; congr 1; exact Subtype.ext (by simp)
      map_add' := fun y z => by rw [← map_add]; congr 1; exact Subtype.ext (by simp [add_div]) }
  have hs : Function.Surjective f := fun r => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    refine ⟨⟨(x : w.adicCompletion K) * p, ?_⟩, ?_⟩
    · rw [mem_B, map_mul, hp]; exact mul_le_of_le_one_left' x.2
    · exact congrArg (IsLocalRing.residue _) (Subtype.ext (mul_div_cancel_right₀ _ hp0))
  have hk : f.ker = (B w (n + 1)).addSubgroupOf (B w n) := by
    ext y
    change IsLocalRing.residue _ _ = 0 ↔ (y : w.adicCompletion K) ∈ B w (n + 1)
    rw [ComplementsTheory.TC9.nonunit_iff, B_succ_iff]
    change Valued.v ((y : w.adicCompletion K) / p) < 1 ↔ _
    rw [map_div₀, hp, div_lt_one₀ (exp_pos)]
  rw [AddSubgroup.relIndex, ← hk, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top]
  exact ComplementsTheory.TC9.card_res w

theorem relIndex_add (n k : ℕ) : (B w (n + k)).relIndex (B w n) = nrm K w ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← AddSubgroup.relIndex_mul_relIndex _ (B w (n + k)) _ (B_anti w (by omega)) (B_anti w (by omega)), ih,
      ← Nat.add_assoc, relIndex_succ, pow_succ']

theorem nrm_ne_zero : nrm K w ≠ 0 := by
  simpa [nrm, Ideal.absNorm_eq_zero_iff] using w.ne_bot

theorem B_open (n : ℕ) : IsOpen (B w n : Set (w.adicCompletion K)) := by
  obtain ⟨p, hp⟩ := exists_pow w n
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
  have hp0 : p ≠ 0 := by intro h; rw [h, map_zero] at hp; exact exp_ne_zero hp.symm
  have : {x : w.adicCompletion K | Valued.v x ≤ Valued.v p} ∈ 𝓝 (0 : w.adicCompletion K) := by
    rw [Valued.mem_nhds_zero]
    exact ⟨Units.mk0 (Valued.v.restrict p) (by simp [hp0]), fun x hx => by
      simpa using ((Valuation.restrict_lt_iff _).1 hx).le⟩
  rw [hp] at this; exact this

theorem exists_B_le (Λ : AddSubgroup (w.adicCompletion K)) (h : IsOpen (Λ : Set (w.adicCompletion K))) (n : ℕ) :
    ∃ k, B w (n + k) ≤ Λ := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 (h.mem_nhds (zero_mem Λ))
  set g := MonoidWithZeroHom.ValueGroup₀.embedding γ.val with hg
  have hy0 : g ≠ 0 := by
    simp [hg]
  refine ⟨((-(log g)) + 1).toNat, fun x hx => hγ ?_⟩
  change Valued.v.restrict x < _
  rw [Valuation.restrict_lt_iff_lt_embedding, ← hg]
  refine lt_of_le_of_lt hx ?_
  rw [← exp_log hy0, exp_lt_exp]
  simp only [log_exp]
  omega

theorem finsum_count {G : Type} [AddCommGroup G] (Λ H : AddSubgroup G) (hle : Λ ≤ H) (hne : Λ.relIndex H ≠ 0)
    (a : ℂ) : ∑ᶠ x : G ⧸ Λ, (H : Set G).indicator (fun _ => a) x.out = (Λ.relIndex H : ℂ) * a := by
  let f := (QuotientAddGroup.mk' Λ).comp H.subtype
  have hk : f.ker = Λ.addSubgroupOf H := by
    ext x; simp [f, AddSubgroup.mem_addSubgroupOf]
  have hc : Nat.card f.range = Λ.relIndex H := by rw [← AddSubgroup.index_ker, hk]; rfl
  have hm : ∀ x : G ⧸ Λ, x.out ∈ H ↔ x ∈ (f.range : Set (G ⧸ Λ)) := fun x => by
    refine ⟨fun h => ⟨⟨x.out, h⟩, QuotientAddGroup.out_eq' x⟩, ?_⟩
    rintro ⟨y, rfl⟩
    obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_add Λ (y : G)
    change (QuotientAddGroup.mk (y : G) : G ⧸ Λ).out ∈ H
    rw [hl]; exact add_mem y.2 (hle l.2)
  have : Finite f.range := Nat.finite_of_card_ne_zero (hc ▸ hne)
  have hfin : (f.range : Set (G ⧸ Λ)).Finite := Set.toFinite _
  calc ∑ᶠ x : G ⧸ Λ, (H : Set G).indicator (fun _ => a) x.out
      = ∑ᶠ x ∈ (f.range : Set (G ⧸ Λ)), a := finsum_congr fun x => by
        rw [finsum_eq_if]; simp [Set.indicator_apply, hm x]
    _ = (Λ.relIndex H : ℂ) * a := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin,
          ← Nat.card_coe_set_eq, ← hc]
        rfl

theorem mean_shell (n : ℕ) (a : ℂ) (ha : a ≠ 0) :
    mean w ((shell w (n : ℤ)).indicator fun _ => a) = a * (((nrm K w : ℂ) ^ n)⁻¹ - ((nrm K w : ℂ) ^ (n + 1))⁻¹) := by
  set h : w.adicCompletion K → ℂ := (shell w (n : ℤ)).indicator fun _ => a with hh
  set q : ℂ := (nrm K w : ℂ) with hq
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.2 (nrm_ne_zero w)
  have key : ∀ Λ : AddSubgroup (w.adicCompletion K), IsOpen (Λ : Set (w.adicCompletion K)) →
      (∀ x, ∀ y ∈ Λ, h (x + y) = h x) →
      (Λ.relIndex (B w 0) : ℂ) * (a * ((q ^ n)⁻¹ - (q ^ (n + 1))⁻¹)) = ∑ᶠ x : w.adicCompletion K ⧸ Λ, h x.out ∧
        Λ.relIndex (B w 0) ≠ 0 := by
    intro Λ hΛ hinv
    obtain ⟨p, hp⟩ := exists_pow w n
    have hle : Λ ≤ B w (n + 1) := fun y hy => by
      have h1 : p + y ∈ shell w (n : ℤ) := by
        by_contra hc
        have e := hinv p y hy
        rw [hh, Set.indicator_of_notMem hc, Set.indicator_of_mem ((mem_shell w).2 hp)] at e
        exact ha e.symm
      have h2 : y ∈ B w n := by
        have : (p + y) - p ∈ B w n := sub_mem (le_of_eq ((mem_shell w).1 h1)) (le_of_eq hp)
        simpa using this
      refine (B_succ_iff w).2 (lt_of_le_of_ne h2 fun hc => ha ?_)
      have hs : -y ∈ shell w (n : ℤ) := by rw [mem_shell, Valuation.map_neg]; exact hc
      have e := hinv (-y) y hy
      rw [hh, neg_add_cancel, Set.indicator_of_notMem (by rw [mem_shell, map_zero]; exact exp_ne_zero.symm), Set.indicator_of_mem hs] at e
      exact e.symm
    obtain ⟨k, hk⟩ := exists_B_le w Λ hΛ (n + 1)
    have hL : Λ.relIndex (B w (n + 1)) ≠ 0 := by
      intro e
      have := AddSubgroup.relIndex_mul_relIndex _ Λ _ hk hle
      rw [e, mul_zero, relIndex_add] at this
      exact pow_ne_zero _ (nrm_ne_zero w) this.symm
    have e1 : Λ.relIndex (B w n) = Λ.relIndex (B w (n + 1)) * nrm K w := by
      rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ hle (B_anti w (Nat.le_succ n)), relIndex_succ]
    have e0 : Λ.relIndex (B w 0) = Λ.relIndex (B w (n + 1)) * nrm K w ^ (n + 1) := by
      rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ hle (B_anti w (Nat.zero_le (n + 1)))]
      have := relIndex_add w 0 (n + 1)
      rw [Nat.zero_add] at this
      rw [this]
    refine ⟨?_, by rw [e0]; exact mul_ne_zero hL (pow_ne_zero _ (nrm_ne_zero w))⟩
    have hn : Λ.relIndex (B w n) ≠ 0 := by rw [e1]; exact mul_ne_zero hL (nrm_ne_zero w)
    have hsplit : ∀ x, h x = (B w n : Set (w.adicCompletion K)).indicator (fun _ => a) x +
        (B w (n + 1) : Set (w.adicCompletion K)).indicator (fun _ => -a) x := fun x => by
      simp only [hh, Set.indicator_apply, SetLike.mem_coe, mem_shell]
      rcases lt_trichotomy (Valued.v x) (exp (-(n : ℤ))) with hx | hx | hx
      · rw [if_neg hx.ne, if_pos (show x ∈ B w n from hx.le), if_pos ((B_succ_iff w).2 hx)]; ring
      · rw [if_pos hx, if_pos (show x ∈ B w n from hx.le),
          if_neg (fun c => ((B_succ_iff w).1 c).ne hx)]; ring
      · rw [if_neg hx.ne', if_neg (fun c : x ∈ B w n => not_lt.2 c hx),
          if_neg (fun c => lt_asymm hx ((B_succ_iff w).1 c))]; ring
    have hfs : ∀ (H : AddSubgroup (w.adicCompletion K)) (b : ℂ), Λ ≤ H → Λ.relIndex H ≠ 0 →
        (Function.support fun x : w.adicCompletion K ⧸ Λ => (H : Set (w.adicCompletion K)).indicator (fun _ => b) x.out).Finite := by
      intro H b hH hne
      let f := (QuotientAddGroup.mk' Λ).comp H.subtype
      have hk' : f.ker = Λ.addSubgroupOf H := by ext x; simp [f, AddSubgroup.mem_addSubgroupOf]
      have : Finite f.range := Nat.finite_of_card_ne_zero (by rw [← AddSubgroup.index_ker, hk']; exact hne)
      refine (Set.toFinite (f.range : Set (w.adicCompletion K ⧸ Λ))).subset fun x hx => ?_
      exact ⟨⟨x.out, Set.mem_of_indicator_ne_zero hx⟩, QuotientAddGroup.out_eq' x⟩
    simp only [hsplit]
    rw [finsum_add_distrib (hfs _ _ (hle.trans (B_anti w (Nat.le_succ n))) hn) (hfs _ _ hle hL),
      finsum_count _ _ (hle.trans (B_anti w (Nat.le_succ n))) hn, finsum_count _ _ hle hL, e1, e0]
    push_cast
    rw [← hq]
    field_simp
    ring
  have hadm : ∀ x, ∀ y ∈ B w (n + 1), h (x + y) = h x := fun x y hy => by
    have hy' := (B_succ_iff w).1 hy
    have : x + y ∈ shell w (n : ℤ) ↔ x ∈ shell w (n : ℤ) := by
      simp only [mem_shell]
      constructor <;> intro e
      · rw [← add_sub_cancel_right x y, Valuation.map_sub_eq_of_lt_left _ (e ▸ hy')]; exact e
      · rw [Valuation.map_add_eq_of_lt_left _ (e ▸ hy')]; exact e
    simp only [hh, Set.indicator_apply, this]
  refine (fun hP => ?_) (Classical.epsilon_spec (p := fun c : ℂ =>
    ∀ Λ : AddSubgroup (w.adicCompletion K), IsOpen (Λ : Set (w.adicCompletion K)) →
      Λ ≤ (w.adicCompletionIntegers K).toAddSubgroup → (∀ x, ∀ y ∈ Λ, h (x + y) = h x) →
      (Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) * c = ∑ᶠ x : w.adicCompletion K ⧸ Λ, h x.out)
    ⟨a * ((q ^ n)⁻¹ - (q ^ (n + 1))⁻¹), fun Λ hΛ _ hinv => (congrArg (fun H => (Λ.relIndex H : ℂ) * (a * ((q ^ n)⁻¹ - (q ^ (n + 1))⁻¹))) (B_zero w)).symm.trans (key Λ hΛ hinv).1⟩)
  obtain ⟨k1, k2⟩ := key _ (B_open w (n + 1)) hadm
  have := hP _ (B_open w (n + 1)) (B_zero w ▸ B_anti w (Nat.zero_le _)) hadm
  rw [← k1, show (B w (n + 1)).relIndex (w.adicCompletionIntegers K).toAddSubgroup = (B w (n + 1)).relIndex (B w 0) from
    congrArg _ (B_zero w).symm] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 k2) this

theorem mean_zero : mean w (fun _ => 0) = 0 := by
  refine (fun hP => ?_) (Classical.epsilon_spec (p := fun c : ℂ =>
    ∀ Λ : AddSubgroup (w.adicCompletion K), IsOpen (Λ : Set (w.adicCompletion K)) →
      Λ ≤ (w.adicCompletionIntegers K).toAddSubgroup → (∀ _x : w.adicCompletion K, ∀ y ∈ Λ, (0 : ℂ) = 0) →
      (Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) * c = ∑ᶠ _x : w.adicCompletion K ⧸ Λ, (0 : ℂ))
    ⟨0, fun Λ _ _ _ => by simp⟩)
  have := hP _ (B_open w 0) (B_zero w).le (fun _ _ _ => rfl)
  rw [show (B w 0).relIndex (w.adicCompletionIntegers K).toAddSubgroup = 1 from
    (congrArg _ (B_zero w).symm).trans (AddSubgroup.relIndex_self _)] at this
  simpa [mean] using this

end ArtinAllFieldsLemmas.TateBallIntegrals
