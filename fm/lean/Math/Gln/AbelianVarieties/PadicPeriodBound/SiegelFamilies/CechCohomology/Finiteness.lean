import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.TwistedGenerators

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace P
open Finset Module
variable {ι : Type} [Fintype ι]

lemma free_model (L σ : Type) [CommRing L] [Finite σ] : ∃ (x : ι → (AddMonoidAlgebra L (ι → ℤ))ˣ)
    (b : Basis (σ × (ι → ℤ)) L (σ → AddMonoidAlgebra L (ι → ℤ))), ∀ α p, mo x α • b p = b (p.1, α + p.2) := by
  classical
  haveI := Fintype.ofFinite σ
  let χ := (AddMonoidAlgebra.of L (ι → ℤ)).toHomUnits
  refine ⟨fun i => χ (Multiplicative.ofAdd (Pi.single i 1)),
    (Pi.basis fun _ : σ => AddMonoidAlgebra.basis (ι → ℤ) L).reindex (Equiv.sigmaEquivProd _ _), fun α p => ?_⟩
  have : mo (fun i => χ (Multiplicative.ofAdd (Pi.single i 1))) α = AddMonoidAlgebra.single α 1 := by
    simp only [mo, ← map_zpow, ← map_prod, ← ofAdd_zsmul, ← ofAdd_sum]
    rw [show ∑ i, α i • (Pi.single i 1 : ι → ℤ) = α from (pi_eq_sum_univ' α).symm]
    rfl
  rw [this]
  simp [Pi.basis_apply, ← Pi.single_smul, AddMonoidAlgebra.single_mul_single]

theorem cechCohomology_finite_twistedModule [LinearOrder ι] (L : Type) [CommRing L] [IsNoetherianRing L] (k : ℕ) : ∀ r, Fintype.card ι ≤ r + k →
    ∀ (A W σ : Type) [CommRing A] [AddCommGroup W] [Module L W] [Algebra L A] [Module A W] [IsScalarTower L A W] [Finite σ]
      (x : ι → Aˣ) (w : σ → W) (e : σ → ℤ), HasFiniteCechGroup (TwistedGeneratorSubmodule L x w e) r := by
  induction k with
  | zero =>
    intro r h A W σ _ _ _ _ _ _ _ x w e
    refine ⟨⊥, Submodule.fg_bot, fun F hF => ?_⟩
    rw [show F = 0 from funext fun s => (mem_Co.1 hF.1 s).2 (by have := s.card_le_univ; omega)]
    exact zero_mem _
  | succ k ih =>
    intro r h A W σ _ _ _ _ _ _ _ x w e
    obtain ⟨x', b, hb⟩ := free_model (ι := ι) L σ
    let π := b.constr L fun p => mo x p.2 • w p.1
    have h1 : ∀ α v, π (mo x' α • v) = mo x α • π v := fun α v => by
      have hv := b.mem_span v
      induction hv using Submodule.span_induction with
      | mem _ h => obtain ⟨p, rfl⟩ := h; rw [hb, Basis.constr_basis, Basis.constr_basis, monomial_exponent_add, mul_smul]
      | zero => rw [smul_zero, map_zero, smul_zero]
      | add _ _ _ _ a c => rw [smul_add, map_add, map_add, a, c, smul_add]
      | smul c _ _ a => rw [smul_comm, π.map_smul, π.map_smul, a, smul_comm]
    obtain ⟨t, d, ht⟩ := ker_gen hb e (LinearMap.ker π) fun α v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [h1, hv, smul_zero]
    have h2 := step_map π (Fs_mono b e) (free_fin b e r) (by rw [funext ht]; exact ih (r + 1) (by omega) _ _ _ _ _ _)
    convert h2 using 2 with s
    rw [TwistedGeneratorSubmodule, BasisSpanSubmodule, Submodule.map_span, ← Set.image_comp]
    congr 1
    ext v
    exact ⟨fun ⟨a, α, h, c⟩ => ⟨(a, α), h, (b.constr_basis L _ _).trans c.symm⟩, fun ⟨p, h, c⟩ => ⟨p.1, p.2, h, c.symm.trans (b.constr_basis L _ _)⟩⟩

theorem twistedGenerators_hasFiniteCechGroup [LinearOrder ι] {L A W σ : Type} [CommRing L] [IsNoetherianRing L] [CommRing A] [AddCommGroup W] [Module L W] [Algebra L A]
    [Module A W] [IsScalarTower L A W] [Finite σ] (x : ι → Aˣ) (w : σ → W) (e : σ → ℤ) (r : ℕ) : HasFiniteCechGroup (TwistedGeneratorSubmodule L x w e) r :=
  cechCohomology_finite_twistedModule L (Fintype.card ι) r (by omega) A W σ x w e

variable {A W σ : Type} [CommRing A] [AddCommGroup W]
abbrev uu (x : ι → Aˣ) : ι → ι → A := fun i j => ((x j / x i : Aˣ) : A)
lemma laurentMonomial_mem_chartRing₂ (L : Subring A) (x : ι → Aˣ) {s : Finset ι} {α : ι → ℤ} (h : adm s 0 α) : mo x α ∈ chB L (uu x) s := by
  obtain ⟨⟨i, hi⟩, h1, h2⟩ := h
  have : mo x α = mo (fun j => x j / x i) α := by
    simp only [mo, div_zpow, prod_div_distrib]
    have h3 : ∀ t : Finset ι, ∏ j ∈ t, x i ^ α j = x i ^ ∑ j ∈ t, α j := fun t => by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t h ih => rw [prod_cons, sum_cons, zpow_add, ih]
    rw [h3, h1, zpow_zero, div_one]
  rw [this]
  refine laurentMonomial_mem _ _ fun j => ⟨Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩), ?_⟩
  by_cases c : j ∈ s
  · exact .inr (Subring.subset_closure (.inr ⟨j, c, i, by rw [inv_div]⟩))
  · exact .inl (h2 j c)
lemma adm_single [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (e : ℤ) : adm s e (Pi.single i e) :=
  ⟨⟨i, hi⟩, by simp, fun j hj => by rw [Pi.single_eq_of_ne fun c : j = i => hj (c ▸ hi)]⟩

variable [Module A W]
lemma chartRing_smul_mem_twistedModule (L : Subring A) (x : ι → Aˣ) (w : σ → W) (e : σ → ℤ) (s : Finset ι) {c : A} (hc : c ∈ chB L (uu x) s) :
    ∀ v ∈ TwistedGeneratorSubmodule L x w e s, c • v ∈ TwistedGeneratorSubmodule L x w e s := by
  classical
  induction hc using Subring.closure_induction with
  | mem c h =>
    intro v hv
    rcases h with h | ⟨i, hi, j, rfl⟩
    · exact Submodule.smul_mem _ (⟨c, h⟩ : L) hv
    · induction hv using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, α, h, rfl⟩ := h
        refine Submodule.subset_span ⟨a, Pi.single j 1 + (Pi.single i (-1) + α), ?_, ?_⟩
        · have := adm.add (e := 1) (α := Pi.single j 1) ⟨h.1, by simp, fun k _ => by rw [Pi.single_apply]; split_ifs <;> norm_num⟩ ((adm_single hi (-1)).add h)
          simpa using this
        · rw [monomial_exponent_add, monomial_exponent_add, laurentMonomial_single₂, laurentMonomial_single₂, smul_smul, uu, div_eq_mul_inv, zpow_one, zpow_neg_one, Units.val_mul, mul_assoc]
      | zero => rw [smul_zero]; exact zero_mem _
      | add _ _ _ _ a c => rw [smul_add]; exact add_mem a c
      | smul c _ _ a => rw [smul_comm]; exact Submodule.smul_mem _ _ a
  | zero => intro v _; rw [zero_smul]; exact zero_mem _
  | one => intro v hv; rwa [one_smul]
  | add _ _ _ _ a c => intro v hv; rw [add_smul]; exact add_mem (a v hv) (c v hv)
  | neg _ _ a => intro v hv; rw [neg_smul]; exact neg_mem (a v hv)
  | mul _ _ _ _ a c => intro v hv; rw [mul_smul]; exact a _ (c v hv)
lemma le_chartRing {κ : Type} (L : Subring A) (u : κ → κ → A) (s : Set κ) : L ≤ chB L u s := fun _ h => Subring.subset_closure (.inl h)
lemma mem_twistedModule_iff_mem_span (L : Subring A) (x : ι → Aˣ) (w : σ → W) (e : σ → ℤ) (s : Finset ι) (v : W) :
    v ∈ TwistedGeneratorSubmodule L x w e s ↔ v ∈ Submodule.span (chB L (uu x) s) {v | ∃ i ∈ (s : Set ι), ∃ a, v = (x i ^ e a) • w a} := by
  classical
  constructor <;> intro hv
  · induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, α, h, rfl⟩ := h
      obtain ⟨i, hi⟩ := h.1
      have h1 := h.add (adm_single hi (-e a))
      rw [add_neg_cancel] at h1
      have := Submodule.smul_mem _ (⟨_, laurentMonomial_mem_chartRing₂ L x h1⟩ : chB L (uu x) s)
        (Submodule.subset_span (s := {v | ∃ i ∈ (s : Set ι), ∃ a, v = (x i ^ e a) • w a}) ⟨i, hi, a, rfl⟩)
      convert this using 1
      show _ = mo x _ • ((x i ^ e a : Aˣ) : A) • w a
      rw [smul_smul, monomial_exponent_add, laurentMonomial_single₂, mul_assoc, zpow_neg, Units.inv_mul, mul_one]
    | zero => exact zero_mem _
    | add _ _ _ _ a c => exact add_mem a c
    | smul c _ _ a => exact Submodule.smul_mem _ (⟨c.1, le_chartRing L _ _ c.2⟩ : chB L (uu x) s) a
  · induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, hi, a, rfl⟩ := h
      exact Submodule.subset_span ⟨a, _, adm_single hi _, by rw [laurentMonomial_single₂]; rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ a c => exact add_mem a c
    | smul c _ _ a => exact chartRing_smul_mem_twistedModule L x w e s c.2 _ a

variable {N r : ℕ}
def rg (t : Fin r ↪o Fin N) : Finset (Fin N) := univ.map t.toEmbedding
lemma coe_orderEmbRange (t : Fin r ↪o Fin N) : (rg t : Set (Fin N)) = Set.range t := by simp [rg]
lemma cechCoboundary_orderEmbRange (F : Finset (Fin N) → W) (t : Fin (r + 1) ↪o Fin N) : dd F (rg t) = cob (fun t => F (rg t)) t := by
  rw [dd, cob, rg, sum_map]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  · rw [ep, prod_map]
    simp [sg, prod_ite, filter_gt_eq_Iio]
  · congr 1
    ext k
    simp only [rg, mem_erase, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨h, i, rfl⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := j) fun c => h (by rw [c])
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨fun c => Fin.succAbove_ne j i (t.injective c), _, rfl⟩
def xt (f : (Fin r ↪o Fin N) → W) (s : Finset (Fin N)) : W := if h : s.card = r then f (s.orderEmbOfFin h) else 0
lemma extendCochain_range (f : (Fin r ↪o Fin N) → W) (t : Fin r ↪o Fin N) : xt f (rg t) = f t := by
  have h : (rg t).card = r := by simp [rg]
  rw [xt, dif_pos h, ← orderEmbOfFin_unique' h (f := t) fun i => by simp [rg]]
lemma exists_orderEmbRange_eq_of_card {s : Finset (Fin N)} (h : s.card = r) : ∃ t : Fin r ↪o Fin N, s = rg t :=
  ⟨s.orderEmbOfFin h, coe_injective (by rw [coe_orderEmbRange, range_orderEmbOfFin])⟩

theorem ser (free : Prop) (N r : ℕ) : Ser free N r := by
  intro A W _ _ _ L _ x m w e _ M
  have hM : ∀ {r} (t : Fin r ↪o Fin (N + 1)) v, v ∈ TwistedGeneratorSubmodule L x w e (rg t) ↔ v ∈ M (Set.range t) := fun t v => by
    rw [mem_twistedModule_iff_mem_span, coe_orderEmbRange]
  obtain ⟨S, a, b, c⟩ := (twistedGenerators_hasFiniteCechGroup (L := L) x w e r).pull LinearMap.id _ (Submodule.map_id _).le
  obtain ⟨k, z, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 a
  refine ⟨k, fun a t => z a (rg t), fun a => ?_, fun f hf hm => ?_⟩
  · have := b (Submodule.subset_span ⟨a, rfl⟩)
    exact ⟨funext fun t => (cechCoboundary_orderEmbRange _ t).symm.trans (congrFun (show dd (z a) = 0 from this.2) (rg t)), fun t => (hM t _).1 (mem_Co.1 this.1 _).1⟩
  · have h0 : ∀ s : Finset (Fin (N + 1)), s.card ≠ r + 1 → xt f s = 0 := fun s h => dif_neg h
    have h1 : xt f ∈ Co (TwistedGeneratorSubmodule L x w e) (r + 1) := mem_Co.2 fun s => ⟨by
      by_cases h : s.card = r + 1
      · obtain ⟨t, rfl⟩ := exists_orderEmbRange_eq_of_card h
        rw [extendCochain_range]; exact (hM t _).2 (hm t)
      · rw [h0 s h]; exact zero_mem _, h0 s⟩
    have h2 : dd (xt f) = 0 := funext fun s => by
      by_cases h : s.card = r + 1 + 1
      · obtain ⟨t, rfl⟩ := exists_orderEmbRange_eq_of_card h
        rw [cechCoboundary_orderEmbRange, funext (extendCochain_range f), hf]; rfl
      · exact coboundary_eq_zero_of_card_ne h0 s h
    obtain ⟨y, hy, v, ⟨-, h, hh, hv⟩, e⟩ := Submodule.mem_sup.1 (c ⟨h1, h2⟩)
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hy
    refine ⟨a, fun t => h (rg t), fun t => (hM t _).1 (mem_Co.1 hh _).1, funext fun t => ?_⟩
    rw [← extendCochain_range f t, ← e, Pi.add_apply, Pi.add_apply, ← cechCoboundary_orderEmbRange, Finset.sum_apply, Finset.sum_apply, show v = dd h from hv.symm]
    rfl
end P

theorem serFree_of : SerFree := P.ser True
theorem serStep_of : SerStep := fun N r _ _ => P.ser False N r
theorem serRow_of : SerRow := P.ser False

end MumfordTateTateForms.LG.LevelRing
