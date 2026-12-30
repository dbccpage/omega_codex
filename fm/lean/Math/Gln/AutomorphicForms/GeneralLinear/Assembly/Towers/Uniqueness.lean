import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.BoundedPairings

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans
open GeneralLinearForms.ProductsFromTransfers (tn)

namespace Uniq
variable {k : Type} [Field k] [NumberField k]

theorem tr_tw (α : Sys k) (e : Pl k → ℂ) (v : Pl k) : tr (tw α e) v = tr α v * e v := by
  simp [tr, tw, Multiset.sum_map_mul_right]
theorem trace_tensor_conj (α β : Sys k) (v : Pl k) : tr (tn α (cj β)) v = tr α v * conj (tr β v) := by
  simp [tr, tn, ten, cj, Multiset.sum_bind, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, map_multiset_sum]
theorem tempered_twist {α : Sys k} {e : Pl k → ℂ} (he : ∀ v, ‖e v‖ = 1) : Tm α → Tm (tw α e) := fun ⟨n, h⟩ => ⟨n, h.mono fun v hv => ⟨by simp [tw, hv.1], fun z hz => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_mul, hv.2 x hx, he, one_mul]⟩⟩
theorem isWeaklyAutomorphic_add (W : CuspidalSumRules k) {γ δ : Sys k} (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) : IsWeaklyAutomorphic (γ + δ) := by
  simpa using W.sum Bool Finset.univ (fun b => bif b then γ else δ) fun b _ => by cases b <;> assumption

theorem ind_add (D : DegreeOnePlaceRules k) (α β : Sys k) : inductionToRat (α + β) = inductionToRat α + inductionToRat β := by
  funext w
  obtain ⟨T, -, hT⟩ := D.fib w
  have : {v : Pl k | v.under (𝓞 ℚ) = w} = (T : Set (Pl k)) := Set.ext fun v => (hT v).symm
  simp only [inductionToRat, WhittakerExponentBound.ind, Pi.add_apply, this, finsum_mem_coe_finset, Multiset.add_bind, Finset.sum_add_distrib]
theorem ind_congr (D : DegreeOnePlaceRules k) {α β : Sys k} (h : α =ᶠ[cofinite] β) : inductionToRat α =ᶠ[cofinite] inductionToRat β := by
  filter_upwards [D.down _ h] with w hw
  exact finsum_mem_congr rfl fun v hv => by rw [hw v hv]
end Uniq
open Uniq

theorem systemUniquenessImplication_holds : SystemUniquenessImplication := by
  intro _ dg cr wa im wp sep K _ _
  refine ⟨fun fl wi γ hγ => ⟨(wa K).tm γ hγ, fun e he => ?_⟩, fun R hR α hα => ⟨⟨hR.tm α hα, fun e he => hR.ind _ (hR.tw α e hα he)⟩, fun β hβ => ?_⟩,
    fun α β hα hβ h => sep K α β hα.1 hβ.1 fun e he => (wp ℚ _ _ (hα.2 e he) (hβ.2 e he)).2.1 ?_⟩
  · obtain ⟨S, m, hm, hS⟩ := ((wa K).tw ∅ γ e he).1 hγ
    have all : ∀ m : Multiset (Sys K), (∀ c ∈ m, IsUnimodularCuspidalOff S c) → IsWeaklyAutomorphic (inductionToRat fun v => m.bind (· v)) := fun m => by
      induction m using Multiset.induction_on with
      | empty => exact fun _ => ⟨∅, 0, by simp, fun v _ => by simp [inductionToRat, WhittakerExponentBound.ind]⟩
      | cons c m ih =>
        intro h
        have hc := h c (Multiset.mem_cons_self _ _)
        have : (fun v => (c ::ₘ m).bind (· v)) = c + fun v => m.bind (· v) := by
          funext v; simp
        rw [this, ind_add (dg K)]
        refine isWeaklyAutomorphic_add (wa ℚ) ?_ (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))
        obtain ⟨f, hf⟩ := hc.1
        obtain ⟨Y, hY⟩ := wi f S c hf
        exact (wa ℚ).ofI fl Y _ hY (((dg ℚ).inf.and_eventually (im K c c ((wa K).tm c ((wa K).cuspCondition₂ S c hc).1)).2.2).mono fun _ h => h.2)
    exact (wa ℚ).congr _ _ (all m hm) (ind_congr (dg K) (S.eventually_cofinite_notMem.mono fun v hv => (hS v hv).symm))
  · have h := hR.tn _ _ hα (hR.cj β hβ)
    have one : IsWeaklyAutomorphic (ch fun _ : Pl ℚ => (1 : ℂ)) := ((wa ℚ).cuspCondition₂ ∅ _ ⟨(cr ℚ).one, fun v _ z hz => by simp [Multiset.mem_singleton.1 hz]⟩).1
    obtain ⟨n, hn⟩ := (wp ℚ _ _ (hR.ind _ h) one).1
    have e1 : (fun v => tr (inductionToRat (tn α (cj β))) v * conj (tr (ch fun _ : Pl ℚ => (1 : ℂ)) v)) = tr (inductionToRat (tn α (cj β))) := by
      funext v; simp [tr, ch]
    rw [HasMeanInnerProduct, e1] at hn
    have := (im K _ α (hR.tm _ h)).1 n hn
    rw [funext (trace_tensor_conj α β)] at this
    exact ⟨n, this⟩
  · have n1 := (cr K).norm e he
    refine (im K _ _ (tempered_twist n1 hα.1)).2.1 (tempered_twist n1 hβ.1) ?_
    unfold Close HasMeanInnerProduct at h ⊢
    convert h using 2 with v
    simp only [Pi.sub_apply, tr_tw, ← sub_mul, mul_conj, normSq_mul, normSq_eq_norm_sq (e v), n1, one_pow, mul_one]

end GeneralLinearForms.LanglandsGroupStatements
