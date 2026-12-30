import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

theorem wt_term {h a : ℕ} (le : h ≤ a) (ζ : ℂ) : exp ζ ^ h * conj (exp ζ) ^ (a - h) = (‖exp ζ‖ : ℂ) ^ a * ex ((h : ℂ) - (a : ℂ) / 2) ζ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left, norm_exp, ofReal_exp, ← exp_conj, ex, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  congr 1
  apply Complex.ext <;> simp <;> ring

theorem wt_sum {d a : ℕ} {h : Fin d → ℕ} (le : ∀ i, h i ≤ a) (ζ : ℂ) : ∑ i, (expUnit₃ ζ).val ^ h i * conj (expUnit₃ ζ).val ^ (a - h i) =
    (‖(expUnit₃ ζ).val‖ : ℂ) ^ a * tx (Finset.univ.val.map fun i => (h i : ℂ) - (a : ℂ) / 2) ζ := by
  rw [tx, Multiset.map_map, ← Finset.sum_eq_multiset_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => wt_term (le i) ζ

theorem wt_list {d a : ℕ} {l : Multiset ℂ} (c : l.card = d) (w : OfWeight a l) :
    ∃ h : Fin d → ℕ, (∀ i, h i ≤ a) ∧ l = Finset.univ.val.map fun i => (h i : ℂ) - (a : ℂ) / 2 := by
  induction l using Quotient.inductionOn with | h l => ?_
  obtain rfl : l.length = d := c
  choose h h1 h2 using fun i : Fin l.length => w (l.get i) (List.get_mem l i)
  refine ⟨h, h1, ?_⟩
  rw [← funext h2, Fin.univ_val_map]
  exact congrArg _ (List.ofFn_get l).symm

theorem wt_iff (X : CharacterIndependenceRules) {F : Frame4} {K : Type} [Field K] [NumberField K] (hA : AtInfinity F K) {d a : ℕ} {ρ : Param (F.sub K) d} {α L}
    (hρ : HasEig (F.Frob K) ρ α) (hL : HasIsobaricInfinitesimalCharacter₂ α L) : HasWeight F.ι ρ a ↔ ∀ τ, OfWeight a (L τ) := by
  obtain ⟨b, hb⟩ := hA
  have rt : ∀ (g : F.Z) ζ (x : F.sub K), x.val = g * F.ι (toWeil (expUnit₃ ζ)) * g⁻¹ → (ρ x).val.charpoly.roots = (L (b (g⁻¹ : F.Z))).map (ex · ζ) :=
    fun g ζ x hx => hb d ρ α L hρ hL g⁻¹ ζ x (by rwa [inv_inv])
  refine ⟨fun H τ => ?_, fun H g => ?_⟩
  · obtain ⟨c, rfl⟩ := b.surjective τ
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨h, le, H⟩ := H g⁻¹
    have e : L (b g) = Finset.univ.val.map fun i => (h i : ℂ) - (a : ℂ) / 2 := X.auxiliaryMapInjective (funext fun ζ => by
      obtain ⟨x, hx, e⟩ := H (expUnit₃ ζ)
      rw [wt_sum le, trace_eq_sum_roots_charpoly, rt _ ζ x hx, inv_inv] at e
      exact mul_left_cancel₀ (pow_ne_zero _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Units.ne_zero _)))) e)
    intro z hz
    rw [e] at hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨h i, le i, rfl⟩
  · have c := congrArg Multiset.card (rt g 0 ⟨_, F.conj_mem K g _⟩ rfl)
    rw [uni_card, Multiset.card_map] at c
    obtain ⟨h, le, e⟩ := wt_list c.symm (H _)
    refine ⟨h, le, fun u => ⟨⟨_, F.conj_mem K g u⟩, rfl, ?_⟩⟩
    obtain ⟨ζ, rfl⟩ : ∃ ζ, u = expUnit₃ ζ := ⟨log u.val, Units.ext (exp_log u.ne_zero).symm⟩
    rw [wt_sum le, trace_eq_sum_roots_charpoly, rt g ζ _ rfl, ← e, tx]

theorem s_wt : St_wt := by
  intro X nm F K _ _ i b α d a
  have hA := nm F K i b
  have en := ((endAll F.toFrame3 K).1 i b).1 α
  have inf := (numberFieldPlaces_residueCard_holds K).2.1
  have rk : ∀ {e} {ρ : Param (F.sub K) e} {Y : RealIsobaricSum K}, HasEig (F.Frob K) ρ α → (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (α v)) → Y.rank = e := fun {e ρ Y} h1 h2 => by
    obtain ⟨v, ⟨u, hu⟩, h, c, hc, k⟩ := ((F.exK K).and (h1.and h2)).exists
    rw [← uni_card (ρ u), h u hu, k, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hc i).1]
  refine ⟨fun ⟨ρ, w, hρ⟩ => ?_, fun ⟨Y, u, r, s, hl⟩ => ?_⟩
  · obtain ⟨S, t, c, hc, e⟩ := (en.1 ((F.repIff K α).2 ⟨d, ρ, hρ⟩)).fam
    choose f hf using fun j => (hc j).1
    choose g _ _ h2 h3 using fun j => s_ExactTransfers_St_rep K (f j)
    choose l hl using fun τ j => (h3 j τ).1
    let Y : RealIsobaricSum K := ⟨t, g, 0⟩
    have s : ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (α v) := (ev_notMem S).mono fun v hv => ⟨fun j => c j v, fun j => h2 j v _ (hf j v hv), by simp [Y, e v hv]⟩
    have n : ∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (∑ j, (l τ j).map fun z : ℂ => z + Y.x j) := fun τ => ⟨l τ, hl τ, rfl⟩
    exact ⟨Y, fun _ => rfl, rk hρ s, s, fun τ => ⟨_, n τ, (wt_iff X hA hρ ⟨Y, s, n⟩).1 w τ⟩⟩
  · have fl : AllRanksTemperedAE K := (unit_moduli_pass_along_extensions ℚ K).1 i (towerFieldConclusionImplication_holds (rationalFieldConclusion_holds F.toFrame).2.1).1
    have t := eventually_all.2 fun j => fl _ (Y.f j) rfl (s.mono fun v ⟨c, hc, _⟩ => ⟨_, hc j⟩)
    have w : IsWeaklyAutomorphic α := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr K).ofI fl Y α s ((s.and t).mono fun v ⟨⟨c, hc, e⟩, h⟩ z hz => by
      rw [e, Multiset.mem_sum] at hz
      obtain ⟨j, -, hz⟩ := hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨c', h1, h2⟩ := h j
      rw [satake_uniqueness K _ v _ _ (hc j) h1] at hy
      simp [u j, h2 y hy]).frequently
    obtain ⟨e, ρ, hρ⟩ := (F.repIff K α).1 (en.2 w)
    obtain rfl : e = d := (rk hρ s).symm.trans r
    choose L h1 h2 using hl
    exact ⟨ρ, (wt_iff X hA hρ ⟨Y, s, h1⟩).2 h2, hρ⟩

end GeneralLinearForms.LanglandsGroupStatements
