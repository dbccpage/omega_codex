import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.CentreDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.RiemannRochLargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
open PolarDivisorDegree

theorem polarFunctionsGivenPoints_holds (h0 : L0) (h1 : M1) (h2 : M2) (hAx : AxLemma₄) : PolarFunctionsGivenPoints := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X Q hQ hfin hMP hCT p hp
  have : IsAlgClosed Ω := b.ok.1.1
  have hF : IsFunField Ω F := M.ff.1
  obtain ⟨⟨g, hg⟩, hu, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  have hgC : g ≤ (PivotSet X)ᶜ.ncard := hCT g (fun D hD => riemannRoch_of_two_genus_sub_one_le_deg PadicSections.K.riemann_roch_any_char hF g hg D hD)
  let Γs := hfin.toFinset
  let n : ℕ := max (Γs.sup fun q => q.2 + 1) (p.2 + 1)
  have hn1 : (Γs.sup fun q => q.2 + 1) ≤ n := le_max_left _ _
  have hn2 : p.2 + 1 ≤ n := le_max_right _ _
  have hnΓ : ∀ q ∉ PivotSet X, q.2 < n := fun q hq => by
    have hq' : q ∈ Γs := hfin.mem_toFinset.2 hq
    have := Finset.le_sup (f := fun q : PolarIndex r => q.2 + 1) hq'
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (this.trans hn1)
  have hnp : p.2 < n := by omega
  let T : Finset (PolarIndex r) := Finset.univ ×ˢ Finset.range n
  let S : Finset (PolarIndex r) := T.filter (· ∈ PivotSet X)
  have hT : T.card = (r + 1) * n := by simp [T, Finset.card_product]
  have hTΓ : T.filter (· ∉ PivotSet X) = Γs := by
    ext q
    simp only [Finset.mem_filter, T, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, Γs,
      Set.Finite.mem_toFinset, Set.mem_compl_iff]
    exact ⟨fun h => h.2, fun h => ⟨hnΓ q h, h⟩⟩
  have hcard : S.card + Γs.card = (r + 1) * n := by
    rw [← hTΓ, ← hT]; exact Finset.card_filter_add_card_filter_not _
  have hΓn : (PivotSet X)ᶜ.ncard = Γs.card := Set.ncard_eq_toFinset_card _ hfin
  have hmemS : ∀ q ∈ PivotSet X, q.2 < n → q ∈ S := fun q hq hqn =>
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hqn⟩, hq⟩
  let W := LSp (CentreDivisorMultiple Q n)
  have hfd : FiniteDimensional Ω W := (hg.1 (CentreDivisorMultiple Q n)).1
  have hge : (CentreDivisorMultiple Q n).deg + 1 - (g : ℤ) ≤ (Module.finrank Ω W : ℤ) := (hg.1 (CentreDivisorMultiple Q n)).2
  rw [deg_Dn hdeg1] at hge
  have hspec : ∀ (a : F) j i, b.j (Function.invFun b.j (X.e a j i)) = X.e a j i := fun a j i => by
    obtain ⟨k', hk'⟩ := echelonSpanning_alg X a
    obtain ⟨c, hc, -⟩ := hk' j i
    exact Function.invFun_eq ⟨c, hc⟩
  let cf : Fin (r + 1) × ℤ → F →ₗ[Ω] Ω := fun ji =>
    { toFun := fun a => Function.invFun b.j (X.e a ji.1 ji.2)
      map_add' := fun a a' => b.j.injective (by rw [map_add, hspec, hspec, hspec, echelonSpanning_add h0]; rfl)
      map_smul' := fun c a => b.j.injective (by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hspec, hspec, Algebra.smul_def, echelonSpanning_smul h0]) }
  let idx : Option S → Fin (r + 1) × ℤ := fun o => o.elim (0, 0) (fun q => (q.1.1, -((q.1.2 : ℤ) + 1)))
  let ψ : W →ₗ[Ω] (Option S → Ω) := (LinearMap.pi fun o => cf (idx o)) ∘ₗ W.subtype
  have hψ : ∀ x o, ψ x o = Function.invFun b.j (X.e x.1 (idx o).1 (idx o).2) := fun x o => rfl
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxL : InL (CentreDivisorMultiple Q n) x.1 := mem_riemannRochSpace_iff_inL₃.1 x.2
    have hz : ∀ o, X.e x.1 (idx o).1 (idx o).2 = 0 := fun o => by
      have h1 : Function.invFun b.j (X.e x.1 (idx o).1 (idx o).2) = 0 := (hψ x o).symm.trans (congrFun hx o)
      rw [← hspec, h1, map_zero]
    have h00 : X.e x.1 0 0 = 0 := hz none
    have hpo : ∀ q ∈ PivotSet X, ‖po (X.e x.1) q‖ ≤ 0 := fun q hq => by
      unfold po
      by_cases hqn : q.2 < n
      · have := hz (some ⟨q, hmemS q hq hqn⟩)
        simp only [idx, Option.elim_some] at this
        rw [this, norm_zero]
      · rw [expansion_coeff_eq_zero_of_mem_riemannRochSpace h0 h2 X Q hQ hu n hxL q.1 _ (by omega), norm_zero]
    have hall := hMP x.1 (isRegularOffDiscs_of_mem_riemannRochSpace X Q hQ hu n hxL) h00 0 le_rfl hpo
    exact Subtype.ext (e_eq_zero h0 X fun j i => norm_le_zero_iff.1 (hall j i))
  have hrk : Module.finrank Ω (Option S → Ω) = S.card + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_coe]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hrk] at hle
  have heq : Module.finrank Ω W = Module.finrank Ω (Option S → Ω) := by
    rw [hrk]
    refine Nat.le_antisymm hle ?_
    have hc' : ((S.card : ℤ) + Γs.card = ((r : ℤ) + 1) * n) := by exact_mod_cast hcard
    have hg' : (g : ℤ) ≤ Γs.card := by rw [← hΓn]; exact_mod_cast hgC
    have : ((S.card : ℤ) + 1 ≤ Module.finrank Ω W) := by linarith
    exact_mod_cast this
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj
  have hpS : p ∈ S := hmemS p hp hnp
  obtain ⟨x, hx⟩ := hsurj (fun o => if o = some ⟨p, hpS⟩ then 1 else 0)
  have hxL : InL (CentreDivisorMultiple Q n) x.1 := mem_riemannRochSpace_iff_inL₃.1 x.2
  have hA := isRegularOffDiscs_of_mem_riemannRochSpace X Q hQ hu n hxL
  have hfp := expansion_coeff_eq_zero_of_mem_riemannRochSpace h0 h2 X Q hQ hu n hxL
  have hval : ∀ o, X.e x.1 (idx o).1 (idx o).2 = b.j (if o = some ⟨p, hpS⟩ then 1 else 0) := fun o => by
    have h1 : Function.invFun b.j (X.e x.1 (idx o).1 (idx o).2) = (if o = some ⟨p, hpS⟩ then 1 else 0) :=
      (hψ x o).symm.trans (congrFun hx o)
    rw [← h1, hspec]
  have h00 : X.e x.1 0 0 = 0 := by
    have := hval none
    simpa [idx] using this
  have hpo : ∀ q ∈ PivotSet X, po (X.e x.1) q = if q = p then 1 else 0 := fun q hq => by
    unfold po
    by_cases hqn : q.2 < n
    · have := hval (some ⟨q, hmemS q hq hqn⟩)
      simp only [idx, Option.elim_some, Option.some.injEq, Subtype.mk.injEq] at this
      rw [this]; split_ifs <;> simp
    · have hqp : q ≠ p := fun h => hqn (h ▸ hnp)
      rw [if_neg hqp, hfp q.1 _ (by omega)]
  have hnorm : ∀ j i, ‖X.e x.1 j i‖ ≤ 1 := hMP x.1 hA h00 1 zero_le_one (fun q hq => by
    rw [hpo q hq]; split_ifs <;> simp)
  have hfix : ∀ j i, ∀ σ, IsIsometryFixingField k σ → σ (X.e x.1 j i) = X.e x.1 j i := by
    intro j i σ hσ
    have hAy := isRegularOffDiscs_sub X (A_gal h1 h2 X hσ hA) hA
    have he : ∀ j i, X.e ((τ σ).σ x.1 - x.1) j i = σ (X.e x.1 j i) - X.e x.1 j i := fun j i => by
      rw [echelonSpanning_sub h0 X, Pi.sub_apply, Pi.sub_apply, ((X.xp.2 x.1).2.1 σ hσ j i)]
    have hy00 : X.e ((τ σ).σ x.1 - x.1) 0 0 = 0 := by rw [he, h00, map_zero, sub_zero]
    have hall := hMP _ hAy hy00 0 le_rfl (fun q hq => by
      have e2 : po (X.e ((τ σ).σ x.1 - x.1)) q = σ (po (X.e x.1) q) - po (X.e x.1) q := by
        unfold po; exact he _ _
      rw [e2, hpo q hq]; split_ifs <;> simp)
    have h3 := norm_le_zero_iff.1 (hall j i)
    rw [he] at h3
    exact sub_eq_zero.1 h3
  refine ⟨x.1, hA, ⟨n, hfp⟩, fun j i => mem_Ob_of_fixed hAx (hnorm j i) (fun σ hσ => hfix j i σ hσ), hnorm, ?_, ?_⟩
  · rw [hpo p hp, if_pos rfl]
  · intro p' hp' hlt
    rw [hpo p' hp', if_neg (fun h => by subst h; exact lt_irrefl _ hlt)]

end PadicSections.G.LocalCurveModels
