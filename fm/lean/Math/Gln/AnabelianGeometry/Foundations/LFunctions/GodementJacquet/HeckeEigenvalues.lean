import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.ProductOverPlaces
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.IwahoriCharacter
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.Lemmas
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.BiinvariantSets
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.CharacterTwist
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
structure HeckeEigenvalueFrame (gen : ℤ) (K0 : B.HDiv ka K) (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (pi : P ka K → Kˣ) : Prop where
  kf : CuspFormHypothesesConjunction
  kl : LocalAlgebraFacts
  fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ
  hp : ∀ V, B.IsUnif V (pi V : K)
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}

theorem unif_eq {V : P ka K} {t t' : K} (h : B.IsUnif V t) (h' : B.IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)
theorem ad_inv {g : Fam ka K k} (h : IsAdelicFamily g) : IsAdelicFamily g⁻¹ := by simpa [IsAdelicFamily] using h
theorem ad_mul_iff {g h : Fam ka K k} (hh : IsAdelicFamily h) : IsAdelicFamily (g * h) ↔ IsAdelicFamily g :=
  ⟨fun a => by simpa using adelic_mul a (ad_inv hh), fun a => adelic_mul a hh⟩
theorem ad_mul_iff' {g h : Fam ka K k} (hh : IsAdelicFamily g) : IsAdelicFamily (g * h) ↔ IsAdelicFamily h :=
  ⟨fun a => by simpa using adelic_mul (ad_inv hh) a, fun a => adelic_mul hh a⟩
theorem ad_of (T : Finset (P ka K)) {g : Fam ka K k} (h : ∀ V ∉ T, g V ∈ Kx k V) : IsAdelicFamily g :=
  T.finite_toSet.subset fun V hV => by_contra fun a => hV (h V a)
theorem ad_single (V : P ka K) (c : GL (Fin k) K) : IsAdelicFamily (Pi.mulSingle V c : Fam ka K k) :=
  ad_of {V} fun W hW => by rw [Pi.mulSingle_eq_of_ne (by simpa using hW)]; exact one_mem _
theorem degree_mul_of_mem_Kx (g : Fam ka K k) {h : Fam ka K k} (hh : ∀ V, h V ∈ Kx k V) : dg (g * h) = dg g := by simp only [dg, isDeg_mul_of_mem_Kx g hh]
theorem valuation_zpow_injective₃ {O : ValuationSubring K} {π : Kˣ} (h : O.valuation π < 1) {a b : ℤ} (e : O.valuation π ^ a = O.valuation π ^ b) : a = b :=
  zpow_right_injective₀ (by simp [zero_lt_iff]) h.ne e
theorem len_zero {O : ValuationSubring K} {π : Kˣ} {c : GL (Fin k) K} : Lo.Len O π c 0 ↔ c ∈ Lo.IntegralGeneralLinearSubgroup O k := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨(mem_Kg_iff_integral_and_inv_integral.1 h).1, by simpa using valuation_det_eq_one_of_mem_Kg h⟩⟩
  let M : Matrix (Fin k) (Fin k) O := of fun a b => ⟨_, h1 a b⟩
  have e : O.subtype.mapMatrix M = c.val := rfl
  have : IsUnit M.det := by
    rw [ValuationSubring.valuation_eq_one_iff]
    change O.valuation (O.subtype _) = 1
    rw [O.subtype.map_det, e, h2, pow_zero]
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det M).2 this
  exact ⟨u, Units.ext (by rw [← e, ← hu]; rfl)⟩
def ti : GL (Fin k) K ≃* GL (Fin k) K where
  toFun c := ⟨(c⁻¹).valᵀ, c.valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩
  invFun c := ⟨(c⁻¹).valᵀ, c.valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩
  left_inv _ := Units.ext rfl
  right_inv _ := Units.ext rfl
  map_mul' a b := Units.ext (by change ((a * b)⁻¹).valᵀ = (a⁻¹).valᵀ * (b⁻¹).valᵀ; rw [← transpose_mul, _root_.mul_inv_rev, Units.val_mul])
theorem transposeInverse_involutive₂ (c : GL (Fin k) K) : ti (ti c) = c := Units.ext rfl
theorem familyTransposeInverse_eq (g : Fam ka K k) (V : P ka K) : dv g V = ti (g V) := by
  have : (ti (g V)).val.det ≠ 0 := (GeneralLinearGroup.det (ti (g V))).ne_zero
  unfold dv gl
  rw [dif_pos (by exact this)]
  exact Units.ext rfl
theorem ti_mem_Kg_iff {O : ValuationSubring K} {c : GL (Fin k) K} : ti c ∈ Lo.IntegralGeneralLinearSubgroup O k ↔ c ∈ Lo.IntegralGeneralLinearSubgroup O k := by
  rw [mem_Kg_iff_integral_and_inv_integral, mem_Kg_iff_integral_and_inv_integral, and_comm]
  exact and_congr forall_comm forall_comm
theorem len_ti_iff_len_inv {O : ValuationSubring K} {π : Kˣ} {c : GL (Fin k) K} {n : ℕ} : Lo.Len O π (ti c) n ↔ Lo.Len O π c⁻¹ n :=
  and_congr forall_comm (by change O.valuation (det _ᵀ) = _ ↔ _; rw [det_transpose])
theorem len_K {V : P ka K} {π : Kˣ} (s : ℤˣ) {c h : GL (Fin k) K} {n : ℕ} (hh : h ∈ Kx k V) : Lo.Len V.1 π ((c * h) ^ (s : ℤ)) n ↔ Lo.Len V.1 π (c ^ (s : ℤ)) n := by
  have : ∀ {c h : GL (Fin k) K}, h ∈ Kx k V → Lo.Len V.1 π (c ^ (s : ℤ)) n → Lo.Len V.1 π ((c * h) ^ (s : ℤ)) n := fun hh a => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using ((HeckeRootBoundMain.biinvariant_length π n _ (by simpa using a)).2 _ hh).2
    · simpa using ((HeckeRootBoundMain.biinvariant_length π n _ (by simpa using a)).2 _ (inv_mem hh)).1
  exact ⟨fun a => by simpa using this (inv_mem hh) a, this hh⟩
theorem len_val {V : P ka K} {π : Kˣ} (s : ℤˣ) {c : GL (Fin k) K} {n : ℕ} (h : Lo.Len V.1 π (c ^ (s : ℤ)) n) :
    V.1.valuation c.val.det = V.1.valuation π ^ ((s : ℤ) * n) := by
  have := h.2
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using this
  · simp only [Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one, coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv, map_inv₀] at this
    simp [← this]
theorem inv_sum {V : P ka K} {π : Kˣ} (n : ℕ) (W : GL (Fin k) K → Om) (hW : IsRightInvariantUnder₆ (Kx k V) W) :
    ∑ᶠ (c : GL (Fin k) K ⧸ Kx k V) (_ : Lo.Len V.1 π c.out⁻¹ n), W c.out = ∑ᶠ (c : GL (Fin k) K ⧸ Kx k V) (_ : Lo.Len V.1 π c.out n), W (ti c.out) := by
  have := quot_reindex (Kx k V) ti.toEquiv (fun a b => by
      have := ti_mem_Kg_iff (O := V.1) (c := a⁻¹ * b)
      rw [map_mul, map_inv] at this; exact this)
    (fun c => ∑ᶠ (_ : Lo.Len V.1 π c⁻¹ n), W c) fun g h hh => by
      have := len_K (π := π) (-1) (c := g) (n := n) hh
      simp only [Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one] at this
      simp only [this, hW g h hh]
  rw [← this]
  refine finsum_congr fun c => ?_
  rw [← len_ti_iff_len_inv]; rfl

namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem g0 (k : ℕ) : type_of% (by have := E.kf.2.2.2.2.1 ka K Om gen K0 om ψ k E.fr; dsimp only at this; exact this) := E.kf.2.2.2.2.1 ka K Om gen K0 om ψ k E.fr
theorem loc (V : P ka K) : Nat.card (Lo.κ V.1) = Nat.card ka ^ V.deg ∧ ∃ ψ' : AddChar K Om, Lo.Fr V.1 (pi V) ψ' ∧
    ∀ x, ψ' x = ψ (om (Pi.single V (x / (pi V : K) ^ K0 V))) := (E.kf.2.2.2.2.2.1 ka K Om gen K0 om ψ 0 E.fr).1 V _ (E.hp V)
theorem deg_ne (V : P ka K) : V.deg ≠ 0 := fun h => by
  obtain ⟨a, _, b, -⟩ := E.loc V
  have := b.1
  have := Finite.one_lt_card (α := Lo.κ V.1)
  rw [a, h] at this; simp at this
theorem un (V : P ka K) : WhittakerUnfolding.IsUniformizerOfValuationSubring V.1 (pi V) := fun x => by
  rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (by simp [zero_lt_iff])]
  exact ⟨fun h => h.trans_lt (E.hp V).1, (E.hp V).2 x⟩
theorem isDeg_iff_dg_eq {g : Fam ka K k} (hg : IsAdelicFamily g) {d : ℤ} : IsDeg g d ↔ dg g = d := by
  have a := ((E.g0 k).1 g g hg hg).2.1
  have b : IsDeg g (dg g) := epsilon_spec a.exists
  exact ⟨fun h => a.unique b h, fun h => h ▸ b⟩
theorem dg_mul_of_isAdelicFamily {g h : Fam ka K k} (hg : IsAdelicFamily g) (hh : IsAdelicFamily h) : dg (g * h) = dg g + dg h := by
  have := ((E.g0 k).1 _ h (adelic_mul hg hh) hh).2.2 _ _ ((E.isDeg_iff_dg_eq (adelic_mul hg hh)).2 rfl) ((E.isDeg_iff_dg_eq hh).2 rfl)
  rw [mul_inv_cancel_right] at this
  rw [(E.isDeg_iff_dg_eq hg).1 this]; ring
theorem dg_eq_deg_of_valuation_det {g : Fam ka K k} (hg : IsAdelicFamily g) (D : B.HDiv ka K) (h : ∀ V : P ka K, V.1.valuation (g V).val.det = V.1.valuation (pi V) ^ D V) : dg g = D.deg :=
  (E.isDeg_iff_dg_eq hg).1 ⟨D, rfl, fun V t ht => by rw [h, unif_eq ht (E.hp V)]⟩
theorem dg_mulSingle_of_valuation_det {V : P ka K} {c : GL (Fin k) K} {m : ℤ} (h : V.1.valuation c.val.det = V.1.valuation (pi V) ^ m) : dg (Pi.mulSingle V c : Fam ka K k) = m * V.deg := by
  rw [E.dg_eq_deg_of_valuation_det (ad_single V c) (Finsupp.single V m), deg_single]
  intro W
  by_cases e : W = V
  · subst e; simpa using h
  · simp [e]
theorem int_len {V : P ka K} {c : GL (Fin k) K} (h : Lo.Int V.1 c) : ∃ n, Lo.Len V.1 (pi V) c n := by
  obtain ⟨-, _, b, -⟩ := E.loc V
  obtain ⟨m, hm⟩ := b.2.2.1 c.val.det (GeneralLinearGroup.det c).ne_zero
  have := HeckeRootBoundMain.int_det h
  rw [hm, zpow_le_one_iff_right_of_lt_one₀ (by simp [zero_lt_iff]) b.2.1] at this
  lift m to ℕ using this
  exact ⟨m, h, by simpa using hm⟩
theorem len_fin (s : ℤˣ) (V : P ka K) (n : ℕ) : {c : GL (Fin k) K ⧸ Kx k V | Lo.Len V.1 (pi V) (c.out ^ (s : ℤ)) n}.Finite := by
  obtain ⟨-, ψ', b, -⟩ := E.loc V
  have f : {c : GL (Fin k) K ⧸ Kx k V | Lo.Len V.1 (pi V) c.out n}.Finite := (E.kl.2.1 K V.1 (pi V) Om ψ' k b 0 n 1 fun _ _ _ => rfl).1
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using f
  · refine (f.image fun c => ((ti c.out : GL (Fin k) K) : _ ⧸ Kx k V)).subset fun c hc => ⟨(ti c.out : GL (Fin k) K), ?_, ?_⟩
    · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (ti c.out)
      have := (len_K (π := pi V) 1 (c := ti c.out) (n := n) h.2).2 (by simpa [len_ti_iff_len_inv] using hc)
      simpa [e] using this
    · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (ti c.out)
      simp only [e, map_mul, transposeInverse_involutive₂]
      rw [QuotientGroup.mk_mul_of_mem _ (show ti h.1 ∈ Kx k V from ti_mem_Kg_iff.2 h.2), QuotientGroup.out_eq']
theorem eig {sq : Om} (hs : sq ^ 2 = Nat.card ka) {N : B.HDiv ka K} {φ : Fam ka K k → Om} {V : P ka K} {A : Multiset Om} (au : IsLeftRightInvariantOfLevel ⊤ N φ) (hN : N V = 0)
    (h : EigAt sq φ V A) (s : ℤˣ) (n : ℕ) (g : Fam ka K k) (hg : IsAdelicFamily g) :
    ∑ᶠ (c : GL (Fin k) K ⧸ Kx k V) (_ : Lo.Len V.1 (pi V) (c.out ^ (s : ℤ)) n), φ (g * Pi.mulSingle V c.out) =
      sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC (A.map (· ^ (s : ℤ))) n * φ g := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa [Lo.Len, Lo.Int] using h.2 n _ (E.hp V) g hg
  by_cases h0 : ∃ g, IsAdelicFamily g ∧ φ g ≠ 0
  swap
  · push Not at h0
    simp [h0 g hg, h0 _ (adelic_mul hg (ad_single V _))]
  have tw := E.kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ka K Om gen K0 om ψ k E.fr sq N φ φ V A hs au hN h
  have a := (tw.2.2.2.2 (tw.2.1 A h0 h).2).2 n _ (E.hp V) (dv g) (by
    refine hg.subset fun W hW a => hW ?_
    rw [familyTransposeInverse_eq]; exact ti_mem_Kg_iff.2 a)
  have e1 : ∀ c, dv (dv g * Pi.mulSingle V c) = g * Pi.mulSingle V (ti c) := fun c => funext fun W => by
    by_cases e : W = V
    · subst e; simp [familyTransposeInverse_eq, transposeInverse_involutive₂]
    · simp [familyTransposeInverse_eq, transposeInverse_involutive₂, e]
  have e2 : dv (dv g) = g := by simpa using e1 1
  simp only [e1, e2] at a
  simp only [Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one]
  refine (inv_sum (V := V) n (fun c : GL (Fin k) K => φ (g * (Pi.mulSingle V c : Fam ka K k))) ?_).trans a
  · intro c u hu
    have := au.2 _ (adelic_mul hg (ad_single V c)) 1 trivial (Pi.mulSingle V u) fun W => by
      by_cases e : W = V
      · subst e; simpa [hN] using cong_zero_of_mem_Kx hu
      · simpa [e] using cong_one₂ _ _
    simp only [Pi.mulSingle_mul, ← mul_assoc]
    rw [← this]; congr 1; ext1 W; simp [cst]
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
