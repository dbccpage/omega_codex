import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.AttachedForm

open NumberField Filter RamanujanSelberg Polynomial
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local ArithmeticRepresentations₂
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open FiniteCoverTheory.Statement (IsWeil polynomial)
variable {K : Type} [Field K] [NumberField K]

namespace Exponents
def box (o : ℂ → ℂ → ℂ) (a b : Multiset ℂ) : Multiset ℂ := a.bind fun z => b.map (o z)
theorem box_sum (o : ℂ → ℂ → ℂ) {s s' : ℕ} (a : Fin s → Multiset ℂ) (b : Fin s' → Multiset ℂ) : box o (∑ i, a i) (∑ k, b k) = ∑ p : Fin s × Fin s', box o (a p.1) (b p.2) := by
  have l (y) : box o (∑ i, a i) y = ∑ i, box o (a i) y := by
    induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction <;> simp_all [box]
  have r (x) : box o x (∑ k, b k) = ∑ k, box o x (b k) := by
    induction (Finset.univ : Finset (Fin s')) using Finset.cons_induction <;> simp_all [box]
  simp only [l, r, Fintype.sum_prod_type]
theorem box_map {o : ℂ → ℂ → ℂ} {g : ℂ → ℂ} (h : ∀ x y, g (x + y) = o (g x) (g y)) (a b : Multiset ℂ) : box o (a.map g) (b.map g) = (box (· + ·) a b).map g := by
  simp [box, Multiset.map_bind, Multiset.bind_map, h]
def Z (n : ℕ) : Multiset ℂ := (Multiset.range (n + 1)).map fun i : ℕ => (n : ℂ) - 2 * i
theorem Z_rule (n : ℕ) : box (· + ·) (Z 1) (Z (n + 1)) = Z (n + 2) + Z n := by
  have a : Z (n + 2) = (-(n : ℂ) - 2) ::ₘ (Z (n + 1)).map (1 + ·) := by
    rw [Z, Multiset.range_succ, Multiset.map_cons, Z, Multiset.map_map]
    congr 1
    · push_cast; ring
    · exact Multiset.map_congr rfl fun _ _ => by simp; ring
  have b : (Z (n + 1)).map (-1 + ·) = (-(n : ℂ) - 2) ::ₘ Z n := by
    rw [Z, Multiset.map_map, Multiset.range_succ, Multiset.map_cons, Z]
    congr 1
    · simp; ring
    · exact Multiset.map_congr rfl fun _ _ => by simp; ring
  have c : Z 1 = {-1, 1} := by simp [Z, Multiset.range_succ]; norm_num
  rw [c, box, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, a, b, Multiset.cons_add, Multiset.cons_add, add_comm]
theorem exp_rule (n : ℕ) : box (· + ·) (symExp 1) (symExp (n + 1)) = symExp (n + 2) + symExp n := by
  have e (n) : symExp n = (Z n).map (· / 2) := by
    rw [symExp, Z, Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ => by simp; ring
  rw [e, e, e, e, box_map (fun x y => add_div x y 2), Z_rule, Multiset.map_add]
theorem sys_rule (E : WeierstrassCurve K) (n : ℕ) (v) : box (· * ·) (symSys E 1 v) (symSys E (n + 1) v) = symSys E (n + 2) v + symSys E n v := by
  have e (n) : symSys E n v = (Z n).map fun z => Complex.exp (z * GaussianFoundations.EllipticCurves.angle E v * Complex.I) := by
    rw [symSys, Z, Multiset.map_map]; rfl
  rw [e, e, e, e, box_map (fun x y => by rw [← Complex.exp_add]; ring_nf), Z_rule, Multiset.map_add]

theorem inf_iff {Y : RealIsobaricSum K} (u : Y.Unitary) {τ l} : Y.HasIsobaricInfinitesimalCharacter τ l ↔ ∃ b : Fin Y.r → Multiset ℂ, (∀ i, HasInfinitesimalCharacter τ (Y.f i).φ (b i)) ∧ l = ∑ i, b i := by
  simp [RealIsobaricSum.HasIsobaricInfinitesimalCharacter, u _]
theorem card_inf {Y : RealIsobaricSum K} {τ l} (h : Y.HasIsobaricInfinitesimalCharacter τ l) : l.card = Y.rank := by
  obtain ⟨b, h, rfl⟩ := h
  simp [RealIsobaricSum.rank, Multiset.card_sum, Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ (h _)]
theorem exists_inf {Y : RealIsobaricSum K} {x β} (h : IsLAlgebraicWith ⟨Y.r, Y.f, x⟩ β) : ∃ L : (K →+* ℂ) → Multiset ℂ, ∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (L τ) := by
  choose _ h _ using h.2
  choose b h _ using h
  exact ⟨_, fun τ => ⟨b τ, h τ, rfl⟩⟩
theorem hasExponents_sum {ι : Type} [Fintype ι] {γ : ι → Sys K} {L : ι → (K →+* ℂ) → Multiset ℂ} (h : ∀ i, HasIsobaricInfinitesimalCharacter₂ (γ i) (L i)) : HasIsobaricInfinitesimalCharacter₂ (fun v => ∑ i, γ i v) fun τ => ∑ i, L i τ := by
  simpa using (Main.Top.exact_transfers_aux_one K).2.2.2.2.1 ι γ L 0 h
theorem hasExponents_box (P : Main.Products K) {Y Y' : RealIsobaricSum K} {γ γ'} {L L' : (K →+* ℂ) → Multiset ℂ} (h : Has Y γ) (h' : Has Y' γ') (i : ∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (L τ)) (i' : ∀ τ, Y'.HasIsobaricInfinitesimalCharacter τ (L' τ)) :
    HasIsobaricInfinitesimalCharacter₂ (fun v => box (· * ·) (γ v) (γ' v)) fun τ => box (· + ·) (L τ) (L' τ) := by
  have := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨c, hc⟩ := (h.2.mono fun v s => (LocalInverseRoots.sat_iff h.1).1 s).choice
  obtain ⟨c', hc'⟩ := (h'.2.mono fun v s => (LocalInverseRoots.sat_iff h'.1).1 s).choice
  choose l hl e using fun τ => (inf_iff h.1).1 (i τ)
  choose l' hl' e' using fun τ => (inf_iff h'.1).1 (i' τ)
  have := hasExponents_sum (γ := fun (p : Fin Y.r × Fin Y'.r) v => box (· * ·) (c v p.1) (c' v p.2)) (L := fun p τ => box (· + ·) (l τ p.1) (l' τ p.2)) fun p => by
    obtain ⟨S, -, -, s, k⟩ := P (Y.f p.1) (Y'.f p.2)
    exact ⟨S, (hc.and hc').mono fun v x => s v _ _ (x.1.1 _) (x.2.1 _), fun τ => k τ _ _ (hl τ _) (hl' τ _)⟩
  simp only [e, e', box_sum]
  exact (Main.Top.exact_transfers_aux_one K).2.1 _ _ _ this ((hc.and hc').mono fun v x => by simp only [x.1.2, x.2.2, box_sum])

theorem sys_one (E : WeierstrassCurve K) (v) : symSys E 1 v =
    {Complex.exp (-GaussianFoundations.EllipticCurves.angle E v * Complex.I), Complex.exp (GaussianFoundations.EllipticCurves.angle E v * Complex.I)} := by
  simp [symSys, Multiset.range_succ]; norm_num

theorem isWeil (E : WeierstrassCurve K) [E.IsElliptic] : IsWeil (symSys E 1) 1 := by
  have H := GaussianFoundations.Fourth.elliptic_curves K E
  refine ⟨(⊥ : IntermediateField ℚ ℂ).toSubfield, NumberField.of_module_finite ℚ (⊥ : IntermediateField ℚ ℂ), H.good.mono fun v g => ?_⟩
  obtain ⟨s, p⟩ := GaussianFoundations.SlidingFunctions.Elliptic.sum_and_product (H.hasse g).2
  let P : ℤ[X] := X ^ 2 - C (av E v) * X + C (v.asIdeal.absNorm : ℤ)
  have m : P.Monic := by unfold P; monicity!
  have e : polynomial (symSys E 1) 1 v = P.map (Int.castRingHom ℂ) := by
    have : P.map (Int.castRingHom ℂ) = X ^ 2 - C (av E v : ℂ) * X + C (v.asIdeal.absNorm : ℂ) := by simp [P]
    rw [this, s, p, polynomial, sys_one]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, pow_one, map_add, map_mul]
    ring
  have n (z) (h : aeval z P = 0) : ‖(z : ℂ)‖ = √(v.asIdeal.absNorm : ℝ) ^ 1 := by
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, ← e, polynomial, sys_one] at h
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, eval_mul, eval_sub, eval_X, eval_C,
      mul_eq_zero, sub_eq_zero] at h
    rcases h with rfl | rfl <;> simp [Complex.norm_exp, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨fun i => by rw [e, coeff_map]; exact intCast_mem _ _, fun z hz => ?_⟩
  have r : aeval z P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, ← e]; exact isRoot_of_mem_roots hz
  refine ⟨⟨P, m, r⟩, fun z' h' => n z' ?_⟩
  rw [← aeval_map_algebraMap ℚ] at r ⊢
  exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z r) (mem_aroots.1 h').2
end Exponents
open Exponents

theorem s_exponents (t : AdelicTransferComparison.Transfers) {ℓ : ℕ} [Fact ℓ.Prime] {E : WeierstrassCurve K} {r : LAdicRep K ℓ 2} {s} (p : Powers E r s)
    (F : ∀ n : ℕ, IsFormOf n (symSys E n)) : St_exponents E := by
  intro _
  have := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  have uq := (Main.Top.exact_transfers_aux_one K).1
  have P := ((MainTheorems₃.analytic t).ramanujan K).1.2.2.1
  choose Y _ _ _ has alg _ using F
  choose L inf using fun n => exists_inf (alg n)
  have hl (n) : HasIsobaricInfinitesimalCharacter₂ (symSys E n) (L n) := ⟨Y n, (has n).2, inf n⟩
  have card (n τ) : (L n τ).card = n + 1 := by
    obtain ⟨v, s⟩ := (has n).2.exists
    rw [card_inf (inf n τ), ← card_sat s]; simp [symSys]
  have rule (n τ) : box (· + ·) (L 1 τ) (L (n + 1) τ) = L (n + 2) τ + L n τ := by
    have := hasExponents_sum (γ := ![symSys E (n + 2), symSys E n]) (L := ![L (n + 2), L n]) (Fin.forall_fin_two.2 ⟨hl _, hl _⟩)
    simpa using congrFun (uq _ _ _ _ (hasExponents_box P (has 1) (has (n + 1)) (inf _) (inf _)) this (.of_forall fun v => by simp [sys_rule])) τ
  have zero (τ) : L 0 τ = {0} := by
    have := congrFun (uq _ _ _ _ (hasExponents_box P (has 0) (has 0) (inf _) (inf _)) (hl 0) (.of_forall fun v => by simp [symSys, box])) τ
    obtain ⟨z, e⟩ := Multiset.card_eq_one.1 (card 0 τ)
    simpa [e, box] using this
  have one (τ) : L 1 τ = symExp 1 := by
    obtain ⟨Y', -, -, s', w⟩ := ((weak t K).onePrime (symSys E 1) 2 1 ℓ).2 ⟨isWeil E, s_adic K ℓ 2 1 _ (isWeil E) fun j => ⟨s 1,
      (p.pure 1 j).2.congr (.of_forall fun v => by simp [weighted, scale])⟩⟩
    choose l i w using w
    obtain rfl := uq _ _ _ _ (hl 1) ⟨Y', s', i⟩ .rfl
    have m : (0 : ℂ) ∈ box (· + ·) (L 1 τ) (L 1 τ) := by rw [rule 0, zero]; simp
    obtain ⟨x, y, e⟩ := Multiset.card_eq_two.1 (card 1 τ)
    obtain ⟨a, ha, rfl⟩ := w τ x (by simp [e])
    obtain ⟨b, hb, rfl⟩ := w τ y (by simp [e])
    rw [e] at m ⊢
    have c : symExp 1 = {-(1 / 2), 1 / 2} := by simp [symExp, Multiset.range_succ]; norm_num
    rw [c]
    interval_cases a <;> interval_cases b
    · norm_num [box] at m
    · norm_num
    · rw [Multiset.pair_comm]; norm_num
    · norm_num [box] at m
  have all (τ n) : L n τ = symExp n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [zero, symExp]
    | one => exact one τ
    | more n a b =>
      have := rule n τ
      rw [one, a, b, exp_rule] at this
      exact (add_right_cancel this).symm
  exact fun n => (funext fun τ => all τ n : L n = fun _ => symExp n) ▸ hl n

end GeneralLinearForms.Reciprocity.Curve
