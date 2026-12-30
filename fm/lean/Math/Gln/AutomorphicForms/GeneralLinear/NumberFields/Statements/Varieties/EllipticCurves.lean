import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.EllipticCurvesStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.Reciprocity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Transfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local ArithmeticRepresentations₂ Exponents
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
variable {K : Type} [Field K] [NumberField K]

theorem exponents_at (P : Main.Products K) (W : Weak K) {ℓ : ℕ} [Fact ℓ.Prime] {E : WeierstrassCurve K} [E.IsElliptic] {r : LAdicRep K ℓ 2} {s} (p : Powers E r s)
    (Y : ℕ → RealIsobaricSum K) (L : ℕ → (K →+* ℂ) → Multiset ℂ) (has : ∀ n, Has (Y n) (symSys E n)) (inf : ∀ n τ, (Y n).HasIsobaricInfinitesimalCharacter τ (L n τ)) (τ n) : L n τ = symExp n := by
  have := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  have uq := (Main.Top.exact_transfers_aux_one K).1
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
    obtain ⟨Y', -, -, s', w⟩ := (W.onePrime (symSys E 1) 2 1 ℓ).2 ⟨isWeil E, s_adic K ℓ 2 1 _ (isWeil E) fun j => ⟨s 1,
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
  induction n using Nat.twoStepInduction with
  | zero => simp [zero, symExp]
  | one => exact one τ
  | more n a b =>
    have := rule n τ
    rw [one, a, b, exp_rule] at this
    exact (add_right_cancel this).symm
end GeneralLinearForms.Reciprocity.Curve

namespace GeneralLinearForms.MainStatements₂.Elliptic
open GeneralLinearForms.Reciprocity.Curve (leaves Powers)
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K} [E.IsElliptic]

theorem hasType_of_ellipticCurves_hasType {μ d} (h : GaussianFoundations.EllipticCurves.HasType E μ d) : HasType E μ d := by
  obtain ⟨r, s, -, -, x⟩ := (leaves K 2).exists E
  exact ⟨h.1.1, h.1.2, fun n => (x n μ d h).1⟩

theorem unique {μ μ' d d'} (h : HasType E μ d) (h' : HasType E μ' d') : d = d' := by
  have e (n) : d ∣ n ↔ d' ∣ n := by
    have := (GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂.s_pole K).uniq _ _ _ (h.poles n) (h'.poles n)
    split_ifs at this <;> simp_all
  exact Nat.dvd_antisymm ((e _).2 dvd_rfl) ((e _).1 dvd_rfl)

theorem exists_ellipticCurves_hasType {μ d} (h : HasType E μ d) : ∃ μ', GaussianFoundations.EllipticCurves.HasType E μ' d ∧ (d = 0 → μ' = GaussianFoundations.EllipticCurves.semicircle) := by
  obtain ⟨-, -, -, -, -, -, x | x | x, -⟩ := GaussianFoundations.Fourth.elliptic_curves K E
  all_goals obtain rfl := unique h (hasType_of_ellipticCurves_hasType x); exact ⟨_, x, by simp⟩

theorem free [Footing] : Free := by
  refine ⟨fun K _ _ E _ => ?_, fun K _ _ E _ ℓ _ => ?_, fun K _ _ ℓ _ => (GeneralLinearForms.Reciprocity.Curve.galois K ℓ).1, GaussianFoundations.Fourth.first_example.curve⟩
  · obtain ⟨a, b, c, d, e, ⟨L, f, g, h, -⟩, i, j⟩ := GaussianFoundations.Fourth.elliptic_curves K E
    obtain ⟨r, s, -, p, -⟩ := (leaves K 2).exists E
    refine ⟨a, fun _ => b, fun v W m => ?_, fun _ => d, fun _ => e, p.ordinary, ⟨L, f, g, h⟩, i.imp hasType_of_ellipticCurves_hasType (.imp hasType_of_ellipticCurves_hasType hasType_of_ellipticCurves_hasType), fun h => hasType_of_ellipticCurves_hasType (j h), ?_⟩
    · have := c m
      have n : Nat.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := rfl
      rw [Classical2.ap, n]
      exact eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 this)
    · convert Fields2.aut ((Footing.two K).curve E).1 using 1
      funext v
      refine (GeneralLinearForms.Reciprocity.Curve.Exponents.sys_one E v).trans ?_
      rw [Multiset.pair_comm, neg_mul]; rfl
  · obtain ⟨r, s, ⟨e, ρ, m⟩, p, h⟩ := (leaves K ℓ).exists E
    refine ⟨r, s, ⟨(AddSubgroup.subtype _).comp e.toAddMonoidHom, ρ, Subtype.val_injective.comp e.injective, Set.ext fun P => ⟨?_, fun h => ⟨e.symm ⟨P, h⟩, by simp⟩⟩, m⟩,
      fun n σ i k => congrFun (congrFun (p.isSym n σ) i) k, p.traces, p.det, ⟨p.one ▸ p.arithmetic 1, p.arithmetic⟩, p.pure, (leaves K ℓ).field E r s p,
      fun μ d n x => ?_, fun μ F _ _ _ ψ n x => ?_⟩
    · rintro ⟨x, rfl⟩
      exact (e x).2
    · obtain ⟨μ', y, -⟩ := exists_ellipticCurves_hasType x
      exact (h n μ' d y).2
    · obtain ⟨μ', y, z⟩ := exists_ellipticCurves_hasType x
      exact (leaves K ℓ).strong E r s p (z rfl ▸ y) F ψ n

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := by
  have k := GoodField₂.formProperties_of_good g
  obtain ⟨G, M⟩ := Footing.fields.1.2.2.2.2 K g
  obtain ⟨j⟩ := (M.reciprocity.2 2).1
  have key (E : WeierstrassCurve K) [E.IsElliptic] {r : Recip.Adic K 2 2} {s} (p : Powers E r s) (n : ℕ) : ∃ P : Isobaric K, Recip.IsFormOf n (symSys E n) P ∧
      P.rank = n + 1 ∧ (∀ τ, P.exponents τ = symExp n) ∧ (Simple (fun σ => (s n σ).val) ↔ P.card = 1) := by
    choose P h using fun n : ℕ => (Recip.form g j _ (s n) n (symSys E n) (p.arithmetic n) (p.pure n j)).exists
    obtain ⟨u, -, u⟩ := (h n).constituents 2 j
    obtain ⟨-, rk, ir, -⟩ := u _ _ (p.pure n j)
    refine ⟨P n, h n, rk.symm, fun τ => ?_, ir⟩
    exact GeneralLinearForms.Reciprocity.Curve.exponents_at G.ramanujan.1.2.2.1 M.reciprocity.1 p (fun n => (P n).toIsobaricSumUnshifted) (fun n => (P n).exponents)
      (fun n => ⟨(k.sum.has _).1.1, ((k.sum.has _).1.2.and (h n).roots).mono fun v x => (show (P n).toIsobaricSumUnshifted.HasIsobaricSatakeParameters v (symSys E n v) from x.2 ▸ x.1)⟩)
      (fun n τ => (Recip.inf k _ τ _).2 rfl) τ n
  refine ⟨fun E _ n => ?_, fun E _ h => ?_, fun n => ?_⟩
  · obtain ⟨r, s, -, p, h⟩ := (leaves K 2).exists E
    obtain ⟨P, f, rk, i, ir⟩ := key E p n
    refine ⟨P, f, rk, i, fun μ d x => ?_⟩
    obtain ⟨μ', y, -⟩ := exists_ellipticCurves_hasType x
    refine ⟨ir.symm.trans (h n μ' d y).2, ?_⟩
    have c := f.completion P le_rfl
    rw [(GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂.s_pole K).uniq _ _ _ f.pole (x.poles n)] at c
    split_ifs at c ⊢ <;> exact c
  · obtain ⟨r, s, -, p, x⟩ := (leaves K 2).exists E
    have H := GaussianFoundations.Fourth.elliptic_curves K E
    have irr : GeneralLinearForms.Reciprocity.Irreducible (s 1) :=
      h.elim (fun h => (x 1 _ _ (H.generic h)).2.2 fun m a _ d => by omega) fun h => p.one ▸ ((leaves K 2).field E r s p).resolve_right h
    obtain ⟨P, f, rk, i, ir⟩ := key E p 1
    obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (ir.1 irr)
    refine ⟨π, by simpa [Isobaric.rank] using rk, fun τ => ?_, ?_⟩
    · refine (Multiset.singleton_bind ..).symm.trans ((i τ).trans ?_)
      rw [Multiset.pair_comm]
      simp [symExp, Multiset.range_succ]; norm_num
    · filter_upwards [f.roots, H.good, (k.level.invariants π).unramified] with v e o u
      refine ⟨_, ⟨by simpa [Isobaric.conductor] using u.1, e.trans (GeneralLinearForms.Reciprocity.Curve.Exponents.sys_one E v)⟩, by simp [← Complex.exp_add], ?_⟩
      have t : ((GaussianFoundations.EllipticCurves.trace E v : ℝ) : ℂ) = _ := congrArg Complex.ofReal (H.hasse o).2
      refine Eq.trans ?_ t.symm
      simp [q, Complex.cos]; ring
  · obtain ⟨s, i, a⟩ := free.dimensions K 2 n
    have R := ((goodOf.fields K g).reciprocity 2).2 j
    obtain ⟨P, ⟨l, m⟩, -⟩ := R.toAutomorphic _ s a
    obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 ((R.irreducible _ s P l m).1 i)
    exact ⟨y, l, by simpa [Recip.rank] using Recip.dimension k _ s _ m⟩

end GeneralLinearForms.MainStatements₂.Elliptic
