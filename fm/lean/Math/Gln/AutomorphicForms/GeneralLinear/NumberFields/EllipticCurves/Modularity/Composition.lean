import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.InfinitesimalCharacters

open NumberField Filter RamanujanSelberg
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local ArithmeticRepresentations₂ Exponents
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

variable (K ℓ) in
structure Leaves : Prop where
  module (E : WeierstrassCurve K) : St_module ℓ E
  powers (E : WeierstrassCurve K) : St_powers ℓ E
  simple (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) (E : WeierstrassCurve K) : St_simple C j E
  field (E : WeierstrassCurve K) : St_field ℓ E
  strong (E : WeierstrassCurve K) : St_strong ℓ E

theorem Leaves.exists (h : Leaves K ℓ) (E : WeierstrassCurve K) [e : E.IsElliptic] : ∃ (r : LAdicRep K ℓ 2) (s : ∀ n, LAdicRep K ℓ (n + 1)), IsTateModule E r ∧ Powers E r s ∧
    ∀ n μ d, GaussianFoundations.EllipticCurves.HasType E μ d → HasPole (symSys E n) (if d ∣ n then 1 else 0) ∧ (Irreducible (s n) ↔ Simple d n) := by
  obtain ⟨r, m, tr⟩ := h.module E e
  obtain ⟨s, p⟩ := h.powers E e r tr
  obtain ⟨C⟩ := Chart.nonempty K
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  exact ⟨r, s, m, p, fun n => (h.simple C j E r s p n).2⟩

variable (L : ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Leaves K ℓ)
include L

theorem galois_of (R : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Restricts ℚ ℓ) : Galois := by
  intro K _ _ ℓ _
  refine ⟨fun n => ?_, fun E _ => ?_⟩
  · obtain ⟨e, two⟩ := GaussianFoundations.Fourth.first_example.curve
    obtain ⟨r, s, -, p, -⟩ := (L ℚ ℓ).exists _ (e := e)
    let ψ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K := (IsAlgClosure.equivOfAlgebraic ℚ K _ _).symm
    obtain ⟨t, x, i⟩ := (L ℚ ℓ).strong _ r s p ((GaussianFoundations.Fourth.elliptic_curves ℚ _).generic two) K ψ n
    exact ⟨t, i, (R ℓ K ψ _ _ t x).2 (p.arithmetic n)⟩
  · obtain ⟨r, s, m, p, h⟩ := (L K ℓ).exists E
    exact ⟨r, m, p.traces, p.one ▸ p.arithmetic 1, (L K ℓ).field E r s p, fun n => ⟨s n, p.isSym n, p.arithmetic n, p.pure n, fun μ d x => (h n μ d x).2⟩⟩

theorem modular_of (t : AdelicTransferComparison.Transfers) (G : Galois) (F : FormSide) (P : St_pole K) : Modular K := by
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv 2
  have uq := (Main.Top.exact_transfers_aux_one K).1
  have key (E : WeierstrassCurve K) [e : E.IsElliptic] {r : LAdicRep K 2 2} {s} (p : Powers E r s) (n : ℕ) : ∃ Y : RealIsobaricSum K, Has Y (symSys E n) ∧ Y.rank = n + 1 ∧
      (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (symExp n)) ∧ (Irreducible (s n) ↔ Y.r = 1) ∧ ∀ m, HasPole (symSys E n) m → Whole (symSys E n) (∑ _τ : K →+* ℂ, symExp n) (Multiset.replicate m 0) := by
    have f (n : ℕ) := ((F K).2 2 j _ (s n)).1 _ _ (p.arithmetic n) (p.pure n j)
    have x := s_exponents t p f e n
    obtain ⟨Y, c, l, m, has, alg, -, -, -, hl, po, W, -, u⟩ := f n
    obtain ⟨u, -, u⟩ := u 2 j
    obtain ⟨rk, ir, -⟩ := u _ _ (p.pure n j)
    obtain ⟨M, i⟩ := exists_inf alg
    obtain rfl := uq _ _ _ _ ⟨Y, has.2, i⟩ x .rfl
    refine ⟨Y, has, rk.symm, i, ir, fun m' po' => ?_⟩
    obtain rfl := P.uniq _ _ _ po po'
    simpa only [← Finset.sum_apply, uq _ _ _ _ hl x .rfl] using W
  refine ⟨fun E _ n => ?_, fun E _ h => ?_, fun n => ?_⟩
  · obtain ⟨r, s, -, p, h⟩ := (L K 2).exists E
    obtain ⟨Y, has, rk, i, ir, W⟩ := key E p n
    refine ⟨Y, has, rk, i, fun μ d x => ⟨ir.symm.trans (h n μ d x).2, ?_⟩⟩
    convert W _ (h n μ d x).1
    split_ifs <;> rfl
  · obtain ⟨r, s, -, p, k⟩ := (L K 2).exists E
    have H := GaussianFoundations.Fourth.elliptic_curves K E
    have irr : Irreducible (s 1) := h.elim (fun h => (k 1 _ _ (H.generic h)).2.2 fun m a _ d => by omega) fun h => p.one ▸ ((L K 2).field E r s p).resolve_right h
    obtain ⟨⟨_, f, x⟩, has, rk, i, ir, -⟩ := key E p 1
    obtain rfl := ir.1 irr
    refine ⟨f 0, by simpa [RealIsobaricSum.rank] using rk, fun τ => ?_, (has.2.and H.good).mono fun v ⟨s, g⟩ => ?_⟩
    · obtain ⟨b, h, e⟩ := (inf_iff has.1).1 (i τ)
      convert h 0
      rw [← Fin.sum_univ_one b, ← e, Multiset.pair_comm]
      simp [symExp, Multiset.range_succ]; norm_num
    · obtain ⟨b, h, e⟩ := (LocalInverseRoots.sat_iff has.1).1 s
      refine ⟨b 0, h 0, ?_⟩
      rw [← Fin.sum_univ_one b, ← e, sys_one, (GaussianFoundations.SlidingFunctions.Elliptic.sum_and_product (H.hasse g).2).1]
      exact ⟨by simp [← Complex.exp_add], by simp [q]; ring⟩
  · obtain ⟨s, i, a⟩ := (G K 2).1 n
    obtain ⟨Y, β, l, rk, m⟩ := (steps t K j).onto s a
    exact ⟨⟨(Y, β), l, rk, ((steps t K j).irreducible t s Y β l m).1 i⟩⟩

end GeneralLinearForms.Reciprocity.Curve
