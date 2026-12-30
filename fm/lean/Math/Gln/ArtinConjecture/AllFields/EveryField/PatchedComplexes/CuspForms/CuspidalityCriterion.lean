import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.PrincipalSeriesHomology
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.AlgebraicCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeModel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeGroupHomology
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.ClassicalFibre
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.IdelicWeights
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Embeddings
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
open Function
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
  (ι : PadicAlgCl p ≃+* ℂ) (j : O →ₐ[ℤ_[p]] PadicAlgCl p)

abbrev toC : O →+* ℂ := ι.toRingHom.comp j.toRingHom

theorem norm_le (x : O) : ‖j x‖ ≤ 1 := by
  let V := (Valued.v (R := PadicAlgCl p)).integer
  let _ : Algebra ℤ_[p] V := ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict V fun a =>
    show ‖algebraMap ℤ_[p] (PadicAlgCl p) a‖ ≤ 1 from (PadicAlgCl.norm_extends p a.1).trans_le a.2).toAlgebra
  have : IsScalarTower ℤ_[p] V (PadicAlgCl p) := .of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers _).mem_of_integral (((IsIntegral.of_finite ℤ_[p] x).map j).tower_top (A := V))

theorem norm_unit (u : Oˣ) : ‖j u‖ = 1 := by
  have : ‖j u‖ * ‖j u⁻¹.1‖ = 1 := by rw [← norm_mul, ← map_mul, u.mul_inv, map_one, norm_one]
  nlinarith [norm_le j u, norm_le j u⁻¹.1, norm_nonneg (j u)]

theorem sum_le {f : ℕ → ℕ} {b} (h : ∀ s, ∑ k ∈ s, f k ≤ b) (s : Finset ℤ) : ∑ k ∈ s, (if 0 ≤ k then f k.toNat else 0) ≤ b := by
  rw [← Finset.sum_filter, ← Finset.sum_image (f := f) (g := Int.toNat) fun a ha b hb e => by simp at ha hb; omega]
  exact h _

variable {j} (inj : Injective j)

section
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] [NumberField.IsTotallyComplex K] {X : Side p K} {S V : Finset (Pl K)} {δ : Fin N → (Af K)ˣ →* Oˣ} {m : Pl K → Fin N → ℤ} {Q : Pl K → O[X]}

theorem card_complexPlaces : Fintype.card (AutomorphicRepresentationsGL.CP K) = deg K := Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyComplex.isComplex)

include inj

theorem IsLow.exists_isModel_smooth (low : IsLow X δ m S) : ∃ (D : HidaTheory.Dat p N O ℂ (S : Set (Pl K))) (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq K N) W)
    (pl : (K →+* ℂ) → Pl K), D.For X δ ∧ IsModel X S (smooth X δ m (toC ι j)) ρ (toC ι j) D.ps ∧ ∀ V, S ⊆ V → Ok S V (smooth X δ m (toC ι j)) ρ fun τ i => -m (pl τ) i := by
  obtain ⟨W, _, _, σ, y, pl, a, w⟩ := exists_algRep X ι low.mono
  obtain ⟨D, h, md⟩ := a.exists_dat (e := toC ι j) (ι.injective.comp inj) (fun a => congrArg ι (j.commutes a)) low
  refine ⟨D, W, _, _, _, pl, h, md, fun V le => ⟨w, ?_, le, fun v hv i => ?_⟩⟩
  · obtain ⟨v, hv, -⟩ := GaloisLifts.Classicality₂.ClassicalControl.exists_ext (p := p) (K := K) (Classical.arbitrary _)
    exact ⟨_, low.lev.2 hv⟩
  · filter_upwards [low.near v hv i, ((IsUltrametricDist.isOpen_sphere (0 : AdelicSymplecticBasics.Fv K v) one_ne_zero).preimage Units.continuous_val).mem_nhds (x := 1) (by simp)] with u a b
    rw [smooth_apply, a, mem_sphere_zero_iff_norm.1 b]; simp

theorem IsLow.occurs {m : Fin N → ℤ} (low : IsLow X δ (fun _ => m) S) {π : AutomorphicRepresentationsGL.Cusp K (Fin N)} (w : π.Wt fun _ i => -m i) (sat : ∀ v ∉ S, Sat (π.loc v) ((Q v).map (toC ι j)))
    (chr : ∀ v ∈ S, HasChr (π.loc v).π (smooth X δ (fun _ => m) (toC ι j) v)) :
    ∃ D : HidaTheory.Dat p N O ℂ (S : Set (Pl K)), D.For X δ ∧ ∃ k : ℕ, k ≤ deg K * N ^ 2 ∧ rank (X.sys D.ps ∅) S Q k ≠ 0 := by
  obtain ⟨D, W, _, _, ρ, pl, h, md, ok⟩ := low.exists_isModel_smooth ι inj
  obtain ⟨k, le, ne⟩ := (ok S le_rfl).occurs w sat chr
  refine ⟨D, h, k, le.trans ?_, ?_⟩
  · rw [AutomorphicCohomology.cohomologyBottomDegree, AutomorphicCohomology.lz, card_complexPlaces]
    have : N * (N - 1) / 2 + N ≤ N ^ 2 := by have := N.le_mul_self; rw [Nat.mul_sub_one, sq]; omega
    have := Nat.mul_le_mul_left (deg K) this
    rw [mul_add] at this; omega
  · rwa [md.rank_eq h (ι.injective.comp inj) le_rfl (.inr ⟨rfl, (ok S le_rfl).inner sat⟩), if_pos k.cast_nonneg]

theorem IsLow.top (low : IsLow X δ m S) (hS : ↑S = wild p K) (bal : ∃ w, ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w N fun v => heckeEigenvalue₂ v ((Q v).map (toC ι j))) :
    ∃ D : HidaTheory.Dat p N O ℂ (S : Set (Pl K)), D.For X δ ∧ ∀ V, S ⊆ V → ∀ k : ℤ, (deg K * N.choose 2 + (deg K * N - 1) + N * S.card : ℕ) ≤ k → rank (X.sys D.ps .univ) V Q k ≠ 0 →
      (∃ (π : AutomorphicRepresentationsGL.Cusp K (Fin N)) (pl : _ → Pl K), (π.Wt fun τ i => -m (pl τ) i) ∧ (∀ v ∉ V, Sat (π.loc v) ((Q v).map (toC ι j))) ∧
        ∀ v ∈ S, HasChr (π.loc v).π (smooth X δ m (toC ι j) v)) ∧
      ∀ A, A = ∅ ∨ A = .univ → ∀ s, ∑ k ∈ s, rank (X.sys D.ps A) V Q k ≤ 2 ^ (deg K * N - 1 + N * S.card) := by
  obtain ⟨D, W, _, _, ρ, pl, h, md, ok⟩ := low.exists_isModel_smooth ι inj
  refine ⟨D, h, fun V le k hk ne => ?_⟩
  rw [md.rank_eq h (ι.injective.comp inj) le (.inl rfl), if_pos (by omega)] at ne
  have ge : k.toNat ≥ AutomorphicCohomology.cohomologyBottomDegree K N + AutomorphicCohomology.lz K N + N * S.card := by rw [AutomorphicCohomology.cohomologyBottomDegree, AutomorphicCohomology.lz, card_complexPlaces, ← Nat.choose_two_right]; omega
  obtain ⟨π, w, sat, chr⟩ := (ok V le).cusp bal ⟨_, ge, ne⟩
  refine ⟨⟨π, pl, w, sat, chr⟩, fun A hA s => ?_⟩
  rw [Finset.sum_congr rfl fun k _ => md.rank_eq h (ι.injective.comp inj) le (hA.symm.imp_right (⟨·, (ok V le).inner sat⟩)) k, ← card_complexPlaces]
  exact sum_le ((ok V le).bound bal ⟨_, ge, ne⟩ ι (Set.ext_iff.1 hS) fun v hv => ⟨m v, low.mono v (hS.le hv), fun i u => ⟨_, norm_unit j (unweightedCharacter X δ m v i u), rfl⟩⟩) s
end

variable [CharZero O] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Num F) {S : F.Lev}

def _root_.ArtinAllFields.EF.Sh.Eig.IsBalancedThrough (e : Eig N S O) (c : O →+* ℂ) : Prop := ∃ w, ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight (E := 𝔫.fld) w N fun v => heckeEigenvalue₂ v ((e.hecke (RatioDeterminant.pr 𝔫 v)).map c)

variable {e : Eig N S O} {m : Pl 𝔫.fld → Fin N → ℤ} (dp : S.IsDeep) (sm : e.Small) (η : e.η = 0) {δ : Fin N → (Af 𝔫.fld)ˣ →* Oˣ} (hδ : δ = fun i => (e.δ i).comp (𝔫.toH S))
  (low : IsLow (RatioDeterminant.sd 𝔫) δ m (wild p 𝔫.fld)) (r : 𝔫.MultiplicityLowerBound e ⊥) (bal : e.IsBalancedThrough 𝔫 (toC ι j))
include inj dp sm η hδ low r bal

theorem cuspidal_of_rich_classical_balanced : (𝔫.MultiplicitySumUpperBound ⊤ e ⊥ ∧ 𝔫.MultiplicitySumUpperBound ⊥ e ⊥) ∧ ∃ (π : AutomorphicRepresentationsGL.Cusp 𝔫.fld (Fin N)) (pl : _ → Pl 𝔫.fld), (π.Wt fun τ i => -m (pl τ) i) ∧
    (∀ v ∉ wild p 𝔫.fld, Sat (π.loc v) ((e.hecke (RatioDeterminant.pr 𝔫 v)).map (toC ι j))) ∧ ∀ v ∈ wild p 𝔫.fld, HasChr (π.loc v).π (smooth (RatioDeterminant.sd 𝔫) δ m (toC ι j) v) := by
  have X := RatioDeterminant.sd 𝔫
  have : NumberField.IsTotallyComplex 𝔫.fld := by totally_complex
  obtain ⟨T, hT⟩ := low.lev.1.exists_finset_coe
  rw [← hT] at low ⊢
  obtain ⟨D, h, H⟩ := low.top ι inj hT bal
  have le {B} (le : T ⊆ B) {A : Set (Pos 𝔫.fld)} (hA : A = ∅ ∨ A = .univ) {V} (hV : ∀ v ∉ B, RatioDeterminant.pr 𝔫 v ∈ V) : ∃ c, N * T.card + c = N * S.primes.card ∧ ∀ k, 𝔫.mult (fun _ => A) V e ⊥ k ≤
      ∑ j ∈ .range (c + 1), c.choose j * rank ((RatioDeterminant.sd 𝔫).sys D.ps A) B (fun v => e.hecke (RatioDeterminant.pr 𝔫 v)) (-(k + j)) := by
    subst hδ
    exact mult_le 𝔫 dp sm η hT le h hA fun P n => ⟨RatioDeterminant.proj_unitOfPlace_eq_prime 𝔫 P ▸ hV _ n, congrArg e.hecke (RatioDeterminant.proj_unitOfPlace_eq_prime 𝔫 P)⟩
  rw [show deg 𝔫.fld = F.d from 𝔫.deg_eq] at H
  have top {B} (l : T ⊆ B) : ∃ k : ℤ, (F.d * N.choose 2 + (F.d * N - 1) + N * T.card : ℕ) ≤ k ∧ rank ((RatioDeterminant.sd 𝔫).sys D.ps .univ) B (fun v => e.hecke (RatioDeterminant.pr 𝔫 v)) k ≠ 0 := by
    obtain ⟨c, hc, l⟩ := le l (.inr rfl) (V := .univ) fun _ _ => trivial
    obtain ⟨i, hi, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Nat.choose_pos le_rfl).trans_le ((r ⊤ (.inr rfl) (codim N S)).trans (l _))).ne'
    refine ⟨_, ?_, right_ne_zero_of_mul n⟩
    rw [Finset.mem_range] at hi
    rw [top, codim, 𝔫.deg_eq]; omega
  have poor (A : Set (Pos 𝔫.fld)) (hA : A = ∅ ∨ A = .univ) : 𝔫.MultiplicitySumUpperBound (fun _ => A) e ⊥ := fun V am s => by
    obtain ⟨B, hB⟩ := (Set.Finite.preimage (f := RatioDeterminant.pr 𝔫) (LeftInverse.injective (g := (𝔫.pl · 0)) (RatioDeterminant.pl_pr_eq_self 𝔫 · 0)).injOn am).exists_finset
    have l : T ⊆ T ∪ B := Finset.subset_union_left
    obtain ⟨c, hc, le⟩ := le l hA (V := V) fun v n => by_contra fun k => n (Finset.mem_union_right _ ((hB v).2 ⟨⟨_, rfl⟩, k⟩))
    obtain ⟨k, a, b⟩ := top l
    refine (Finset.sum_le_sum fun k _ => le k).trans ?_
    rw [Finset.sum_comm, codim, ← hc, ← add_assoc, pow_add _ _ c, mul_comm, ← Nat.sum_range_choose c, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (H _ l k a b).2 A hA (s.image fun k => -(k + i))
    rw [Finset.sum_image fun _ _ _ _ e => by simpa using e] at this
    rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ this
  obtain ⟨k, a, b⟩ := top le_rfl
  exact ⟨⟨poor .univ (.inr rfl), poor ∅ (.inl rfl)⟩, (H T le_rfl k a b).1⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms
