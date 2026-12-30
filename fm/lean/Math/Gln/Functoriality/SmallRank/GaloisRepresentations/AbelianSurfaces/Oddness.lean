import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement Topology EllipticTateModule
open scoped Matrix NumberField Pointwise NumberTheorySymbols
noncomputable section
namespace AbelianSurfaceModularity.PieceOddness
lemma inv2 {K : Type} [Field K] [CharZero K] {M : Matrix (Fin 2) (Fin 2) K} (h : M * M = 1) :
    (M.trace = 0 ∧ M.det = -1) ∨ (M.trace ^ 2 = 4 ∧ M.det = 1) := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
  simp at h00 h01 h10 h11
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  by_cases t : M 0 0 + M 1 1 = 0
  · left
    refine ⟨t, ?_⟩
    have e : M 1 1 = - M 0 0 := by linear_combination t
    rw [e]
    linear_combination -h00
  · right
    have b0 : M 0 1 = 0 := by
      have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination h01
      exact (mul_eq_zero.1 this).resolve_right t
    have c0 : M 1 0 = 0 := by
      have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination h10
      exact (mul_eq_zero.1 this).resolve_right t
    rw [b0] at h00 h11 ⊢
    have e : (M 0 0 - M 1 1) * (M 0 0 + M 1 1) = 0 := by linear_combination h00 - h11
    have e' : M 0 0 = M 1 1 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right t)
    rw [c0] at h00 h11
    rw [← e']
    constructor
    · linear_combination 4 * h00
    · linear_combination h00
lemma rt {K K' : Type} [Field K] [Field K'] [Algebra ℚ K] [Algebra ℚ K'] {b : ℚ} (hb : ¬ IsSquare b)
    {β : K} {β' : K'} (e : β ^ 2 = algebraMap ℚ K b) (e' : β' ^ 2 = algebraMap ℚ K' b) {p : ℚ[X]}
    (h : aeval β p = 0) : aeval β' p = 0 := by
  have irr : Irreducible (X ^ 2 - C b : ℚ[X]) := (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).2 fun y e => hb ⟨y, by rw [← e]; ring⟩
  have mo : (X ^ 2 - C b : ℚ[X]).Monic := monic_X_pow_sub_C b two_ne_zero
  have m : X ^ 2 - C b = minpoly ℚ β :=
    minpoly.eq_of_irreducible_of_monic irr (by simp [e]) mo
  obtain ⟨q, rfl⟩ := m ▸ minpoly.dvd ℚ β h
  simp [e']
lemma pf (b : ℤ) (n : ℕ) : n ≠ 0 → J(b | n) = -1 → ∃ p, p.Prime ∧ J(b | p) = -1 := by
  induction n using Nat.recOnMul with
  | zero => exact fun h => absurd rfl h
  | one => exact fun _ h => by simp at h
  | prime p hp => exact fun _ h => ⟨p, hp, h⟩
  | mul a c ia ic =>
    intro n0 h
    have a0 : a ≠ 0 := left_ne_zero_of_mul n0
    have c0 : c ≠ 0 := right_ne_zero_of_mul n0
    rw [jacobiSym.mul_right' b a0 c0] at h
    rcases jacobiSym.trichotomy b a with e | e | e
    · simp [e] at h
    · exact ic c0 (by simpa [e] using h)
    · exact ia a0 e
lemma jacobiSym_eq_one_of_dvd_succ {m n : ℕ} (hm : Odd m) (hn : n % 8 = 7) (d : m ∣ n + 1) : J((m : ℤ) | n) = 1 := by
  have on : Odd n := Nat.odd_iff.2 (by omega)
  have e : J((n : ℤ) | m) = J(-1 | m) := by
    refine jacobiSym.mod_left' (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ?_))
    have : (m : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast d
    simpa using this
  rw [jacobiSym.at_neg_one hm] at e
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hm) with h | h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h on, e, ZMod.χ₄_nat_one_mod_four h]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h (by omega), e, ZMod.χ₄_nat_three_mod_four h]
    simp
lemma jacobiSym_neg_eight_mul_sub_one {a : ℕ} (ha : 0 < a) : J(-(a : ℤ) | 8 * a - 1) = -1 := by
  set n := 8 * a - 1 with hn
  have h8 : n % 8 = 7 := by omega
  have on : Odd n := Nat.odd_iff.2 (by omega)
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have d : m ∣ n + 1 := ⟨8 * 2 ^ e, by rw [hn]; have : 0 < 2 ^ e * m := ha; zify [show 1 ≤ 8 * (2 ^ e * m) by omega]; ring⟩
  have t : J(2 | n) = 1 := by
    rw [jacobiSym.at_two on, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_pos (by omega)]
  have : -(((2 ^ e * m : ℕ)) : ℤ) = -1 * (2 ^ e * m) := by push_cast; ring
  rw [this, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, t, jacobiSym_eq_one_of_dvd_succ hm h8 d, jacobiSym.at_neg_one on,
    ZMod.χ₄_nat_three_mod_four (by omega)]
  simp
lemma nsq {b : ℤ} (hb : b < 0) : ∃ (p : ℕ) (_ : Fact p.Prime), ¬ ∃ y : ℚ_[p], y ^ 2 = b := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, b = -(a : ℤ) := ⟨(-b).toNat, by omega⟩
  have ha : 0 < a := by omega
  obtain ⟨p, pp, hp⟩ := pf _ _ (by omega) (jacobiSym_neg_eight_mul_sub_one ha)
  have : Fact p.Prime := ⟨pp⟩
  refine ⟨p, inferInstance, ?_⟩
  rintro ⟨y, hy⟩
  have n1 : ‖y‖ ≤ 1 := by
    have : ‖y‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hy, show ((-(a : ℤ) : ℤ) : ℚ_[p]) = (((-(a : ℤ) : ℤ) : ℤ_[p]) : ℚ_[p]) by simp]
      exact PadicInt.norm_le_one _
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  let z : ℤ_[p] := ⟨y, n1⟩
  have e : z * z = ((-(a : ℤ) : ℤ) : ℤ_[p]) := Subtype.ext (by
    show y * y = _
    rw [← sq, hy]; simp)
  refine ZMod.nonsquare_of_jacobiSym_eq_neg_one hp ⟨PadicInt.toZMod z, ?_⟩
  rw [← map_mul, e, map_intCast]
lemma lc {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {f : X → Y} (hf : Continuous f)
    {F : Set Y} (hF : F.Finite) (hm : ∀ g, f g ∈ F) (y : Y) : IsOpen {g | f g = y} := by
  have : {g | f g = y} = f ⁻¹' (F \ {y})ᶜ := by
    ext g
    simp [hm g]
  rw [this]
  exact ((hF.subset Set.sdiff_subset).isClosed.isOpen_compl).preimage hf
lemma cj {z : ℂ} {b : ℝ} (e : z ^ 2 = b) (hb : 0 < b) : (starRingEnd ℂ) z = z := by
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  simp [sq] at r i
  have : z.im = 0 := by
    rcases (by
      have : z.re * z.im = 0 := by linarith
      exact mul_eq_zero.1 this : z.re = 0 ∨ z.im = 0) with h | h
    · rw [h] at r; nlinarith [mul_self_nonneg z.im]
    · exact h
  exact Complex.conj_eq_iff_im.2 this
lemma cx {u v : ℂ} {q : ℝ} (e : (starRingEnd ℂ) (u + v) = u + v) (hu : ‖u‖ ^ 2 = q) (hv : ‖v‖ ^ 2 = q) :
    (u + v) * (u * v) = q * (u + v) := by
  have a : u * (starRingEnd ℂ) u = q := by rw [Complex.mul_conj', ← Complex.ofReal_pow, hu]
  have b : v * (starRingEnd ℂ) v = q := by rw [Complex.mul_conj', ← Complex.ofReal_pow, hv]
  rw [map_add] at e
  linear_combination (-u * v) * e + v * a + u * b
end AbelianSurfaceModularity.PieceOddness
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement Topology EllipticTateModule
open scoped Matrix NumberField Pointwise
noncomputable section
namespace AbelianSurfaceModularity.PieceOddness
variable {S : Sys}
structure EigenpiecePair (S : Sys) (k : Fld) (x : S.E) (b : ℤ) (l : ℕ) [Fact l.Prime] (β : Ql l) (s s' : Rep 2 (Ql l)) : Prop where
  sq : β ^ 2 = b
  rp : IsContinuousFinitelyRamified k s
  mu : ∀ g ∈ Gal k, (up (S.ρ l) g).val.charpoly = (s g).val.charpoly * (s' g).val.charpoly
  tr : ∀ g ∈ Gal k, 2 * β * (s g).val.trace =
    β * (up (S.ρ l) g).val.trace + (S.tq l x * (up (S.ρ l) g).val).trace
lemma ex (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {x : S.E} {b : ℤ} (sq : S.IsTraceZeroSquareRoot x b) {k : Fld} (hk : ∀ g ∈ Gal k, S.a g x = x)
    (l : ℕ) [Fact l.Prime] : ∃ β s s', EigenpiecePair S k x b l β s s' := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (b : Ql l) two_pos
  have t := ((hP S h).2 l k x b sq hk).1
  obtain ⟨⟨s, hs⟩, -⟩ := t β hβ
  obtain ⟨⟨s', hs'⟩, -⟩ := t (-β) (by simpa using hβ)
  obtain ⟨a, c, -⟩ := (t β hβ).2 s s' hs hs'
  exact ⟨β, s, s', hβ, a, fun g hg => (c g hg).1, fun g hg => (c g hg).2⟩
lemma tq_mul_up_eq_map_zq (l : ℕ) [Fact l.Prime] (y : S.E) (g : G) :
    S.tq l y * (up (S.ρ l) g).val = (S.τ l y * (S.ρ l g).val).map (zq l) := by
  rw [Matrix.map_mul]; rfl
lemma tr_map {l : ℕ} [Fact l.Prime] (A : SquareMatrix₄ 4 ℤ_[l]) : (A.map (zq l)).trace = zq l A.trace := by
  simp [Matrix.trace, map_sum]
lemma hm (h : S.SystemConsequences) (l : ℕ) [Fact l.Prime] (a b : G) : S.ρ l (a * b) = S.ρ l a * S.ρ l b :=
  h.hom l a trivial b trivial
lemma ti (h : S.SystemConsequences) (y : S.E) {k : Fld} (fd : FiniteDimensional ℚ k) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal)
    (o : Off S.B P) (f : IsFrob k P φ) : ∃ t u : ℤ, ∀ (l : ℕ) [Fact l.Prime], (l : Zb) ∉ P →
      (S.tq l y * (up (S.ρ l) φ).val).trace = t ∧ (S.tq l y * (up (S.ρ l) (φ * φ)).val).trace = u := by
  obtain ⟨n, φ₀, n0, f₀, -, e⟩ := h.frk k P φ fd hP o f
  obtain ⟨t, ht⟩ := h.rat y P φ₀ (n - 1) hP o f₀
  obtain ⟨u, hu⟩ := h.rat y P φ₀ (2 * n - 1) hP o f₀
  refine ⟨t, u, fun l _ lP => ?_⟩
  have a : (S.ρ l φ).val = (S.ρ l φ₀).val ^ (n - 1 + 1) := by
    rw [e l lP, Nat.sub_add_cancel n0, Units.val_pow_eq_pow_val]
  have b : (S.ρ l (φ * φ)).val = (S.ρ l φ₀).val ^ (2 * n - 1 + 1) := by
    rw [hm h, e l lP, Nat.sub_add_cancel (by omega), Units.val_mul, Units.val_pow_eq_pow_val, two_mul, pow_add]
  rw [tq_mul_up_eq_map_zq, tq_mul_up_eq_map_zq, tr_map, tr_map, a, b, ht l lP, hu l lP]
  simp
lemma lin {K : Type} [Field K] [CharZero K] {β a t t' b : K} (sq : β ^ 2 = b) (hb : b ≠ 0)
    (e : 2 * β * a = β * t + t') : a = t / 2 + t' / (2 * b) * β := by
  have h2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have hw : t' / (2 * b) * (2 * b) = t' := div_mul_cancel₀ _ h2
  refine mul_left_cancel₀ h2 ?_
  linear_combination β * e - (2 * a - t) * sq - β * hw
lemma m2 {K : Type} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) : (M * M).trace = M.trace ^ 2 - 2 * M.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring
lemma fz (h : S.SystemConsequences) {x : S.E} {b : ℤ} (sq : S.IsTraceZeroSquareRoot x b) {k : Fld} (fd : FiniteDimensional ℚ k) {P : Ideal Zb} {φ : G}
    (hP : P.IsMaximal) (o : Off S.B P) (f : IsFrob k P φ) : ∃ (t₀ t₁ : ℤ) (D : ℚ[X]),
      ∀ (l : ℕ) [Fact l.Prime] (β : Ql l) (s s' : Rep 2 (Ql l)), (l : Zb) ∉ P → EigenpiecePair S k x b l β s s' →
        2 * β * (s φ).val.trace = β * t₀ + t₁ ∧ (s φ).val.det = aeval β D := by
  obtain ⟨t₀, u₀, h0⟩ := ti h 1 fd hP o f
  obtain ⟨t₁, u₁, h1⟩ := ti h x fd hP o f
  let A : ℚ[X] := C ((t₀ : ℚ) / 2) + C ((t₁ : ℚ) / (2 * b)) * X
  let U : ℚ[X] := C ((u₀ : ℚ) / 2) + C ((u₁ : ℚ) / (2 * b)) * X
  refine ⟨t₀, t₁, C (1 / 2) * (A ^ 2 - U), fun l _ β s s' lP pr => ?_⟩
  have one : S.tq l 1 = 1 := by simp [Sys.tq, map_one, Matrix.map_one]
  obtain ⟨a0, b0⟩ := h0 l lP
  obtain ⟨a1, b1⟩ := h1 l lP
  rw [one, one_mul] at a0 b0
  have e1 := pr.tr φ f.1
  have e2 := pr.tr (φ * φ) (mul_mem f.1 f.1)
  rw [a0, a1] at e1
  rw [b0, b1, pr.rp.hom φ f.1 φ f.1, Units.val_mul, m2] at e2
  have hb : (b : Ql l) ≠ 0 := by exact_mod_cast sq.1
  refine ⟨e1, ?_⟩
  have l1 := lin pr.sq hb e1
  have l2 := lin pr.sq hb e2
  have : aeval β A = (s φ).val.trace := by rw [l1]; simp [A]
  have v : aeval β U = (s φ).val.trace ^ 2 - 2 * (s φ).val.det := by rw [l2]; simp [U]
  simp only [map_mul, map_sub, map_pow, this, v, aeval_C]
  simp
lemma mem_roots_charpoly_of_piece {k : Fld} {x : S.E} {b : ℤ} {l : ℕ} [Fact l.Prime] {β : Ql l} {s s' : Rep 2 (Ql l)} (pr : EigenpiecePair S k x b l β s s')
    {g : G} (hg : g ∈ Gal k) {z : Ql l} (hz : z ∈ (s g).val.charpoly.roots) : z ∈ (up (S.ρ l) g).val.charpoly.roots := by
  refine (mem_roots (Matrix.charpoly_monic _).ne_zero).2 ?_
  rw [pr.mu g hg]
  have e : eval z (s g).val.charpoly = 0 := (mem_roots (Matrix.charpoly_monic _).ne_zero).1 hz
  show eval z (_ * _) = 0
  rw [eval_mul, e, zero_mul]
lemma pw {K : Type} [Field K] [IsAlgClosed K] {A : Matrix (Fin 4) (Fin 4) K} {n : ℕ} (hn : 0 < n) {z : K}
    (hz : z ∈ (A ^ n).charpoly.roots) : ∃ w ∈ A.charpoly.roots, z = w ^ n := by
  have e : z ∈ spectrum K (A ^ n) := Matrix.mem_spectrum_iff_isRoot_charpoly.2
    ((mem_roots (Matrix.charpoly_monic _).ne_zero).1 hz)
  rw [spectrum.map_pow_of_pos A hn] at e
  obtain ⟨w, hw, rfl⟩ := e
  exact ⟨w, (mem_roots (Matrix.charpoly_monic _).ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hw), rfl⟩
lemma wt (hd : T.ORD) (h : S.SystemConsequences) {k : Fld} (fd : FiniteDimensional ℚ k) {x : S.E} {b : ℤ} {l : ℕ} [Fact l.Prime]
    {β : Ql l} {s s' : Rep 2 (Ql l)} (pr : EigenpiecePair S k x b l β s s') : IsPureOfWeight₅ 1 k s := by
  obtain ⟨B, hB⟩ := (hd S l h).1.2
  refine ⟨insert l (B ∪ S.B), fun P hP o φ f z hz ι => ?_⟩
  have oB : Off B P := fun p q r => o p (by simp [q]) r
  have oS : Off S.B P := fun p q r => o p (by simp [q]) r
  have lP : (l : Zb) ∉ P := o l (by simp) Fact.out
  obtain ⟨n, φ₀, n0, f₀, e, hρ⟩ := h.frk k P φ fd hP oS f
  have z1 := mem_roots_charpoly_of_piece pr f.1 hz
  have e1 : (up (S.ρ l) φ).val = (up (S.ρ l) φ₀).val ^ n := by
    show (Matrix.GeneralLinearGroup.map (zq l) (S.ρ l φ)).val = _
    rw [hρ l lP, map_pow, Units.val_pow_eq_pow_val]
    rfl
  rw [e1] at z1
  obtain ⟨w, hw, rfl⟩ := pw n0 z1
  have := hB P hP oB φ₀ f₀ w hw ι
  rw [map_pow, norm_pow, this, e]
  push_cast
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, pow_one, pow_one, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity), mul_comm]
lemma dk (S : Sys) {k : Fld} (fd : FiniteDimensional ℚ k) {Z : Set (Gal k)} (hZ : IsClosed Z) (Ls : Finset ℕ)
    (hL : ∀ p ∈ Ls, p.Prime) (e : ∀ P : Ideal Zb, P.IsMaximal → Off S.B P → (∀ p ∈ Ls, (p : Zb) ∉ P) →
      ∀ φ (f : IsFrob k P φ), (⟨φ, f.1⟩ : Gal k) ∈ Z) (g : Gal k) : g ∈ Z := by
  have := ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem L.cheb (k := k) (Ls ∪ S.B.filter Nat.Prime) (fun p hp => by
      rcases Finset.mem_union.1 hp with q | q
      · exact hL p q
      · exact (Finset.mem_filter.1 q).2) (Z := {x | x⁻¹ ∈ Z}) (hZ.preimage continuous_inv)
    (fun P p1 p2 φ f => by
      simpa using e P p1 (fun p q r => p2 p (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨q, r⟩)))
        (fun p q => p2 p (Finset.mem_union_left _ q)) φ f) g⁻¹
  simpa using this
lemma ct {k : Fld} {l : ℕ} [Fact l.Prime] {s : Rep 2 (Ql l)} (r : IsContinuousFinitelyRamified k s) : Continuous fun g : Gal k => (s g).val :=
  continuousOn_iff_continuous_domRestrict.1 r.cont
lemma ep (l : ℕ) [Fact l.Prime] {k : Fld} (fd : FiniteDimensional ℚ k) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal)
    (lP : (l : Zb) ∉ P) (f : IsFrob k P φ) : eps l φ = normOfPlaceUnder k P := by
  have := TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob (l := l) fd hP lP f
  show zq l (ez l φ : ℤ_[l]) = _
  rw [this]; simp
end AbelianSurfaceModularity.PieceOddness
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement Topology EllipticTateModule
open scoped Matrix NumberField Pointwise
noncomputable section
namespace AbelianSurfaceModularity.PieceOddness
variable {S : Sys}
lemma en (l : ℕ) [Fact l.Prime] (g : G) : eps l g ≠ 0 := fun e => by
  have := GaloisComparison.eps_mul l g g⁻¹
  rw [mul_inv_cancel, GaloisComparison.eps_one, e, zero_mul] at this
  exact one_ne_zero this
lemma ec (l : ℕ) {k : Fld} [Fact l.Prime] : Continuous fun g : Gal k => eps l g :=
  (GaloisComparison.eps_cont l).comp continuous_subtype_val
lemma rl (hd : T.ORD) (h : S.SystemConsequences) {x : S.E} {b : ℤ} (sq : S.IsTraceZeroSquareRoot x b) (hb : 0 < b) {k : Fld} (fd : FiniteDimensional ℚ k)
    {l : ℕ} [Fact l.Prime] {β : Ql l} {s s' : Rep 2 (Ql l)} (pr : EigenpiecePair S k x b l β s s') (g : Gal k) :
    (s g).val.trace * (s g).val.det = eps l g * (s g).val.trace := by
  obtain ⟨B, hB⟩ := wt hd h fd pr
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have c := ct pr.rp
  refine dk S fd (Z := {g : Gal k | (s g).val.trace * (s g).val.det = eps l g * (s g).val.trace})
    (isClosed_eq (c.matrix_trace.mul c.matrix_det) ((ec l).mul c.matrix_trace)) (insert l (B.filter Nat.Prime))
    (fun p hp => ?_) (fun P hP o e φ f => ?_) g
  · rcases Finset.mem_insert.1 hp with rfl | q
    · exact Fact.out
    · exact (Finset.mem_filter.1 q).2
  have lP := e l (by simp)
  have oB : Off B P := fun p q r => e p (by simp [q, r])
  obtain ⟨t₀, t₁, D, hz⟩ := fz h sq fd hP o f
  have e1 := (hz l β s s' lP pr).1
  show (s φ).val.trace * (s φ).val.det = eps l φ * (s φ).val.trace
  rw [ep l fd hP lP f]
  set M := (s φ).val with hM
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root M.charpoly (by rw [Matrix.charpoly_degree_eq_dim]; simp)
  have ev : ∀ y, M.charpoly.IsRoot y ↔ y ^ 2 - M.trace * y + M.det = 0 := fun y => by
    simp [IsRoot, Matrix.charpoly_fin_two]
  have a1 := (ev α).1 hα
  have r2 : M.charpoly.IsRoot (M.trace - α) := (ev _).2 (by linear_combination a1)
  have nz := (Matrix.charpoly_monic M).ne_zero
  have w1 := hB P hP oB φ f α ((mem_roots nz).2 hα) ι
  have w2 := hB P hP oB φ f _ ((mem_roots nz).2 r2) ι
  have qn : (0 : ℝ) ≤ (normOfPlaceUnder k P : ℝ) := Nat.cast_nonneg _
  have n1 : ‖ι α‖ ^ 2 = (normOfPlaceUnder k P : ℝ) := by rw [w1, pow_one, Real.sq_sqrt qn]
  have n2 : ‖ι (M.trace - α)‖ ^ 2 = (normOfPlaceUnder k P : ℝ) := by rw [w2, pow_one, Real.sq_sqrt qn]
  have z2 : (ι β) ^ 2 = ((b : ℝ) : ℂ) := by rw [← map_pow, pr.sq]; simp
  have zc := cj z2 (by exact_mod_cast hb)
  have z0 : ι β ≠ 0 := fun e0 => by
    rw [e0] at z2
    have : (b : ℝ) = 0 := by simpa using z2.symm
    exact sq.1 (by exact_mod_cast this)
  have i2 : ι 2 = 2 := map_ofNat ι 2
  have e2 : 2 * ι β * ι M.trace = ι β * t₀ + t₁ := by simpa [i2] using congrArg ι e1
  have e3 := congrArg (starRingEnd ℂ) e2
  simp only [map_mul, map_add, map_ofNat, map_intCast, zc] at e3
  have tc : (starRingEnd ℂ) (ι M.trace) = ι M.trace := by
    have : (2 * ι β) * (starRingEnd ℂ) (ι M.trace) = (2 * ι β) * ι M.trace := e3.trans e2.symm
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero z0) this
  have := cx (u := ι α) (v := ι (M.trace - α)) (by rw [← map_add, add_sub_cancel, tc]) n1 n2
  rw [← map_add, add_sub_cancel, ← map_mul, ← map_mul] at this
  have d : α * (M.trace - α) = M.det := by linear_combination -a1
  rw [d] at this
  apply ι.injective
  simpa [mul_comm] using this
lemma dp {k : Fld} {l : ℕ} [Fact l.Prime] {s : Rep 2 (Ql l)} (r : IsHom (Gal k) s) {g : G} (hg : g ∈ Gal k) (n : ℕ) :
    (s (g ^ (n + 1))).val.det = (s g).val.det ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ g, r _ (pow_mem hg _) _ hg, Units.val_mul, Matrix.det_mul, ih, pow_succ _ (n + 1)]
lemma ppow (l : ℕ) [Fact l.Prime] (g : G) (n : ℕ) : eps l (g ^ n) = eps l g ^ n := by
  induction n with
  | zero => simpa using GaloisComparison.eps_one l
  | succ n ih => rw [pow_succ, GaloisComparison.eps_mul, ih, pow_succ]
lemma eigenvalue_sq_eq_of_eigenpiecePair {k : Fld} {x : S.E} {b : ℤ} {l : ℕ} [Fact l.Prime] {β : Ql l} {s s' : Rep 2 (Ql l)} (pr : EigenpiecePair S k x b l β s s') :
    β ^ 2 = algebraMap ℚ (Ql l) (b : ℚ) := by rw [pr.sq]; simp
lemma fo (hP : T.EndomorphismActionPieces) (hD : T.WeightTwoCharIsCyclotomic) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD) (h : S.SystemConsequences) {x : S.E} {b : ℤ} (sq : S.IsTraceZeroSquareRoot x b)
    (hq : ¬ IsSquare (b : ℚ)) {k : Fld} (fd : FiniteDimensional ℚ k) (hk : ∀ g ∈ Gal k, S.a g x = x) {c : G} (hc : IsComplexConjugation₄ c)
    (cG : c ∈ Gal k) : ∃ m, 0 < m ∧ ∀ (l : ℕ) [Fact l.Prime] (β : Ql l) (s s' : Rep 2 (Ql l)), EigenpiecePair S k x b l β s s' →
      ∀ g : Gal k, (s g).val.det ^ m = eps l g ^ m := by
  obtain ⟨c0, h0⟩ := hs S ⊥ ∅ h inferInstance
  obtain ⟨l₀, pl, -, -, -, od, -⟩ := h0 0
  have : Fact l₀.Prime := ⟨pl⟩
  obtain ⟨β₀, s₀, s₀', p₀⟩ := ex hP h sq hk l₀
  have oo := ((hd S l₀ h).2 od).1
  obtain ⟨-, N, fN, hN⟩ := hD l₀ k c s₀ fd hc cG p₀.rp
    (fun P hP lP g hg z hz => oo P hP lP g ⟨hg.1, AutomorphicTensorProduct.mem_Gal_bot g⟩ z (mem_roots_charpoly_of_piece p₀ hg.2 hz)) (wt hd h fd p₀)
  have := fd
  have := fN
  have : Finite (G ⧸ (Gal k ⊓ Gal N)) :=
    Subgroup.quotient_finite_of_isOpen _ ((isOpen_Gal k).inter (isOpen_Gal N))
  have : (Gal k ⊓ Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn⟩ : ∃ n, (Gal k ⊓ Gal N).normalCore.index = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have base : ∀ g : Gal k, (s₀ g).val.det ^ (n + 1) = eps l₀ g ^ (n + 1) := fun g => by
    have m : (g : G) ^ (n + 1) ∈ Gal k ⊓ Gal N :=
      Subgroup.normalCore_le _ (hn ▸ Subgroup.pow_index_mem _ (g : G))
    rw [← dp p₀.rp.hom g.2, hN _ m, ppow]
  refine ⟨n + 1, n.succ_pos, fun l _ β s s' pr g => ?_⟩
  have c := ct pr.rp
  refine dk S fd (Z := {g : Gal k | (s g).val.det ^ (n + 1) = eps l g ^ (n + 1)})
    (isClosed_eq (c.matrix_det.pow _) ((ec l).pow _)) {l, l₀} (fun p hp => ?_) (fun P hP o e φ f => ?_) g
  · rcases Finset.mem_insert.1 hp with rfl | q
    · exact Fact.out
    · rw [Finset.mem_singleton.1 q]; exact pl
  have lP := e l (by simp)
  have l0 := e l₀ (by simp)
  obtain ⟨t₀, t₁, D, hz⟩ := fz h sq fd hP o f
  have b0 := base ⟨φ, f.1⟩
  simp only [] at b0
  rw [(hz l₀ β₀ s₀ s₀' l0 p₀).2, ep l₀ fd hP l0 f] at b0
  have p : aeval β (D ^ (n + 1) - C (normOfPlaceUnder k P : ℚ) ^ (n + 1)) = 0 :=
    rt hq (eigenvalue_sq_eq_of_eigenpiecePair p₀) (eigenvalue_sq_eq_of_eigenpiecePair pr) (by simp [b0])
  show (s φ).val.det ^ (n + 1) = eps l φ ^ (n + 1)
  rw [(hz l β s s' lP pr).2, ep l fd hP lP f]
  simpa [sub_eq_zero] using p
lemma fin (K : Type) [Field K] {m : ℕ} (hm : 0 < m) : {z : K | z ^ m = 1}.Finite := by
  classical
  exact ((nthRoots m (1 : K)).toFinset.finite_toSet).subset fun z hz => by
    simpa [mem_nthRoots hm] using hz
lemma key (hP : T.EndomorphismActionPieces) (hD : T.WeightTwoCharIsCyclotomic) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD) (h : S.SystemConsequences) {x : S.E} {b : ℤ} (sq : S.IsTraceZeroSquareRoot x b)
    (hq : ¬ IsSquare (b : ℚ)) {k : Fld} (fd : FiniteDimensional ℚ k) (hk : ∀ g ∈ Gal k, S.a g x = x) {c : G} (hc : IsComplexConjugation₄ c)
    (cG : c ∈ Gal k) {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] {β : Ql l} {β' : Ql l'} {s s₁ : Rep 2 (Ql l)}
    {u u₁ : Rep 2 (Ql l')} (pr : EigenpiecePair S k x b l β s s₁) (pu : EigenpiecePair S k x b l' β' u u₁) (hu : (u c).val.det = -1) :
    (s c).val.det = -1 := by
  obtain ⟨m, m0, hm⟩ := fo hP hD hs hd h sq hq fd hk hc cG
  have e1 : eps l c = -1 := AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc
  have e2 : eps l' c = -1 := AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc
  let f : Gal k → Ql l := fun g => (s g).val.det / eps l g
  let f' : Gal k → Ql l' := fun g => (u g).val.det / eps l' g
  have o := lc (f := f) ((ct pr.rp).matrix_det.div (ec l) fun g => en l g) (fin _ m0)
    (fun g => by simp only [f, Set.mem_ofPred_eq, div_pow, hm l β s s₁ pr g]; exact div_self (pow_ne_zero _ (en l g)))
    (f ⟨c, cG⟩)
  have o' := lc (f := f') ((ct pu.rp).matrix_det.div (ec l') fun g => en l' g) (fin _ m0)
    (fun g => by simp only [f', Set.mem_ofPred_eq, div_pow, hm l' β' u u₁ pu g]; exact div_self (pow_ne_zero _ (en l' g)))
    (f' ⟨c, cG⟩)
  have c1 : f' ⟨c, cG⟩ = 1 := by simp [f', hu, e2]
  by_contra ne
  have : (⟨c, cG⟩ : Gal k) ∈ ({g | f g = f ⟨c, cG⟩} ∩ {g | f' g = f' ⟨c, cG⟩})ᶜ :=
    dk S fd (o.inter o').isClosed_compl {l, l'} (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | q
      · exact Fact.out
      · rw [Finset.mem_singleton.1 q]; exact Fact.out) (fun P hP o e φ f₁ => ?_) _
  · exact this ⟨rfl, rfl⟩
  rintro ⟨a1, a2⟩
  have lP := e l (by simp)
  have l1 := e l' (by simp)
  obtain ⟨t₀, t₁, D, hz⟩ := fz h sq fd hP o f₁
  have b1 : (u φ).val.det = eps l' φ := by
    have a3 : (u φ).val.det / eps l' φ = 1 := a2.trans c1
    exact (div_eq_one_iff_eq (en l' φ)).1 a3
  rw [(hz l' β' u u₁ l1 pu).2, ep l' fd hP l1 f₁] at b1
  have p : aeval β (D - C (normOfPlaceUnder k P : ℚ)) = 0 := rt hq (eigenvalue_sq_eq_of_eigenpiecePair pu) (eigenvalue_sq_eq_of_eigenpiecePair pr) (by simp [b1])
  have b2 : (s φ).val.det = eps l φ := by
    rw [(hz l β s s₁ lP pr).2, ep l fd hP lP f₁]
    simpa [sub_eq_zero] using p
  have a4 : f ⟨c, cG⟩ = 1 := by
    rw [← show f ⟨φ, f₁.1⟩ = f ⟨c, cG⟩ from a1]
    exact (div_eq_one_iff_eq (en l φ)).2 b2
  apply ne
  have : (s c).val.det / eps l c = 1 := a4
  rw [e1, div_neg, div_one, neg_eq_iff_eq_neg] at this
  exact this
end AbelianSurfaceModularity.PieceOddness
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement Topology EllipticTateModule
open scoped Matrix NumberField Pointwise
noncomputable section
namespace AbelianSurfaceModularity.PieceOddness
variable {S : Sys}
lemma sc {k : Fld} {x : S.E} {b : ℤ} {l : ℕ} [Fact l.Prime] {β : Ql l} {s s' : Rep 2 (Ql l)} (pr : EigenpiecePair S k x b l β s s')
    {c : G} (hc : IsComplexConjugation₄ c) (cG : c ∈ Gal k) : (s c).val * (s c).val = 1 := by
  have c2 : c * c = 1 := by
    obtain ⟨φ, hφ⟩ := hc
    refine AlgEquiv.ext fun z => φ.injective ?_
    show φ (c (c z)) = φ z
    rw [hφ, hφ, star_star]
  have o := pr.rp.hom 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at o
  have e := pr.rp.hom c cG c cG
  rw [c2, mul_eq_left.1 o.symm] at e
  rw [← Units.val_mul, ← e]; rfl
end AbelianSurfaceModularity.PieceOddness
namespace AbelianSurfaceModularity
open PieceOddness in
theorem odd (hP : T.EndomorphismActionPieces) (hD : T.WeightTwoCharIsCyclotomic) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD) : T.PieceOddDeterminant := by
  intro S x b c h sq hc hxc l _
  obtain ⟨k, fd, hk⟩ := (hP S h).1.2.2.2 x
  have hk' : ∀ g ∈ Gal k, S.a g x = x := fun g hg => (hk g).1 hg
  have cG := (hk c).2 hxc
  obtain ⟨β, s, s', pr⟩ := ex hP h sq hk' l
  have b0 : (b : Ql l) ≠ 0 := by exact_mod_cast sq.1
  have β0 : β ≠ 0 := fun e => b0 (by rw [← pr.sq, e]; simp)
  have t0 : ∀ (l : ℕ) [Fact l.Prime], (up (S.ρ l) c).val.trace = 0 := fun l _ => by
    rw [show (up (S.ρ l) c).val = (S.ρ l c).val.map (zq l) from rfl, tr_map, h.cc l c hc, map_zero]
  suffices a0 : (s c).val.trace = 0 by
    have e := pr.tr c cG
    rw [a0, t0, tq_mul_up_eq_map_zq, tr_map] at e
    have z : zq l (S.τ l x * (S.ρ l c).val).trace = zq l 0 := by simpa using e.symm
    exact ((algebraMap ℚ_[l] (Ql l)).injective.comp Subtype.val_injective) z
  rcases lt_trichotomy b 0 with hn | h0 | hp
  · have hq : ¬ IsSquare (b : ℚ) := fun ⟨y, e⟩ => by
      have : (b : ℚ) < 0 := by exact_mod_cast hn
      nlinarith [mul_self_nonneg y]
    obtain ⟨p, _, ns⟩ := nsq hn
    obtain ⟨β', u, u₁, pu⟩ := ex hP h sq hk' p
    have hu : (u c).val.det = -1 := by
      rcases inv2 (sc pu hc cG) with ⟨-, d⟩ | ⟨t, -⟩
      · exact d
      · exfalso
        have e := pu.tr c cG
        rw [t0, tq_mul_up_eq_map_zq, tr_map] at e
        set w := (S.τ p x * (S.ρ p c).val).trace
        have e3 : (zq p w) ^ 2 = 16 * (b : Ql p) := by
          linear_combination (-(2 * β' * (u c).val.trace + zq p w)) * e + 4 * β' ^ 2 * t + 16 * pu.sq
        refine ns ⟨(w : ℚ_[p]) / 4, (algebraMap ℚ_[p] (Ql p)).injective ?_⟩
        have e4 : algebraMap ℚ_[p] (Ql p) (w : ℚ_[p]) = zq p w := rfl
        simp only [map_pow, map_div₀, e4, map_ofNat, map_intCast]
        linear_combination e3 / 16
    have d := key hP hD hs hd h sq hq fd hk' hc cG pr pu hu
    rcases inv2 (sc pr hc cG) with ⟨t, -⟩ | ⟨-, d'⟩
    · exact t
    · rw [d] at d'
      norm_num at d'
  · exact absurd h0 sq.1
  · have e := rl hd h sq hp fd pr ⟨c, cG⟩
    have ecc : eps l c = -1 := AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc
    simp only [ecc] at e
    rcases inv2 (sc pr hc cG) with ⟨t, -⟩ | ⟨-, d⟩
    · exact t
    · rw [d] at e
      have : (2 : Ql l) * (s c).val.trace = 0 := by linear_combination e
      simpa using this
end AbelianSurfaceModularity
end
end
