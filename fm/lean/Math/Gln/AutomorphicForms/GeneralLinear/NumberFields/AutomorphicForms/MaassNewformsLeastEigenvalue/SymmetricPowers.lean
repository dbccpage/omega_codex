import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.LaplaceEigenvalue
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.WeightSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricRoots

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Main.Top
open GeneralLinearForms.ClassicalMaassForms (CompletionRealEquiv IsAdelicMaassFunction)
open GeneralLinearForms.ClassicalHecke (HasNebentypusLevel IsLevelFunctionWithCharacter)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full Level)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)


theorem sign_sum (L : List ArchimedeanWhittaker.CharacterEntry) : (L.map fun x => (-1 : ℂ) ^ x.1).sum = L.length - 2 * (L.countP fun x => Odd x.1 : ℕ) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rcases Int.even_or_odd x.1 with h | h
    · simp [ih, h.neg_one_zpow, Int.not_odd_iff_even.2 h]; ring
    · simp [ih, h.neg_one_zpow, h]; ring

theorem weights (h7 : St_shift) (h15 : St_conj) (h20 : St_weight) : Weights := fun m hm F 𝔠 β w τ l h i im => by
  obtain ⟨X⟩ := setup F
  obtain ⟨rfl, rfl⟩ := X.of_full h
  obtain rfl := X.inf_eq (same_refl F) i
  refine ⟨_, h20 m F X hm im, fun t => ⟨fun μ N ε e => ?_, fun z E _ _ _ r a => ?_⟩⟩
  · rw [h7 t m F X hm im μ N ε e, Multiset.map_coe, Multiset.coe_countP, List.countP_map]
    refine List.countP_congr fun x hx => ?_
    simp only [Function.comp, decide_eq_true_eq, Complex.add_re, im _ (Multiset.mem_map_of_mem _ hx), add_zero, Complex.intCast_re, Int.odd_iff]
    norm_cast
  · simpa only [sign_sum, X.length, Nat.cast_succ] using (h15 t).2 m F X hm z E r a

theorem ofShifts (h6 : St_one) (h7 : St_shift) (h11 : St_sum) (t : AdelicTransferComparison.Transfers) : OfShifts := fun m hm F l N ε e he im z h => by
  have := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨X⟩ := setup F
  obtain ⟨⟨n, _, φ, cu⟩, rfl : n = m + 1, eg, sat, inf⟩ := s_ExactTransfers_St_rep ℚ F.f
  have s : Same F.f (CuspEigenformOfRank.f ⟨φ, cu, eg⟩) := F.eigen.mono fun v ⟨a, x⟩ => ⟨a, x, sat v a x⟩
  obtain ⟨l', i⟩ := (inf X.τ).1
  obtain ⟨μ, ε', -, y, -, -, mt⟩ := whole t (X.move s) hm
  obtain ⟨R, _, hR⟩ := (MainTheorems₃.withNewforms t).1.1.1.2.2.2
  obtain ⟨_, -, -, _, _, u, -⟩ := hR.conductor ℚ _ _ (EpsilonFactors₂.EpsQ.has F.eigen)
  rw [← X.b_lr t] at u h ⊢
  obtain rfl := ((u ..).1 y).1.trans ((u ..).1 h).1.symm
  obtain rfl : l = X.l := Eq.trans (LanglandsGroupStatements.sh_unique <| Eq.trans (by
    have c (z) (hz : z ∈ l) : (starRingEnd ℂ) z = -z := Complex.ext (by simp [im z hz]) (by simp)
    rw [Multiset.map_map, Multiset.map_map]
    interval_cases e
    · rw [add_comm]; congr 1 <;> exact Multiset.map_congr rfl fun z hz => by simp [c z hz, sub_eq_add_neg]
    · congr 1 <;> exact Multiset.map_congr rfl fun z hz => by simp [c z hz]; ring) (mt _ _ i).symm) (X.inf_eq s i)
  have p : Parity (m + 1) X.L e := X.parity.2 fun x hx => by
    obtain ⟨y, hy, c⟩ := Multiset.mem_map.1 (h7 t m F X hm im _ _ _ h ▸ Multiset.mem_map_of_mem (fun x : ℤ × ℂ => ((x.1 % 2 : ℤ) : ℂ) + x.2) hx)
    have := congrArg Complex.re c
    rw [Complex.add_re, Complex.add_re, im y hy, im _ (Multiset.mem_map_of_mem _ hx), Complex.intCast_re, Complex.natCast_re] at this
    exact_mod_cast (add_right_cancel this).symm
  exact ⟨⟨X.f, e, X.β, X.names.1, he, X.names.2.1⟩, (h11.2 m hm _ _).2 F X ⟨((h6.2 m F X hm).2 e p).1 im, rfl, z, rfl, rfl, p⟩, (X.cond t h).symm, rfl, fun p v x => (X.names.2.2 p v x).2⟩

theorem powers (au : ClassicalNewforms.St_auto) (t : AdelicTransferComparison.Transfers) (os : OfShifts) : MaassPowers := fun τ N f b e η sq h k hk => by
  have := s_Ra_adelesLocallyCompact ℚ
  have res := (MainTheorems₃.withNewforms t).1.1
  obtain ⟨⟨Λ, c⟩, ⟨r, g, x⟩, A, rfl : r = 1, -⟩ := (au res _ N 1 f b e η h).2 sq rfl k hk
  generalize hβ : (fun p => ClassicalNewforms.sym k (ClassicalNewforms.roots (1 : DirichletCharacter ℂ N) b p)) = β at c A
  have gd : ∀ᶠ p : ℕ in atTop, p.Prime → (β p).card = k + 1 ∧ (β p).prod = 1 ∧ p.Coprime N := (eventually_gt_atTop N).mono fun p l hp => by
    have co := (Nat.coprime_of_lt_prime h.pos.ne' l hp)
    have o : (1 : DirichletCharacter ℂ N) p = 1 := MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).2 co)
    obtain ⟨x, y, -, u, v⟩ := ClassicalNewforms.Symm.roots_good (χ := (1 : DirichletCharacter ℂ N)) (b := b) (p := p) (o ▸ one_ne_zero)
    simp only [← hβ, v]
    exact ⟨by rw [ClassicalNewforms.Symm.pair_range]; simp, ClassicalNewforms.Symm.pair_prod (u.trans o) k, co⟩
  have sy (p : Nat.Primes) : β p = ClassicalNewforms.sys β (pl p) := by rw [ClassicalNewforms.sys, absNorm_placeOfPrime]
  have sat : ∀ᶠ v in cofinite, Sat v (g 0).φ (ClassicalNewforms.sys β v) := A.1.2.mono fun v ⟨a, u, w⟩ => by simpa [w, show x 0 = 0 from A.1.1 0] using u 0
  have L := ((res.1.2.2.1.systems ℚ).congr _ _ (sat.mono fun v u => LanglandsGroupStatements.FunctorialLifts₂.sat_eq u)).trans A.2.1
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain ⟨v, u, w, -⟩ := (sat.and (ae_iff.1 gd)).exists
  rw [sy, pl.apply_symm_apply, u.1] at w
  generalize g 0 = g at *
  obtain ⟨n, _, φ, cu⟩ := g
  obtain rfl : n = k + 1 := w
  let F : CuspEigenformOfRank ℚ k := ⟨φ, cu, sat.mono fun _ x => ⟨_, x⟩⟩
  obtain ⟨X⟩ := setup F
  obtain ⟨_, _, -, y, -⟩ := whole t X hk
  rw [X.b_lr t] at y
  obtain ⟨x, s, h1, h2, h3⟩ := os k hk F ((Multiset.range (k + 1)).map fun j : ℕ => ((k : ℂ) - 2 * j) * τ * Complex.I) (N ^ k : ℕ) _ (e * k % 2) (by omega) (by simp)
    (by
      have : (∑ i ∈ Finset.range (k + 1), (i : ℂ)) * 2 = (k + 1) * k := by simpa using congrArg (Nat.cast : ℕ → ℂ) (Finset.sum_range_id_mul_two (k + 1))
      rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right, ← Finset.range_val, ← Finset.sum_eq_multiset_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_comm 2, this]
      simp)
    ⟨y.roots, by simp, Nat.cast_pos.2 (pow_pos h.pos k), by simp [h.fricke.1], 0, Λ, c.1, c.2.1, fun s hs => by
      rw [Multiset.map_map]; exact L ▸ (euler_iff sy ..).1 (c.2.2 s hs)⟩
  have h4 (p : ℕ) (hp : p.Prime) : x.β p = β p := by rw [h3 p _ (residueCard_placeOfPrime ⟨p, hp⟩), sy ⟨p, hp⟩]; exact congrFun L _
  have h1 : x.f = N ^ k := Nat.cast_injective h1
  exact ⟨x, s, h1, h2, gd.mono fun p u hp => by rw [h4 p hp, (u hp).2.1, MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).2 (h1 ▸ (u hp).2.2.pow_right k))], fun p hp => (h4 p hp).trans (congrFun hβ p).symm⟩

theorem s_lift (au : ClassicalNewforms.St_auto) (h6 : St_one) (h7 : St_shift) (h11 : St_sum) (h15 : St_conj) (h20 : St_weight) : St_lift :=
  ⟨weights h7 h15 h20, fun t => ⟨ofShifts h6 h7 h11 t, powers au t (ofShifts h6 h7 h11 t)⟩⟩

end GeneralLinearForms.Least
