import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Lemmas

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Main.Top
open GeneralLinearForms.ClassicalMaassForms (CompletionRealEquiv IsAdelicMaassFunction)
open GeneralLinearForms.ClassicalHecke (HasNebentypusLevel IsLevelFunctionWithCharacter)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full Level)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open GeneralLinearForms.LaplaceEigenvalues
open GeneralLinearForms.SphericalZetaIntegral (hZ)

theorem Setup.parity [AdeleTopologyProperties ℚ] {m e : ℕ} {F : CuspEigenformOfRank ℚ m} (X : Setup F) : Parity (m + 1) X.L e ↔ ∀ x ∈ X.L, x.1 % 2 = e := by
  rw [Parity, ← X.length, List.forall_mem_iff_getElem]
  exact forall₂_congr fun i h => by rw [List.getD_eq_getElem _ _ h]
theorem unit_ae {N : ℕ} {M : (Ad ℚ)ˣ} (hN : N ≠ 0) (h : ∀ v, pv v M.val = N) : ∀ᶠ v in cofinite, ‖pv v M.val‖ = 1 :=
  have ⟨S, hS⟩ := s_ClassicalMaassForms_St_fS N hN
  S.eventually_cofinite_notMem.mono fun v hv => h v ▸ (hS v).2 hv
theorem dn_pos (m : ℕ) {k : ℕ} (h : k ≠ 0) : 0 < dn (m + 1) k := by
  rw [dn, pow_succ, ArithmeticFunction.mul_zeta_apply]
  exact Finset.sum_pos' (by simp) ⟨1, by simpa, by rw [ArithmeticFunction.isMultiplicative_zeta.pow.1]; exact one_pos⟩

theorem IsSystem.form {m l x} (h : IsSystem m l x) : ∃ χ : DirichletCharacter ℂ x.f, HasDeterminantCharacter χ x.β ∧ ∃ φ ∈ HeckeEigenpart m χ l x.β, IsMaassCuspFormGammaZero χ l φ := by
  obtain ⟨χ, c⟩ := h.char
  refine ⟨χ, c, by_contra fun z => ?_⟩
  have := h.dim _ x.pos.ne' χ
  rw [ite_eq_left ⟨dvd_rfl, c⟩, Nat.div_self x.pos, Set.finrank, Submodule.span_eq_bot.2 fun φ a => a.1.resolve_right fun y => z ⟨φ, a, y⟩, finrank_bot, dn,
    ArithmeticFunction.isMultiplicative_zeta.pow.1] at this
  exact zero_ne_one this

theorem symmetrization_eq_of_eqOn_det_pos {n N : ℕ} {φ ψ : GL (Fin (n + 1)) ℝ → ℂ} (h : CuspFn N φ) (e : ∀ x, 0 < x.val.det → ψ x = φ x) : sy ψ = φ := funext fun x => by
  have d : (x * ep).val.det = -x.val.det := by simp [ep]
  have o : φ (x * ep) = φ x := h.hn x ep 1 (by rw [one_smul]; simpa [ep] using (ep (n := n + 1)).val_inv)
  rcases lt_or_gt_of_ne ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero with c | c
  · rw [sy, ClassicalMaassForms.pl, ClassicalMaassForms.pl, ite_eq_right c.not_gt, ite_eq_left (by linarith), e _ (by linarith), o, zero_add]
  · rw [sy, ClassicalMaassForms.pl, ClassicalMaassForms.pl, ite_eq_left c, ite_eq_right (by linarith), e _ c, add_zero]

def clL {n : ℕ} {τ} (e : CompletionRealEquiv τ) : (G ℚ n → ℂ) →ₗ[ℂ] GL (Fin n) ℝ → ℂ where
  toFun := cl e
  map_add' _ _ := funext fun x => by simp only [cl, sy, ClassicalMaassForms.pl, Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := funext fun x => by simp only [cl, sy, ClassicalMaassForms.pl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

variable {m N : ℕ} (χ : DirichletCharacter ℂ N) {l : Multiset ℂ} {β β' : ℕ → Multiset ℂ} {φ : GL (Fin (m + 1)) ℝ → ℂ}
def HeckeDeterminantLinearMap (k : ℕ) : (GL (Fin (m + 1)) ℝ → ℂ) →ₗ[ℂ] GL (Fin (m + 1)) ℝ → ℂ where
  toFun := HeckeOperatorOfDeterminant χ k
  map_add' _ _ := funext fun x => by simp [HeckeOperatorOfDeterminant, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun x => by simp [HeckeOperatorOfDeterminant, Finset.mul_sum, mul_left_comm]
variable {χ}
theorem roots_iff {p b} : Roots χ p b φ ↔ ∀ j : ℕ, HeckeDeterminantLinearMap χ (p ^ j) φ = hZ b j • φ :=
  ⟨fun ⟨c, s, h⟩ => by rwa [classical_hecke_aux_three.1 _ _ _ s (s_ClassicalHecke_completeHomogeneousGeneratingSeries b)] at h, fun h => ⟨_, s_ClassicalHecke_completeHomogeneousGeneratingSeries b, h⟩⟩
open Polynomial in
theorem eq_of_hZ_eq {b b' : Multiset ℂ} (h0 : 0 ∉ b) (h0' : 0 ∉ b') (h : ∀ j : ℕ, hZ b j = hZ b' j) : b = b' := by
  have r {b : Multiset ℂ} (h0 : 0 ∉ b) : (b.map fun z => 1 - C z * X).prod.roots = b.map (·⁻¹) := by
    rw [roots_multiset_prod _ (by simp only [Multiset.mem_map, not_exists, not_and]; exact fun z _ x => by simpa using congrArg (eval 0) x), Multiset.bind_map, ← Multiset.bind_singleton]
    refine Multiset.bind_congr fun z hz => ?_
    rw [← neg_sub, roots_neg, ← C_1, roots_C_mul_X_sub_C _ fun x => h0 (x ▸ hz), mul_one]
  have c (b : Multiset ℂ) : (b.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod = Polynomial.toPowerSeries (b.map fun z => 1 - C z * X).prod := by
    rw [← coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp [coeToPowerSeries.ringHom_apply])
  have x := s_ClassicalHecke_completeHomogeneousGeneratingSeries b
  have y := s_ClassicalHecke_completeHomogeneousGeneratingSeries b'
  rw [IsInverseEulerSeries, c] at x y
  rw [funext h] at x
  exact Multiset.map_injective inv_injective (by rw [← r h0, ← r h0', coe_injective _ (left_inv_eq_right_inv ((mul_comm ..).trans x) y)])

variable (m χ) in
def W (β : ℕ → Multiset ℂ) : Submodule ℂ (GL (Fin (m + 1)) ℝ → ℂ) where
  carrier := {φ | ∀ᶠ p : ℕ in atTop, p.Prime → Roots χ p (β p) φ}
  zero_mem' := .of_forall fun _ _ => roots_iff.2 (by simp)
  add_mem' a b := (a.and b).mono fun _ x h => roots_iff.2 fun j => by rw [map_add, roots_iff.1 (x.1 h), roots_iff.1 (x.2 h), smul_add]
  smul_mem' c _ a := a.mono fun _ x h => roots_iff.2 fun j => by rw [map_smul, roots_iff.1 (x h), smul_comm]
def Sim (β β' : ℕ → Multiset ℂ) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, hZ (β p) j = hZ (β' p) j
theorem Sim.symm (h : Sim β β') : Sim β' β := h.mono fun _ x p j => (x p j).symm
theorem Sim.mem (h : Sim β β') (a : φ ∈ W m χ β') : φ ∈ W m χ β := (h.and a).mono fun _ x p => roots_iff.2 fun j => x.1 p j ▸ roots_iff.1 (x.2 p) j
theorem indep (h : φ ∈ W m χ β) (s : φ ∈ Submodule.span ℂ {ψ | ∃ β', ¬ Sim β β' ∧ ψ ∈ W m χ β'}) : φ = 0 := by
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 s
  choose b hb hg using fun i => (g i).2
  clear s
  generalize (Finset.univ : Finset (Fin n)) = t at h ⊢
  induction t using Finset.induction_on generalizing c with
  | empty => rfl
  | insert i t hi ih =>
    obtain ⟨p, x, y, z⟩ := ((not_eventually.1 (hb i)).and_eventually (Eventually.and h (eventually_all.2 hg))).exists
    obtain ⟨hp, j, hj⟩ : p.Prime ∧ ∃ j : ℕ, hZ (β p) j ≠ hZ (b i p) j := by simpa using x
    have e : (hZ (β p) j - hZ (b i p) j) • ∑ k ∈ insert i t, c k • (g k).1 = ∑ k ∈ t, (c k * (hZ (b k p) j - hZ (b i p) j)) • (g k).1 := by
      rw [sub_smul, ← roots_iff.1 (y hp), map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hi, map_smul, roots_iff.1 (z i hp), smul_comm, sub_self, zero_add]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, roots_iff.1 (z k hp), mul_smul, sub_smul, smul_sub, smul_comm (c k) (hZ (b i p) j)]
    exact (smul_eq_zero.1 (e.trans (ih _ (e ▸ (W m χ β).smul_mem _ h)))).resolve_left (sub_ne_zero.2 hj)
theorem pick {A : (ℕ → Multiset ℂ) → Set (GL (Fin (m + 1)) ℝ → ℂ)} (hA : ∀ b, A b ⊆ W m χ b) (h : φ ∈ W m χ β) (s : φ ∈ Submodule.span ℂ {ψ | ∃ b, ψ ∈ A b}) :
    φ ∈ Submodule.span ℂ {ψ | ∃ b, Sim β b ∧ ψ ∈ A b} := by
  have := Submodule.span_mono (t := {ψ | ∃ b, Sim β b ∧ ψ ∈ A b} ∪ {ψ | ∃ b, ¬ Sim β b ∧ ψ ∈ W m χ b}) (by rintro ψ ⟨b, x⟩; exact (em (Sim β b)).imp (⟨b, ·, x⟩) (⟨b, ·, hA b x⟩)) s
  rw [Submodule.span_union] at this
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 this
  rwa [indep (((W m χ β).add_mem_iff_right (Submodule.span_le.2 (by rintro ψ ⟨b, u, v⟩; exact u.mem (hA b v)) hx)).1 h) hy, add_zero]

theorem IsSystem.eq {x y : Data} (hx : IsSystem m l x) (hy : IsSystem m l y) (h : Sim x.β y.β) : x = y := by
  have key {x y : Data} (hx : IsSystem m l x) (hy : IsSystem m l y) (h : Sim x.β y.β) : y.f ∣ x.f := by
    obtain ⟨χ, c⟩ := hx.char
    have := hx.dim _ x.pos.ne' χ
    rw [show HeckeEigenpart m χ l x.β = HeckeEigenpart m χ l y.β from Set.ext fun _ => and_congr_right' ⟨h.symm.mem, h.mem⟩, hy.dim _ x.pos.ne', ite_eq_left (And.intro dvd_rfl c), Nat.div_self x.pos] at this
    exact by_contra fun z => (dn_pos m one_ne_zero).ne (by rwa [ite_eq_right fun w => z w.1] at this)
  have f := Nat.dvd_antisymm (key hy hx h.symm) (key hx hy h)
  obtain ⟨χ, -, φ, a, b⟩ := hx.form
  have n : φ ≠ 0 := b.2.1.2.2.1.ne
  obtain ⟨p1, r1⟩ := hx.eigen _ x.pos.ne' χ φ a
  obtain ⟨p2, r2⟩ := hy.eigen _ x.pos.ne' χ φ ⟨a.1, h.symm.mem a.2⟩
  have e : x.e = y.e := by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 n
    have := mul_right_cancel₀ hg ((p1 g).symm.trans (p2 g))
    have := x.le; have := y.le
    interval_cases x.e <;> interval_cases y.e <;> norm_num at *
  have : x.β = y.β := funext fun p => by
    by_cases hp : p.Prime
    · refine eq_of_hZ_eq (hx.roots p hp).1 (hy.roots p hp).1 fun j => smul_left_injective ℂ n ((roots_iff.1 (r1 p hp ?_).1 j).symm.trans (roots_iff.1 (r2 p hp ?_).1 j)) <;>
        simp [← f, Nat.div_self x.pos, hp.ne_one]
    · rw [x.off p hp, y.off p hp]
  cases x; cases y; simp_all

theorem rank_sum (hN : N ≠ 0) [FiniteDimensional ℂ (Submodule.span ℂ (Space m χ l))] (T : Finset Data) (h : ∀ x ∈ T, IsSystem m l x ∧ x.f ∣ N ∧ HasDeterminantCharacter χ x.β) :
    Module.finrank ℂ (Submodule.span ℂ (⋃ x ∈ T, HeckeEigenpart m χ l x.β)) = ∑ x ∈ T, dn (m + 1) (N / x.f) := by
  induction T using Finset.induction_on with
  | empty => rw [show (⋃ x ∈ (∅ : Finset Data), HeckeEigenpart m χ l x.β) = ∅ by simp, Submodule.span_empty, finrank_bot, Finset.sum_empty]
  | insert x T hx ih =>
    obtain ⟨⟨s, c⟩, h⟩ := (Finset.forall_mem_insert ..).1 h
    have : FiniteDimensional ℂ (Submodule.span ℂ (HeckeEigenpart m χ l x.β)) := Submodule.finiteDimensional_of_le (Submodule.span_mono fun _ => And.left)
    have : FiniteDimensional ℂ (Submodule.span ℂ (⋃ x ∈ T, HeckeEigenpart m χ l x.β)) := Submodule.finiteDimensional_of_le (Submodule.span_mono (Set.iUnion₂_subset fun _ _ _ => And.left))
    have d := s.dim N hN χ
    rw [ite_eq_left c, Set.finrank] at d
    rw [Finset.set_biUnion_insert, Submodule.span_union, Finset.sum_insert hx, ← ih h, ← d, ← Submodule.finrank_sup_add_finrank_inf_eq,
      (Submodule.eq_bot_iff (Submodule.span ℂ (HeckeEigenpart m χ l x.β) ⊓ Submodule.span ℂ (⋃ x ∈ T, HeckeEigenpart m χ l x.β))).2 fun φ a => indep (χ := χ) (β := x.β) (Submodule.span_le.2 (fun _ => And.right) a.1)
        (Submodule.span_mono (Set.iUnion₂_subset fun y hy ψ b => by exact ⟨y.β, fun z => hx (s.eq (h y hy).1 z ▸ hy), b.2⟩) a.2), finrank_bot, add_zero]

end GeneralLinearForms.Least
