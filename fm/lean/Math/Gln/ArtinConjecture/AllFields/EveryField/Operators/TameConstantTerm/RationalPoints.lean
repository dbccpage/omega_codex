import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.CosetSum
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.BlockTriangular
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Function NumberField
namespace ArtinAllFields.EF.Op.Tm
open ArtinSoluble.L.Op
open ArtinSoluble.L.Op.Tm (Full mem_of_dvd away_map lat_map lat_inf)
variable {p : ℕ} [hp : Fact p.Prime] {k K V V' A L : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [AddCommGroup V] [AddCommGroup V']
  [AddCommGroup A] {a b n : ℕ} {𝔠 : Cut p}

theorem big_away {S : AddSubgroup V} (fg : S.FG) {Λ : AddSubgroup V'} (h : Full Λ) (f : V →+ V') : ∀ᶠ n in big p, ∀ x ∈ away p S, n • f x ∈ away p Λ := by
  obtain ⟨T, rfl⟩ := fg
  obtain ⟨m, m0, h⟩ := h.all fun x : T => f x
  obtain ⟨i, m, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.1.ne_one
  refine (big_dvd c).mono fun n d x ⟨j, e⟩ => ⟨i + j, ?_⟩
  have := (AddSubgroup.closure_le (Λ.comap ((p ^ i * n) • f))).2 (fun x m => mem_of_dvd (h ⟨x, m⟩) (mul_dvd_mul_left _ d.1)) e
  simpa [smul_smul, pow_add, mul_assoc, mul_comm n] using this

theorem exists_int [Module k V] [IsAddTorsionFree A] {φ : V → A} (h : IsTame p φ) : ∃ (I : Type) (_ : Fintype I) (ψ : I → V → ℤ) (r : I → A),
    (∀ i (𝒰 : Set (Submodule k V)), Good 𝔠 𝒰 φ → Good 𝔠 𝒰 (ψ i)) ∧ φ = fun x => ∑ i, ψ i x • r i := by
  obtain ⟨⟨S, hS, su⟩, Λ, hΛ, per⟩ := h
  have fin : (Set.range φ).Finite := ((ArtinSoluble.L.Op.Tm.finite_image (φ := φ) hS hΛ.full per).insert 0).subset
    (Set.range_subset_iff.2 fun x => (eq_or_ne _ _).imp_right fun n => ⟨x, su x n, rfl⟩)
  have := Module.Finite.span_of_finite ℤ fin
  let f (x) : Submodule.span ℤ (.range φ) := ⟨φ x, Submodule.subset_span ⟨x, rfl⟩⟩
  let B := Module.Free.chooseBasis ℤ (Submodule.span ℤ (.range φ))
  refine ⟨_, inferInstance, fun i => B.coord i ∘ f, (B ·), fun i 𝒰 ⟨⟨a, b⟩, c, d, e⟩ => Good.map (φ := f) ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ (B.coord i).toAddMonoidHom,
    funext fun x => (congrArg Subtype.val (B.sum_repr (f x))).symm.trans (Submodule.coe_sum ..)⟩ <;>
  simpa only [Miss, Kill, Periodic, Ne, Subtype.ext_iff, Submodule.coe_sum]

variable (K a b) in
def dirs : Module.Basis (Dir K a b) ℚ (Matrix (Fin a) (Fin b) K) := (integralBasis K).matrix _ _

theorem dirs_eq_single_integralBasis (d) : dirs K a b d = single d.1 d.2.1 (integralBasis K d.2.2) := Module.Basis.matrix_apply ..

variable (K a b n) in
def lt : AddSubgroup (Matrix (Fin a) (Fin b) K) := .closure (.range (n • dirs K a b ·))

theorem lt_eq : lt K a b n = (lt K a b 1).map (nsmulAddMonoidHom n) := by simp [lt, AddMonoidHom.map_closure, ← Set.range_comp']

theorem mem_lt {w} : w ∈ lt K a b n ↔ ∀ r c, ∃ x : 𝓞 K, w r c = n * x := by
  have e (z : Dir K a b → ℤ) (r c) : (∑ d, z d • n • dirs K a b d) r c = n * algebraMap _ K (∑ i, z (r, c, i) • RingOfIntegers.basis K i) := by
    simp [Matrix.sum_apply, Fintype.sum_prod_type, dirs_eq_single_integralBasis, single_apply, ite_and, Finset.mul_sum, mul_left_comm]
  rw [lt, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨z, h⟩ r c => ⟨_, h ▸ e z r c⟩, fun h => ?_⟩
  choose x h using h
  exact ⟨fun d => (RingOfIntegers.basis K).repr (x d.1 d.2.1) d.2.2, Matrix.ext fun r c => by rw [e, h]; simp only [Module.Basis.sum_repr]⟩

variable (K a b) in
theorem lattice_lt (n0 : n ≠ 0) : IsLattice (lt K a b n) := by
  refine ⟨(AddSubgroup.fg_iff _).2 ⟨_, rfl, Set.finite_range _⟩, fun w => ?_⟩
  obtain ⟨m, m0, h⟩ := Full.all (P := (Int.castAddHom ℚ).range) (fun x => ⟨x.den, x.den_nz, x.num, by simp⟩) fun d => (dirs K a b).repr w d / n
  refine ⟨m, m0, ?_⟩
  rw [← (dirs K a b).sum_repr w, Finset.smul_sum]
  refine sum_mem fun d _ => (h d).elim fun z (e : (z : ℚ) = _) => ?_
  convert (lt K a b n).zsmul_mem (AddSubgroup.subset_closure ⟨d, rfl⟩) z using 1
  simp [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, e, mul_assoc, n0]

theorem away_lt : AddSubgroup.closure {w : Matrix (Fin a) (Fin b) K | ∀ r c, ∃ (i : ℕ) (x : 𝓞 K), p ^ i * w r c = n * x} = away p (lt K a b n) := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 fun w h => Eventually.exists (f := atTop) ?_) fun w ⟨i, h⟩ =>
    AddSubgroup.subset_closure fun r c => ⟨i, by simpa using mem_lt.1 h r c⟩
  simp only [mem_lt, eventually_all]
  intro r c
  obtain ⟨i, x, e⟩ := h r c
  refine (eventually_ge_atTop i).mono fun j l => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨p ^ j * x, by simp; linear_combination p ^ j * e⟩

variable {φ : SquareMatrix₁₃ (a + b) K → A} {φ' : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K → A}

theorem big_term (h : IsTame p φ) : ∀ᶠ n in big p, (∀ d l, φ ((rad (n • dirs K a b d)).val * l) = φ l) ∧ (∀ w ∈ away p (lt K a b n), Periodic φ (tri 0 w)) ∧
    ∀ l, ∃ y, HasCosetSum (away p (lt K a b n)) (fun w => φ (tri l w)) y := by
  obtain ⟨⟨S, hS, su⟩, Λ, hΛ, per⟩ := h
  filter_upwards [big_dvd hp.1.not_dvd_one, big_away (lattice_lt K a b one_ne_zero).fg hΛ.full (blockTriangularLinear ℕ K a b ∘ₗ .inr ..).toAddMonoidHom,
    eventually_all.2 fun d => big_away (p := p) hS.fg hΛ.full (.mulLeft (tri 0 (dirs K a b d)))] with n c h h'
  have n0 : n ≠ 0 := by rintro rfl; simp at c
  have pe : ∀ w ∈ away p (lt K a b n), Periodic φ (tri 0 w) := fun w ⟨i, m⟩ => by
    rw [lt_eq] at m
    obtain ⟨x, m, e : n • x = _⟩ := m
    obtain ⟨j, m : p ^ j • n • tri 0 x ∈ Λ⟩ := h x ⟨0, by simpa⟩
    exact per _ ⟨j + i, by simpa only [pow_add, mul_smul, tri_smul, smul_zero, e] using m⟩
  refine ⟨fun d l => ?_, pe, fun l => ?_⟩
  · have e : (rad (n • dirs K a b d)).val * l = l + n • (tri 0 (dirs K a b d) * l) := by
      rw [← smul_mul_assoc, ← one_add_mul, ← tri_one, tri_smul, tri_add]; simp [rad]
    by_cases z : φ l = 0
    · by_contra ne
      have := h' d _ (su _ (z ▸ ne))
      rw [AddMonoidHom.coe_mulLeft, ← mul_assoc, show tri 0 (dirs K a b d) * (rad _).val = tri 0 (dirs K a b d) by simp [rad, tri_mul]] at this
      exact ne (e ▸ per _ this l)
    · exact e ▸ per _ (h' d l (su l z)) l
  have fin := ArtinSoluble.L.Op.Tm.finite_image (m := p) (φ := QuotientAddGroup.mk (s := away p (lt K a b n))) (lat_map hS (ur K a b) fun w => ⟨_, ur_tri_eq_self 0 w⟩)
    (lattice_lt K a b n0).full fun w m x => by simpa
  exact ⟨_, .mk (fun w m x => by simpa only [tri_add, add_zero] using pe w m (tri l x)) fun w z => fin.mem_toFinset.2
    ⟨_, away_map (ur K a b) (fun x => AddSubgroup.mem_map_of_mem _) (su _ z), by simp⟩⟩

theorem kill_equiv [Module k V] [Module k V'] {U : Submodule k V} {φ : V → A} {c} (e : V' ≃ₗ[k] V) : Kill c U φ → Kill c (U.comap e.toLinearMap) (φ ∘ e) :=
  fun ⟨r, n, u, h, s⟩ => ⟨r, n, e.symm ∘ u, fun i => ⟨by simpa using (h i).1, fun x => by simpa using (h i).2 (e x)⟩, fun x => by simpa using s (e x)⟩

theorem good_term [Fintype L] [Nontrivial L] (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) (g : ∀ U ∈ inner k e, Good 𝔠 {U} φ) {H}
    (h : ∀ l, HasCosetSum H (fun w => φ (tri l w)) (φ' l)) : Good 𝔠 (ArtinSoluble.L.Op.Tm.axes k L) (φ' ∘ e.equivFun.symm) := by
  have g₁ (i : L) := g _ ⟨{i}, Set.singleton_ne_empty _, Set.singleton_ne_univ _, rfl⟩
  obtain ⟨⟨S, hS, su⟩, Λ, hΛ, per⟩ := (g₁ (Classical.arbitrary L)).tame
  have z {l} (z : ∀ w, φ (tri l w) = 0) : φ' l = 0 := (h l).unique (by simpa only [z] using HasCosetSum.zero)
  have pe {l w} (z : Periodic φ (tri l w)) : Periodic φ' l := fun x => ((h _).shift w).unique (by simpa only [← tri_add, z _] using h x)
  have lS := lat_map hS (dg K a b) fun l => ⟨_, diagonalBlocks_blockTriangular l 0⟩
  have sm {Λ : AddSubgroup (SquareMatrix₁₃ (a + b) K)} (hΛ : IsLattice Λ) (c) : ∃ Λ', IsLattice Λ' ∧ ∀ l ∈ away c Λ', tri l 0 ∈ away c Λ :=
    let f := (blockTriangularLinear ℕ K a b ∘ₗ .inl ..).toAddMonoidHom
    ⟨_, lat_inf lS (Full.comap hΛ.full f), fun _ => away_map f fun _ h => h.2⟩
  have t : IsTame p (φ' ∘ e.equivFun.symm) := ArtinSoluble.L.Op.Tm.tame_comp e.equivFun.symm.toAddEquiv ⟨⟨_, lS, fun l n => by
    obtain ⟨w, n⟩ := not_forall.1 (mt z n)
    exact diagonalBlocks_blockTriangular l w ▸ away_map (dg K a b) (fun x => AddSubgroup.mem_map_of_mem _) (su _ n)⟩, (sm hΛ p).imp fun _ => .imp_right fun h l m => pe (per _ (h l m))⟩
  have mem (T u) : e.equivFun.symm u ∈ Submodule.span k (e '' T) ↔ ∀ j, u j ≠ 0 → j ∈ T := by
    obtain ⟨x, rfl⟩ := e.equivFun.surjective u
    rw [LinearEquiv.symm_apply_apply]; simp [e.mem_span_image, Set.subset_def]
  have ms (i) : Miss 𝔠.d (LinearMap.ker (.proj i : (L → k) →ₗ[k] k)) (φ' ∘ e.equivFun.symm) := by
    obtain ⟨Λ, hΛ, m⟩ := (g _ ⟨{i}ᶜ, by simp, by simp, rfl⟩).miss _ rfl
    obtain ⟨Λ', l, le⟩ := sm hΛ 𝔠.d
    refine (ArtinSoluble.L.Op.Tm.miss_comp (U := .span k (e '' {i}ᶜ)) e.equivFun.symm ⟨Λ', l, fun u hu x hx => z fun w => ?_⟩).imp
      fun _ => .imp_right fun h u (m : u i = 0) => h u ((mem _ u).2 fun j n (e : j = i) => n (e ▸ m))
    simpa only [tri_add, add_zero] using m _ (mem_above.2 ⟨u, hu, w, rfl⟩) _ (le x hx)
  refine ⟨t, (ms (Classical.arbitrary L)).imp fun _ => .imp_right fun h u m => h u (bot_le (α := Submodule k _) m), Set.forall_mem_range.2 ms, fun 𝒯 le ne => ?_⟩
  obtain ⟨x, m, ne⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨i, ne⟩ := ne_iff.1 ne
  refine (kill_equiv (U := .span k (e '' {i})) e.equivFun.symm ?_).mono t (le_sInf fun U hU u hu => ?_) dvd_rfl
  · obtain ⟨r, n, u, hu, s⟩ := (g₁ i).kill _ le_rfl (by
      rw [sInf_singleton]
      exact fun z => (span_le_span e (T' := ∅)).1 (above_le.1 (z.le.trans bot_le)) rfl)
    rw [sInf_singleton] at hu
    choose l m w e using fun j => mem_above.1 (hu j).1
    simp only [← e, tri_smul] at hu s
    have ts (l : Fin n → SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) (w : Fin n → _) : ∑ i, tri (l i) (w i) = tri (∑ i, l i) (∑ i, w i) :=
      (map_sum (blockTriangularLinear ℕ K a b) (fun i => (l i, w i)) _).symm.trans (by rw [← prod_mk_sum]; rfl)
    refine ⟨r, n, l, fun j => ⟨m j, pe (hu j).2⟩, fun x => (HasCosetSum.sum _ fun c : Fin n → Fin _ => (h _).shift (∑ j, (c j).1 • w j)).unique ?_⟩
    simpa only [← tri_add, ← ts, s] using HasCosetSum.zero
  · obtain ⟨j, rfl⟩ := le hU
    by_contra n
    obtain rfl : j = i := (mem _ u).1 hu j n
    exact ne (sInf_le hU m)

end ArtinAllFields.EF.Op.Tm
