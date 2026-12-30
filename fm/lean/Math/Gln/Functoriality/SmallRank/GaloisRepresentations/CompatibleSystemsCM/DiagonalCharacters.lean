import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.FiniteOrderTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CrystallineInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.GrowingPrimeSet
section
open Polynomial
open scoped Matrix
noncomputable section
namespace DerivedPatching.DiagonalCharacterPair
variable {l : ℕ} [Fact l.Prime] {Γ K : Type} [Group Γ] [Field K]

theorem fix_mem (i : ZMod l →+* K) {x : K} (h : x ^ l = x) : ∃ z, i z = x := by
  classical
  have pl := (Fact.out : l.Prime)
  set f : K[X] := X ^ l - X with hf
  have d1 : f.natDegree = l := by
    rw [hf]; exact natDegree_sub_eq_left_of_natDegree_lt (by simpa using pl.one_lt)|>.trans (by simp)
  have f0 : f ≠ 0 := fun e => by rw [e] at d1; simp at d1; exact pl.ne_zero d1.symm
  have mr : ∀ y : K, y ^ l = y → y ∈ f.roots := fun y hy => (mem_roots f0).2 (by simp [hf, IsRoot, hy])
  have sub : (Finset.univ.image i) ⊆ f.roots.toFinset := fun y hy => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    exact Multiset.mem_toFinset.2 (mr _ (by rw [← map_pow, ZMod.pow_card]))
  have c1 : (Finset.univ.image i).card = l := by
    rw [Finset.card_image_of_injective _ i.injective, Finset.card_univ, ZMod.card]
  have c2 : f.roots.toFinset.card ≤ l :=
    (Multiset.toFinset_card_le _).trans ((card_roots' f).trans d1.le)
  have e := Finset.eq_of_subset_of_card_le sub (by omega)
  have : x ∈ Finset.univ.image i := e ▸ Multiset.mem_toFinset.2 (mr x h)
  obtain ⟨z, -, hz⟩ := Finset.mem_image.1 this
  exact ⟨z, hz⟩

variable [CharP K l]
theorem conj_root (i : ZMod l →+* K) {x y : K} {t D : ZMod l} (h1 : x + y = i t) (h2 : x * y = i D) :
    x ^ l = x ∨ x ^ l = y := by
  have e : x ^ 2 - i t * x + i D = 0 := by rw [← h1, ← h2]; ring
  have := congrArg (frobenius K l) e
  simp only [map_sub, map_add, map_mul, map_pow, map_zero, frobenius_def] at this
  rw [← map_pow i t, ← map_pow i D, ZMod.pow_card, ZMod.pow_card, ← h1, ← h2] at this
  have e2 : (x ^ l - x) * (x ^ l - y) = 0 := by
    linear_combination this
  rcases mul_eq_zero.1 e2 with h | h
  · exact .inl (sub_eq_zero.1 h)
  · exact .inr (sub_eq_zero.1 h)

theorem fix_or (H : Subgroup Γ) (i : ZMod l →+* K) {d e : Γ → K} (dm : ∀ a ∈ H, ∀ b ∈ H, d (a * b) = d a * d b)
    (em : ∀ a ∈ H, ∀ b ∈ H, e (a * b) = e a * e b) (d0 : ∀ a ∈ H, d a ≠ 0) (e0 : ∀ a ∈ H, e a ≠ 0)
    (ds : ∀ a ∈ H, ∃ t D : ZMod l, d a + e a = i t ∧ d a * e a = i D) :
    (∀ a ∈ H, d a ^ l = d a) ∨ ∀ a ∈ H, d a ^ l = e a := by
  have key : ∀ a ∈ H, d a ^ l = d a ∨ d a ^ l = e a := fun a ha => by
    obtain ⟨t, D, h1, h2⟩ := ds a ha
    exact conj_root i h1 h2
  by_contra hn
  push Not at hn
  obtain ⟨⟨g, hg, h1⟩, h, hh, h2⟩ := hn
  have a1 := (key g hg).resolve_left h1
  have a2 := (key h hh).resolve_right h2
  rcases key _ (mul_mem hg hh) with a3 | a3
  · rw [dm _ hg _ hh, mul_pow, a2] at a3
    exact h1 (mul_right_cancel₀ (d0 h hh) a3)
  · rw [dm _ hg _ hh, em _ hg _ hh, mul_pow, a1] at a3
    exact h2 (mul_left_cancel₀ (e0 g hg) a3)

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
variable {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}

abbrev ii (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := ModularityOverCMFields.FiniteOrderCorrection.zr l

theorem reduction_mod_isHom (h : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) : IsHom (Gal k) (md ρ) := fun x hx y hy => by
  have mi : Function.Injective (Matrix.GeneralLinearGroup.map (ii l) : GL (Fin 2) (ZMod l) → _) := fun a b e =>
    Units.ext (Matrix.ext fun x y => (ii l).injective (congrArg (fun M : GL (Fin 2) (kl l) => M.val x y) e))
  exact mi (by
    rw [map_mul, ← TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map, ← TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map, ← TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map, AutomorphyLiftingStatement.red, AutomorphyLiftingStatement.red, AutomorphyLiftingStatement.red, h.rep.1 x hx y hy, map_mul])

theorem reduction_mod_factors_through_finite (h : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, md ρ g = 1 := by
  have e : ∀ (g : G) i j, ((gen (repOverIntegralClosure ρ) g).val - 1) i j =
      algebraMap ℚ_[l] (Ql l) (((((ρ g).val - 1) i j : ℤ_[l])) : ℚ_[l]) := fun g i j => by
    by_cases c : i = j
    · subst c; simp [gen, repOverIntegralClosure, zO]; rfl
    · simp [gen, repOverIntegralClosure, zO, c]; rfl
  have o : repOverIntegralClosure ρ 1 = 1 := by
    have := h.rep.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have c : Continuous fun g : Gal k => (gen (repOverIntegralClosure ρ) g).val := h.rep.2.domRestrict
  obtain ⟨N, hN, fz⟩ := EllipticTateModule.ImaginaryQuadraticHeckeChar.small_N (k := k) (s := {g | ∀ i j, ‖((gen (repOverIntegralClosure ρ) g).val - 1) i j‖ < 1})
    (IsOpen.mem_nhds (by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt ((c.sub continuous_const).matrix_elem i j).norm continuous_const) fun i j => by
      simp [gen, o])
  refine ⟨N, hN, fun g hg => Units.ext (Matrix.ext fun i j => ?_)⟩
  have h0 : PadicInt.toZMod (((ρ g).val - 1) i j) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    have := fz ⟨g, hg.1⟩ hg.2 i j
    rw [e, norm_algebraMap'] at this
    exact PadicInt.mem_nonunits.2 this
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
  show ((ρ g).val.map PadicInt.toZMod) i j = _
  rw [Matrix.map_apply, h0]
  by_cases e : i = j
  · subst e; simp
  · simp [e]

def TT (X : GL (Fin 2) (kl l)) (ρ : Rep 2 ℤ_[l]) (g : G) : GL (Fin 2) (kl l) := X * red (repOverIntegralClosure ρ) g * X⁻¹
variable {X : GL (Fin 2) (kl l)}
theorem tt_mul (h : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) {x y : G} (hx : x ∈ Gal k) (hy : y ∈ Gal k) :
    TT X ρ (x * y) = TT X ρ x * TT X ρ y := by
  simp only [TT, AutomorphyLiftingStatement.red, h.rep.1 x hx y hy, map_mul]; group
theorem tt_tr (g : G) : (TT X ρ g).val.trace = ii l (md ρ g).val.trace := by
  rw [TT, show (X * red (repOverIntegralClosure ρ) g * X⁻¹).val.trace = (red (repOverIntegralClosure ρ) g).val.trace from Matrix.trace_units_conj X _,
    TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map (ii l)]
  simp [Matrix.trace_fin_two]
theorem tt_det (g : G) : (TT X ρ g).val.det = ii l (md ρ g).val.det := by
  rw [TT, show (X * red (repOverIntegralClosure ρ) g * X⁻¹).val.det = (red (repOverIntegralClosure ρ) g).val.det from Matrix.det_units_conj X _,
    TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map (ii l)]
  simp [Matrix.det_fin_two]
end DerivedPatching.DiagonalCharacterPair
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
noncomputable section
namespace DerivedPatching.DiagonalCharacterPair
variable {l : ℕ} [Fact l.Prime] {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}
  {X : GL (Fin 2) (kl l)}

theorem mul_d (h : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) (st : ∀ g ∈ Gal k, (TT X ρ g).val 1 0 = 0) :
    (∀ x ∈ Gal k, ∀ y ∈ Gal k, (TT X ρ (x * y)).val 0 0 = (TT X ρ x).val 0 0 * (TT X ρ y).val 0 0) ∧
    ∀ x ∈ Gal k, ∀ y ∈ Gal k, (TT X ρ (x * y)).val 1 1 = (TT X ρ x).val 1 1 * (TT X ρ y).val 1 1 := by
  constructor <;> intro x hx y hy <;> rw [tt_mul h hx hy] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, st x hx, st y hy]

theorem sum_d (g : G) : (TT X ρ g).val 0 0 + (TT X ρ g).val 1 1 = ii l (md ρ g).val.trace := by
  rw [← tt_tr (X := X), Matrix.trace_fin_two]
theorem prod_d {g : G} (s : (TT X ρ g).val 1 0 = 0) :
    (TT X ρ g).val 0 0 * (TT X ρ g).val 1 1 = ii l (md ρ g).val.det := by
  rw [← tt_det (X := X), Matrix.det_fin_two, s]; ring
theorem det_reduction_mod_eq_toZMod (g : G) : (md ρ g).val.det = PadicInt.toZMod (ρ g).val.det := by
  show ((ρ g).val.map _).det = _
  simp [Matrix.det_fin_two]
theorem trace_md_eq_toZMod_trace (g : G) : (md ρ g).val.trace = PadicInt.toZMod (ρ g).val.trace := by
  show ((ρ g).val.map _).trace = _
  simp [Matrix.trace_fin_two]
theorem det_unit (h : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) {g : G} (hg : g ∈ Gal k) :
    (md ρ g).val.det * (um l (ez l g) : ZMod l) = 1 := by
  have := congrArg PadicInt.toZMod (h.det g hg)
  rw [map_mul, map_pow, pow_one, map_one, ← det_reduction_mod_eq_toZMod] at this
  exact this

theorem trace_eq_one_add_det_on_inertia : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (lam : M →+* ℚ_[l])
    (ρ : Rep 2 ℤ_[l]) (X : GL (Fin 2) (kl l)), C < l → FiniteDimensional ℚ k → SplC l k → CrystallineSystemMemberOddWeight 1 k M a B lam ρ →
    (∀ g ∈ Gal k, (TT X ρ g).val 1 0 = 0) → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P,
      (md ρ g).val.trace = 1 + (md ρ g).val.det := by
  obtain ⟨C, hC⟩ := TotallyRealModularity.G.inU 1 0 one_pos
  refine ⟨C, fun l _ k M a B lam ρ X hl fd hs h st P hP hlP g hg => ?_⟩
  have c := (hC l k P ρ hl fd hP hlP (hs P hP hlP) ⟨fun a ha b hb => h.rep.1 a ha.2 b hb.2, h.rep.2.mono fun g hg => hg.2⟩
    (h.cr P hP hlP).1 (h.cr P hP hlP).2).2 X (fun g hg => st g hg.2) g hg
  have := congrArg (Polynomial.eval 1) c
  rw [Matrix.charpoly_fin_two] at this
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, sub_self, zero_mul, one_pow, mul_one] at this
  linear_combination -this

theorem two_unit (hl : 2 < l) : ∃ u : ℤ_[l]ˣ, um l u ≠ 1 := by
  have h2 : (2 : ZMod l) ≠ 0 := fun e => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast e))
    omega
  have u : IsUnit (2 : ℤ_[l]) := by
    by_contra c
    have := (PadicInt.ker_toZMod (p := l)) ▸ (show (2 : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] from c)
    exact h2 (by simpa [map_ofNat] using (map_ofNat (PadicInt.toZMod (p := l)) 2).symm.trans (RingHom.mem_ker.1 this))
  refine ⟨u.unit, fun e => ?_⟩
  have e2 := congrArg Units.val e
  have e3 : (2 : ZMod l) = 1 := (map_ofNat (PadicInt.toZMod (p := l)) 2).symm.trans e2
  exact one_ne_zero (α := ZMod l) (by linear_combination e3)

theorem exists_w (hl : 2 < l) (hs : SplC l k) (h : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) (st : ∀ g ∈ Gal k, (TT X ρ g).val 1 0 = 0)
    (tr1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, (md ρ g).val.trace = 1 + (md ρ g).val.det) :
    ∃ w : G → ZMod l, ∀ g ∈ Gal k, ii l (w g) = (TT X ρ g).val 0 0 := by
  have := TotallyRealModularity.CrystallineReductionInertia.chK (l := l)
  have nz : ∀ g ∈ Gal k, (TT X ρ g).val 0 0 * (TT X ρ g).val 1 1 ≠ 0 := fun g hg e => by
    rw [prod_d (st g hg)] at e
    have := det_unit h hg
    rw [(map_eq_zero _).1 e, zero_mul] at this
    exact zero_ne_one this
  rcases fix_or (Gal k) (ii l) (mul_d h st).1 (mul_d h st).2 (fun g hg => left_ne_zero_of_mul (nz g hg))
    (fun g hg => right_ne_zero_of_mul (nz g hg)) (fun g hg => ⟨_, _, sum_d g, prod_d (st g hg)⟩) with c | c
  · have : ∀ g, ∃ z, g ∈ Gal k → ii l z = (TT X ρ g).val 0 0 := fun g => by
      by_cases hg : g ∈ Gal k
      · obtain ⟨z, e⟩ := fix_mem (ii l) (c g hg)
        exact ⟨z, fun _ => e⟩
      · exact ⟨0, fun e => absurd e hg⟩
    choose w hw using this
    exact ⟨w, hw⟩
  · exfalso
    obtain ⟨P, hP, hlP, -⟩ := EllipticTateModule.DihedralCaseInduction.exists_P (l := l) (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql l).toRingHom
    obtain ⟨u, hu⟩ := two_unit hl
    obtain ⟨g, hgI, rfl⟩ := EllipticTateModule.ine.2.1 l P hP hlP u
    have hg : g ∈ Gal k := hs P hP hlP (Ine_le_Dec P hgI)
    have e1 := sum_d (X := X) (ρ := ρ) g
    have e2 := prod_d (st g hg)
    have e3 := c g hg
    rw [tr1 P hP hlP g hgI, map_add, map_one] at e1
    generalize (TT X ρ g).val 0 0 = x at *
    generalize (TT X ρ g).val 1 1 = y at *
    have d1 : (md ρ g).val.det = 1 := (ii l).injective (by
      rw [map_one]
      have e4 : (x - 1) * (y - 1) = 0 := by linear_combination e2 - e1
      rcases mul_eq_zero.1 e4 with e5 | e5
      · rw [sub_eq_zero.1 e5, one_pow] at e3
        rw [← e2, sub_eq_zero.1 e5, ← e3, one_mul]
      · have e6 : x = ii l (md ρ g).val.det := by rw [sub_eq_zero.1 e5] at e1; linear_combination e1
        rw [e6, ← map_pow, ZMod.pow_card, sub_eq_zero.1 e5] at e3
        exact e3)
    have := det_unit h hg
    rw [d1, one_mul] at this
    exact hu (Units.ext this)
end DerivedPatching.DiagonalCharacterPair
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsOpenKernelHom)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
noncomputable section
namespace DerivedPatching.DiagonalCharacterPair
variable {l : ℕ} [Fact l.Prime] {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}
  {X : GL (Fin 2) (kl l)}

structure ReducibleMemberCharacters (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (χ : G → (ZMod l)ˣ) :
    Prop where
  hom : IsHom (Gal k) χ
  fz : IsOpenKernelHom (Gal k) χ
  unr : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
  frob : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (l : Zb) ∉ P → IsFrob k P φ → ∃ A : ℤ_[l],
    (A : ℚ_[l]) = lam (a P) ∧ (χ φ : ZMod l) ^ 2 - PadicInt.toZMod A * (χ φ : ZMod l) + normOfPlaceUnder k P = 0
  ine : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, χ g = 1 ∨ χ g = um l (ez l g)

theorem exists_reducibleMemberCharacters (hl : 2 < l) (hfd : FiniteDimensional ℚ k) (hs : SplC l k) (h : CrystallineSystemMemberOddWeight 1 k M a B lam ρ)
    (st : ∀ g ∈ Gal k, (TT X ρ g).val 1 0 = 0)
    (tr1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, (md ρ g).val.trace = 1 + (md ρ g).val.det) :
    ∃ χ, ReducibleMemberCharacters k M a B l lam χ := by
  obtain ⟨w, hw⟩ := exists_w hl hs h st tr1
  have ij := (ii l).injective
  have wm : ∀ x ∈ Gal k, ∀ y ∈ Gal k, w (x * y) = w x * w y := fun x hx y hy => ij (by
    rw [map_mul, hw _ (mul_mem hx hy), hw _ hx, hw _ hy, (mul_d h st).1 x hx y hy])
  have w2 : ∀ g ∈ Gal k, w g ^ 2 - (md ρ g).val.trace * w g + (md ρ g).val.det = 0 := fun g hg => ij (by
    simp only [map_add, map_sub, map_mul, map_pow, map_zero]
    rw [hw g hg, ← sum_d (X := X), ← prod_d (st g hg)]; ring)
  have w0 : ∀ g ∈ Gal k, w g ≠ 0 := fun g hg e => by
    have e1 := w2 g hg
    have e2 := det_unit h hg
    rw [e] at e1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self, zero_add] at e1
    rw [e1, zero_mul] at e2
    exact zero_ne_one e2
  have w1 : ∀ g ∈ Gal k, md ρ g = 1 → w g = 1 := fun g hg e => ij (by
    rw [hw g hg, map_one, TT, TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map (ii l), e]; simp)
  let ψ : G → (ZMod l)ˣ := fun g => if hz : w g = 0 then 1 else Units.mk0 _ hz
  have hψ : ∀ g ∈ Gal k, (ψ g : ZMod l) = w g := fun g hg => by simp [ψ, w0 g hg]
  have hh : IsHom (Gal k) ψ := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, hψ _ (mul_mem hx hy), hψ _ hx, hψ _ hy, wm x hx y hy])
  have hχ : IsHom (Gal k) fun g => (ψ g)⁻¹ := fun x hx y hy => by
    show (ψ (x * y))⁻¹ = _
    rw [hh x hx y hy, mul_inv]
  have m1 : md ρ 1 = 1 := by
    have := reduction_mod_isHom h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have c1 : ∀ g ∈ Gal k, md ρ g = 1 → (ψ g)⁻¹ = 1 := fun g hg e => inv_eq_one.2 (Units.ext (by
    rw [hψ g hg, w1 g hg e, Units.val_one]))
  obtain ⟨N, hN, hfz⟩ := reduction_mod_factors_through_finite h
  refine ⟨fun g => (ψ g)⁻¹, hχ, ⟨hχ, N, hN, fun g hg => c1 g hg.1 (hfz g hg)⟩, fun P hP ho hlP g hg => c1 g hg.2 ?_, ?_, ?_⟩
  · show Matrix.GeneralLinearGroup.map _ _ = 1
    rw [(h.frob P hP ho hlP).1 g hg, map_one]
  · intro P φ hP ho hlP hφ
    have hk : φ⁻¹ ∈ Gal k := inv_mem hφ.1
    have e1 : (ψ φ)⁻¹ = ψ φ⁻¹ := inv_eq_of_mul_eq_one_right (Units.ext (by
      rw [Units.val_mul, hψ _ hφ.1, hψ _ hk, ← wm _ hφ.1 _ hk, mul_inv_cancel, w1 1 (one_mem _) m1, Units.val_one]))
    have e2 : (um l (ez l φ) : ZMod l) = normOfPlaceUnder k P := by
      show PadicInt.toZMod _ = _
      rw [TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob hfd hP hlP hφ]; simp
    have e3 := det_unit h hφ.1
    have e4 : (md ρ φ).val.det * (md ρ φ⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, ← reduction_mod_isHom h _ hφ.1 _ hk, mul_inv_cancel, m1]; simp
    have e5 : (md ρ φ⁻¹).val.det = normOfPlaceUnder k P := by
      rw [← e2]; linear_combination (um l (ez l φ) : ZMod l) * e4 - (md ρ φ⁻¹).val.det * e3
    refine ⟨(ρ φ⁻¹).val.trace, (h.frob P hP ho hlP).2 φ hφ, ?_⟩
    have := w2 _ hk
    rw [e5, trace_md_eq_toZMod_trace, ← hψ _ hk, ← e1] at this
    exact this
  · intro P hP hlP g hg
    have hk : g ∈ Gal k := hs P hP hlP (Ine_le_Dec P hg)
    have e1 := w2 g hk
    rw [tr1 P hP hlP g hg] at e1
    have e2 : (w g - 1) * (w g - (md ρ g).val.det) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 e2 with e | e
    · exact .inl (inv_eq_one.2 (Units.ext (by rw [hψ g hk, sub_eq_zero.1 e, Units.val_one])))
    · exact .inr (inv_eq_of_mul_eq_one_right (Units.ext (by
        rw [Units.val_mul, hψ g hk, sub_eq_zero.1 e, Units.val_one, det_unit h hk])))
end DerivedPatching.DiagonalCharacterPair
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField EllipticTateModule.ResidualFullImage
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsOpenKernelHom)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
noncomputable section
namespace DerivedPatching.DiagonalCharacterPair
variable {l : ℕ} [Fact l.Prime] {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]}

structure SystemInertialType (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (Φ : Finset (k →+* Qb)) (N₀ : ℕ) (l : ℕ) [Fact l.Prime]
    (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ) : Prop where
  hom : IsHom (Gal k) χ
  fz : IsOpenKernelHom (Gal k) χ
  unr : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
  frob : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (l : Zb) ∉ P → IsFrob k P φ → ∃ A : ℤ_[l],
    algebraMap ℚ_[l] (Ql l) (A : ℚ_[l]) = j (a P) ∧
      (χ φ : ZMod l) ^ 2 - PadicInt.toZMod A * (χ φ : ZMod l) + normOfPlaceUnder k P = 0
  bad : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ N₀ = 1
  typ : ∀ (τ : k →+* Qb) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
    (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖j (τ (x : k))‖ < 1) → ∀ g ∈ Ine P ⊓ Gal k, χ g = if τ ∈ Φ then um l (ez l g) else 1

theorem ext_hom {F E L : Type} [Field F] [Field E] [Field L] [IsAlgClosed L] [Algebra F E] [Algebra.IsAlgebraic F E]
    (f : F →+* L) : ∃ g : E →+* L, ∀ x, g (algebraMap F E x) = f x := by
  let _ := f.toAlgebra
  exact ⟨(IsAlgClosed.lift : E →ₐ[F] L).toRingHom, fun x => AlgHom.commutes _ x⟩

theorem j_ex (lam : M →+* ℚ_[l]) : ∃ j : Qb →+* Ql l, ∀ x : M, j (x : Qb) = algebraMap ℚ_[l] (Ql l) (lam x) :=
  have : Algebra.IsAlgebraic M Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) M
  ext_hom ((algebraMap ℚ_[l] (Ql l)).comp lam)

theorem exists_systemInertialType {χ : G → (ZMod l)ˣ} {N₀ c : ℕ} (d : ReducibleMemberCharacters k M a B l lam χ) (hfd : FiniteDimensional ℚ k) (hsp : SplC l k)
    (hMB : ∀ p ∈ B, p.Prime → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (normOfPlaceUnder k P - 1) * p ^ c ∣ N₀)
    (hc : ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) [Fintype (k →+* Qb)] (j : Qb →+* Ql l)
    (hj : ∀ x : M, j (x : Qb) = algebraMap ℚ_[l] (Ql l) (lam x)) : ∃ Φ, SystemInertialType k M a B Φ N₀ l j χ := by
  have hh := d.hom
  let e : G → (ZMod l)ˣ := fun g => um l (ez l g)
  have he : IsHom (Gal k) e := fun x _ y _ => by
    show um l (ez l (x * y)) = _
    rw [show ez l (x * y) = ez l x * ez l y from map_mul (cyclotomicCharacter Qb l) x.toRingEquiv y.toRingEquiv, map_mul]
  have hIk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal k := fun P a b =>
    (Ine_le_Dec P).trans (hsp P a b)
  have dich : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      (∀ g ∈ Ine P, χ g = e g) ∨ ∀ g ∈ Ine P, χ g = 1 := by
    intro P hP hl
    by_contra hn
    push Not at hn
    obtain ⟨⟨g, hg, h1⟩, y, hy, h2⟩ := hn
    have hgk := hIk P hP hl hg
    have hyk := hIk P hP hl hy
    have a1 := (d.ine P hP hl g hg).resolve_right h1
    have a2 := (d.ine P hP hl y hy).resolve_left h2
    rcases d.ine P hP hl _ (mul_mem hg hy) with a3 | a3
    · rw [hh _ hgk _ hyk, a1, one_mul] at a3; exact h2 a3
    · rw [hh _ hgk _ hyk, show um l (ez l (g * y)) = e g * e y from he _ hgk _ hyk, a1, a2, one_mul] at a3
      exact h1 (a1.trans (mul_eq_right.1 a3.symm).symm)
  let Φ : Finset (k →+* Qb) := Finset.univ.filter fun τ => ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧
    (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖j (τ (x : k))‖ < 1) ∧ ∀ g ∈ Ine P, χ g = e g
  refine ⟨Φ, hh, d.fz, d.unr, ?_, ?_, ?_⟩
  · intro P φ hP ho hl hφ
    obtain ⟨A, e1, e2⟩ := d.frob P φ hP ho hl hφ
    exact ⟨A, by rw [e1, hj], e2⟩
  · intro P hP hl g hg
    by_cases ho : Off B P
    · rw [d.unr P hP ho hl g hg, one_pow]
    · simp only [Off, not_forall, not_not] at ho
      obtain ⟨p', hB, hp', hm'⟩ := ho
      obtain ⟨b, hb⟩ := EllipticTateModule.ine.1 k _ χ p' P hfd hp' hP hm' ⟨fun x hx y hy => hh x hx.2 y hy.2, by
        obtain ⟨-, N, a, b⟩ := d.fz
        exact ⟨N, a, fun g hg => b g ⟨hg.1.2, hg.2⟩⟩⟩ g hg
      exact unit_pow _ hp' hb (hc p' hB hp') (hMB p' hB hp' P hP hm')
  · intro τ P hP hl hx g hg
    by_cases hcs : τ ∈ Φ
    · rw [if_pos hcs]
      obtain ⟨Q, hQ, hlQ, hxQ, hall⟩ := (Finset.mem_filter.1 hcs).2
      have := hP.isPrime
      have := hQ.isPrime
      obtain ⟨t, ht, rfl⟩ := trans_primes k Q P (Ideal.ext fun x => by rw [hxQ, hx])
      have hgk := hIk _ hP hl hg.1
      have := hall _ (mem_Ine_smul.1 hg.1)
      rwa [hom_conj hh ht hgk, hom_conj he ht hgk] at this
    · rw [if_neg hcs]
      exact (dich P hP hl).resolve_left (fun h => hcs (Finset.mem_filter.2
        ⟨Finset.mem_univ _, P, hP, hl, hx, h⟩)) g hg.1

def W0 : WeierstrassCurve Qb := ⟨0, 0, 0, 0, 0⟩
theorem no_good (k : Fld) (P : Ideal Zb) (a : ℤ) : ¬ EllipticTateModule.GoodAt k W0 P a := by
  rintro ⟨O, C, W', -, -, hG, -⟩
  have := hG.int.Δ
  rw [WeierstrassCurve.variableChange_Δ] at this
  simp [W0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] at this

variable {Φ : Finset (k →+* Qb)} {N₀ : ℕ} {j : Qb →+* Ql l} {χ : G → (ZMod l)ˣ}
theorem SystemInertialType.toL (t : SystemInertialType k M a B Φ N₀ l j χ) : ModularityOverCMFields.M.HasModLCharacterType k W0 Φ N₀ l j χ :=
  ⟨t.hom, t.fz, fun _ _ _ h => absurd h (no_good _ _ _), fun _ _ _ _ h => absurd h (no_good _ _ _), t.bad, t.typ⟩

theorem unitS [NumberField k] (H : ∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ), b < l ∧
    SplC l k ∧ SystemInertialType k M a B Φ N₀ l j χ) (u : (𝓞 k)ˣ) : (∏ τ ∈ Φ, τ ((u : 𝓞 k) : k)) ^ (2 * N₀) = 1 := by
  refine sub_eq_zero.1 (ModularityOverCMFields.M.eqZeroOfSmallAtInfinitelyManyPrimes_holds _ fun b => ?_)
  obtain ⟨l, fl, j, χ, hb, hs, ty⟩ := H b
  obtain ⟨z, hz, hz1⟩ := ModularityOverCMFields.UnitProductCongruence.core inferInstance hs ty.toL (u : 𝓞 k) u.isUnit
  refine ⟨l, fl, j, hb, ?_⟩
  rw [map_sub, map_one, ← hz]
  have e : algebraMap ℚ_[l] (Ql l) (z : ℚ_[l]) - 1 = algebraMap ℚ_[l] (Ql l) ((z - 1 : ℤ_[l]) : ℚ_[l]) := by simp
  rw [e, norm_algebraMap']
  have : z - 1 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by simp [RingHom.mem_ker, hz1]
  rw [PadicInt.ker_toZMod] at this
  exact PadicInt.mem_nonunits.1 this
end DerivedPatching.DiagonalCharacterPair
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R ModularityOverCMFields.ResidualCharacterComparison
open EllipticTateModule (SplC ez um normOfPlaceUnder IsOpenKernelHom)
noncomputable section
namespace DerivedPatching.DiagonalCharacterPair
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]
section
variable {χ : G → (ZMod l)ˣ} (h : IsHom (Gal k) χ) (hz : IsOpenKernelHom (Gal k) χ) {N₀ : ℕ} {B₁ : Finset ℕ} {U₀ : Subgroup (IdeleGroup₄ k)}
include hz
lemma hecke_character_eq_prod_local_on_open (hN : 0 < N₀) (unr : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g = 1)
    (bad : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ N₀ = 1)
    {u : IdeleGroup₄ k} (hu : u ∈ openU U₀ B₁ N₀) :
    hecke k (residueFieldCharacter χ h) u = ∏ v ∈ PlacesOverPrime₅ k l, hecke k (residueFieldCharacter χ h) (atF v (evI v u)) := by
  let _ : TopologicalSpace (kl l)ˣ := ⊥
  have : DiscreteTopology (kl l)ˣ := ⟨rfl⟩
  obtain ⟨-, hU, hpos, hpw⟩ := mem_openU.1 hu
  refine prod_formula (continuous_hecke_residueFieldCharacter h hz) (PlacesOverPrime₅ k l) (LocalGlobalTorsion.T.CyclotomicInertia.hecke_pos ClassFieldsTheory.classFieldTheory_of_reciprocity (continuous_residueFieldCharacter h hz) _ hpos) fun v hv => ?_
  have hv' := mt mem_Sl.2 hv
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
  have hlP : (l : Zb) ∉ P := fun e => hv' ((mem_over ho).1 e)
  have hc : Valued.v (evI v u : FinitePlaceCompletion v) = 1 := mem_idelesUnitOutside₂.1 hU v (by simp)
  by_cases hsb : v ∈ placesB k B₁
  · obtain ⟨y, hy⟩ := hpw v hsb
    have hy1 : Valued.v (y : FinitePlaceCompletion v) = 1 := by
      rw [← hy, Units.val_pow_eq_pow_val, map_pow] at hc
      exact (pow_eq_one_iff.1 hc).resolve_right hN.ne'
    obtain ⟨w, hw, -, e⟩ := exists_mem_inertia_hecke_chiK_eq h hz hP ho y hy1
    rw [← hy, map_pow, map_pow, e]
    show (Units.map _ (χ w)) ^ N₀ = 1
    rw [← map_pow, bad P hP hlP w hw, map_one]
  · have hoff : Off B₁ P := fun p hp pp e => off_placesB hsb p hp pp (by rw [← ho]; exact (nat_under p).2 e)
    exact hecke_residueFieldCharacter_local_unit h hz hP ho (unr P hP hoff hlP) _ hc
end
section
variable {χ : G → (ZMod l)ˣ} (h : IsHom (Gal k) χ) (hz : IsOpenKernelHom (Gal k) χ) {N₀ : ℕ}
  {B₁ : Finset ℕ} {U₀ : Subgroup (IdeleGroup₄ k)} {j : Qb →+* Ql l} {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ}
include hz
lemma hecke_character_eq_reduction_on_open (hN : 0 < N₀) (unr : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g = 1)
    (bad : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ N₀ = 1)
    (typ : ∀ (τ : k →+* Qb) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖j (τ (x : k))‖ < 1) → ∀ g ∈ Ine P ⊓ Gal k,
        χ g = if τ ∈ Φ then um l (ez l g) else 1)
    (hs : SplC l k) (hU₀ : ∀ u ∈ U₀, μ u = 1)
    (hμ : ∀ v : HeightOneSpectrum (𝓞 k), (∀ p ∈ B₁, p.Prime → (p : 𝓞 k) ∉ v.asIdeal) →
      ∀ b : (v.adicCompletion k)ˣ, Valued.v (b : v.adicCompletion k) = 1 → μ (atF v b) = 1)
    (hlB : ∀ p ∈ B₁, p < l) (hn : ∀ a, ‖(nuPhi j Φ μ a : Ql l)‖ = 1) {u : IdeleGroup₄ k} (hu : u ∈ openU U₀ B₁ N₀) :
    hecke k (residueFieldCharacter χ h) u = residueCharacter (nuPhi j Φ μ) hn u := by
  obtain ⟨hu0, hU, -, -⟩ := mem_openU.1 hu
  have hvB : ∀ v ∈ PlacesOverPrime₅ k l, ∀ p ∈ B₁, p.Prime → (p : 𝓞 k) ∉ v.asIdeal := fun v hv p hp pp =>
    off_l (mem_Sl.1 hv) pp (hlB p hp).ne
  have hc : ∀ v, Valued.v (evI v u : FinitePlaceCompletion v) = 1 := fun v => mem_idelesUnitOutside₂.1 hU v (by simp)
  rw [hecke_character_eq_prod_local_on_open h hz hN unr bad hu, Finset.prod_congr rfl fun v hv =>
    at_l h hz typ hs (mem_Sl.1 hv) _ (hc v) (hμ v (hvB v hv) _ (hc v)) hn, ← map_prod, ← part_eq]
  refine residueCharacter_congr (Units.ext ?_)
  rw [nuPhi_val, nuPhi_val, hU₀ u hu0]
  simp only [lAt_part]
  congr 1
  rw [part_eq, map_prod, Finset.prod_eq_one fun v hv => hμ v (hvB v hv) _ (hc v)]
end
variable {M : Fld} {a : Ideal Zb → M} {Φ : Finset (k →+* Qb)} {N₀ : ℕ} {B₁ : Finset ℕ} {μ₀ : IdeleGroup₄ k →* Qbˣ}
theorem omegaS (hN : 0 < N₀) {U₀ : Subgroup (IdeleGroup₄ k)} (hU₀o : IsOpen (U₀ : Set (IdeleGroup₄ k))) (hU₀ : ∀ u ∈ U₀, μ₀ u = 1)
    (hp : ∀ x : kˣ, (μ₀ (principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹)
    (hunr : ∀ v : HeightOneSpectrum (𝓞 k), (∀ p ∈ B₁, p.Prime → (p : 𝓞 k) ∉ v.asIdeal) →
      ∀ b : (v.adicCompletion k)ˣ, Valued.v (b : v.adicCompletion k) = 1 → μ₀ (atF v b) = 1)
    {j : Qb →+* Ql l} {χ : G → (ZMod l)ˣ} (hl : B₁.sup id < l) (hs : SplC l k) (T : SystemInertialType k M a B₁ Φ N₀ l j χ) :
    ∃ ω : IdeleGroup₄ k →* (kl l)ˣ, (∀ u ∈ openU U₀ B₁ N₀, ω u = 1) ∧ (∀ x : kˣ, ω (principalIdele₄ k x) = 1) ∧
      (∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ), P.IsMaximal →
        P.under (𝓞 k) = v.asIdeal → (l : Zb) ∉ P → Off B₁ P → Valued.v (b : v.adicCompletion k) = 1 →
        ∃ o : Ol l, (o : Ql l) = j (μ₀ (atF v b)) ∧ (ω (atF v b) : kl l) * IsLocalRing.residue (Ol l) o = 1) ∧
      ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)) (φ : G) (b : (v.adicCompletion k)ˣ), P.IsMaximal →
        P.under (𝓞 k) = v.asIdeal → (l : Zb) ∉ P → Off B₁ P → IsFrob k P φ →
        Valued.v (b : v.adicCompletion k) = WithZero.exp (-1 : ℤ) →
        ∃ o : Ol l, (o : Ql l) = j (μ₀ (atF v b)) ∧
          (ModularityOverCMFields.zk l (χ φ : ZMod l)) * ((ω (atF v b) : kl l) * IsLocalRing.residue (Ol l) o) = 1 := by
  have hlB : ∀ p ∈ B₁, p < l := fun p hp => (Finset.le_sup (f := id) hp).trans_lt hl
  have hn : ∀ a, ‖(nuPhi j Φ μ₀ a : Ql l)‖ = 1 := nuPhi_norm ModularityOverCMFields.M.clFin hU₀o hU₀ hp
  have hz := T.fz
  refine ⟨hecke k (residueFieldCharacter χ T.hom) * (residueCharacter (nuPhi j Φ μ₀) hn)⁻¹, fun u hu => ?_, fun x => ?_, ?_, ?_⟩
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply,
      hecke_character_eq_reduction_on_open T.hom hz hN T.unr T.bad T.typ hs hU₀ hunr hlB hn hu, mul_inv_cancel]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hecke_residueFieldCharacter_principal T.hom hz, residueCharacter_eq_one (nuPhi_principal_eq_one hp x), inv_one, mul_one]
  · intro P v b hP ho hlP hG hb
    have hlv : (l : 𝓞 k) ∉ v.asIdeal := fun e => hlP ((mem_over ho).2 e)
    refine ⟨toIntegralUnits (nuPhi j Φ μ₀) hn (atF v b), by simp [coe_toOU_apply, nuPhi_val, embeddingCharacter_localIdele_eq_one_of_not_mem _ hlv], ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hecke_residueFieldCharacter_local_unit T.hom hz hP ho (T.unr P hP hG hlP) b hb, one_mul,
      ← residueCharacter_val, Units.inv_mul]
  · intro P v φ b hP ho hlP hG hφ hb
    have hlv : (l : 𝓞 k) ∉ v.asIdeal := fun e => hlP ((mem_over ho).2 e)
    refine ⟨toIntegralUnits (nuPhi j Φ μ₀) hn (atF v b), by simp [coe_toOU_apply, nuPhi_val, embeddingCharacter_localIdele_eq_one_of_not_mem _ hlv], ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, mul_assoc, ← residueCharacter_val, Units.inv_mul, mul_one]
    exact hecke_residueFieldCharacter_uniformizer T.hom hz hP ho (T.unr P hP hG hlP) hφ b hb
end DerivedPatching.DiagonalCharacterPair
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain IsLocalRing ModularityOverCMFields.ResidualCharacterComparison ModularityOverCMFields.FiniteOrderCorrection
open EllipticTateModule (SplC ez um normOfPlaceUnder IsOpenKernelHom)
open scoped Classical Matrix Pointwise
noncomputable section
namespace DerivedPatching.DiagonalCharacterPair
variable {l : ℕ} [Fact l.Prime]

theorem norm_frobenius_polynomial_root_lt_one (j : Qb →+* Ql l) {m e : Qbˣ} {w : (kl l)ˣ} (c : ZMod l) (A : ℤ_[l]) (t : Qb) (q : ℕ)
    (ht : algebraMap ℚ_[l] (Ql l) (A : ℚ_[l]) = j t) (hq : c ^ 2 - PadicInt.toZMod A * c + q = 0)
    (h1 : ∃ o : Ol l, (o : Ql l) = j m ∧ ModularityOverCMFields.zk l c * ((w : kl l) * residue (Ol l) o) = 1)
    (h2 : ∃ o : Ol l, (o : Ql l) = j e ∧ residue (Ol l) o = (w : kl l)) :
    ‖j (((m * e : Qbˣ) : Qb)⁻¹ ^ 2 - t * ((m * e : Qbˣ) : Qb)⁻¹ + q)‖ < 1 := by
  obtain ⟨o, ho, ha⟩ := h1
  obtain ⟨o', ho', hb⟩ := h2
  rw [zk_eq_zr, ← hb] at ha
  have hm : IsUnit (o * o') := by
    apply (residue_ne_zero_iff_isUnit _).1
    rw [map_mul]
    intro h0
    have : zr l c * (residue (Ol l) o' * residue (Ol l) o) = 0 := by
      rw [mul_comm (residue (Ol l) o'), h0, mul_zero]
    rw [ha] at this
    exact one_ne_zero this
  obtain ⟨u, hu⟩ := hm
  have e1 : ((u : Ol l) : Ql l) = j ((m * e : Qbˣ) : Qb) := by
    rw [hu]; simp [ho, ho']
  have e2 : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = j (((m * e : Qbˣ) : Qb)⁻¹) := by
    rw [map_inv₀, ← e1]
    apply eq_inv_of_mul_eq_one_left
    rw [← Subring.coe_mul, ← Units.val_mul]
    simp
  have e3 : residue (Ol l) ((u⁻¹ : (Ol l)ˣ) : Ol l) = zr l c := by
    have r1 : residue (Ol l) (u : Ol l) * residue (Ol l) ((u⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have r2 : residue (Ol l) (u : Ol l) * zr l c = 1 := by
      rw [hu, map_mul, ← ha]; ring
    have hne : residue (Ol l) (u : Ol l) ≠ 0 := left_ne_zero_of_mul_eq_one r1
    exact mul_left_cancel₀ hne (r1.trans r2.symm)
  generalize ((u⁻¹ : (Ol l)ˣ) : Ol l) = s at e2 e3
  have e4 : ((s ^ 2 - EllipticTateModule.zO l A * s + (q : Ol l) : Ol l) : Ql l) =
      j (((m * e : Qbˣ) : Qb)⁻¹ ^ 2 - t * ((m * e : Qbˣ) : Qb)⁻¹ + q) := by
    rw [map_add, map_sub, map_mul, map_pow, map_natCast, ← e2, ← ht]; rfl
  rw [← e4]
  apply LocalLiftingRing.res_iff.1
  have e5 := congrArg (zr l) hq
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_zero] at e5
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, e3, TotallyRealModularity.CrystallineReductionInertia.residue_zO_eq_toZMod (zr l)]
  exact e5

variable {k : Fld} [NumberField k] {M : Fld} {a : Ideal Zb → M}

structure LocalReductionAtResidueChar (a : Ideal Zb → M) (B : Finset ℕ) (Φ : Finset (k →+* Qb)) (N₀ : ℕ) (μ₀ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ) (l : ℕ) [Fact l.Prime]
    (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ) (ω : WeilDeligneTheory.IdeleGroup₄ k →* (kl l)ˣ) (e : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ) : Prop where
  typ : SystemInertialType k M a B Φ N₀ l j χ
  unit : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ), P.IsMaximal →
    P.under (𝓞 k) = v.asIdeal → (l : Zb) ∉ P → Off B P → Valued.v (b : v.adicCompletion k) = 1 →
    ∃ o : Ol l, (o : Ql l) = j (μ₀ (WeilDeligneTheory.R.atF v b)) ∧ (ω (WeilDeligneTheory.R.atF v b) : kl l) * residue (Ol l) o = 1
  unif : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)) (φ : G) (b : (v.adicCompletion k)ˣ), P.IsMaximal →
    P.under (𝓞 k) = v.asIdeal → (l : Zb) ∉ P → Off B P → IsFrob k P φ →
    Valued.v (b : v.adicCompletion k) = WithZero.exp (-1 : ℤ) →
    ∃ o : Ol l, (o : Ql l) = j (μ₀ (WeilDeligneTheory.R.atF v b)) ∧
      (ModularityOverCMFields.zk l (χ φ : ZMod l)) * ((ω (WeilDeligneTheory.R.atF v b) : kl l) * residue (Ol l) o) = 1
  red : ∀ x, ∃ o : Ol l, (o : Ql l) = j (e x) ∧ residue (Ol l) o = (ω x : kl l)

theorem algS {B : Finset ℕ} {Φ : Finset (k →+* Qb)} {N₀ : ℕ} {μ₀ e : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ}
    {U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k)} (hUo : IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k))) (hU1 : ∀ u ∈ U, μ₀ u = 1) (hU2 : ∀ u ∈ U, e u = 1)
    (hp : ∀ x : kˣ, (μ₀ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) (hp2 : ∀ x : kˣ, e (WeilDeligneTheory.principalIdele₄ k x) = 1)
    (hL : ∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ) (ω : WeilDeligneTheory.IdeleGroup₄ k →* (kl l)ˣ),
      b < l ∧ LocalReductionAtResidueChar a B Φ N₀ μ₀ l j χ ω e) : DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter k M a B Φ (μ₀ * e) := by
  refine ⟨⟨U, hUo, fun u hu => by rw [MonoidHom.mul_apply, hU1 u hu, hU2 u hu, one_mul]⟩, fun x => ?_, ?_⟩
  · rw [MonoidHom.mul_apply, hp2, mul_one, hp]
  intro P v hP hv hg b
  obtain ⟨c, hc⟩ := big_out P hP
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · refine Units.ext (sub_eq_zero.1 (ModularityOverCMFields.M.eqZeroOfSmallAtInfinitelyManyPrimes_holds _ fun B' => ?_))
    obtain ⟨l, fl, j, χ, ω, hlt, hD⟩ := hL (max B' c)
    refine ⟨l, fl, j, (le_max_left _ _).trans_lt hlt, ?_⟩
    exact red_one j (hD.unit P v b hP hv (hc l fl.out ((le_max_right _ _).trans_lt hlt)) hg hb) (hD.red _)
  · refine ModularityOverCMFields.M.eqZeroOfSmallAtInfinitelyManyPrimes_holds _ fun B' => ?_
    obtain ⟨l, fl, j, χ, ω, hlt, hD⟩ := hL (max B' c)
    refine ⟨l, fl, j, (le_max_left _ _).trans_lt hlt, ?_⟩
    have nl := hc l fl.out ((le_max_right _ _).trans_lt hlt)
    obtain ⟨φ, hφ⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob (WeilDeligneTheory.Pt.mk k inferInstance v P hP hv)
    obtain ⟨A, h1, h2⟩ := hD.typ.frob P φ hP hg nl hφ
    exact norm_frobenius_polynomial_root_lt_one j _ A _ (normOfPlaceUnder k P) h1 h2 (hD.unif P v φ b hP hv nl hg hφ hb) (hD.red _)

theorem exists_algebraic_character_of_inertial_type {B₁ : Finset ℕ} {Φ : Finset (k →+* Qb)} {N₀ : ℕ} {μ₀ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ} (hN : 0 < N₀)
    {U₀ : Subgroup (WeilDeligneTheory.IdeleGroup₄ k)} (hU₀o : IsOpen (U₀ : Set (WeilDeligneTheory.IdeleGroup₄ k))) (hU₀ : ∀ u ∈ U₀, μ₀ u = 1)
    (hp : ∀ x : kˣ, (μ₀ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹)
    (hunr : ∀ v : HeightOneSpectrum (𝓞 k), (∀ p ∈ B₁, p.Prime → (p : 𝓞 k) ∉ v.asIdeal) →
      ∀ b : (v.adicCompletion k)ˣ, Valued.v (b : v.adicCompletion k) = 1 → μ₀ (WeilDeligneTheory.R.atF v b) = 1)
    (hF : ∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ), b < l ∧ SplC l k ∧
      SystemInertialType k M a B₁ Φ N₀ l j χ) : ∃ μ, DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter k M a B₁ Φ μ := by
  set U := openU U₀ B₁ N₀ with hUd
  have hUo : IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) := open_openU hU₀o B₁ hN
  have hU1 : ∀ u ∈ U, μ₀ u = 1 := fun u hu => hU₀ u (mem_openU.1 hu).1
  have fC := ModularityOverCMFields.M.clFin k U hUo
  set S := U ⊔ (WeilDeligneTheory.principalIdele₄ k).range with hS
  have h0 : Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S) ≠ 0 := Nat.card_pos.ne'
  have : NeZero (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S)) := ⟨h0⟩
  let eo : (WeilDeligneTheory.IdeleGroup₄ k ⧸ S →* rootsOfUnity (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S)) Qb) → (WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ) := fun η =>
    (Subgroup.subtype _).comp (η.comp (QuotientGroup.mk' S))
  have he : ∀ η, ∀ u ∈ S, eo η u = 1 := fun η u hu => by
    have : (QuotientGroup.mk' S) u = 1 := (QuotientGroup.eq_one_iff u).2 hu
    simp only [eo, MonoidHom.comp_apply, this, map_one]
  have : Finite (WeilDeligneTheory.IdeleGroup₄ k ⧸ S →* rootsOfUnity (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S)) Qb) :=
    Finite.of_injective (fun f => (f : WeilDeligneTheory.IdeleGroup₄ k ⧸ S → rootsOfUnity (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S)) Qb)) DFunLike.coe_injective
  obtain ⟨η, hη⟩ := pigeon (fun b η => ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ)
      (ω : WeilDeligneTheory.IdeleGroup₄ k →* (kl l)ˣ), b < l ∧ LocalReductionAtResidueChar a B₁ Φ N₀ μ₀ l j χ ω (eo η))
    (fun a b t hab ⟨l, fl, j, χ, ω, hlt, hD⟩ => ⟨l, fl, j, χ, ω, hab.trans_lt hlt, hD⟩) fun b => by
      obtain ⟨l, fl, j, χ, hlt, hs, ht⟩ := hF (max b (max (B₁.sup id) (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S))))
      have l1 : b < l := (le_max_left _ _).trans_lt hlt
      have l2 : B₁.sup id < l := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlt
      have l3 : Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S) < l := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt
      obtain ⟨ω, w1, w2, w3, w4⟩ := omegaS hN hU₀o hU₀ hp hunr l2 hs ht
      have hk : S ≤ ω.ker := sup_le (fun u hu => w1 u hu) (by rintro _ ⟨x, rfl⟩; exact w2 x)
      obtain ⟨η, hη⟩ := lift_root j (QuotientGroup.lift S ω hk) l3
      exact ⟨η, l, fl, j, χ, ω, l1, ht, w3, w4, fun x => hη (x : WeilDeligneTheory.IdeleGroup₄ k ⧸ S)⟩
  exact ⟨μ₀ * eo η, algS hUo hU1 (fun u hu => he η u (le_sup_left (a := U) hu)) hp
    (fun x => he η _ (le_sup_right (b := (WeilDeligneTheory.principalIdele₄ k).range) ⟨x, rfl⟩)) hη⟩

omit [NumberField k] in
theorem SystemInertialType.mono {B B₁ : Finset ℕ} (hB : B ⊆ B₁) {Φ : Finset (k →+* Qb)} {N₀ : ℕ} {j : Qb →+* Ql l} {χ : G → (ZMod l)ˣ}
    (t : SystemInertialType k M a B Φ N₀ l j χ) : SystemInertialType k M a B₁ Φ N₀ l j χ :=
  ⟨t.hom, t.fz, fun P hP ho => t.unr P hP fun p hp => ho p (hB hp), fun P φ hP ho => t.frob P φ hP fun p hp => ho p (hB hp),
    t.bad, t.typ⟩
end DerivedPatching.DiagonalCharacterPair
open DerivedPatching.DiagonalCharacterPair in
theorem DerivedPatching.K.diagonal_characters_system : DerivedPatching.K.MuS := by
  intro k M N _ a B b c _ hinf
  have hfd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨C, hC⟩ := trace_eq_one_add_det_on_inertia
  obtain ⟨N₀, N0, hMB⟩ := EllipticTateModule.ResidualFullImage.bound k hfd B c
  obtain ⟨Φ, hΦ⟩ := ModularityOverCMFields.ModLCharacterType.exists_forall_of_finite_of_antitone (fun b Φ => ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ),
      b < l ∧ SplC l k ∧ SystemInertialType k M a B Φ N₀ l j χ)
    (fun Φ b b' hb ⟨l, i, j, χ, h1, h2⟩ => ⟨l, i, j, χ, by omega, h2⟩) fun b => by
      obtain ⟨l, hl, lam, hlb, hsp, hcl, ρ, hm, X, hX⟩ := hinf (b + 2 + C)
      have st : ∀ g ∈ Gal k, (TT X ρ g).val 1 0 = 0 := hX
      obtain ⟨χ, d⟩ := exists_reducibleMemberCharacters (by omega) hfd hsp hm st (hC l k M a B lam ρ X (by omega) hfd hsp hm st)
      obtain ⟨j, hj⟩ := j_ex lam
      obtain ⟨Φ, h⟩ := exists_systemInertialType d hfd hsp hMB hcl j hj
      exact ⟨Φ, l, hl, j, χ, by omega, hsp, h⟩
  obtain ⟨B₁, hB, μ₀, ⟨U₀, hU₀o, hU₀⟩, hp, hunr⟩ := ModularityOverCMFields.M.muChar' k Φ (2 * N₀) B (by omega) (fun u => unitS hΦ u)
  obtain ⟨μ, hμ⟩ := exists_algebraic_character_of_inertial_type N0 hU₀o hU₀ hp hunr fun b => by
    obtain ⟨l, i, j, χ, h1, h2, h3⟩ := hΦ b
    exact ⟨l, i, j, χ, h1, h2, h3.mono hB⟩
  exact ⟨B₁, Φ, μ, hμ⟩
end
end
