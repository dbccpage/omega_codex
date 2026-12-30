import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem ex_half {X : Type} (c : X → X) (hc : ∀ x, c (c x) = x) (S U : Set X) (hS : ∀ x ∈ S, c x ≠ x ∧ c x ∈ S)
    (hU : U ⊆ S) (hU' : ∀ x ∈ U, c x ∉ U) :
    ∃ T : Set X, U ⊆ T ∧ (∀ x, x ∈ S ↔ x ∈ T ∨ c x ∈ T) ∧ ∀ x ∈ T, c x ∉ T := by
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  refine ⟨{x | x ∈ U ∨ (x ∈ S ∧ c x ∉ U ∧ x < c x)}, fun x h => .inl h, fun x => ⟨fun h => ?_, ?_⟩, ?_⟩
  · by_cases a : x ∈ U
    · exact .inl (.inl a)
    by_cases b : c x ∈ U
    · exact .inr (.inl b)
    rcases lt_or_gt_of_ne (hS x h).1 with e | e
    · exact .inr (.inr ⟨(hS x h).2, by rwa [hc], by rwa [hc]⟩)
    · exact .inl (.inr ⟨h, b, e⟩)
  · rintro ((h | h) | h | h)
    · exact hU h
    · exact h.1
    · exact hc x ▸ (hS _ (hU h)).2
    · exact hc x ▸ (hS _ h.1).2
  · rintro x (h | h) (h' | h')
    · exact hU' x h h'
    · exact h'.2.1 (by rwa [hc])
    · exact h.2.1 h'
    · exact lt_asymm h.2.2 (by simpa only [hc] using h'.2.2)

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l : ℕ} [Fact l.Prime] (Z : Setup n B C S) (ι : Ql l ≃+* ℂ)

noncomputable abbrev io (ι : Ql l ≃+* ℂ) : Ol l →+* ℂ := ι.toRingHom.comp (algebraMap (Ol l) (Ql l))

structure LT (u : Pl k) where
  d : ℕ
  ρ : FiniteAdelicUnitaryGroup₄ B C →* Mat d (Ol l)
  i₀ : Fin d
  loc : ∀ g, prG C u g = 1 → ρ g = 1
  opn : IsOpen {g | ρ g = 1}
  irr : WeilDeligneTheory.Irred ((RingHom.mapMatrix (algebraMap (Ol l) (Ql l))).toMonoidHom.comp ρ)
  dg : ∀ x ∈ Z.F.K, ∀ a b, a ≠ b → ρ x a b = 0
  mo : ∀ i, ∃ g ∈ LocalUnitarySubgroup₂ B C u, ∀ b, ρ g i₀ b = if b = i then 1 else 0

theorem irred_one {H K : Type} [Group H] [Field K] (ρ : H →* Mat 1 K) : WeilDeligneTheory.Irred ρ :=
  ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩

noncomputable def LT.one (u : Pl k) : LT (l := l) Z u :=
  ⟨1, 1, 0, fun _ _ => rfl, by simp, irred_one _, fun _ _ a b h => (h (Subsingleton.elim a b)).elim,
    fun i => ⟨1, one_mem _, fun b => by simp [Subsingleton.elim b i, Subsingleton.elim 0 i]⟩⟩

theorem isHighestWeightRep_one : IsHighestWeightRep (n := n) (d := 1) 0 1 :=
  ⟨⟨0, fun _ _ => 1, fun g i j => by simp [Subsingleton.elim i j]⟩, irred_one _, 1, by simp,
    fun b _ => by simp⟩

include Z in
theorem unitaryComponent_conjPlace_eq_one_of_eq_one {u : Pl k} {g : FiniteAdelicUnitaryGroup₄ B C} (h : prG C u g = 1) : prG C (conjPlace k u) g = 1 := by
  have := Z.H.dagger_local u (g.1.1 - 1) (by
    rw [map_sub, map_one, sub_eq_zero]; exact congrArg Units.val h)
  rw [map_sub, map_sub, dagger_one, map_one, sub_eq_zero,
    show dag B (adc C) g.1.1 = (g⁻¹ : FiniteAdelicUnitaryGroup₄ B C).1.1 from (Units.inv_eq_of_mul_eq_one_left g.2).symm] at this
  rw [← inv_eq_one, ← map_inv]
  exact Units.ext this

section eta
variable {u : Pl k} {L : LocDiv n B u} {ϖ : (Ew k u)ˣ} (N : ReducedNormProperties n k B) (hn : 0 < n)
  (hϖ : Valued.v (ϖ : Ew k u) = WithZero.exp (-1 : ℤ))
include N hn hϖ
theorem tameCharacterExtendedByZero_zpow_smul {R : Type} [CommRing R] (η : L.κ →* R) {y} (r : ℤ) (x : L.O) (hx : L.red x ≠ 0)
    (e : y = ((ϖ ^ r : (Ew k u)ˣ) : Ew k u) • (x : LocalAlgebraAt B u)) : tameCharacterExtendedByZero L ϖ η y = η (L.red x) := by
  have h : ∃ p : ℤ × L.O, L.red p.2 ≠ 0 ∧ y = ((ϖ ^ p.1 : (Ew k u)ˣ) : Ew k u) • (p.2 : LocalAlgebraAt B u) :=
    ⟨(r, x), hx, e⟩
  rw [tameCharacterExtendedByZero, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  generalize h.choose = p at h1 h2
  have v : ∀ (r : ℤ) (x : L.O), L.red x ≠ 0 → Valued.v (reducedNorm₂ n (Ew k u)
      (((ϖ ^ r : (Ew k u)ˣ) : Ew k u) • (x : LocalAlgebraAt B u))) = WithZero.exp (-(r * n)) := fun r x hx => by
    rw [Algebra.smul_def, N.mul, N.scal, map_mul,
      le_antisymm ((L.mem _).1 x.2) (not_lt.1 fun h => hx ((L.ker x).2 h)), mul_one, map_pow,
      Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul]
    simp [mul_comm]
  have : r = p.1 := by
    have := (v r x hx).symm.trans ((congrArg _ (congrArg _ (e.symm.trans h2))).trans (v _ _ h1))
    simpa [hn.ne'] using this
  subst this
  congr 2
  exact Subtype.ext (smul_right_injective _ (Units.ne_zero _) (h2.symm.trans e))
theorem map_tameCharacterExtendedByZero_inv {R : Type} [CommRing R] (f : R →+* ℂ) {η' : L.κ →* R} {η : L.κ →* ℂ}
    (e' : ∀ x ≠ 0, f (η' x) = η x⁻¹) (y : (LocalAlgebraAt B u)ˣ) :
    f (tameCharacterExtendedByZero L ϖ η' (y⁻¹ : (LocalAlgebraAt B u)ˣ)) = tameCharacterExtendedByZero L ϖ η y := by
  have key : ∀ (y : (LocalAlgebraAt B u)ˣ) (r : ℤ) (x : L.O), L.red x ≠ 0 →
      (y : LocalAlgebraAt B u) = ((ϖ ^ r : (Ew k u)ˣ) : Ew k u) • (x : LocalAlgebraAt B u) → ∃ x' : L.O, L.red x' * L.red x = 1 ∧
        ((y⁻¹ : (LocalAlgebraAt B u)ˣ) : LocalAlgebraAt B u) = ((ϖ ^ (-r) : (Ew k u)ˣ) : Ew k u) • (x' : LocalAlgebraAt B u) := by
    intro y r x hx e
    have a : (((ϖ ^ r : (Ew k u)ˣ) : Ew k u) • ((y⁻¹ : (LocalAlgebraAt B u)ˣ) : LocalAlgebraAt B u)) * x = 1 := by
      rw [smul_mul_assoc, ← mul_smul_comm, ← e, Units.inv_mul]
    have b := congrArg (fun z => Valued.v (reducedNorm₂ n (Ew k u) z)) a
    simp only [N.mul, map_mul, N.one, map_one,
      le_antisymm ((L.mem _).1 x.2) (not_lt.1 fun h => hx ((L.ker x).2 h)), mul_one] at b
    refine ⟨⟨_, (L.mem _).2 b.le⟩, ?_, ?_⟩
    · rw [← map_mul, ← map_one L.red]; congr 1; exact Subtype.ext a
    · rw [smul_smul, ← Units.val_mul]; simp
  by_cases h : ∃ p : ℤ × L.O, L.red p.2 ≠ 0 ∧
      (y : LocalAlgebraAt B u) = ((ϖ ^ p.1 : (Ew k u)ˣ) : Ew k u) • (p.2 : LocalAlgebraAt B u)
  · obtain ⟨⟨r, x⟩, h1, h2⟩ := h
    obtain ⟨x', a, b⟩ := key y r x h1 h2
    rw [tameCharacterExtendedByZero_zpow_smul N hn hϖ η r x h1 h2, tameCharacterExtendedByZero_zpow_smul N hn hϖ η' _ x' (left_ne_zero_of_mul_eq_one a) b,
      e' _ (left_ne_zero_of_mul_eq_one a), inv_eq_of_mul_eq_one_right a]
  · rw [tameCharacterExtendedByZero, tameCharacterExtendedByZero, dif_neg h, dif_neg, map_zero]
    rintro ⟨⟨r, x⟩, h1, h2⟩
    obtain ⟨x', a, b⟩ := key y⁻¹ r x h1 h2
    exact h ⟨(-r, x'), left_ne_zero_of_mul_eq_one a, by simpa using b⟩
end eta

set_option maxHeartbeats 800000 in
theorem ex_LT (T : InducedRepresentationProperties) (hn : n.Prime) {u : Pl k} (hu : u ∈ S) (ϖ : (Ew k u)ˣ)
    (hϖ : Valued.v (ϖ : Ew k u) = WithZero.exp (-1 : ℤ)) (L : LocDiv n B u) (η : L.κ →* ℂ) {t : ℕ} (t0 : 0 < t)
    (h1 : ∀ x ≠ 0, η x ^ t = 1) (h2 : ∃ x ≠ 0, η (x ^ Ideal.absNorm u.asIdeal) ≠ η x) :
    ∃ (R : LT (l := l) Z u) (θ : Z.F.K →* ℂ), (∀ x, θ x ^ t = 1) ∧ (∀ x : Z.F.K, prG C u x.1 = 1 → θ x = 1) ∧
      (∀ x : Z.F.K, io ι (R.ρ x R.i₀ R.i₀) * θ x = 1) ∧
      ∀ g, ((R.ρ g⁻¹).map (io ι)).trace = (inducedTameCharacterMatrix L ϖ η (prG C u g)).trace := by
  have inO : ∀ x : L.κ, x ≠ 0 → ι.symm (η x⁻¹) ∈ Ol l := fun x hx => mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    have : ‖ι.symm (η x⁻¹)‖ ^ t = 1 := by rw [← norm_pow, ← map_pow, h1 _ (inv_ne_zero hx)]; simp
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) t0.ne').1 this).le)
  let η' : L.κ →* Ol l :=
    { toFun := fun x => if h : x = 0 then 0 else ⟨_, inO x h⟩
      map_one' := by simp [Subtype.ext_iff]
      map_mul' := fun a b => by
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        simp [ha, hb, Subtype.ext_iff, mul_comm] }
  have e' : ∀ x ≠ 0, io ι (η' x) = η x⁻¹ := fun x hx => by simp [η', hx]
  obtain ⟨⟨ρ, hρ⟩, a2, a3, a4⟩ := T n k B u L ϖ (Ol l) η' hn Z.N hϖ
  have mO : ∀ x : Z.F.K, (prG C u x.1 : LocalAlgebraAt B u) ∈ L.O := fun x => (L.mem _).2 (Z.unit_of_K x.2 hu).le
  have nz : ∀ x : Z.F.K, L.red ⟨_, mO x⟩ ≠ 0 := fun x h => ((L.ker _).1 h).ne (Z.unit_of_K x.2 hu)
  obtain ⟨j, -, j1, j2, -⟩ := Z.H.iota u (Z.D.spl u hu).1
  have ρ1 : ∀ a b, tameCharacterExtendedByZero L ϖ η' ((((L.P ^ a.val)⁻¹ * L.P ^ b.val : (LocalAlgebraAt B u)ˣ)) : LocalAlgebraAt B u) =
      (1 : Mat n (Ol l)) a b := fun a b => by
    have := congrFun (congrFun ((hρ 1).symm.trans (map_one ρ)) a) b
    simpa only [inducedTameCharacterMatrix, Matrix.of_apply, mul_one] using this
  refine ⟨⟨n, ρ.comp (prG C u), ⟨0, hn.pos⟩, fun g hg => by simp [hg], ?_, ?_, fun x hx a b h => ?_,
    fun i => ⟨j (L.P ^ i.val)⁻¹, j1 ▸ ⟨_, rfl⟩, fun b => ?_⟩⟩,
    { toFun := fun x => η (L.red ⟨_, mO x⟩)
      map_one' := by rw [← map_one η, ← map_one L.red]; exact congrArg _ (congrArg _ (Subtype.ext (by simp)))
      map_mul' := fun a b => by 
        rw [← map_mul η, ← map_mul L.red]; exact congrArg _ (congrArg _ (Subtype.ext (by simp))) },
    fun x => h1 _ (nz x), fun x hx => ?_, fun x => ?_, fun g => ?_⟩
  · simpa [hρ] using a2.preimage (Z.H.projectionContinuous₂ u)
  · obtain ⟨x, x0, hx⟩ := h2
    have := a4 (Ql l) (algebraMap _ _) ((RingHom.mapMatrix (algebraMap (Ol l) (Ql l))).toMonoidHom.comp ρ)
      (fun g => by simp [hρ]) ⟨x⁻¹, inv_ne_zero x0, fun e => hx (by
        have := congrArg ι e
        change io ι _ = io ι _ at this
        rwa [e' _ (pow_ne_zero _ (inv_ne_zero x0)), e' _ (inv_ne_zero x0), inv_pow, inv_inv, inv_inv] at this)⟩
    refine ⟨this.1, fun V hV => this.2 V fun g v hv => ?_⟩
    simpa [j2] using hV (j g) v hv
  · simp [hρ, a3 _ ⟨_, mO ⟨x, hx⟩⟩ rfl (nz ⟨x, hx⟩), h]
  · simp only [MonoidHom.comp_apply, j2, hρ, inducedTameCharacterMatrix, Matrix.of_apply, pow_zero, inv_one, one_mul, ρ1,
      Matrix.one_apply, eq_comm]
  · change η _ = 1
    rw [← map_one η, ← map_one L.red]; exact congrArg _ (congrArg _ (Subtype.ext (by simp [hx])))
  · change io ι (ρ _ _ _) * η _ = 1
    rw [hρ, a3 _ ⟨_, mO x⟩ rfl (nz x)]
    simp only [Matrix.diagonal_apply_eq, mul_zero, pow_zero, pow_one, e' _ (nz x), ← map_mul,
      inv_mul_cancel₀ (nz x), map_one]
  · simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, MonoidHom.comp_apply, hρ, inducedTameCharacterMatrix,
      Matrix.of_apply, map_inv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (L.P ^ i.val)⁻¹ * (prG C u g)⁻¹ * L.P ^ i.val =
      ((L.P ^ i.val)⁻¹ * prG C u g * L.P ^ i.val)⁻¹ by group]
    generalize (L.P ^ i.val)⁻¹ * prG C u g * L.P ^ i.val = y
    exact map_tameCharacterExtendedByZero_inv Z.N hn.pos hϖ (io ι) e' y

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open CellEstimates.HeckeCongruences (forms StabTriv)
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l : ℕ} [Fact l.Prime] (Z : Setup n B C S) (ι : Ql l ≃+* ℂ)

theorem piHom_one {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J] {d : J → ℕ}
    (τ : ∀ j, Γ →* Mat (d j) ℂ) {g : Γ} (h : ∀ j, τ j g = 1) : piHom τ g = 1 := by
  rw [← map_one (piHom τ)]
  ext a b
  change ∏ j, τ j g _ _ = ∏ j, τ j 1 _ _
  simp [h]

theorem nat_c (w : Pl k) (N : ℕ) : (N : 𝓞 k) ∈ (conjPlace k w).asIdeal ↔ (N : 𝓞 k) ∈ w.asIdeal := by
  simp [conjPlace, Ideal.mem_comap]

include Z in
theorem Setup.cen (w : Pl k) : Algebra.IsCentral (Ew k w) (LocalAlgebraAt B w) ∧
    Module.finrank (Ew k w) (LocalAlgebraAt B w) = n ^ 2 := by
  have := Z.D.central
  refine ⟨⟨fun x hx => ?_⟩, by rw [Module.finrank_baseChange, Z.D.dim]⟩
  obtain ⟨a, e⟩ := exists_eq_algebraMap_of_central_baseChange x fun y => ((Subalgebra.mem_center_iff.1 hx) y).symm
  exact ⟨a, e.symm⟩

theorem ex_coef (T : PadicEmbeddingsAndAuxiliaryPrimes) (hl : HasSplitImaginaryQuadratic k l) (hS : ∀ w ∈ S, (l : 𝓞 k) ∉ w.asIdeal) (U : Set (Pl k))
    (hU : U ⊆ S) (hU' : ∀ x ∈ U, conjPlace k x ∉ U) (R : ∀ u, LT (l := l) Z u) (a : Fin n → ℤ)
    (ha : Antitone a) (ha' : ∀ i, a i = -a i.rev) {d} (ξ : GL (Fin n) ℂ →* Mat d ℂ) (hξ : IsHighestWeightRep a ξ) :
    ∃ St Sl pl ext sp, ∃ h1 h2 h3 h4 h5 h6, (∀ u ∈ U, u ∈ St) ∧ ∃ c : Coef B n C S l, c =
      ⟨St, h1, h2, Sl, h3, h4, pl, ext, h5, h6, sp, fun _ => a, fun _ => ha, fun _ => ha', fun _ => d,
        fun _ => ξ, fun _ => hξ, fun u => (R u).d, fun u => (R u).ρ, fun u _ => (R u).loc,
        fun u _ => (R u).opn, fun u _ => (R u).irr⟩ := by
  obtain ⟨St, a1, a2, a3⟩ := ex_half (conjPlace k) cPl_cPl S U (fun x h => Z.D.spl x h) hU hU'
  obtain ⟨Sl, -, b2, b3⟩ := ex_half (conjPlace k) cPl_cPl {w | (l : 𝓞 k) ∈ w.asIdeal} ∅
    (fun x h => ⟨(T k).2.1 l hl x h, (nat_c x l).2 h⟩) (by simp) (by simp)
  obtain ⟨pl, ext, c1, c2, -, c4⟩ := (T k).1 l
  have fin : St.Finite := S.finite_toSet.subset fun x h => (a2 x).2 (.inl h)
  exact ⟨fin.toFinset, Sl, pl, ext,
    fun τ => (Z.D.split _ fun h => hS _ h ((c4 _).2 ⟨τ, rfl⟩)).some,
    fun w => by simpa using a2 w, fun w => by simpa using a3 w, b2, b3, c1, c2,
    fun u hu => by simpa using a1 hu, _, rfl⟩

set_option maxHeartbeats 800000 in
theorem ex_coef0 (T : PadicEmbeddingsAndAuxiliaryPrimes) (hl : HasSplitImaginaryQuadratic k l) (hS : ∀ w ∈ S, (l : 𝓞 k) ∉ w.asIdeal) (U : Set (Pl k))
    (hU : U ⊆ S) (hU' : ∀ x ∈ U, conjPlace k x ∉ U) (R : ∀ u, LT (l := l) Z u) :
    ∃ (c : Coef B n C S l) (i₀ : ∀ j, Fin (c.d j)), (∀ u ∈ U, u ∈ c.St) ∧
      (∀ v g, (c.ρC ι v g).trace = (((R v).ρ g).map (io ι)).trace) ∧ c.wt ι = 0 ∧
      (∀ w ∉ S, ∀ g ∈ LocalUnitarySubgroup₂ B C w, c.τ ι g = 1) ∧ (∀ x ∈ Z.F.K, ∀ a b, a ≠ b → c.τ ι x a b = 0) ∧
      (∀ x, c.τ ι x i₀ i₀ = ∏ v ∈ c.St, io ι ((R v).ρ x (R v).i₀ (R v).i₀)) ∧
      ∀ j i, ∃ g, (g = 1 ∨ ∃ u ∈ S, g ∈ LocalUnitarySubgroup₂ B C u) ∧
        (∀ b, c.fac ι j g (i₀ j) b = if b = i then 1 else 0) ∧ ∀ j' ≠ j, c.fac ι j' g = 1 := by
  obtain ⟨St, Sl, pl, ext, sp, h1, h2', h3, h4, h5, h6, hU, c, hc⟩ := ex_coef Z T hl hS U hU hU' R 0
    (fun _ _ _ => le_rfl) (by simp) 1 isHighestWeightRep_one
  refine ⟨c, ?_⟩
  subst hc
  have inS : ∀ v ∈ St, v ∈ S := fun v h => (h1 v).2 (.inl h)
  have fl : ∀ v g, prG C v g = 1 → ((R v).ρ g).map (io ι) = 1 := fun v g h => by
    rw [(R v).loc g h, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨fun j => Sum.rec (fun _ => (0 : Fin 1)) (fun v => (R v).i₀) j, hU, fun _ _ => rfl, rfl,
    fun w hw g hg => piHom_one _ ?_, fun x hx a b hab => ?_, fun x => ?_, ?_⟩
  · rintro (τ | v)
    · rfl
    · exact fl v g (mem_Gv'.1 hg _ (fun e => hw (e ▸ inS _ v.2)) fun e => Z.cS hw (e ▸ inS _ v.2))
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hab
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rcases j with τ | v
    · exact (hj (Subsingleton.elim (α := Fin 1) _ _)).elim
    · exact (congrArg (io ι) ((R v).dg x hx _ _ hj)).trans (map_zero _)
  · refine (Fintype.prod_sum_type _).trans ?_
    exact (congrArg₂ (· * ·) (Finset.prod_eq_one fun _ _ => rfl)
      (Finset.prod_coe_sort St fun v => io ι ((R v).ρ x (R v).i₀ (R v).i₀))).trans (one_mul _)
  · rintro (τ | v) i
    · refine ⟨1, .inl rfl, fun b => ?_, fun _ _ => map_one _⟩
      exact (show (1 : Mat 1 ℂ) 0 b = 1 from (congrArg _ (Subsingleton.elim (α := Fin 1) b 0)).trans rfl).trans
        (if_pos (Subsingleton.elim (α := Fin 1) _ _)).symm
    · obtain ⟨g, hg, e⟩ := (R v).mo i
      refine ⟨g, .inr ⟨v, inS _ v.2, hg⟩, fun b => (congrArg (io ι) (e b)).trans (by
        by_cases h : b = i
        · exact (congrArg _ (if_pos h)).trans ((map_one _).trans (if_pos h).symm)
        · exact (congrArg _ (if_neg h)).trans ((map_zero _).trans (if_neg h).symm)), ?_⟩
      rintro (τ | v') hv
      · rfl
      · exact fl v' g (mem_Gv'.1 hg _ (fun e => hv (congrArg _ (Subtype.ext e)))
          fun e => h2' _ v.2 (e ▸ v'.2))

variable {ι} {c : Coef B n C S l}
include Z in
theorem four_c (T : DefiniteUnitaryStatements) (hn : 0 < n) (hL : Loc k n) {Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)} {u : Pl k} (hu : u ∈ c.St)
    (hs : ∀ e, IsInducedByConjugation k C u e → IsStar e (Pi.loc u) (Pi.loc (conjPlace k u))) {θ σ'} (h1 : c.IsCh ι u u θ)
    (h2 : IsJacquetLanglandsTransfer₂ θ σ') (h3 : IsUnramifiedTwist (Pi.loc u) σ') : ∃ θ σ σ', c.IsCh ι u (conjPlace k u) θ ∧ IsJacquetLanglandsTransfer₂ θ σ' ∧
      Pi.IsLoc (conjPlace k u) σ ∧ IsUnramifiedTwist σ σ' := by
  have huS := (c.St_spec u).2 (.inl hu)
  obtain ⟨e, he, -⟩ := T.spl n k B C u
  obtain ⟨j, -, -, j2, -⟩ := Z.H.iota (conjPlace k u) (Z.D.spl _ (Z.D.spl u huS).2).1
  have key : ∀ g : FiniteAdelicUnitaryGroup₄ B C, θ (prG C u (j (prG C _ g))) = θ (prG C u g) := fun g => by
    have := unitaryComponent_conjPlace_eq_one_of_eq_one Z (u := conjPlace k u) (g := g⁻¹ * j (prG C _ g)) (by simp [j2])
    have e : ∀ v, v = u → prG C v (g⁻¹ * j (prG C _ g)) = 1 → prG C u (j (prG C _ g)) = prG C u g := by
      rintro _ rfl h; rw [map_mul, map_inv, inv_mul_eq_one] at h; exact h.symm
    rw [e _ (cPl_cPl u) this]
  obtain ⟨a, b, d⟩ := T.auxiliary_statement_holds₂ n k B C S Z.F u e θ (fun x => θ (prG C u (j x))) hn Z.N Z.H
    (Z.D.spl u huS).1 he key
  obtain ⟨σ'', hσ⟩ := a σ'
  exact ⟨_, _, σ'', fun g => (key g).trans (h1 g), b _ _ hσ h2, (hL Pi _).1, d _ _ _ _ (hs e he) hσ h3⟩

theorem hasFixedVector_mono₂ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι] {τ : Γ →* Matrix ι ι ℂ} {π} {A A' : Set Γ}
    (h : HasNonzeroFixedVector τ π A) (e : A' ⊆ A) : HasNonzeroFixedVector τ π A' := let ⟨f, a, b, d⟩ := h; ⟨f, a, b, fun u hu => d u (e hu)⟩

variable (n B S) in
def StAt : Prop := ∀ w ∈ S, ∃ σ' : Rp (AutomorphicComparison.GLv (Fin n) w), IsJacquetLanglandsTransfer₂ (D := LocalAlgebraAt B w) (fun _ => 1) σ' ∧
  ∀ σ : Rp (AutomorphicComparison.GLv (Fin n) w), σ.Good → (IsUnramifiedTwist σ σ' ↔ AutomorphicRepresentationsGL.IsSt σ)

def ClsA (S : Finset (Pl k)) (u : Fin 2 → Pl k) (Ty : ∀ i, Rp (AutomorphicComparison.GLv (Fin n) (u i)) → Prop)
    (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) : Prop :=
  Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual ∧ Pi.Wt 0 ∧
  (∀ w ∈ S, (∀ i, w ≠ u i ∧ w ≠ conjPlace k (u i)) → AutomorphicRepresentationsGL.IsSt (Pi.loc w)) ∧ (∀ i, Ty i (Pi.loc (u i))) ∧
  ∀ w ∉ S, (Pi.loc w).Sph

set_option maxHeartbeats 2000000 in
theorem p63_aut (T : DefiniteUnitaryStatements) (St1 : StAt B n S) (hC : ClozelHarrisTaylorBaseChange) (hT : AutomorphicRepresentationsGL.LocalLanglandsGL) (hn : n.Prime) (h2 : n ≠ 2) (hL : Loc k n)
    (ι : Ql l ≃+* ℂ) (nl : n < l) (hl : HasSplitImaginaryQuadratic k l) (hS : ∀ w ∈ S, (l : 𝓞 k) ∉ w.asIdeal)
    (star : ∀ (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) w e, Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual →
      IsInducedByConjugation k C w e → IsStar e (Pi.loc w) (Pi.loc (conjPlace k w)))
    (u : Fin 2 → Pl k) (hu : ∀ i, u i ∈ S) (u01 : u 0 ≠ u 1) (uc : ∀ i j, conjPlace k (u i) ≠ u j)
    (Ty : ∀ i, Rp (AutomorphicComparison.GLv (Fin n) (u i)) → Prop) (R : ∀ i, LT (l := l) Z (u i))
    (χ : ∀ i, (LocalAlgebraAt B (u i))ˣ → ℂ) (σ' : ∀ i, Rp (AutomorphicComparison.GLv (Fin n) (u i)))
    (hχ : ∀ i g, (((R i).ρ g⁻¹).map (io ι)).trace = χ i (prG C _ g)) (hJ : ∀ i, IsJacquetLanglandsTransfer₂ (χ i) (σ' i))
    (hTy : ∀ i σ, σ.Good → (IsUnramifiedTwist σ (σ' i) ↔ Ty i σ))
    (N0 : ∀ σ, σ.Good → Ty 0 σ → ∃ P hP ho, ∀ a ∈ AutomorphicRepresentationsGL.rec' (pt (u 0) P hP ho) _ σ, a.1.2 = 0)
    {O : Type} [CommRing O] [Algebra O ℂ] [FaithfulSMul O ℂ] (θ : Z.F.K →* O)
    (hθ : ∀ x : Z.F.K, (∀ w ∈ S, prG C w x.1 = 1) → θ x = 1) (st : StabTriv (jG B C).range Z.F.K θ)
    (en : ∀ x : Z.F.K, io ι ((R 0).ρ x (R 0).i₀ (R 0).i₀) * io ι ((R 1).ρ x (R 1).i₀ (R 1).i₀) *
      algebraMap O ℂ (θ x) = 1) :
    (∀ i i', Z.T θ hθ i * Z.T θ hθ i' = Z.T θ hθ i' * Z.T θ hθ i) ∧ (∃ Pi, ClsA S u Ty Pi) ∧
    (∀ φ : Algebra.adjoin O (Set.range (Z.T θ hθ)) →ₐ[O] ℂ, ∃ Pi, ClsA S u Ty Pi ∧
      ∀ i, φ ⟨Z.T θ hθ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = tS Z Pi i) ∧
    ∀ Pi, ClsA S u Ty Pi → ∃ φ : Algebra.adjoin O (Set.range (Z.T θ hθ)) →ₐ[O] ℂ,
      ∀ i, φ ⟨Z.T θ hθ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = tS Z Pi i := by
  let R' : ∀ w, LT (l := l) Z w :=
    Function.update (Function.update (LT.one Z) (u 0) (R 0)) (u 1) (R 1)
  have r1 : ∀ i, R' (u i) = R i := Fin.forall_fin_two.2 ⟨by simp [R', Function.update_of_ne u01], by simp [R']⟩
  have r2 : ∀ w, (∀ i, w ≠ u i) → R' w = LT.one Z w := fun w h => by
    simp [R', Function.update_of_ne (h 0), Function.update_of_ne (h 1)]
  clear_value R'
  obtain ⟨c, i₀, hU, tr, wt, tv, dg, en', mo⟩ := ex_coef0 Z ι T.emb hl hS (Set.range u)
    (by rintro _ ⟨i, rfl⟩; exact hu i) (by rintro _ ⟨i, rfl⟩ ⟨j, e⟩; exact uc i j e.symm) R'
  have H := hC n l k B C S c ι hn.two_le nl (hn.odd_of_ne_two h2) hl hS Z.D
  have ch1 : ∀ i, c.IsCh ι (u i) (u i) (χ i) := fun i g => by rw [← hχ, ← r1 i, tr]
  have ch2 : ∀ v w, (∀ i, v ≠ u i) → c.IsCh ι v w fun _ => 1 := fun v w h g => by
    rw [tr, r2 v h]
    change 1 = ((1 : Mat 1 (Ol l)).map (io ι)).trace
    rw [Matrix.map_one _ (map_zero _) (map_one _)]; simp
  have hSt : ∀ i, u i ∈ c.St := fun i => hU _ ⟨i, rfl⟩
  have inS : ∀ v ∈ c.St, v ∈ S := fun v h => (c.St_spec v).2 (.inl h)
  refine core63 Z T.sat hn.pos hL H.one θ hθ st i₀ tv dg (fun x => ?_) mo _
    (fun _ h => h.2.2.2.2) (fun π hπ hf => ?_) fun Pi h => ?_
  · rw [en', Finset.prod_eq_mul_of_mem _ _ (hSt 0) (hSt 1) u01 fun v _ hv => by
      rw [r2 v (Fin.forall_fin_two.2 hv)]; exact map_one _, r1 0, r1 1, en]
  · rcases H.three π hπ fun v hv => hasFixedVector_mono₂ hf (Z.KD_eq_inf_Gv (inS v hv) ▸ fun _ h => h.1) with
      ⟨Pi, h⟩ | ⟨m, n', m1, e, Pi, h⟩
    · refine ⟨Pi, ⟨h.1, wt ▸ h.2.2.1, fun w hw hw' => ?_, fun i => ?_,
        fun w hw => ascend Z hL hπ h hw (hasFixedVector_mono₂ hf fun _ h => h.1)⟩, h.2.1⟩
      · obtain ⟨s, s1, s2⟩ := St1 w hw
        obtain ⟨σ, a, b⟩ : ∃ σ, Pi.IsLoc w σ ∧ IsUnramifiedTwist s σ := by
          rcases (c.St_spec w).1 hw with h' | h'
          · exact h.2.2.2.2 w h' w (.inl rfl) _ (ch2 _ _ fun i => (hw' i).1) s s1
          · exact h.2.2.2.2 _ h' w (.inr (cPl_cPl w).symm) _
              (ch2 _ _ fun i e => (hw' i).2 (by rw [← e, cPl_cPl])) s s1
        exact (s2 _ (hL Pi w).1.1).1 ((b.trans (.of_iso ((hL Pi w).2 σ a))).symm)
      · obtain ⟨σ, a, b⟩ := h.2.2.2.2 _ (hSt i) _ (.inl rfl) _ (ch1 i) _ (hJ i)
        exact (hTy i _ (hL Pi _).1.1).1 ((b.trans (.of_iso ((hL Pi _).2 σ a))).symm)
    · exfalso
      obtain ⟨σ₀, σ, a1, a2, a3, a4, a5⟩ := h.2 _ (hSt 0) _ (.inl rfl) _ (ch1 0) _ (hJ 0)
      obtain ⟨P, hP, ho, b⟩ := N0 σ a3 ((hTy 0 σ a3).1 a4.symm)
      obtain ⟨a, t, e'⟩ := (((Classical.epsilon_spec hT).1 (pt (u 0) P hP ho)).sc (Fin n') σ₀
        ⟨⟨0, Nat.pos_of_ne_zero fun z => hn.ne_zero (by rw [e, z, mul_zero])⟩⟩ a1.1).1 a2
      have := b _ (a5 P hP ho a t e' ▸ Multiset.mem_singleton_self _)
      change m - 1 = 0 at this
      omega
  · obtain ⟨π, a1, a2, a3, a4⟩ := H.four Pi h.1 (wt ▸ h.2.1) fun v hv w hw => by
      by_cases e : ∃ i, v = u i
      · obtain ⟨i, rfl⟩ := e
        have b := (hTy i _ (hL Pi _).1.1).2 (h.2.2.2.1 i)
        rcases hw with rfl | rfl
        · exact ⟨_, _, _, ch1 i, hJ i, (hL Pi _).1, b⟩
        · exact four_c Z T hn.pos hL (hSt i) (fun e => star Pi _ e h.1) (ch1 i) (hJ i) b
      · push Not at e
        have hw' : w ∈ S := by rcases hw with rfl | rfl; exacts [inS _ hv, (Z.D.spl _ (inS _ hv)).2]
        obtain ⟨s, s1, s2⟩ := St1 w hw'
        refine ⟨_, _, s, ch2 _ _ e, s1, (hL Pi _).1, (s2 _ (hL Pi w).1.1).2 (h.2.2.1 w hw' fun i => ?_)⟩
        rcases hw with rfl | rfl
        · exact ⟨e i, fun e' => c.St_disj _ (hSt i) (e' ▸ hv)⟩
        · exact ⟨fun e' => c.St_disj _ hv (e' ▸ hSt i), fun e' => e i (cPl_inj e')⟩
    exact ⟨π, a1, hasFixedVector_mono₂ (descend Z hL a1 a2 a3 a4 ∅ fun w _ hw => h.2.2.2.2 w hw)
      fun x hx => ⟨hx, mem_trivialComponentsSubgroup_iff.2 (by simp)⟩, a3⟩

end DefiniteUnitaryGroup
end
