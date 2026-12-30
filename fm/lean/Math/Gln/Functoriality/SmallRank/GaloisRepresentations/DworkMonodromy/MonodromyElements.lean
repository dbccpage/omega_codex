import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.RootElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigMonodromyStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

variable {N n u : ℕ}

lemma pow_eq_pow_of_modEq_of_pow_eq_one₂ {M : Type} [Monoid M] {z : M} {N : ℕ} (hz : z ^ N = 1) {a b : ℕ} (h : a ≡ b [MOD N]) :
    z ^ a = z ^ b := by
  rw [pow_eq_pow_mod a hz, pow_eq_pow_mod b hz, show a % N = b % N from h]

lemma u_cop (P : Par N n u) : u.Coprime N := by
  have h0 : 0 < orderOf (u : ZMod N) := by rw [P.ord]; exact P.np.pos
  exact (ZMod.isUnit_iff_coprime u N).1 (orderOf_pos_iff.1 h0).isUnit

lemma exists_gal_actsOnRootsOfUnityByPow (P : Par N n u) : ∃ σ : G, ActsOnRootsOfUnityByPow N σ (u : ZMod N) := by
  have h0 : 0 < N := by have := P.three; omega
  haveI : NeZero N := ⟨h0.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim h0
  have hu := hζ.pow_of_coprime u (u_cop P)
  have hc : IsConjRoot ℚ (ζ ^ u) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hu h0,
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ h0]
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  refine ⟨σ, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hσ, ZMod.val_natCast, ← pow_mul, mul_comm, pow_mul, ← pow_eq_pow_mod u hz]

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma fo (c : (kl p)ˣ) : IsOfFinOrder c := by
  obtain ⟨m, h1, h2⟩ := GaloisComparison.fin_order_kl c
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero ?_, h2⟩
  rintro rfl
  have : p = 1 := by simpa using h1.symm
  exact (Fact.out : p.Prime).one_lt.ne' this

lemma mem_integers_of_pow_eq_one_of_ne_zero {x : Ql p} {e : ℕ} (he : e ≠ 0) (h : x ^ e = 1) : x ∈ Ol p := by
  rw [Valuation.mem_valuationSubring_iff]
  by_contra hc
  have h1 := one_lt_pow₀ (not_le.1 hc) he
  rw [← map_pow, h, map_one] at h1
  exact lt_irrefl _ h1

lemma ex_x (P : Par N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) {e : ℕ} (he : e.Prime) (hd : e ∣ N) (hp : ¬ p ∣ e) :
    ∃ (s : G0 N n u P) (z : Qb) (ζ : kl p), s ∈ DecompositionGroupAtPlace N n u P p0 ∧ z ^ N = 1 ∧
      rr P F X0 s = rd (F.V0 1 z) ∧ IsPrimitiveRoot ζ e ∧
      (rr P F X0 s).val = Matrix.diagonal fun i : Fin n => ζ ^ u ^ i.val := by
  have hN : 0 < N := by have := P.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : Fact e.Prime := ⟨he⟩
  obtain ⟨z, hz⟩ := ex_prim he.pos
  have hzN : z ^ N = 1 := by
    obtain ⟨c, rfl⟩ := hd
    rw [pow_mul, hz.pow_eq_one, one_pow]
  obtain ⟨s, hs, h1, h2⟩ := exists_mem_decompositionGroupAtPlace_over P p0 1 (memPowersMod_one₄ P) (actsOnRootsOfUnityByPow_one₂ P) hzN
  have hr := conjResidualRep_decomposition_eq_reduction P F h0 hs h1 h2
  obtain ⟨e', he', hv⟩ := F.v0z
  have hw : j z ^ e = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  have hwm := mem_integers_of_pow_eq_one_of_ne_zero he.ne_zero hw
  let w' : Ol p := ⟨j z, hwm⟩
  have hw' : w' ^ e = 1 := Subtype.ext hw
  let ζ₀ : kl p := IsLocalRing.residue (Ol p) w'
  have e1 : ζ₀ ^ e = 1 := by rw [← map_pow, hw', map_one]
  have w1 : w' ≠ 1 := fun h => hz.ne_one he.one_lt (j.injective (by
    rw [map_one]; exact congrArg Subtype.val h))
  have gs : ∑ i ∈ Finset.range e, w' ^ i = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 w1)
    rw [mul_geom_sum, hw', sub_self, mul_zero]
  have e2 : ζ₀ ≠ 1 := fun h => by
    have := congrArg (IsLocalRing.residue (Ol p)) gs
    rw [map_sum, map_zero] at this
    simp only [map_pow] at this
    have h3 : ∀ i, IsLocalRing.residue (Ol p) w' ^ i = 1 := fun i => by
      show ζ₀ ^ i = 1
      rw [h, one_pow]
    simp only [h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact hp ((CharP.cast_eq_zero_iff (kl p) p e).1 this)
  have hprim : IsPrimitiveRoot ζ₀ e := orderOf_eq_prime e1 e2 ▸ IsPrimitiveRoot.orderOf ζ₀
  have cop : (e'.val).Coprime e := by
    have := ZMod.val_coe_unit_coprime he'.unit
    rw [IsUnit.unit_spec] at this
    exact this.coprime_dvd_right hd
  refine ⟨s, z, ζ₀ ^ e'.val, hs, hzN, hr, hprim.pow_of_coprime _ cop, ?_⟩
  rw [hr]
  ext i i'
  have hvv := congrFun (congrFun (hv z hzN) i) i'
  rw [genericFibreGL_val] at hvv
  by_cases hii : i = i'
  · subst hii
    rw [Matrix.diagonal_apply_eq] at hvv ⊢
    have h4 : (F.V0 1 z).val i i = w' ^ (e' * (u : ZMod N) ^ i.val).val := Subtype.ext hvv
    show IsLocalRing.residue (Ol p) ((F.V0 1 z).val i i) = _
    rw [h4, map_pow, ← pow_mul]
    refine pow_eq_pow_of_modEq_of_pow_eq_one₂ e1 (Nat.ModEq.of_dvd hd ?_)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · rw [Matrix.diagonal_apply_ne _ hii] at hvv ⊢
    have h4 : (F.V0 1 z).val i i' = 0 := Subtype.ext hvv
    show IsLocalRing.residue (Ol p) ((F.V0 1 z).val i i') = _
    rw [h4, map_zero]

lemma v0_pow (F : Fam N n u p j J) {z : Qb} (hz : z ^ N = 1) (m : ℕ) :
    F.V0 1 (z ^ m) = F.V0 1 z ^ m := by
  have h1 : (1 : G) ∈ Gal (K0 N n u) := one_mem _
  have hm : ∀ a b : Qb, a ^ N = 1 → b ^ N = 1 → F.V0 1 (a * b) = F.V0 1 a * F.V0 1 b := fun a b ha hb => by
    have := F.v0mul 1 1 a b h1 h1 ha hb
    simpa using this
  induction m with
  | zero =>
    have := hm 1 1 (one_pow N) (one_pow N)
    rw [mul_one] at this
    simpa using this
  | succ m ih =>
    rw [pow_succ, pow_succ, hm _ _ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) hz, ih]

lemma ex_phi (P : Par N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) {z : Qb} (hz : z ^ N = 1) (hn : 1 < n) :
    ∃ s : G0 N n u P, s ∈ DecompositionGroupAtPlace N n u P p0 ∧
      rr P F X0 s * rd (F.V0 1 z) * (rr P F X0 s)⁻¹ = rd (F.V0 1 z) ^ u := by
  obtain ⟨σ, hO⟩ := exists_gal_actsOnRootsOfUnityByPow P
  have ha : MemPowersMod N n u (u : ZMod N) := ⟨1, hn, by simp⟩
  obtain ⟨s, hs, h1, h2⟩ := exists_mem_decompositionGroupAtPlace_over P p0 σ ha hO (one_pow N)
  rw [constant_one₂, one_mul] at h2
  refine ⟨s, hs, ?_⟩
  have hσ := mem_gal_of_actsOnRootsOfUnityByPow₂ P ha hO
  have hr : rr P F X0 s = rd (F.V0 σ 1) :=
    conjResidualRep_decomposition_eq_reduction P F h0 hs h1 (by rw [constant_one₂, one_mul]; exact h2)
  have e1 : σ z = z ^ u := by
    rw [hO z hz, ZMod.val_natCast, ← pow_eq_pow_mod u hz]
  have hz' : (z ^ u) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have e2 : F.V0 σ 1 * F.V0 1 z = F.V0 1 z ^ u * F.V0 σ 1 := by
    rw [v0_a F hσ hz, e1, ← v0_b F hσ hz', v0_pow F hz]
  rw [hr, ← map_mul, e2, map_mul, map_pow, mul_inv_cancel_right]

end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

lemma not_dvd {N p : ℕ} (hp : p.Prime) (h : p ≡ 1 [MOD N]) : ¬ p ∣ N := fun hd => by
  have := Nat.ModEq.of_dvd hd h
  simp [Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt hp.one_lt] at this

theorem bigH (gt : BigImageGroupCriterion) (c1 : CaseI) (c2 : CaseII) : DworkBigMonodromy := by
  intro n hn hn2
  refine ⟨8 * n + 8, ?_⟩
  intro N u e p _ j J F P he hd ho hJ hnN hpN hC
  have hpp : p.Prime := Fact.out
  have hpN' := not_dvd hpp hpN
  have hp2 : ¬ p ∣ 2 * N := fun h => by
    rcases (hpp.dvd_mul).1 h with h | h
    · have := Nat.le_of_dvd two_pos h
      omega
    · exact hpN' h
  have hpe : ¬ p ∣ e := fun h => hpN' (h.trans hd)
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨X0, hX0⟩ := F.spec0 p0
  have h0 : IsAdaptedBasisAtZero F p0 X0 := hX0
  obtain ⟨s0, z, ζ, hs0, hz, hr, hζ, hx⟩ := ex_x P F h0 he hd hpe
  obtain ⟨s1, hs1, hφ⟩ := ex_phi P F h0 hz hn.one_lt
  rw [← hr] at hφ
  have hnorm : ∀ g ∈ (rr P F X0).range, ∀ h ∈ (DworkGeometricSubgroup₂ N n u P).map (rr P F X0),
      g * h * g⁻¹ ∈ (DworkGeometricSubgroup₂ N n u P).map (rr P F X0) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b * a⁻¹, (ge_normal P).conj_mem b hb a, by simp⟩
  have hsup : (rr P F X0).range ≤
      (DworkGeometricSubgroup₂ N n u P).map (rr P F X0) ⊔ (DecompositionGroupAtPlace N n u P p0).map (rr P F X0) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨s, hs, h, hh, rfl⟩ := g0_split P p0 g
    rw [map_mul, sup_comm]
    exact Subgroup.mul_mem_sup ⟨s, hs, rfl⟩ ⟨h, hh, rfl⟩
  have htr : ∀ g ∈ (rr P F X0).range, g.val.trace ^ p = g.val.trace := by
    rintro _ ⟨g, rfl⟩
    have e1 : (rr P F X0 g).val.trace = (F.rhob g.1).val.trace := by
      rw [conjResidualRep_apply, Units.val_mul, Units.val_mul]
      exact Matrix.trace_units_conj' X0 _
    rw [e1]
    have := F.ratG g.1 g.2 1 (by simpa using hpN)
    simpa using this
  have hJ1 : LarsenPinkRootElements.J n < e := (le_max_left _ _).trans_lt hJ
  have hJ2 : 23 ^ n ^ 2 < e := (le_max_right _ _).trans_lt hJ
  have main := gt n hn hn2 p e u (kl p) (rr P F X0).range ((DworkGeometricSubgroup₂ N n u P).map (rr P F X0))
    ((DecompositionGroupAtPlace N n u P p0).map (rr P F X0)) (rr P F X0 s0) (rr P F X0 s1) ζ hpp fo (fin_range P F X0)
    (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) hnorm (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) (t_solv P F h0) hsup he hJ1 hJ2
    ho (Nat.ModEq.of_dvd hd hpN) hζ hx ⟨_, rfl⟩ ⟨_, rfl⟩ hφ htr
  rcases main with h | ⟨h1, h2⟩ | ⟨X, h1, h2⟩
  · exact (c1 N n u p j J F p0 X0 P hp2 (by omega) h0
      fun g hg => h _ ⟨⟨g, geo_g0 P hg⟩, hg, rfl⟩).elim
  · refine (c2 N n u p j J F p0 X0 P hpN' hnN h0 (fun g hg => h1 _ ⟨⟨g, geo_g0 P hg⟩, hg, rfl⟩)
      fun i k => ?_).elim
    obtain ⟨_, ⟨b, hb, rfl⟩, τ, h3, h4⟩ := h2 i k
    exact ⟨b.1, hb, τ, h3, h4⟩
  · refine ⟨X * X0⁻¹, fun h hrat hdet => ?_, fun g hg => ?_⟩
    · obtain ⟨b, hb, e1⟩ := h1 h hrat hdet
      refine ⟨b.1, hb, ?_⟩
      rw [conjResidualRep_apply] at e1
      have e2 : F.rhob b.1 = X0 * (X0⁻¹ * F.rhob b.1 * X0) * X0⁻¹ := by group
      rw [e2, e1]
      group
    · obtain ⟨c, hc⟩ := h2 _ ⟨⟨g, hg⟩, rfl⟩
      refine ⟨c, ?_⟩
      have e1 : X * rr P F X0 ⟨g, hg⟩ * X⁻¹ = X * X0⁻¹ * F.rhob g * (X * X0⁻¹)⁻¹ := by
        rw [conjResidualRep_apply]; group
      rw [← e1]
      exact hc

end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open Matrix

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

section frob
variable {m p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p]

def Fr (m p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] : GL (Fin m) k →* GL (Fin m) k :=
  Matrix.GeneralLinearGroup.map (frobenius k p)

variable {k}

lemma fr_val (g : GL (Fin m) k) (i j : Fin m) : (Fr m p k g).val i j = g.val i j ^ p := rfl

lemma mem_fix {g : GL (Fin m) k} : g ∈ LarsenPink.fix (Fr m p k) ↔ HasFrobeniusFixedEntries p g := by
  constructor
  · intro h i j
    have h1 : Fr m p k g = g := h
    rw [← fr_val, h1]
  · intro h
    exact Units.ext (Matrix.ext fun i j => by rw [MonoidHom.id_apply, fr_val]; exact h i j)

lemma kind_fr : LarsenPink.Kind (p ^ 1) (Fr m p k) := Or.inl fun g => by
  ext i j
  rw [fr_val, pow_one]
  rfl

lemma det_tot : (Matrix.mvPolynomialX (Fin m) (Fin m) k).det.totalDegree ≤ m := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun σ _ => ?_)
  have h1 : (∏ i, Matrix.mvPolynomialX (Fin m) (Fin m) k (σ i) i).totalDegree ≤ m := by
    refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
    simp [Matrix.mvPolynomialX_apply, MvPolynomial.totalDegree_X]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact h1
  · rw [h, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg]; exact h1

lemma frobenius_fixedPoints_property_of_lt (hp : 4 * m ^ 2 + m < p) : LarsenPinkRootElements.IsGenericSubgroup (LarsenPink.fix (Fr m p k)) := by
  intro R d hd hR h0
  have hpp : p.Prime := Fact.out
  let f : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  let S : Finset k := Finset.univ.image f
  have hS : S.card = p := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, ZMod.card]
  have hSp : ∀ x ∈ S, x ^ p = x := fun x hx => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    rw [← map_pow, ZMod.pow_card]
  have hD0 := Matrix.det_mvPolynomialX_ne_zero (Fin m) k
  have hdeg : ∀ i, (R * (Matrix.mvPolynomialX (Fin m) (Fin m) k).det).degreeOf i < S.card := fun i => by
    have h1 := MvPolynomial.degreeOf_le_totalDegree (R * (Matrix.mvPolynomialX (Fin m) (Fin m) k).det) i
    have h2 := MvPolynomial.totalDegree_mul R (Matrix.mvPolynomialX (Fin m) (Fin m) k).det
    have h3 := hR.totalDegree_le
    have h4 := det_tot (m := m) (k := k)
    rw [hS]
    omega
  have Q0 := MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S) hdeg fun x hx => by
    let M : Matrix (Fin m) (Fin m) k := Matrix.of fun i j => x (i, j)
    have hdet : MvPolynomial.eval x (Matrix.mvPolynomialX (Fin m) (Fin m) k).det = M.det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [M, Matrix.mvPolynomialX_apply]
    rw [map_mul, hdet]
    by_cases h : M.det = 0
    · rw [h, mul_zero]
    · have := h0 (Matrix.GeneralLinearGroup.mkOfDetNeZero M h) (mem_fix.2 fun i j => hSp _ (hx (i, j)))
      have e : LarsenPink.ev (Matrix.GeneralLinearGroup.mkOfDetNeZero M h).val R = MvPolynomial.eval x R := by
        rw [LarsenPink.ev, MvPolynomial.aeval_eq_eval]
        rfl
      rw [e] at this
      rw [this, zero_mul]
  exact (mul_eq_zero.1 Q0).resolve_right hD0

lemma exists_isTransvection_fixed_frobeniusGL (hm : 2 ≤ m) : ∃ g ∈ LarsenPink.fix (Fr m p k), LarsenPinkRootElements.IsTransvection g := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let v : Fin m → k := Pi.single i0 1
  let φ : Fin m → k := Pi.single i1 1
  have hdot : φ ⬝ᵥ v = 0 := by simp [φ, v, hne.symm]
  obtain ⟨g, hg⟩ := LarsenPinkRootElements.Simp.tvU (y := vecMulVec v φ) ⟨v, φ, hdot, rfl⟩
  refine ⟨g, mem_fix.2 fun i j => ?_, ?_⟩
  · rw [hg, Matrix.add_apply, Matrix.vecMulVec_apply, add_pow_char, mul_pow, Matrix.one_apply]
    have h1 : ∀ a : Fin m, ∀ b : Fin m, ((Pi.single a 1 : Fin m → k) b) ^ p = (Pi.single a 1 : Fin m → k) b := by
      intro a b
      by_cases h : b = a
      · subst h; simp
      · simp [Pi.single_apply, h, (Fact.out : p.Prime).ne_zero]
    rw [h1 i0 i, h1 i1 j]
    by_cases h : i = j
    · simp [h]; rfl
    · simp [h, (Fact.out : p.Prime).ne_zero]; rfl
  · refine ⟨?_, v, φ, hdot, by rw [hg, add_sub_cancel_left]⟩
    rw [hg, add_sub_cancel_left]
    intro h
    have := congrFun (congrFun h i0) i1
    simp [Matrix.vecMulVec_apply, v, φ] at this

lemma mem_special_fixed_frobeniusGL_iff {g : GL (Fin m) k} : g ∈ LarsenPinkRootElements.SpecialFixedSubgroup (Fr m p k) ↔ HasFrobeniusFixedEntries p g ∧ g.val.det = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mem_fix.1 h1, ?_⟩
    have : Matrix.GeneralLinearGroup.det g = 1 := h2
    exact congrArg Units.val this
  · rintro ⟨h1, h2⟩
    exact ⟨mem_fix.2 h1, Units.ext h2⟩

lemma isTransvection_pow_char {g : GL (Fin m) k} (hm : 1 ≤ m) (h : LarsenPinkRootElements.IsTransvection g) : g ^ p = 1 := by
  obtain ⟨-, v, φ, hd, hω⟩ := h
  have hpp : p.Prime := Fact.out
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have sq : (g.val - 1) * (g.val - 1) = 0 := by
    rw [hω, Matrix.vecMulVec_mul_vecMulVec, hd]
    simp
  have e : g.val = 1 + (g.val - 1) := by abel
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, e, add_pow_char_of_commute _ (Commute.one_left _), one_pow]
  have : (g.val - 1) ^ p = 0 := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
    rw [hq, pow_add, pow_two, sq, mul_zero]
  simp [add_sub_cancel_left, this]

end frob
end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open Matrix

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

section sc
variable {m : ℕ} {k : Type} [Field k]

lemma smul_val (c : kˣ) (g : GL (Fin m) k) : (c • g).val = (c : k) • g.val := rfl

lemma smul_mul_smul' (c c' : kˣ) (g g' : GL (Fin m) k) : (c • g) * (c' • g') = (c * c') • (g * g') := by
  apply Units.ext
  simp only [Units.val_mul, smul_val, Units.val_mul, smul_mul_smul_comm]

lemma smul_inv' (c : kˣ) (g : GL (Fin m) k) : (c • g)⁻¹ = c⁻¹ • g⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [smul_mul_smul', mul_inv_cancel, mul_inv_cancel, one_smul]

lemma comm_smul (c c' : kˣ) (g g' : GL (Fin m) k) : ⁅c • g, c' • g'⁆ = ⁅g, g'⁆ := by
  rw [commutatorElement_def, commutatorElement_def, smul_inv', smul_inv', smul_mul_smul',
    smul_mul_smul', smul_mul_smul']
  have : c * c' * c⁻¹ * c'⁻¹ = 1 := by
    rw [mul_comm c c', mul_inv_cancel_right, mul_inv_cancel]
  rw [this, one_smul]

lemma smul_one_comm (c : kˣ) (g : GL (Fin m) k) : (c • (1 : GL (Fin m) k)) * g = g * (c • 1) := by
  apply Units.ext
  simp [smul_val]

lemma center_smul (hm : 0 < m) {g : GL (Fin m) k} (h : g ∈ Subgroup.center (GL (Fin m) k)) :
    ∃ c : kˣ, g = c • 1 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 h
  have a0 : a ≠ 0 := by
    rintro rfl
    have h1 : g.val = 0 := by rw [← ha]; simp
    exact g.ne_zero h1
  refine ⟨Units.mk0 a a0, Units.ext ?_⟩
  rw [smul_val, ← ha]
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

lemma rat_smul {p : ℕ} {c : kˣ} {g : GL (Fin m) k} (hc : (c : k) ^ p = c) (h : HasFrobeniusFixedEntries p g) :
    HasFrobeniusFixedEntries p (c • g) := fun i j => by
  rw [smul_val, Matrix.smul_apply, smul_eq_mul, mul_pow, hc, h i j]

lemma root {p n : ℕ} (hp : 2 < p) (hn : n.Prime) (hnp : ¬ p ≡ 1 [MOD n]) {d : k} (hd0 : d ≠ 0)
    (hd : d ^ p = d) : ∃ b : k, b ≠ 0 ∧ b ^ p = b ∧ b ^ n = d := by
  have cop : n.Coprime (p - 1) := (Nat.Prime.coprime_iff_not_dvd hn).2 fun h =>
    hnp ((Nat.modEq_iff_dvd' (by omega)).2 h).symm
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop (by omega)
  have h1 : d ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ hd0
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hd, one_mul]
  have h2 : d ^ (n * a) = d := by
    have : n * a ≡ 1 [MOD p - 1] := by
      rw [Nat.ModEq, ha, Nat.mod_eq_of_lt (by omega)]
    rw [pow_eq_pow_of_modEq_of_pow_eq_one₂ h1 this, pow_one]
  refine ⟨d ^ a, pow_ne_zero _ hd0, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hd]
  · rw [← pow_mul, mul_comm, h2]
end sc

section fr
variable {n p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

lemma to_sl (hp : 2 < p) (hn : n.Prime) (hnp : ¬ p ≡ 1 [MOD n]) {M : GL (Fin n) k} (h : HasFrobeniusFixedEntries p M) :
    ∃ s ∈ LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k), ∃ c : kˣ, M = c • s := by
  have hd0 : M.val.det ≠ 0 := ((Matrix.isUnits_det_units M).ne_zero)
  have hd : M.val.det ^ p = M.val.det := by
    have := (frobenius k p).map_det M.val
    have e : (frobenius k p).mapMatrix M.val = M.val := by
      ext i j
      exact h i j
    rw [e] at this
    exact this
  obtain ⟨b, b0, hb, hbn⟩ := root hp hn hnp hd0 hd
  let c : kˣ := Units.mk0 b b0
  have hc : ((c⁻¹ : kˣ) : k) ^ p = (c⁻¹ : kˣ) := by
    show (b⁻¹) ^ p = b⁻¹
    rw [inv_pow, hb]
  refine ⟨c⁻¹ • M, mem_special_fixed_frobeniusGL_iff.2 ⟨rat_smul hc h, ?_⟩, c, (smul_inv_smul c M).symm⟩
  rw [smul_val, Matrix.det_smul, Fintype.card_fin]
  show (b⁻¹) ^ n * _ = 1
  rw [inv_pow, hbn, inv_mul_cancel₀ hd0]

abbrev G1 (n p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] : Type :=
  LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k) ⧸ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k))

lemma key_mk {x y : LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)} {a b : kˣ} (h : a • x.1 = b • y.1) :
    (QuotientGroup.mk x : G1 n p k) = QuotientGroup.mk y := by
  rw [QuotientGroup.eq, Subgroup.mem_center_iff]
  have e : (x⁻¹ * y).1 = (b⁻¹ * a) • (1 : GL (Fin n) k) := by
    have h1 : y.1 = (b⁻¹ * a) • x.1 := by rw [mul_smul, h, inv_smul_smul]
    show x.1⁻¹ * y.1 = _
    rw [h1]
    apply Units.ext
    simp [smul_val]
  intro g
  apply Subtype.ext
  show g.1 * (x⁻¹ * y).1 = (x⁻¹ * y).1 * g.1
  rw [e, smul_one_comm]

lemma ex_pi (hp : 2 < p) (hn : n.Prime) (hnp : ¬ p ≡ 1 [MOD n]) {E : Type} [Group E]
    (Y : E →* GL (Fin n) k) (a1 : ∀ e, ∃ c : kˣ, HasFrobeniusFixedEntries p (c • Y e)) :
    ∃ π : E →* G1 n p k, ∀ e, ∃ (s : LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)) (c : kˣ), Y e = c • s.1 ∧
      π e = QuotientGroup.mk s := by
  have ex : ∀ e, ∃ (s : LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)) (c : kˣ), Y e = c • s.1 := fun e => by
    obtain ⟨c, hc⟩ := a1 e
    obtain ⟨s, hs, c', e1⟩ := to_sl hp hn hnp hc
    exact ⟨⟨s, hs⟩, c⁻¹ * c', by rw [mul_smul, ← e1, inv_smul_smul]⟩
  choose s c hs using ex
  refine ⟨MonoidHom.mk' (fun e => QuotientGroup.mk (s e)) fun a b => ?_, fun e =>
    ⟨s e, c e, hs e, rfl⟩⟩
  rw [← QuotientGroup.mk_mul]
  apply key_mk (a := c (a * b)) (b := c a * c b)
  rw [← hs, map_mul, hs a, hs b, smul_mul_smul']
  rfl

end fr

lemma pow_prime_one {G : Type} [Group G] [Finite G] {l : ℕ} (hc : Nat.card G < l) (hl : l.Prime)
    {x : G} (hx : x ^ l = 1) : x = 1 := by
  have h1 := orderOf_dvd_of_pow_eq_one hx
  rcases (Nat.dvd_prime hl).1 h1 with h | h
  · exact orderOf_eq_one_iff.1 h
  · have h2 := Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard x)
    omega

lemma kill {n l : ℕ} [Fact l.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k l] {E : Type} [Group E]
    {G₁ : Type} [Group G₁] [Finite G₁] (hc : Nat.card G₁ < l) (hn3 : 3 ≤ n) (hl : 23 ≤ l)
    (Y : E →* GL (Fin n) k) (f : E →* G₁)
    (hK : ∀ e, Y e ∈ Subgroup.center (GL (Fin n) k) → f e = 1)
    (b1 : ∀ e, ∃ c : kˣ, HasFrobeniusFixedEntries l (c • Y e))
    (b2 : ∀ h : GL (Fin n) k, HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ e, Y e = h) (a b : E) : f ⁅a, b⁆ = 1 := by
  have hlp : l.Prime := Fact.out
  have gen := LarsenPinkRootElements.transvectionGeneration_holds n l 1 k (Fr n l k) hn3 hlp (by simpa using hl) kind_fr
  have hcl : Subgroup.closure {g | g ∈ LarsenPink.fix (Fr n l k) ∧ LarsenPinkRootElements.IsTransvection g} ≤ f.ker.map Y :=
    (Subgroup.closure_le _).2 (by
      rintro t ⟨ht, tv⟩
      have hdet : t.val.det = 1 := by
        have := LarsenPinkRootElements.Simp.det_one_add_eq_one tv.2
        rwa [add_sub_cancel] at this
      obtain ⟨e, rfl⟩ := b2 t (mem_fix.1 ht) hdet
      have h1 : Y e ^ l = 1 := isTransvection_pow_char (by omega) tv
      have h2 : Y (e ^ l) ∈ Subgroup.center (GL (Fin n) k) := by
        rw [map_pow, h1]; exact one_mem _
      have h3 : f e ^ l = 1 := by rw [← map_pow]; exact hK _ h2
      exact ⟨e, pow_prime_one hc hlp h3, rfl⟩)
  obtain ⟨ca, ha⟩ := b1 a
  obtain ⟨cb, hb⟩ := b1 b
  have e1 : Y ⁅a, b⁆ = ⁅ca • Y a, cb • Y b⁆ := by rw [comm_smul, map_commutatorElement]
  have hS : Y ⁅a, b⁆ ∈ LarsenPinkRootElements.SpecialFixedSubgroup (Fr n l k) := by
    show Y ⁅a, b⁆ ∈ LarsenPink.fix (Fr n l k) ⊓ Matrix.GeneralLinearGroup.det.ker
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [e1, commutatorElement_def]
      have m1 := mem_fix.2 ha
      have m2 := mem_fix.2 hb
      exact mul_mem (mul_mem (mul_mem m1 m2) (inv_mem m1)) (inv_mem m2)
    · rw [MonoidHom.mem_ker, map_commutatorElement, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm, mul_comm]
  obtain ⟨g, hg, e2⟩ := hcl (gen hS)
  have h3 : Y (g⁻¹ * ⁅a, b⁆) ∈ Subgroup.center (GL (Fin n) k) := by
    rw [map_mul, map_inv, e2, inv_mul_cancel]; exact one_mem _
  have h4 := hK _ h3
  rw [map_mul, map_inv, show f g = 1 from hg, inv_one, one_mul] at h4
  exact h4

end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open Matrix

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

section sf
variable {n p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

lemma special_fixed_frobeniusGL_simple_and_center [IsAlgClosed k] (hn3 : 3 ≤ n) (hp : 4 * n ^ 2 + n + 23 < p) :
    Finite (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)) ∧ ⁅LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k), LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)⁆ = LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k) ∧
      IsSimpleGroup (G1 n p k) ∧ ∀ g : LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k), g ∈ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)) →
        (g : GL (Fin n) k) ∈ Subgroup.center _ :=
  LarsenPinkRootElements.simp LarsenPinkRootElements.transvectionGeneration_holds n p 1 k (Fr n p k) hn3 Fact.out (by rw [pow_one]; omega) kind_fr
    (frobenius_fixedPoints_property_of_lt (by omega)) (exists_isTransvection_fixed_frobeniusGL (by omega))

lemma card_special_fixed_frobeniusGL_le : Nat.card (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)) ≤ p ^ n ^ 2 := by
  have hpp : p.Prime := Fact.out
  have P0 := FiniteField.X_pow_card_sub_X_ne_zero k hpp.one_lt
  let R : Finset k := (Polynomial.X ^ p - Polynomial.X : Polynomial k).roots.toFinset
  have hR : R.card ≤ p := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq k hpp.one_lt]
  have hm : ∀ x : k, x ^ p = x → x ∈ R := fun x hx => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots P0]
    simp [Polynomial.IsRoot, hx]
  let ι : LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k) → (Fin n × Fin n → R) := fun g ij =>
    ⟨g.1.val ij.1 ij.2, hm _ ((mem_special_fixed_frobeniusGL_iff.1 g.2).1 ij.1 ij.2)⟩
  have hι : Function.Injective ι := fun a b e => Subtype.ext (Units.ext (Matrix.ext fun i j =>
    congrArg Subtype.val (congrFun e (i, j))))
  refine (Nat.card_le_card_of_injective ι hι).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp only [Nat.card_prod, Nat.card_fin]
  rw [sq]
  exact Nat.pow_le_pow_left hR _

lemma exists_noncommuting_pair [IsAlgClosed k] (hn3 : 3 ≤ n) (hp : 4 * n ^ 2 + n + 23 < p) :
    ∃ a b : G1 n p k, a * b ≠ b * a := by
  obtain ⟨-, com, sim, -⟩ := special_fixed_frobeniusGL_simple_and_center (k := k) hn3 hp
  by_contra h
  push Not at h
  have hle : ⁅LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k), LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)⁆ ≤
      (Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k))).map (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)).subtype :=
    Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => ⟨⁅(⟨g₁, h₁⟩ : LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)), ⟨g₂, h₂⟩⁆, by
      refine (QuotientGroup.eq_one_iff _).1 ?_
      have := map_commutatorElement (QuotientGroup.mk' (Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k))))
        (⟨g₁, h₁⟩ : LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)) ⟨g₂, h₂⟩
      rw [QuotientGroup.mk'_apply] at this
      rw [this, commutatorElement_eq_one_iff_mul_comm]
      exact h _ _, rfl⟩
  have all : ∀ y : LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k), (QuotientGroup.mk y : G1 n p k) = 1 := fun y => by
    obtain ⟨z, hz, e⟩ := hle (by rw [com]; exact y.2)
    have : z = y := Subtype.ext e
    rw [← this]
    exact (QuotientGroup.eq_one_iff _).2 hz
  obtain ⟨a, b, hab⟩ := exists_pair_ne (G1 n p k)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact hab ((all a).trans (all b).symm)
end sf

theorem goursat_exists_of_ratM (gour : GoursatSimpleFactor) {n p l : ℕ} [Fact p.Prime] [Fact l.Prime] {k₁ k₂ : Type} [Field k₁]
    [Field k₂] [IsAlgClosed k₁] [IsAlgClosed k₂] [CharP k₁ p] [CharP k₂ l] {E : Type} [Group E]
    (Y₁ : E →* GL (Fin n) k₁) (Y₂ : E →* GL (Fin n) k₂) (hn : n.Prime) (hn3 : 3 ≤ n)
    (hp : 4 * n ^ 2 + n + 23 < p) (hnp : ¬ p ≡ 1 [MOD n]) (hl : p ^ n ^ 2 < l)
    (a1 : ∀ e, ∃ c : k₁ˣ, HasFrobeniusFixedEntries p (c • Y₁ e))
    (a2 : ∀ h : GL (Fin n) k₁, HasFrobeniusFixedEntries p h → h.val.det = 1 → ∃ e, Y₁ e = h)
    (b1 : ∀ e, ∃ c : k₂ˣ, HasFrobeniusFixedEntries l (c • Y₂ e))
    (b2 : ∀ h : GL (Fin n) k₂, HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ e, Y₂ e = h)
    (h : GL (Fin n) k₁) (hh : HasFrobeniusFixedEntries p h) :
    ∃ e, (∃ c : k₁ˣ, Y₁ e = c • h) ∧ ∃ c' : k₂ˣ, Y₂ e = c' • 1 := by
  obtain ⟨fin, -, sim, ce⟩ := special_fixed_frobeniusGL_simple_and_center (k := k₁) hn3 hp
  obtain ⟨π, hπ⟩ := ex_pi (by omega) hn hnp Y₁ a1
  let K : Subgroup E := (Subgroup.center (GL (Fin n) k₂)).comap Y₂
  have hle : p ≤ p ^ n ^ 2 := Nat.le_self_pow (by positivity) p
  have hcard : Nat.card (G1 n p k₁) < l :=
    ((Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective).trans card_special_fixed_frobeniusGL_le).trans_lt hl
  have psurj : ∀ a : G1 n p k₁, ∃ e, π e = a := fun a => by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨e, he⟩ := a2 s.1 (mem_special_fixed_frobeniusGL_iff.1 s.2).1 (mem_special_fixed_frobeniusGL_iff.1 s.2).2
    obtain ⟨s', c, h1, h2⟩ := hπ e
    refine ⟨e, h2.trans (key_mk (a := c) (b := 1) ?_)⟩
    rw [← h1, he, one_smul]
  obtain ⟨a₀, b₀, hab⟩ := exists_noncommuting_pair (k := k₁) hn3 hp
  have g := gour (G1 n p k₁) (E ⧸ K) (π.prod (QuotientGroup.mk' K)).range
    (fun a => by
      obtain ⟨e, he⟩ := psurj a
      exact ⟨QuotientGroup.mk e, e, Prod.ext he rfl⟩)
    (fun b => by
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective b
      exact ⟨π e, e, rfl⟩)
    sim ⟨a₀, b₀, hab⟩ (by
      rintro ⟨f, hf⟩
      have hk := kill hcard hn3 (by omega) Y₂ (f.comp (QuotientGroup.mk' K)) (fun e he => by
        have : (QuotientGroup.mk e : E ⧸ K) = 1 := (QuotientGroup.eq_one_iff e).2 he
        show f (QuotientGroup.mk e) = 1
        rw [this, map_one]) b1 b2
      obtain ⟨a, rfl⟩ := hf a₀
      obtain ⟨b, rfl⟩ := hf b₀
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      have := hk a b
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
      exact hab this)
  obtain ⟨s, hs, c, e1⟩ := to_sl (by omega) hn hnp hh
  obtain ⟨e, he⟩ := g (QuotientGroup.mk ⟨s, hs⟩)
  have h1 : π e = QuotientGroup.mk ⟨s, hs⟩ := congrArg Prod.fst he
  have h2 : (QuotientGroup.mk e : E ⧸ K) = 1 := congrArg Prod.snd he
  have eK : e ∈ K := (QuotientGroup.eq_one_iff e).1 h2
  obtain ⟨c', hc'⟩ := center_smul (by omega) eK
  obtain ⟨s', c2, h3, h4⟩ := hπ e
  have h5 := QuotientGroup.eq.1 (h4.symm.trans h1)
  obtain ⟨t, ht⟩ := center_smul (by omega) (ce _ h5)
  have hst : s = t • s'.1 := by
    have : s'.1⁻¹ * s = t • 1 := ht
    rw [inv_mul_eq_iff_eq_mul] at this
    rw [this]
    apply Units.ext
    simp [smul_val]
  refine ⟨e, ⟨c2 * t⁻¹ * c⁻¹, ?_⟩, c', hc'⟩
  rw [h3, e1, hst, smul_smul, smul_smul]
  congr 1
  group

end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open Matrix

noncomputable section
namespace DworkFamily.F.BigMonodromyFqLemmas
open DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup

section frob
variable {m p f : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

def IterateFrobeniusGL (m p f : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] : GL (Fin m) k →* GL (Fin m) k :=
  Matrix.GeneralLinearGroup.map (iterateFrobenius k p f)

lemma iterateFrobeniusGL_val (g : GL (Fin m) k) (i j : Fin m) : (IterateFrobeniusGL m p f k g).val i j = g.val i j ^ (p ^ f) := rfl

lemma mem_fix_Fq_iff_ratM {g : GL (Fin m) k} : g ∈ LarsenPink.fix (IterateFrobeniusGL m p f k) ↔ HasFrobeniusFixedEntries (p ^ f) g := by
  constructor
  · intro h i j
    have h1 : IterateFrobeniusGL m p f k g = g := h
    rw [← iterateFrobeniusGL_val, h1]
  · intro h
    exact Units.ext (Matrix.ext fun i j => by rw [MonoidHom.id_apply, iterateFrobeniusGL_val]; exact h i j)

lemma kind_iterateFrobeniusGL : LarsenPink.Kind (p ^ f) (IterateFrobeniusGL m p f k) := Or.inl fun g => by
  ext i j
  rw [iterateFrobeniusGL_val]
  rfl

omit [Fact p.Prime] [CharP k p] in
lemma rat_pow {g : GL (Fin m) k} (h : HasFrobeniusFixedEntries p g) : HasFrobeniusFixedEntries (p ^ f) g := fun i j => by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, pow_mul, ih, h i j]

lemma generation_frobenius_fixed_group (hp : 4 * m ^ 2 + m < p) : LarsenPinkRootElements.IsGenericSubgroup (LarsenPink.fix (IterateFrobeniusGL m p f k)) := fun R d hd hR h0 =>
  frobenius_fixedPoints_property_of_lt (k := k) hp R d hd hR fun g hg => h0 g (mem_fix_Fq_iff_ratM.2 (rat_pow (mem_fix.1 hg)))

lemma exists_isTransvection_fixed_iterateFrobeniusGL (hm : 2 ≤ m) : ∃ g ∈ LarsenPink.fix (IterateFrobeniusGL m p f k), LarsenPinkRootElements.IsTransvection g := by
  obtain ⟨g, hg, tv⟩ := exists_isTransvection_fixed_frobeniusGL (p := p) (k := k) hm
  exact ⟨g, mem_fix_Fq_iff_ratM.2 (rat_pow (mem_fix.1 hg)), tv⟩

lemma mem_special_fixed_iterateFrobeniusGL_iff {g : GL (Fin m) k} : g ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k) ↔ HasFrobeniusFixedEntries (p ^ f) g ∧ g.val.det = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mem_fix_Fq_iff_ratM.1 h1, ?_⟩
    have : Matrix.GeneralLinearGroup.det g = 1 := h2
    exact congrArg Units.val this
  · rintro ⟨h1, h2⟩
    exact ⟨mem_fix_Fq_iff_ratM.2 h1, Units.ext h2⟩

lemma special_fixed_iterateFrobeniusGL_center [IsAlgClosed k] (hf : 0 < f) (hn3 : 3 ≤ m) (hp : 4 * m ^ 2 + m + 23 < p) :
    Finite (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k)) ∧ ⁅LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k), LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k)⁆ = LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k) ∧
      IsSimpleGroup (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k) ⧸ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k))) ∧
      ∀ g : LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k), g ∈ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k)) →
        (g : GL (Fin m) k) ∈ Subgroup.center _ :=
  LarsenPinkRootElements.simp LarsenPinkRootElements.transvectionGeneration_holds m p f k (IterateFrobeniusGL m p f k) hn3 Fact.out
    (by have := Nat.le_self_pow hf.ne' p; omega) kind_iterateFrobeniusGL
    (generation_frobenius_fixed_group (by omega)) (exists_isTransvection_fixed_iterateFrobeniusGL (by omega))

lemma card_special_fixed_iterateFrobeniusGL_le (hf : 0 < f) : Nat.card (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k)) ≤ (p ^ f) ^ m ^ 2 := by
  have hpp : p.Prime := Fact.out
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hpp.one_lt
  have P0 := FiniteField.X_pow_card_sub_X_ne_zero k hq
  let R : Finset k := (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial k).roots.toFinset
  have hR : R.card ≤ p ^ f := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq k hq]
  have hm : ∀ x : k, x ^ (p ^ f) = x → x ∈ R := fun x hx => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots P0]
    simp [Polynomial.IsRoot, hx]
  let ι : LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k) → (Fin m × Fin m → R) := fun g ij =>
    ⟨g.1.val ij.1 ij.2, hm _ ((mem_special_fixed_iterateFrobeniusGL_iff.1 g.2).1 ij.1 ij.2)⟩
  have hι : Function.Injective ι := fun a b e => Subtype.ext (Units.ext (Matrix.ext fun i j =>
    congrArg Subtype.val (congrFun e (i, j))))
  refine (Nat.card_le_card_of_injective ι hι).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp only [Nat.card_prod, Nat.card_fin]
  rw [sq]
  exact Nat.pow_le_pow_left hR _
end frob

section comm
variable {m : ℕ} {k : Type} [Field k] {E : Type} [Group E]

lemma comm_in (F' : GL (Fin m) k →* GL (Fin m) k) (Y : E →* GL (Fin m) k)
    (a1 : ∀ e, ∃ c : kˣ, c • Y e ∈ LarsenPink.fix F') {d : E} (hd : d ∈ commutator E) : Y d ∈ LarsenPinkRootElements.SpecialFixedSubgroup F' := by
  have hle : commutator E ≤ (LarsenPinkRootElements.SpecialFixedSubgroup F').comap Y := by
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    obtain ⟨ca, ha⟩ := a1 a
    obtain ⟨cb, hb⟩ := a1 b
    have e1 : Y ⁅a, b⁆ = ⁅ca • Y a, cb • Y b⁆ := by rw [comm_smul, map_commutatorElement]
    show Y ⁅a, b⁆ ∈ LarsenPink.fix F' ⊓ Matrix.GeneralLinearGroup.det.ker
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [e1, commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
    · rw [MonoidHom.mem_ker, map_commutatorElement, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact hle hd

lemma comm_surj {S : Subgroup (GL (Fin m) k)} (hS : ⁅S, S⁆ = S) (Y : E →* GL (Fin m) k)
    (a2 : ∀ h ∈ S, ∃ e, Y e = h) {h : GL (Fin m) k} (hh : h ∈ S) : ∃ d ∈ commutator E, Y d = h := by
  have hle : ⁅S, S⁆ ≤ (commutator E).map Y := by
    refine Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => ?_
    obtain ⟨a, rfl⟩ := a2 g₁ h₁
    obtain ⟨b, rfl⟩ := a2 g₂ h₂
    exact ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b),
      map_commutatorElement Y a b⟩
  rw [hS] at hle
  obtain ⟨d, hd, e⟩ := hle hh
  exact ⟨d, hd, e⟩
end comm

theorem goursat_exists_of_mem_SF (gour : GoursatSimpleFactor) {n p l f : ℕ} [Fact p.Prime] [Fact l.Prime] {k₁ k₂ : Type} [Field k₁]
    [Field k₂] [IsAlgClosed k₁] [IsAlgClosed k₂] [CharP k₁ p] [CharP k₂ l] {E : Type} [Group E]
    (Y₁ : E →* GL (Fin n) k₁) (Y₂ : E →* GL (Fin n) k₂) (hf : 0 < f) (hn3 : 3 ≤ n)
    (hp : 4 * n ^ 2 + n + 23 < p) (hl4 : 4 * n ^ 2 + n + 23 < l) (hl : (p ^ f) ^ n ^ 2 < l)
    (a1 : ∀ e, ∃ c : k₁ˣ, HasFrobeniusFixedEntries (p ^ f) (c • Y₁ e))
    (a2 : ∀ h : GL (Fin n) k₁, HasFrobeniusFixedEntries (p ^ f) h → h.val.det = 1 → ∃ e, Y₁ e = h)
    (b1 : ∀ e, ∃ c : k₂ˣ, HasFrobeniusFixedEntries l (c • Y₂ e))
    (b2 : ∀ h : GL (Fin n) k₂, HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ e, Y₂ e = h)
    (s : GL (Fin n) k₁) (hs : s ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)) :
    ∃ e, (∃ c : k₁ˣ, Y₁ e = c • s) ∧ ∃ c' : k₂ˣ, Y₂ e = c' • 1 := by
  obtain ⟨fin, com, sim, ce⟩ := special_fixed_iterateFrobeniusGL_center (f := f) (k := k₁) hf hn3 hp
  obtain ⟨-, com₂, -, -⟩ := special_fixed_frobeniusGL_simple_and_center (p := l) (k := k₂) hn3 hl4
  let D : Subgroup E := commutator E
  let Z₁ : D →* GL (Fin n) k₁ := Y₁.comp D.subtype
  let Z₂ : D →* GL (Fin n) k₂ := Y₂.comp D.subtype
  have i₁ : ∀ d : D, Z₁ d ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁) := fun d =>
    comm_in _ Y₁ (fun e => by
      obtain ⟨c, hc⟩ := a1 e
      exact ⟨c, mem_fix_Fq_iff_ratM.2 hc⟩) d.2
  have i₂ : ∀ d : D, Z₂ d ∈ LarsenPinkRootElements.SpecialFixedSubgroup (Fr n l k₂) := fun d =>
    comm_in _ Y₂ (fun e => by
      obtain ⟨c, hc⟩ := b1 e
      exact ⟨c, mem_fix.2 hc⟩) d.2
  have s₁ : ∀ h ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁), ∃ d : D, Z₁ d = h := fun h hh => by
    obtain ⟨d, hd, e⟩ := comm_surj com Y₁
      (fun h hh => a2 h (mem_special_fixed_iterateFrobeniusGL_iff.1 hh).1 (mem_special_fixed_iterateFrobeniusGL_iff.1 hh).2) hh
    exact ⟨⟨d, hd⟩, e⟩
  have s₂ : ∀ h ∈ LarsenPinkRootElements.SpecialFixedSubgroup (Fr n l k₂), ∃ d : D, Z₂ d = h := fun h hh => by
    obtain ⟨d, hd, e⟩ := comm_surj com₂ Y₂
      (fun h hh => b2 h (mem_special_fixed_frobeniusGL_iff.1 hh).1 (mem_special_fixed_frobeniusGL_iff.1 hh).2) hh
    exact ⟨⟨d, hd⟩, e⟩
  let G₁ : Type := LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁) ⧸ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁))
  let ρ : D →* LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁) := Z₁.codRestrict _ i₁
  let π : D →* G₁ := (QuotientGroup.mk' _).comp ρ
  let K : Subgroup D := (Subgroup.center (GL (Fin n) k₂)).comap Z₂
  have hcard : Nat.card G₁ < l :=
    ((Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective).trans (card_special_fixed_iterateFrobeniusGL_le hf)).trans_lt hl
  have psurj : ∀ a : G₁, ∃ e, π e = a := fun a => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨e, he⟩ := s₁ x.1 x.2
    have e2 : ρ e = x := Subtype.ext he
    exact ⟨e, by show (QuotientGroup.mk (ρ e) : G₁) = QuotientGroup.mk x; rw [e2]⟩
  have nonab : ∃ a b : G₁, a * b ≠ b * a := by
    by_contra h
    push Not at h
    have hle : ⁅LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁), LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)⁆ ≤
        (Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁))).map (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)).subtype :=
      Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => ⟨⁅(⟨g₁, h₁⟩ : LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)), ⟨g₂, h₂⟩⁆, by
        refine (QuotientGroup.eq_one_iff _).1 ?_
        have := map_commutatorElement (QuotientGroup.mk' (Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁))))
          (⟨g₁, h₁⟩ : LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁)) ⟨g₂, h₂⟩
        rw [QuotientGroup.mk'_apply] at this
        rw [this, commutatorElement_eq_one_iff_mul_comm]
        exact h _ _, rfl⟩
    have all : ∀ y : LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f k₁), (QuotientGroup.mk y : G₁) = 1 := fun y => by
      obtain ⟨z, hz, e⟩ := hle (by rw [com]; exact y.2)
      have : z = y := Subtype.ext e
      rw [← this]
      exact (QuotientGroup.eq_one_iff _).2 hz
    obtain ⟨a, b, hab⟩ := sim.toNontrivial.exists_pair_ne
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact hab ((all a).trans (all b).symm)
  obtain ⟨a₀, b₀, hab⟩ := nonab
  have g := gour G₁ (D ⧸ K) (π.prod (QuotientGroup.mk' K)).range
    (fun a => by
      obtain ⟨e, he⟩ := psurj a
      exact ⟨QuotientGroup.mk e, e, Prod.ext he rfl⟩)
    (fun b => by
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective b
      exact ⟨π e, e, rfl⟩)
    sim ⟨a₀, b₀, hab⟩ (by
      rintro ⟨φ, hφ⟩
      have hk := kill (G₁ := G₁) hcard hn3 (by omega) Z₂ (φ.comp (QuotientGroup.mk' K)) (fun e he => by
        have : (QuotientGroup.mk e : D ⧸ K) = 1 := (QuotientGroup.eq_one_iff e).2 he
        show φ (QuotientGroup.mk e) = 1
        rw [this, map_one])
        (fun e => ⟨1, by rw [one_smul]; exact (mem_special_fixed_frobeniusGL_iff.1 (i₂ e)).1⟩)
        (fun h h1 h2 => s₂ h (mem_special_fixed_frobeniusGL_iff.2 ⟨h1, h2⟩))
      obtain ⟨a, rfl⟩ := hφ a₀
      obtain ⟨b, rfl⟩ := hφ b₀
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      have := hk a b
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
      exact hab this)
  obtain ⟨e, he⟩ := g (QuotientGroup.mk ⟨s, hs⟩)
  have h1 : π e = QuotientGroup.mk ⟨s, hs⟩ := congrArg Prod.fst he
  have h2 : (QuotientGroup.mk e : D ⧸ K) = 1 := congrArg Prod.snd he
  have eK : e ∈ K := (QuotientGroup.eq_one_iff e).1 h2
  obtain ⟨c', hc'⟩ := center_smul (by omega) eK
  have h5 := QuotientGroup.eq.1 h1
  obtain ⟨t, ht⟩ := center_smul (by omega) (ce _ h5)
  have hst : s = t • Z₁ e := by
    have : (Z₁ e)⁻¹ * s = t • 1 := ht
    rw [inv_mul_eq_iff_eq_mul] at this
    rw [this]
    apply Units.ext
    simp
  refine ⟨e.1, ⟨t⁻¹, ?_⟩, c', hc'⟩
  rw [hst, inv_smul_smul]
  rfl

end DworkFamily.F.BigMonodromyFqLemmas
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F.BigMonodromyFqLemmas
open DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup

lemma not_dvd' {N p f : ℕ} (hp : p.Prime) (hf : 0 < f) (h : p ^ f ≡ 1 [MOD N]) : ¬ p ∣ N := fun hd => by
  have h1 : p ∣ 1 := (Nat.ModEq.dvd_iff h hd).1 (dvd_pow_self p hf.ne')
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

theorem big_monodromy_of_cases (bigMonodromy_auxStatement_holds : GTq) (c1 : CaseI) (c2 : CaseII) : BigMonodromyFq := by
  intro n hn hn2
  refine ⟨8 * n + 8, ?_⟩
  intro N u e p f _ j J F P he hd ho hJ hnN hf hpN hC hc1 hc2
  have hpp : p.Prime := Fact.out
  have hpN' := not_dvd' hpp hf hpN
  have hp2 : ¬ p ∣ 2 * N := fun h => by
    rcases (hpp.dvd_mul).1 h with h | h
    · have := Nat.le_of_dvd two_pos h
      omega
    · exact hpN' h
  have hpe : ¬ p ∣ e := fun h => hpN' (h.trans hd)
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨X0, hX0⟩ := F.spec0 p0
  have h0 : IsAdaptedBasisAtZero F p0 X0 := hX0
  obtain ⟨s0, z, ζ, hs0, hz, hr, hζ, hx⟩ := ex_x P F h0 he hd hpe
  obtain ⟨s1, hs1, hφ⟩ := ex_phi P F h0 hz hn.one_lt
  rw [← hr] at hφ
  have hnorm : ∀ g ∈ (rr P F X0).range, ∀ h ∈ (DworkGeometricSubgroup₂ N n u P).map (rr P F X0),
      g * h * g⁻¹ ∈ (DworkGeometricSubgroup₂ N n u P).map (rr P F X0) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b * a⁻¹, (ge_normal P).conj_mem b hb a, by simp⟩
  have hsup : (rr P F X0).range ≤
      (DworkGeometricSubgroup₂ N n u P).map (rr P F X0) ⊔ (DecompositionGroupAtPlace N n u P p0).map (rr P F X0) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨s, hs, h, hh, rfl⟩ := g0_split P p0 g
    rw [map_mul, sup_comm]
    exact Subgroup.mul_mem_sup ⟨s, hs, rfl⟩ ⟨h, hh, rfl⟩
  have htr : ∀ g ∈ (rr P F X0).range, g.val.trace ^ (p ^ f) = g.val.trace := by
    rintro _ ⟨g, rfl⟩
    have e1 : (rr P F X0 g).val.trace = (F.rhob g.1).val.trace := by
      rw [conjResidualRep_apply, Units.val_mul, Units.val_mul]
      exact Matrix.trace_units_conj' X0 _
    rw [e1]
    exact F.ratG g.1 g.2 f hpN
  have hJ1 : LarsenPinkRootElements.J n < e := (le_max_left _ _).trans_lt hJ
  have hJ2 : 23 ^ n ^ 2 < e := (le_max_right _ _).trans_lt hJ
  have main := bigMonodromy_auxStatement_holds n hn hn2 p f e u (kl p) (rr P F X0).range ((DworkGeometricSubgroup₂ N n u P).map (rr P F X0))
    ((DecompositionGroupAtPlace N n u P p0).map (rr P F X0)) (rr P F X0 s0) (rr P F X0 s1) ζ hpp hf fo (fin_range P F X0)
    (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) hnorm (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) (t_solv P F h0) hsup he hJ1 hJ2
    ho hc1 hc2 hζ hx ⟨_, rfl⟩ ⟨_, rfl⟩ hφ htr
  rcases main with h | ⟨h1, h2⟩ | ⟨X, f', hf0, hfd, hpe', h1, h2⟩
  · exact (c1 N n u p j J F p0 X0 P hp2 (by omega) h0
      fun g hg => h _ ⟨⟨g, geo_g0 P hg⟩, hg, rfl⟩).elim
  · refine (c2 N n u p j J F p0 X0 P hpN' hnN h0 (fun g hg => h1 _ ⟨⟨g, geo_g0 P hg⟩, hg, rfl⟩)
      fun i k => ?_).elim
    obtain ⟨_, ⟨b, hb, rfl⟩, τ, h3, h4⟩ := h2 i k
    exact ⟨b.1, hb, τ, h3, h4⟩
  · refine ⟨X * X0⁻¹, f', hf0, hfd, hpe', fun h hrat hdet => ?_, fun g hg => ?_⟩
    · obtain ⟨b, hb, e1⟩ := h1 h hrat hdet
      refine ⟨b.1, hb, ?_⟩
      rw [conjResidualRep_apply] at e1
      have e2 : F.rhob b.1 = X0 * (X0⁻¹ * F.rhob b.1 * X0) * X0⁻¹ := by group
      rw [e2, e1]
      group
    · obtain ⟨c, hc⟩ := h2 _ ⟨⟨g, hg⟩, rfl⟩
      refine ⟨c, ?_⟩
      have e1 : X * rr P F X0 ⟨g, hg⟩ * X⁻¹ = X * X0⁻¹ * F.rhob g * (X * X0⁻¹)⁻¹ := by
        rw [conjResidualRep_apply]; group
      rw [← e1]
      exact hc

end DworkFamily.F.BigMonodromyFqLemmas
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F
open DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup DworkFamily.F.BigMonodromyFqLemmas

theorem bigMonodromyFq_of_cases (bigMonodromy_auxStatement_holds : DworkFamily.F.GTq) (c1 : DworkFamily.M.CaseI) (c2 : DworkFamily.M.CaseII) : DworkFamily.F.BigMonodromyFq := big_monodromy_of_cases bigMonodromy_auxStatement_holds c1 c2

theorem bigMonodromyGoursatFormFq_of_cases (bigMonodromy_auxStatement_holds : DworkFamily.F.GTq) (c1 : DworkFamily.M.CaseI) (c2 : DworkFamily.M.CaseII) (gour : DworkFamily.M.GoursatSimpleFactor) : DworkFamily.F.BigMonodromyGoursatFormFq := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := bigMonodromyFq_of_cases bigMonodromy_auxStatement_holds c1 c2 n hn hn2
  refine ⟨max C (4 * n ^ 2 + n + 23), ?_⟩
  intro N u e p f l _ _ jp jl Jp Jl Fp Fl P he hd ho hJ hnN hf hpN hlN hCp hl h1 h2
  have hC1 : C < p := (le_max_left _ _).trans_lt hCp
  have hC2 : 4 * n ^ 2 + n + 23 < p := (le_max_right _ _).trans_lt hCp
  have hn3 : 3 ≤ n := by have := hn.two_le; omega
  have hn0 : n ≠ 0 := by omega
  have hle : p ≤ p ^ (f * n ^ 2) := Nat.le_self_pow (by positivity) p
  have hl1 : (l : ZMod e) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff l 1 e).2 (Nat.ModEq.of_dvd hd hlN)
    simpa using this
  obtain ⟨Xp, f', hf', hfd, hpe, b1, b2⟩ := hC N u e p f jp Jp Fp P he hd ho hJ hnN hf hpN hC1 h1 h2
  obtain ⟨Xl, f2, -, hfd2, -, d1, d2⟩ := hC N u e l 1 jl Jl Fl P he hd ho hJ hnN one_pos
    (by simpa using hlN) (by omega)
    (fun a b => by
      rw [hl1, one_pow, one_mul]
      simpa using h1 0 b)
    (fun a b _ => by rw [hl1, one_pow])
  obtain rfl : f2 = 1 := Nat.dvd_one.1 hfd2
  simp only [pow_one] at d1 d2
  refine ⟨Xp, Xl, f', hf', hfd, hpe, b2, d2, d1, ?_⟩
  let Y₁ : DworkGeometricSubgroup₂ N n u P →* GL (Fin n) (kl p) := (rr P Fp Xp⁻¹).comp (DworkGeometricSubgroup₂ N n u P).subtype
  let Y₂ : DworkGeometricSubgroup₂ N n u P →* GL (Fin n) (kl l) := (rr P Fl Xl⁻¹).comp (DworkGeometricSubgroup₂ N n u P).subtype
  have e1 : ∀ g, Y₁ g = Xp * Fp.rhob g.1.1 * Xp⁻¹ := fun g => by
    show rr P Fp Xp⁻¹ g.1 = _
    rw [conjResidualRep_apply, inv_inv]
  have e2 : ∀ g, Y₂ g = Xl * Fl.rhob g.1.1 * Xl⁻¹ := fun g => by
    show rr P Fl Xl⁻¹ g.1 = _
    rw [conjResidualRep_apply, inv_inv]
  have hl' : (p ^ f') ^ n ^ 2 < l := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hf hfd))).trans_lt hl
  rintro h hh ⟨a, ha, hdet⟩
  have hd0 : h.val.det ≠ 0 := (Matrix.isUnits_det_units h).ne_zero
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hdet
    exact hd0 hdet.symm
  let c : (kl p)ˣ := Units.mk0 a a0
  have hs : c⁻¹ • h ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f' (kl p)) := by
    refine mem_special_fixed_iterateFrobeniusGL_iff.2 ⟨rat_smul ?_ hh, ?_⟩
    · show (a⁻¹) ^ (p ^ f') = a⁻¹
      rw [inv_pow, ha]
    · rw [smul_val, Matrix.det_smul, Fintype.card_fin]
      show (a⁻¹) ^ n * _ = 1
      rw [inv_pow, hdet, inv_mul_cancel₀ hd0]
  obtain ⟨g, ⟨c₁, hc⟩, c', hc'⟩ := goursat_exists_of_mem_SF gour Y₁ Y₂ hf' hn3 hC2 (by omega) hl'
    (fun g => by rw [e1]; exact b2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := b1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e1]
      show Xp * Fp.rhob g * Xp⁻¹ = h
      rw [hr]
      group)
    (fun g => by rw [e2]; exact d2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := d1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e2]
      show Xl * Fl.rhob g * Xl⁻¹ = h
      rw [hr]
      group)
    (c⁻¹ • h) hs
  refine ⟨g.1.1, g.2, ⟨c₁ * c⁻¹, by rw [← e1, hc, mul_smul]⟩, c', ?_⟩
  have e3 := e2 g
  rw [hc'] at e3
  have e4 : Fl.rhob g.1.1 = Xl⁻¹ * (Xl * Fl.rhob g.1.1 * Xl⁻¹) * Xl := by group
  rw [e4, ← e3, mul_assoc, smul_one_comm, inv_mul_cancel_left]

end DworkFamily.F

end
end
