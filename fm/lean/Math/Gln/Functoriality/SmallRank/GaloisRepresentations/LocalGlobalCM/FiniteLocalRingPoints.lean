import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.TraceCriterion
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial
open scoped Matrix

noncomputable section
namespace DerivedPatching.FiniteLocalAlgebraPoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem l_ne : (l : Ql l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero

theorem exists_eq_pow_mul_of_norm_le {o : OE E} {M : ℕ} (h : ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M) : ∃ u : OE E, o = (l : OE E) ^ M * u := by
  have l0 : (l : Ql l) ^ M ≠ 0 := pow_ne_zero _ l_ne
  refine ⟨⟨(o : Ql l) / (l : Ql l) ^ M, mem_coefficientRing_iff.2 ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
  · exact div_mem (mem_coefficientRing_iff.1 o.2).1 (pow_mem (natCast_mem E l) M)
  · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)
  · simp [mul_div_cancel₀ _ l0]

theorem finite_quotient_span_prime_pow₂ (fd : FiniteDimensional ℚ_[l] E) (C : CompleteNoetherianLocalAlgebra E) [Module.Finite (OE E) C.R] (M : ℕ) :
    Finite (C.R ⧸ Ideal.span {(l : C.R) ^ M}) := by
  obtain ⟨T, hT⟩ := net fd (ε := ‖(l : Ql l)‖ ^ M) (pow_pos (norm_pos_iff.2 l_ne) M)
  obtain ⟨k, b, hb⟩ := Module.Finite.exists_fin (R := OE E) (M := C.R)
  refine Finite.of_surjective (fun t : Fin k → T => Ideal.Quotient.mk _ (∑ i, (t i : OE E) • b i)) fun q => ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (OE E)).1
    (hb ▸ Submodule.mem_top : c ∈ Submodule.span (OE E) (Set.range b))
  have h : ∀ i, ∃ t : T, ∃ u : OE E, a i - t = (l : OE E) ^ M * u := fun i => by
    obtain ⟨t, ht, h1⟩ := hT (a i)
    exact ⟨⟨t, ht⟩, exists_eq_pow_mul_of_norm_le h1.le⟩
  choose t u hu using h
  refine ⟨t, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨∑ i, -(u i • b i), ?_⟩)⟩
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show a i = t i + (l : OE E) ^ M * u i by rw [← hu i]; ring]
  simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_natCast]
  ring

theorem mPow (fd : FiniteDimensional ℚ_[l] E) (C : CompleteNoetherianLocalAlgebra E) [Module.Finite (OE E) C.R] (M : ℕ) :
    ∃ K, maximalIdeal C.R ^ K ≤ Ideal.span {(l : C.R) ^ M} := by
  have := finite_quotient_span_prime_pow₂ fd C M
  refine ⟨Nat.card (C.R ⧸ Ideal.span {(l : C.R) ^ M}), fun x hx => ?_⟩
  have := PolarisedDeformation.ca2.pow_ker (Ideal.Quotient.mk (Ideal.span {(l : C.R) ^ M})) (r := x) (s := 0) (by simpa using hx)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using this)

theorem ptLe (C : CompleteNoetherianLocalAlgebra E) [Module.Finite (OE E) C.R] (y : PolarisedDeformation.Pt C) (x : C.R) : ‖y x‖ ≤ 1 := by
  have hi : IsIntegral (OE E) (y x) := (Algebra.IsIntegral.isIntegral x).map y
  let φ : OE E →+* (Ol l).toSubring := Subring.inclusion inf_le_right
  have h3 : IsIntegral (Ol l) (y x) := IsIntegral.map_of_comp_eq φ (RingHom.id _) rfl hi
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Ol l) (K := Ql l)).1 h3
  rw [← hz]; exact mem_padicClosureIntegers_iff_norm_le_one₂.1 z.2

theorem ptLt (fd : FiniteDimensional ℚ_[l] E) (C : CompleteNoetherianLocalAlgebra E) [Module.Finite (OE E) C.R] (y : PolarisedDeformation.Pt C) {x : C.R}
    (hx : x ∈ maximalIdeal C.R) : ‖y x‖ < 1 := by
  obtain ⟨K, hK⟩ := mPow fd C 1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hK (Ideal.pow_mem_pow hx K))
  have h1 : ‖y x‖ ^ K = ‖(l : Ql l)‖ * ‖y c‖ := by rw [← norm_pow, ← map_pow, hc]; simp
  by_contra h
  rw [le_antisymm (ptLe C y x) (not_lt.1 h), one_pow] at h1
  have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_l (l := l)) (ptLe C y c)
  linarith

theorem finPt (C : CompleteNoetherianLocalAlgebra E) [Module.Finite (OE E) C.R] : Finite (PolarisedDeformation.Pt C) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := OE E) (M := C.R)
  have h : ∀ x : C.R, ∃ p : (OE E)[X], p.Monic ∧ aeval x p = 0 := fun x => Algebra.IsIntegral.isIntegral x
  choose p hp hz using h
  refine Finite.of_injective (β := ∀ b : s, ((p b).map (algebraMap (OE E) (Ql l))).roots.toFinset)
    (fun y b => ⟨y b, ?_⟩) fun y y' e => ?_
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots ((hp b).map _).ne_zero, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap, aeval_algHom_apply, hz, map_zero]
  · have : y.toLinearMap = y'.toLinearMap := LinearMap.ext_on hs fun b hb =>
      congrArg Subtype.val (congrFun e ⟨b, hb⟩)
    exact AlgHom.ext fun x => LinearMap.congr_fun this x

theorem isRep_pt (fd : FiniteDimensional ℚ_[l] E) (C : CompleteNoetherianLocalAlgebra E) [Module.Finite (OE E) C.R] {H : Subgroup G}
    {σ : Rep n C.R} (hh : IsHom H σ) (hc : Cont H (maximalIdeal C.R) σ) (y : PolarisedDeformation.Pt C) {s : Rep n (Ol l)}
    (hs : IsPt H σ (y : C.R →+* Ql l) s) : IsRep H s := by
  have gm : ∀ a ∈ H, ∀ b ∈ H, gen s (a * b) = gen s a * gen s b := fun a ha b hb => by
    rw [← hs _ (H.mul_mem ha hb), ← hs a ha, ← hs b hb]; simp only [push, hh a ha b hb, map_mul]
  have hom : IsHom H s := fun a ha b hb => LocalGlobalTorsion.T.FontaineLaffailleCoverFactor.inj_GL (algebraMap (Ol l) (Ql l)) Subtype.val_injective (by
    rw [map_mul]; exact gm a ha b hb)
  refine ⟨hom, fun g hg => continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b => ?_⟩
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one he (norm_l (l := l))
  obtain ⟨K, hK⟩ := mPow fd C M
  obtain ⟨U, hU, h1⟩ := hc K
  have hV : (fun x => g * x) '' U ∈ nhds g := by
    have : (fun x => g * x) '' U ∈ Filter.map (fun x => g * x) (nhds (1 : G)) := Filter.image_mem_map hU
    rwa [map_mul_left_nhds_one] at this
  refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset hV ?_)
  rintro _ ⟨u, hu, rfl⟩ hgu
  have huH : u ∈ H := by simpa using H.mul_mem (H.inv_mem hg) hgu
  have h2 : ∀ c d, ‖((gen s u).val - 1) c d‖ ≤ ‖(l : Ql l)‖ ^ M := fun c d => by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (hK (h1 u hu huH c d))
    have h3 : ((gen s u).val - 1) c d = y (((σ u).val - 1) c d) := by
      rw [← hs u huH]
      simp [push, Matrix.sub_apply, Matrix.one_apply, apply_ite y]
    rw [h3, ht, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (ptLe C y t)
  have h4 : (gen s (g * u)).val - (gen s g).val = (gen s g).val * ((gen s u).val - 1) := by
    rw [gm g hg u huH, mul_sub, mul_one, Units.val_mul]
  rw [dist_eq_norm]
  change ‖(gen s (g * u)).val a b - (gen s g).val a b‖ < ε
  rw [← Matrix.sub_apply, h4, Matrix.mul_apply]
  refine lt_of_le_of_lt ?_ hM
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [norm_mul]
  have h5 : ‖(gen s g).val a k‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 ((s g).val a k).2
  exact (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans (by rw [one_mul]; exact h2 k b)

theorem pi_pt {I : Type} [Finite I] {R : I → Type} [∀ i, CommRing (R i)] {K : Type} [Field K]
    (z : (∀ i, R i) →+* K) : ∃ (i : I) (w : R i →+* K), ∀ a, z a = w (a i) := by
  classical
  have := Fintype.ofFinite I
  have hs : ∑ i, z (Pi.single i 1) = 1 := by
    have e : ∑ x, (Pi.single x 1 : ∀ i, R i) = 1 := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
    rw [← map_sum, e, map_one]
  obtain ⟨i, hi⟩ : ∃ i, z (Pi.single i 1) ≠ 0 := by
    by_contra! h
    simp [h] at hs
  have h1 : z (Pi.single i 1) = 1 := by
    have : z (Pi.single i 1) * z (Pi.single i 1) = z (Pi.single i 1) := by
      rw [← map_mul, ← Pi.single_mul, mul_one]
    exact mul_left_cancel₀ hi (by rw [this, mul_one])
  have hm : ∀ a : ∀ i, R i, a * Pi.single i 1 = Pi.single i (a i) := fun a => by
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  let w : R i →+* K :=
    { toFun := fun x => z (Pi.single i x)
      map_one' := h1
      map_mul' := fun x y => by simp only [Pi.single_mul, map_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp [Pi.single_add] }
  refine ⟨i, w, fun a => ?_⟩
  change z a = z (Pi.single i (a i))
  rw [← hm a, map_mul, h1, mul_one]

theorem glLift {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [Nontrivial B] (f : A →+* B)
    (hf : Function.Surjective f) (X : GL (Fin n) B) : ∃ Y : GL (Fin n) A, Matrix.GeneralLinearGroup.map f Y = X := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) A, f.mapMatrix M = X.val :=
    ⟨fun a b => (hf (X.val a b)).choose, Matrix.ext fun a b => (hf _).choose_spec⟩
  have hd : f M.det = X.val.det := by rw [RingHom.map_det, hM]
  obtain ⟨u, hu⟩ := Matrix.isUnits_det_units X
  obtain ⟨c, hc⟩ := hf (↑u⁻¹ : B)
  have hU : IsUnit M.det := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (c * M.det) with h | h
    · exact isUnit_of_mul_isUnit_right h
    · have := h.map f
      rw [map_sub, map_one, map_mul, hc, hd, ← hu, Units.inv_mul, sub_self] at this
      exact absurd this not_isUnit_zero
  exact ⟨Matrix.GeneralLinearGroup.mk'' M hU, Units.ext hM⟩

theorem glPi {I : Type} {A : I → Type} [∀ i, CommRing (A i)] (u : ∀ i, GL (Fin n) (A i)) :
    ∃ W : GL (Fin n) (∀ i, A i), ∀ i, Matrix.GeneralLinearGroup.map (Pi.evalRingHom A i) W = u i := by
  classical
  have key : ∀ (i) (v v' : GL (Fin n) (A i)) (_ : v * v' = 1) (a b : Fin n),
      ∑ k, v.val a k * v'.val k b = if a = b then 1 else 0 := fun i v v' h a b => by
    have := congrArg (fun M : GL (Fin n) (A i) => M.val a b) h
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  refine ⟨⟨Matrix.of fun a b i => (u i).val a b, Matrix.of fun a b i => (u i)⁻¹.val a b, ?_, ?_⟩,
    fun i => Units.ext (Matrix.ext fun a b => rfl)⟩
  · refine Matrix.ext fun a b => funext fun i => ?_
    rw [Matrix.mul_apply, Finset.sum_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, Pi.mul_apply]
    rw [key i _ _ (mul_inv_cancel _)]
    split_ifs <;> rfl
  · refine Matrix.ext fun a b => funext fun i => ?_
    rw [Matrix.mul_apply, Finset.sum_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, Pi.mul_apply]
    rw [key i _ _ (inv_mul_cancel _)]
    split_ifs <;> rfl
end DerivedPatching.FiniteLocalAlgebraPoints
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

noncomputable section
namespace DerivedPatching.FiniteLocalAlgebraPoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem mkD (fd : FiniteDimensional ℚ_[l] E) {I : Type} [Finite I] [Nonempty I] (Cc : I → CompleteNoetherianLocalAlgebra E)
    [∀ i, Module.Finite (OE E) (Cc i).R] (sep : ∀ i c, (∀ y : PolarisedDeformation.Pt (Cc i), y c = 0) → c = 0)
    (D : Subalgebra (OE E) (∀ i, (Cc i).R))
    (hD : ∀ c ∈ D, ∃ o : OE E, ∀ i, c i - algebraMap _ _ o ∈ maximalIdeal (Cc i).R) :
    ∃ (C : CompleteNoetherianLocalAlgebra E) (κ : C.R →ₐ[OE E] (∀ i, (Cc i).R)), Function.Injective κ ∧ (∀ c ∈ D, ∃ r, κ r = c) ∧
      Module.Finite (OE E) C.R ∧ (∀ x i, κ x i ∈ maximalIdeal (Cc i).R → x ∈ maximalIdeal C.R) ∧
      (∀ c : C.R, (∀ y : PolarisedDeformation.Pt C, y c = 0) → c = 0) ∧ (κ : C.R →+* (∀ i, (Cc i).R)).IsIntegral := by
  have := noethO fd
  have hne : ∀ i, Nonempty (PolarisedDeformation.Pt (Cc i)) := fun i => by
    by_contra h
    exact one_ne_zero (sep i 1 fun y => (h ⟨y⟩).elim)
  have : ∀ i, Finite (PolarisedDeformation.Pt (Cc i)) := fun i => finPt _
  let A := ∀ i, (Cc i).R
  let S := Σ i, PolarisedDeformation.Pt (Cc i)
  have : Nonempty S := ⟨⟨Classical.arbitrary I, (hne _).some⟩⟩
  let ι : A →ₐ[OE E] (S → Ql l) := Pi.algHom _ _ fun s => s.2.comp (Pi.evalAlgHom (OE E) _ s.1)
  have hιa : ∀ (c : A) (s : S), ι c s = s.2 (c s.1) := fun _ _ => rfl
  have hι : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun a h =>
    funext fun i => sep i _ fun y => congrFun h ⟨i, y⟩
  have : Module.Finite (OE E) D := Module.Finite.iff_fg.2 (IsNoetherian.noetherian (Subalgebra.toSubmodule D))
  let e0 := AlgEquiv.ofInjective (ι.comp D.val) (hι.comp Subtype.val_injective)
  have : Module.Finite (OE E) (D.map ι) := by
    rw [show D.map ι = (ι.comp D.val).range by rw [AlgHom.range_comp, Subalgebra.range_val]]
    exact Module.Finite.equiv e0.toLinearEquiv
  obtain ⟨C, jj, hjj, hr, hle, hm⟩ := TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.exists_completeNoetherianLocal_subring fd (D.map ι) fun b hb => by
    obtain ⟨c, hc, rfl⟩ := hb
    obtain ⟨o, ho⟩ := hD c hc
    refine ⟨o, fun s => ?_⟩
    have := ptLt fd _ s.2 (ho s.1)
    rwa [map_sub, AlgHom.commutes] at this
  have mem : ∀ r, ∃ c ∈ D, ι c = jj r := fun r => by
    have : jj r ∈ D.map ι := hr ▸ ⟨r, rfl⟩
    obtain ⟨c, hc, e⟩ := this
    exact ⟨c, hc, e⟩
  obtain ⟨κ₀, hκ⟩ := LocalGlobalTorsion.T.FontaineLaffailleCoverFactor.fac_hom (ι : A →+* (S → Ql l)) hι jj.toRingHom fun r => (mem r).imp fun c h => h.2
  let κ : C.R →ₐ[OE E] A := { κ₀ with
    commutes' := fun o => hι (by
      have := hκ (algebraMap _ _ o)
      refine this.trans ?_
      change jj (algebraMap _ _ o) = _
      rw [jj.commutes, AlgHom.commutes]) }
  have hκ' : ∀ r, ι (κ r) = jj r := hκ
  have κi : Function.Injective κ := fun a b e => hjj (by rw [← hκ', ← hκ', e])
  have fC : Module.Finite (OE E) C.R := by
    have : Module.Finite (OE E) jj.range := hr ▸ this
    exact Module.Finite.equiv (AlgEquiv.ofInjective jj hjj).symm.toLinearEquiv
  refine ⟨C, κ, κi, fun c hc => ?_, fC, fun x i hx => ?_, fun c hc => hjj ?_, ?_⟩
  · have : ι c ∈ D.map ι := ⟨c, hc, rfl⟩
    rw [← hr] at this
    obtain ⟨r, hr'⟩ := this
    exact ⟨r, hι (by rw [hκ']; exact hr')⟩
  · obtain ⟨y⟩ := hne i
    refine (hm x ⟨i, y⟩).2 ?_
    rw [← hκ', hιa]
    exact ptLt fd _ y hx
  · rw [map_zero]; funext s
    exact hc ((Pi.evalAlgHom (OE E) (fun _ : S => Ql l) s).comp jj)
  · let _ := (κ : C.R →+* A).toAlgebra
    have : IsScalarTower (OE E) C.R A := .of_algebraMap_eq fun o => (κ.commutes o).symm
    have : Module.Finite C.R A := Module.Finite.of_restrictScalars_finite (OE E) C.R A
    exact fun x => Algebra.IsIntegral.isIntegral (R := C.R) x
end DerivedPatching.FiniteLocalAlgebraPoints
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
open DerivedPatching.FiniteLocalAlgebraPoints
namespace FiniteLocalAlgebraPoints
def CovWDescR : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l) (C : CompleteNoetherianLocalAlgebra E) (I : Type) [Finite I] [Nonempty I]
  (T : I → CompleteNoetherianLocalAlgebra E') (p : ∀ i, C.R →+* (T i).R) (H : Subgroup G) (n : ℕ) (ρb : Rep n (kl l))
  (S : Rep n (Ol l) → Prop) (R : Rep n C.R) (ρ : ∀ i, Rep n (T i).R) (X : ∀ i, GL (Fin n) (T i).R),
  E ≤ E' → FiniteDimensional ℚ_[l] E → FiniteDimensional ℚ_[l] E' → Finite C.R → (∀ i, Finite (T i).R) →
  (∀ x, (∀ i, p i x = 0) → x = 0) → (∀ x, x ∈ maximalIdeal C.R ↔ ∀ i, p i x ∈ maximalIdeal (T i).R) →
  (∀ i (o : OE E) (o' : OE E'), (o : Ql l) = o' → p i (algebraMap _ _ o) = algebraMap _ _ o') →
  (∀ s s' : Rep n (Ol l), IsRep H s → IsRep H s' → (∃ Z : GL (Fin n) (Ql l), ∀ g ∈ H, gen s' g = Z * gen s g * Z⁻¹) →
    S s → S s') →
  IsLift E H ρb (maximalIdeal C.R) R →
  (∀ i, ∀ g ∈ H, ρ i g = X i * Matrix.GeneralLinearGroup.map (p i) (R g) * (X i)⁻¹) →
  (∀ i, LocalGlobalTorsion.Cov H ρb S (T i) (ρ i)) → DerivedPatching.CoveredByFlatLiftAfterInjection H ρb S C R
end FiniteLocalAlgebraPoints

theorem largeSplit_holds : LargeSplit := by
  intro l _ E F _ P _ _ hd j hj a ha
  refine LocalLiftingRing.B.mem_large (k := ⊥) hj (fun b hb => ?_) fun g hg => hd hg.1 ⟨a, ha⟩
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hb
  rw [show j (algebraMap ℚ Qb q) = algebraMap ℚ_[l] (Ql l) (q : ℚ_[l]) by simp]
  exact E.algebraMap_mem _

theorem covWDescR_holds : FiniteLocalAlgebraPoints.CovWDescR := by
  intro l _ E E' C I _ _ T p H n ρb S R ρ X hEE fd fd' fC fT hinj hmax halg hS hL hρ hCov
  unfold LocalGlobalTorsion.Cov at hCov
  choose Cc F σ hFs hfin hlift hpush hsep hpts using hCov
  have := hfin
  have := fT
  let A := ∀ i, (Cc i).R
  let B := ∀ i, (T i).R
  have hY := fun i => glLift (F i : (Cc i).R →+* (T i).R) (hFs i) (X i)
  choose Y hY using hY
  let τ : ∀ i, Rep n (Cc i).R := fun i g => (Y i)⁻¹ * σ i g * Y i
  have hτ : ∀ i, ∀ g ∈ H, Matrix.GeneralLinearGroup.map (F i : (Cc i).R →+* (T i).R) (τ i g) =
      Matrix.GeneralLinearGroup.map (p i) (R g) := fun i g hg => by
    have h1 := hpush i g hg
    rw [hρ i g hg] at h1
    simp only [push] at h1
    simp only [τ, map_mul, map_inv, hY, h1]
    group
  have hτm : ∀ i, ∀ a ∈ H, ∀ b ∈ H, τ i (a * b) = τ i a * τ i b := fun i a ha b hb => by
    simp only [τ, (hlift i).hom a ha b hb]
    group
  have hW := fun g => glPi (fun i => τ i g)
  choose W hW using hW
  have hWe : ∀ g i a b, (W g).val a b i = (τ i g).val a b := fun g i a b =>
    congrArg (fun M : GL (Fin n) (Cc i).R => M.val a b) (hW g i)
  have hWm : ∀ a ∈ H, ∀ b ∈ H, W (a * b) = W a * W b := fun a ha b hb => by
    refine Units.ext (Matrix.ext fun c d => funext fun i => ?_)
    have h1 := congrArg (fun M : GL (Fin n) (Cc i).R => M.val c d)
      (show Matrix.GeneralLinearGroup.map (Pi.evalRingHom _ i) (W (a * b)) =
        Matrix.GeneralLinearGroup.map (Pi.evalRingHom _ i) (W a * W b) by
        rw [map_mul, hW, hW, hW, hτm i a ha b hb])
    exact h1
  let j : C.R →+* B := Pi.ringHom p
  have ji : Function.Injective j := (injective_iff_map_eq_zero j).2 fun x h => hinj x fun i => congrFun h i
  let fA : A →ₐ[OE E'] B := Pi.algHom _ _ fun i => (F i).comp (Pi.evalAlgHom (OE E') _ i)
  have hfW : ∀ g ∈ H, Matrix.GeneralLinearGroup.map (fA : A →+* B) (W g) = Matrix.GeneralLinearGroup.map j (R g) :=
    fun g hg => Units.ext (Matrix.ext fun a b => funext fun i => by
      have h1 := congrArg (fun M : GL (Fin n) (T i).R => M.val a b) (hτ i g hg)
      refine (congrArg (F i) (hWe g i a b)).trans h1)
  have hfe : ∀ g ∈ H, ∀ a b, fA ((W g).val a b) = j ((R g).val a b) := fun g hg a b =>
    congrArg (fun M : GL (Fin n) B => M.val a b) (hfW g hg)
  have hfi : ∀ g ∈ H, ∀ a b, fA ((W g)⁻¹.val a b) = j ((R g)⁻¹.val a b) := fun g hg a b => by
    have := congrArg (fun M : GL (Fin n) B => M⁻¹.val a b) (hfW g hg)
    simpa [← map_inv] using this
  let T₀ : Subalgebra (OE E') B := Algebra.adjoin (OE E') (Set.range j)
  have hjT : ∀ x, j x ∈ T₀ := fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have hT0 : ∀ b ∈ T₀, ∃ o : OE E', ∀ i, b i - algebraMap _ _ o ∈ maximalIdeal (T i).R := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨o, ho⟩ := C.res c
      refine ⟨⟨o, hEE o.2.1, o.2.2⟩, fun i => ?_⟩
      have := (hmax _).1 ho i
      rwa [map_sub, halg i o ⟨o, hEE o.2.1, o.2.2⟩ rfl] at this
    | algebraMap o => exact ⟨o, fun i => by
        rw [show (algebraMap (OE E') B o) i = algebraMap _ (T i).R o from rfl, sub_self]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨o, ho⟩ := hx
      obtain ⟨o', ho'⟩ := hy
      refine ⟨o + o', fun i => ?_⟩
      have := add_mem (ho i) (ho' i)
      rw [map_add, Pi.add_apply]
      convert this using 1
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨o, ho⟩ := hx
      obtain ⟨o', ho'⟩ := hy
      refine ⟨o * o', fun i => ?_⟩
      have := add_mem (Ideal.mul_mem_left _ (x i) (ho' i)) (Ideal.mul_mem_left _ (algebraMap _ (T i).R o') (ho i))
      rw [map_mul, Pi.mul_apply]
      convert this using 1
      ring
  have hcm : ∀ i x, F i x ∈ maximalIdeal (T i).R → x ∈ maximalIdeal (Cc i).R := fun i x h => by_contra fun h' =>
    (mem_maximalIdeal _).1 h ((notMem_maximalIdeal.1 h').map (F i))
  let D : Subalgebra (OE E') A := T₀.comap fA
  obtain ⟨Cn, κ, κi, κD, fCn, κm, sepn, κint⟩ := mkD fd' Cc hsep D fun c hc => by
    obtain ⟨o, ho⟩ := hT0 _ hc
    refine ⟨o, fun i => hcm i _ ?_⟩
    have := ho i
    rwa [map_sub, AlgHom.commutes]
  have ent : ∀ g, ∃ M : GL (Fin n) Cn.R, g ∈ H → Matrix.GeneralLinearGroup.map (κ : Cn.R →+* A) M = W g := fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨M, hM⟩ := LocalGlobalTorsion.T.FontaineLaffailleCoverFactor.fac_GL (κ : Cn.R →+* A) κi (W g)
        (fun a b => κD _ (show fA _ ∈ T₀ by rw [hfe g hg]; exact hjT _))
        (fun a b => κD _ (show fA _ ∈ T₀ by rw [hfi g hg]; exact hjT _))
      exact ⟨M, fun _ => hM⟩
    · exact ⟨1, fun h => (hg h).elim⟩
  choose σn hσn using ent
  have hκe : ∀ g ∈ H, ∀ a b, κ ((σn g).val a b) = (W g).val a b := fun g hg a b =>
    congrArg (fun M : GL (Fin n) A => M.val a b) (hσn g hg)
  have hom : IsHom H σn := fun a ha b hb => LocalGlobalTorsion.T.FontaineLaffailleCoverFactor.inj_GL (κ : Cn.R →+* A) κi (by
    rw [map_mul, hσn a ha, hσn b hb, hσn _ (H.mul_mem ha hb), hWm a ha b hb])
  have cont : Cont H (maximalIdeal Cn.R) σn := fun N => by
    obtain ⟨e, he⟩ : ∃ e, (l : B) ^ e = 0 := by
      have h := fun i => LocalGlobalTorsion.T.FontaineLaffailleCoverFactor.nil_max (T i) (LocalGlobalTorsion.T.FontaineLaffailleCoverFactor.l_max (T i))
      choose e he using h
      obtain ⟨M, hM⟩ := Finite.exists_le e
      exact ⟨M, funext fun i => pow_eq_zero_of_le (hM i) (he i)⟩
    have hc : ∀ i, ∃ U ∈ nhds (1 : G), ∀ u ∈ U, u ∈ H → ∀ a b, ∃ d,
        ((τ i u).val - 1) a b = (l : (Cc i).R) ^ (N + e) * d := fun i => by
      obtain ⟨K, hK⟩ := mPow fd' (Cc i) (N + e)
      obtain ⟨U, hU, h1⟩ := PolarisedDeformation.mk1.cont_conj₂ ((Y i)⁻¹) (hlift i).cont K
      refine ⟨U, hU, fun u hu huH a b => ?_⟩
      have := h1 u hu huH a b
      exact Ideal.mem_span_singleton.1 (hK (by simpa [cj, τ] using this))
    choose U hU h1 using hc
    refine ⟨⋂ i, U i, Filter.iInter_mem.2 hU, fun g hg hgH a b => ?_⟩
    have hd := fun i => h1 i g (Set.mem_iInter.1 hg i) hgH a b
    choose d hd using hd
    obtain ⟨r, hr⟩ := κD ((l : A) ^ e * d) (show fA _ ∈ T₀ by
      rw [map_mul, map_pow, map_natCast, he, zero_mul]; exact zero_mem _)
    have : ((σn g).val - 1) a b = (l : Cn.R) ^ N * r := κi (by
      rw [map_mul, map_pow, map_natCast, hr, Matrix.sub_apply, map_sub, hκe g hgH, Matrix.one_apply, apply_ite κ]
      funext i
      have h2 := hd i
      rw [Matrix.sub_apply, Matrix.one_apply] at h2
      simp only [Pi.sub_apply, hWe, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, map_one, map_zero]
      have h3 : ((if a = b then (1 : A) else 0) i) = if a = b then 1 else 0 := by split_ifs <;> rfl
      have h4 : ((l : A) ^ e * d) i = (l : (Cc i).R) ^ e * d i := rfl
      rw [h3, h4, h2, pow_add, mul_assoc])
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (LocalGlobalTorsion.T.FontaineLaffailleCoverFactor.l_max Cn) N)
  have i₀ := Classical.arbitrary I
  have := fCn
  refine ⟨E', hEE, Cn, B, inferInstance, (fA : A →+* B).comp κ, j, σn, fd', inferInstance, ji, fun o => ?_,
    ⟨hom, cont, fun g hg a b => ?_⟩, fun g hg => ?_, sepn, fun y s hy => ?_⟩
  · change fA (κ _) = _
    rw [κ.commutes, fA.commutes]
    funext i
    exact (halg i o _ rfl).symm
  · obtain ⟨o, h1, h2⟩ := hL.red g hg a b
    refine ⟨⟨o, hEE o.2.1, o.2.2⟩, κm _ i₀ (hcm i₀ _ ?_), h2⟩
    have h3 := (hmax _).1 h1 i₀
    rw [map_sub, halg i₀ o ⟨o, hEE o.2.1, o.2.2⟩ rfl] at h3
    have h4 : F i₀ ((W g).val a b i₀) = p i₀ ((R g).val a b) := congrFun (hfe g hg a b) i₀
    rw [map_sub, κ.commutes, hκe g hg]
    change F i₀ ((W g).val a b i₀ - algebraMap _ _ _) ∈ _
    rwa [map_sub, h4, AlgHom.commutes]
  · have := hfW g hg
    rw [← hσn g hg] at this
    exact Units.ext (Matrix.ext fun a b => congrArg (fun M : GL (Fin n) B => M.val a b) this)
  · obtain ⟨z, hz⟩ := LocalGlobalTorsion.T.FontaineLaffailleCoverFactor.ext_pt (κ : Cn.R →+* A) κi κint (y : Cn.R →+* Ql l)
    obtain ⟨i, w, hw⟩ := pi_pt z
    have hyw : ∀ x, y x = w (κ x i) := fun x => (hz x).symm.trans (hw _)
    let wA : PolarisedDeformation.Pt (Cc i) := { w with
      commutes' := fun o => by
        have h1 := hyw (algebraMap _ _ o)
        rw [κ.commutes, y.commutes] at h1
        exact h1.symm }
    let w' : (Cc i).R →+* Ol l := RingHom.codRestrict (wA : (Cc i).R →+* Ql l) (Ol l) fun x => mem_padicClosureIntegers_iff_norm_le_one₂.2 (ptLe _ wA x)
    let s' : Rep n (Ol l) := fun g => Matrix.GeneralLinearGroup.map w' (σ i g)
    have hs' : IsPt H (σ i) (wA : (Cc i).R →+* Ql l) s' := fun g _ => Units.ext (Matrix.ext fun a b => rfl)
    let Zm := Matrix.GeneralLinearGroup.map (wA : (Cc i).R →+* Ql l) (Y i)
    refine hS s' s (isRep_pt fd' (Cc i) (hlift i).hom (hlift i).cont wA hs') (isRep_pt fd' Cn hom cont y hy)
      ⟨Zm⁻¹, fun g hg => ?_⟩ (hpts i wA s' hs')
    have h1 : Matrix.GeneralLinearGroup.map (y : Cn.R →+* Ql l) (σn g) =
        Matrix.GeneralLinearGroup.map (wA : (Cc i).R →+* Ql l) (τ i g) :=
      Units.ext (Matrix.ext fun a b => by
        change y _ = w _
        rw [hyw, hκe g hg, hWe])
    rw [← hy g hg, ← hs' g hg]
    simp only [push, h1, τ, map_mul, map_inv, inv_inv, Zm]
end LocalGlobalTorsion.T.RepresentationGluing
end

end
