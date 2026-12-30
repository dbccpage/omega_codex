import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.PoleDivisor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {I C K : Type} [Field C] [CharZero C] [IsAlgClosed C] [Field K] (𝒰 : Ultrafilter I) (M : I → CoordinatisedFunctionField C)
def boundedDegreeSeqs : Subring (∀ i, (M i).F) where
  carrier := {a | ∃ n : ℤ, ∀ᶠ i in 𝒰, (M i).pd (a i) ≤ n}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, (hm.and hn).mono fun i hi => ((M i).pd_mul_le_add _ _).trans (add_le_add hi.1 hi.2)⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, (hm.and hn).mono fun i hi => ((M i).pd_add_le_add _ _).trans (add_le_add hi.1 hi.2)⟩
  one_mem' := ⟨0, .of_forall fun i => (M i).poleDegree_one.le⟩
  zero_mem' := ⟨0, .of_forall fun i => (M i).poleDegree_zero.le⟩
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, hm.mono fun i hi => ((M i).poleDegree_neg _).le.trans hi⟩
def nullBoundedDegreeSeqs : Ideal (boundedDegreeSeqs 𝒰 M) where
  carrier := {a | ∀ᶠ i in 𝒰, a.1 i = 0}
  add_mem' := fun {a b} ha hb => (Eventually.and ha hb).mono fun i hi => by simp [hi.1, hi.2]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' := fun c a ha => Eventually.mono ha fun i hi => by simp [hi]
instance nullBoundedDegreeSeqs_isMaximal : (nullBoundedDegreeSeqs 𝒰 M).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J a hJ ha haJ => ?_⟩
  · obtain ⟨i, hi⟩ := Eventually.exists h
    exact one_ne_zero hi
  obtain ⟨n, hn⟩ := a.2
  let b : boundedDegreeSeqs 𝒰 M := ⟨fun i => (a.1 i)⁻¹, n, hn.mono fun i hi => ((M i).pd_inv _).le.trans hi⟩
  have h1 : 1 - b * a ∈ nullBoundedDegreeSeqs 𝒰 M := (Ultrafilter.eventually_not.2 ha).mono fun i hi => by
    show 1 - (a.1 i)⁻¹ * a.1 i = 0
    rw [inv_mul_cancel₀ hi, sub_self]
  simpa using J.add_mem (hJ h1) (J.mul_mem_left b haJ)
theorem exists_field_quotient_boundedDegreeSeqs : ∃ (L : Type) (_ : Field L) (mk : boundedDegreeSeqs 𝒰 M →+* L), Function.Surjective mk ∧ ∀ {a b}, mk a = mk b ↔ ∀ᶠ i in 𝒰, a.1 i = b.1 i :=
  ⟨boundedDegreeSeqs 𝒰 M ⧸ nullBoundedDegreeSeqs 𝒰 M, Ideal.Quotient.field _, Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective, Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun _ => sub_eq_zero))⟩
def constToBoundedDegreeSeqs : (I → C) →+* boundedDegreeSeqs 𝒰 M := (RingHom.pi fun i => (M i).κ.comp (Pi.evalRingHom (fun _ => C) i)).codRestrict _ fun _ => ⟨0, .of_forall fun i => ((M i).pd_const_eq_zero _).le⟩
theorem exists_ringHom_constToBoundedDegreeSeqs {κ : (I → C) →+* K} (hk : UltraproductFieldCondition 𝒰 κ) {L : Type} [Field L] (mk : boundedDegreeSeqs 𝒰 M →+* L) (he : ∀ {a b}, mk a = mk b ↔ ∀ᶠ i in 𝒰, a.1 i = b.1 i) : ∃ φ : K →+* L, ∀ a, φ (κ a) = mk (constToBoundedDegreeSeqs 𝒰 M a) := by
  refine ⟨κ.liftOfSurjective hk.1 ⟨mk.comp (constToBoundedDegreeSeqs 𝒰 M), fun a ha => ?_⟩, fun a => κ.liftOfSurjective_comp_apply _ _ _⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, ← map_zero mk, he]
  exact ((hk.2 a).1 ha).mono fun i hi => show (M i).κ (a i) = 0 by rw [hi, map_zero]
end
theorem eq_zero_of_sum_const_mul_x_pow_eq_zero {k : Type} [Field k] (M : CoordinatisedFunctionField k) {N : ℕ} (c : Fin N → k) (h : ∑ l, M.κ (c l) * M.x ^ (l : ℕ) = 0) : c = 0 := by
  have ht : Transcendental k M.x := (transcendental_algebraMap_iff (algebraMap (RatFunc k) M.F).injective).2 RatFunc.transcendental_X
  have h1 : LinearIndependent k fun l : Fin N => M.x ^ (l : ℕ) := by
    have := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval M.x).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 ht))
    have e : (fun l : Fin N => M.x ^ (l : ℕ)) = (⇑(Polynomial.aeval M.x).toLinearMap ∘ ⇑(Polynomial.basisMonomials k)) ∘ Fin.val := funext fun l => by simp
    rw [e]; exact this.comp _ Fin.val_injective
  exact funext (Fintype.linearIndependent_iff.1 h1 c (by simpa only [Algebra.smul_def] using h))
theorem ula_of_nrm_ulr : FunctionAndNormValues₂ → ULr → ULa := by
  intro hN hR C _ _ _ K _ _ _ I 𝒰 κ hk M n hM
  obtain ⟨L, _, mk, hs, he⟩ := exists_field_quotient_boundedDegreeSeqs 𝒰 M
  choose g hg using hs
  obtain ⟨φ, hφ⟩ := exists_ringHom_constToBoundedDegreeSeqs 𝒰 M hk mk he
  let _ : Algebra K L := φ.toAlgebra
  let xA : boundedDegreeSeqs 𝒰 M := ⟨fun i => (M i).x, n, .of_forall fun i => by rw [(M i).poleDegree_x hN]; exact_mod_cast hM i⟩
  set x := mk xA with hx
  have key : ∀ (N : ℕ) (c : Fin N → I → C), ∑ l, φ (κ (c l)) * x ^ (l : ℕ) = 0 → ∀ l, κ (c l) = 0 := fun N c h l => by
    simp only [hφ, hx, ← map_pow, ← map_mul, ← map_sum] at h
    rw [← map_zero mk, he] at h
    refine (hk.2 _).2 (h.mono fun i hi => congrFun (eq_zero_of_sum_const_mul_x_pow_eq_zero (M i) (fun l => c l i) ?_) l)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at hi
    exact hi
  have hinj : Function.Injective (Polynomial.aeval (R := K) x) := (injective_iff_map_eq_zero _).2 fun p hp => by
    choose c hc using fun l : Fin (p.natDegree + 1) => hk.1 (p.coeff l)
    have := key _ c (by rw [← hp, Polynomial.aeval_eq_sum_range, Finset.sum_range]; simp only [hc, Algebra.smul_def]; rfl) (Fin.last _)
    rw [hc] at this
    exact Polynomial.leadingCoeff_eq_zero.1 this
  let ψ : RatFunc K →ₐ[K] L := IsFractionRing.liftAlgHom hinj
  have hψ : ψ RatFunc.X = x := by
    rw [← RatFunc.algebraMap_X, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp
  let _ : Algebra (RatFunc K) L := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) L := IsScalarTower.of_algHom ψ
  obtain ⟨d, hd⟩ := ultrafilter_eventually_const_nat_of_le 𝒰 (fun i => (M i).deg) (.of_forall hM)
  have dep : ∀ v : Fin (d + 1) → L, ¬ LinearIndependent (RatFunc K) v := fun v hv => by
    choose m hm using fun j => (g (v j)).2
    obtain ⟨m0, hm0⟩ := (Set.finite_range m).bddAbove
    obtain ⟨N, hN⟩ := hR C d m0
    have h1 : ∀ᶠ i in 𝒰, ∃ c : Fin (d + 1) → Fin N → C, c ≠ 0 ∧ ∑ j, ∑ l, (M i).κ (c j l) * (M i).x ^ (l : ℕ) * (g (v j)).1 i = 0 := by
      filter_upwards [hd, eventually_all.2 hm] with i h1 h2
      exact hN (M i) h1.le _ fun j => (h2 j).trans (hm0 ⟨j, rfl⟩)
    obtain ⟨c, hc⟩ := h1.choice
    have h2 : ∑ j, (∑ l : Fin N, φ (κ (c · j l)) * x ^ (l : ℕ)) * v j = 0 := by
      have : ∀ j, v j = mk (g (v j)) := fun j => (hg _).symm
      rw [Finset.sum_congr rfl fun j _ => by rw [this j]]
      simp only [Finset.sum_mul, hφ, hx, ← map_pow, ← map_mul, ← map_sum]
      rw [← map_zero mk, he]
      refine hc.mono fun i hi => ?_
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact hi.2
    have h3 : ∀ j, ψ (∑ l : Fin N, algebraMap K _ (κ (c · j l)) * RatFunc.X ^ (l : ℕ)) = ∑ l : Fin N, φ (κ (c · j l)) * x ^ (l : ℕ) := fun j => by
      simp only [map_sum, map_mul, map_pow, hψ, AlgHom.commutes]; rfl
    have h4 := Fintype.linearIndependent_iff.1 hv (fun j => ∑ l : Fin N, algebraMap K _ (κ (c · j l)) * RatFunc.X ^ (l : ℕ)) (by
      rw [← h2]; exact Finset.sum_congr rfl fun j _ => by rw [← h3]; rfl)
    have h5 : ∀ j l, ∀ᶠ i in 𝒰, c i j l = 0 := fun j l => (hk.2 _).1 (key N (fun l i => c i j l) (by rw [← h3, h4, map_zero]) l)
    obtain ⟨i, h6, h7⟩ := (hc.and (eventually_all.2 fun j => eventually_all.2 (h5 j))).exists
    exact h6.1 (funext fun j => funext (h7 j))
  have hr : Module.rank (RatFunc K) L ≤ d := by
    by_contra h
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (R := RatFunc K) (M := L) (n := d + 1) (by
      rw [Nat.cast_succ]; exact Cardinal.add_one_le_of_lt (not_le.1 h))
    exact dep v hv
  have : FiniteDimensional (RatFunc K) L := Module.rank_lt_aleph0_iff.1 (hr.trans_lt Cardinal.natCast_lt_aleph0)
  have e : ∀ {b a}, b = mk a → ∀ᶠ i in 𝒰, (g b).1 i = a.1 i := fun h => he.1 ((hg _).trans h)
  refine ⟨{ F := L }, fun b => (g b).1, fun a b => ?_, fun a => ?_, fun a => (g a).2, fun a m h => ⟨_, e (a := ⟨a, m, h⟩) rfl⟩⟩
  · refine (e (a := g a + g b) (by rw [map_add, hg, hg])).and ((e (a := g a * g b) (by rw [map_mul, hg, hg])).and ?_)
    by_cases h : a = 0
    · exact (e (a := 0) (h.trans (map_zero _).symm)).mono fun i hi => iff_of_true hi h
    · refine (Ultrafilter.eventually_not.2 fun h' => h ?_).mono fun i hi => iff_of_false hi h
      exact (hg _).symm.trans (((he (b := 0)).2 h').trans (map_zero _))
  · exact (e (hφ a)).and ((e (a := xA) hψ).and (hd.mono fun i hi => hi ▸ Module.finrank_le_of_rank_le hr))
end ProPGrothendieck.NodalCurveReduction
