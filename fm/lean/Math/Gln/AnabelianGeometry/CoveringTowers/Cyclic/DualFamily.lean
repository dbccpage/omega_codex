import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Module Matrix

variable {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] {n : ℕ} {s : S}

variable (M n s) in
structure DualFamily where
  vec : Fin n → M
  form : Fin n → Dual S M
  sum_eq : ∀ m, ∑ i, form i m • vec i = s • m

namespace DualFamily

theorem exists_of_free [IsDomain S] [IsNoetherianRing S] [Module.Finite S M] [IsTorsionFree S M]
    (hn : finrank S M = n) (q : Ideal S) [q.IsPrime]
    [Free (Localization.AtPrime q) (LocalizedModule q.primeCompl M)] :
    ∃ s ∉ q, Nonempty (DualFamily M n s) := by
  have := Module.finitePresentation_of_finite S M
  let ι := LocalizedModule.mkLinearMap q.primeCompl M
  have hq := q.primeCompl_le_nonZeroDivisors
  let b := finBasisOfFinrankEq (Localization.AtPrime q) (LocalizedModule q.primeCompl M) (n := n) <| by
    rw [IsLocalization.finrank_eq (Localization.AtPrime q) q.primeCompl hq,
      IsLocalizedModule.finrank_eq q.primeCompl ι hq, hn]
  choose l a hl using fun i => FinitePresentation.exists_lift_of_isLocalizedModule q.primeCompl
    (Algebra.linearMap S (Localization.AtPrime q)) ((b.coord i).restrictScalars S ∘ₗ ι)
  choose v hv using fun i => IsLocalizedModule.surj q.primeCompl ι (b i)
  have key (i m) : ι (l i m • (v i).1) = (a i * (v i).2 : S) • b.repr (ι m) i • b i := by
    have h : algebraMap S _ (l i m) = (a i : S) • b.repr (ι m) i := LinearMap.congr_fun (hl i) m
    rw [map_smul, ← hv, ← algebraMap_smul (Localization.AtPrime q), h, smul_assoc, mul_smul,
      Submonoid.smul_def, smul_comm (b.repr (ι m) i)]
  have hι : Function.Injective ι := fun x y h => by
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists q.primeCompl ι).1 h
    exact smul_right_injective M (nonZeroDivisors.ne_zero (hq c.2)) hc
  refine ⟨∏ i, (a i * (v i).2 : S), q.primeCompl.prod_mem fun i _ => (a i * (v i).2).2,
    ⟨fun i => (∏ k ∈ Finset.univ.erase i, (a k * (v k).2 : S)) • (v i).1, l, fun m => hι ?_⟩⟩
  rw [map_sum, map_smul, ← b.sum_repr (ι m), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm, map_smul, key, ← mul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

variable (F : DualFamily M n s)

theorem sum_mul (l : Dual S M) (m : M) : ∑ i, l (F.vec i) * F.form i m = s * l m := by
  simpa [mul_comm] using congrArg l (F.sum_eq m)

def trace : End S M →ₗ[S] S where
  toFun g := ∑ i, F.form i (g (F.vec i))
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem trace_apply (g : End S M) : F.trace g = ∑ i, F.form i (g (F.vec i)) := rfl

theorem trace_smulRight (l : Dual S M) (m : M) : F.trace (l.smulRight m) = s * l m := by
  simpa [trace_apply] using F.sum_mul l m

theorem mul_trace_mul (g h : End S M) : s * F.trace (g * h) =
    ∑ x : Fin n × Fin n, F.form x.1 (g (F.vec x.2)) * F.form x.2 (h (F.vec x.1)) := by
  rw [trace_apply, Finset.mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (F.sum_mul (F.form i ∘ₗ g) _).symm

variable [IsDomain S]

theorem trace_eq [Module.Finite S M] {g : End S M} {t : S} (h : HasTrace g t) : F.trace g = s * t := by
  have hg : s • g = ∑ i, (F.form i).smulRight (g (F.vec i)) := by
    ext m
    simpa using (congrArg g (F.sum_eq m)).symm
  have key (l : Dual S M) (m : M) : (l.smulRight m).baseChange (FractionRing S) =
      (Dual.baseChange (FractionRing S) l).smulRight (1 ⊗ₜ m) := by
    ext
    simp
  have := congrArg (fun g => LinearMap.trace (FractionRing S) _
    (LinearMap.baseChangeHom S (FractionRing S) M M g)) hg
  simp only [map_sum, map_smul, LinearMap.map_smul_of_tower, LinearMap.baseChangeHom_apply, key,
    LinearMap.trace_smulRight] at this
  rw [show LinearMap.trace _ _ _ = _ from h] at this
  apply IsFractionRing.injective S (FractionRing S)
  simpa [trace_apply, Algebra.smul_def] using this.symm

include F in
theorem det_smul_mem_span [Module.Finite S M] [IsTorsionFree S M] (hs : s ≠ 0)
    {x y : Fin n × Fin n → End S M} {G : Matrix (Fin n × Fin n) (Fin n × Fin n) S}
    (hG : ∀ a b, HasTrace (x a * y b) (G a b)) (l : Dual S M) (m : M) :
    G.det • l.smulRight m ∈ Submodule.span S (Set.range x) := by
  by_cases hd : G.det = 0
  · simp [hd]
  let P : Matrix _ (Fin n × Fin n) S := .of fun a k => F.form k.1 (x a (F.vec k.2))
  let Q : Matrix (Fin n × Fin n) _ S := .of fun k b => F.form k.2 (y b (F.vec k.1))
  have hPQ : P * Q = (s * s) • G := by
    ext a b
    rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← F.trace_eq (hG a b), mul_trace_mul]
    rfl
  have hQ : Q.det ≠ 0 := right_ne_zero_of_mul (a := P.det) <| by
    rw [← det_mul, hPQ, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hs hs)) hd
  obtain ⟨c, hc⟩ : ∃ c, c ᵥ* G = G.det • fun b => l (y b m) :=
    ⟨(fun b => l (y b m)) ᵥ* G.adjugate, by rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]⟩
  refine (Submodule.mem_span_range_iff_exists_fun S).2 ⟨c, sub_eq_zero.1 ?_⟩
  have h₁ (b) : F.trace ((∑ a, c a • x a - G.det • l.smulRight m) * y b) = 0 := by
    have h : ∑ a, c a * G a b = G.det * l (y b m) := congrFun hc b
    have e : l.smulRight m * y b = (l ∘ₗ y b).smulRight m := rfl
    simp only [sub_mul, Finset.sum_mul, smul_mul_assoc, map_sub, map_sum, map_smul,
      F.trace_eq (hG _ _), e, trace_smulRight, smul_eq_mul, mul_left_comm _ s, ← Finset.mul_sum, h,
      LinearMap.comp_apply, sub_self]
  generalize ∑ a, c a • x a - G.det • l.smulRight m = g at h₁
  have h₂ : (fun k : Fin n × Fin n => F.form k.1 (g (F.vec k.2))) = 0 :=
    eq_zero_of_vecMul_eq_zero hQ <| funext fun b => (F.mul_trace_mul g (y b)).symm.trans (by simp [h₁])
  have h₃ (k) : g (F.vec k) = 0 := by
    have (i : Fin n) : F.form i (g (F.vec k)) = 0 := congrFun h₂ (i, k)
    simpa [this, hs] using (F.sum_eq (g (F.vec k))).symm
  ext v
  simpa [h₃, hs] using (congrArg g (F.sum_eq v)).symm

end DualFamily

end MainClauses.AnabelianReciprocity.Tower.Cyclic
