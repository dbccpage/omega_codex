import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.PullbackAlongSection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ShuffleSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.LevelOfFunction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.Counting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.QuotientRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.Part01

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime]

theorem measure_eq_zero_of_scaledPullback_invariant {X : Type} [TopologicalSpace X] (R : X → X → Prop) (m : TestFunctionFunctional p X) (τ : X → X) (u : ℤ_[p]ˣ) (hm : IsPadicMeasure₂ m) (hτ : Continuous τ) (hu : ¬ IsOfFinOrder u)
    (hR : ∀ s t, R s t → R (τ s) (τ t))
    (hper : ∀ k (φ : LocallyConstant X (ZMod (p ^ k))), ∃ r, 0 < r ∧ ∀ t, φ (τ^[r] t) = φ t)
    (H : ∀ k (φ ψ : LocallyConstant X (ZMod (p ^ k))), (∀ s t, R s t → φ s = φ t) → IsScaledPullback u τ φ ψ → m k φ = m k ψ)
    (k : ℕ) (φ : LocallyConstant X (ZMod (p ^ k))) (hφ : ∀ s t, R s t → φ s = φ t) : m k φ = 0 := by
  let π : C(X, Quot R) := ⟨Quot.mk R, continuous_quot_mk⟩
  let τ' : Quot R → Quot R := Quot.map τ hR
  have it : ∀ r t, τ'^[r] (Quot.mk R t) = Quot.mk R (τ^[r] t) := fun r => by
    induction r with
    | zero => intro t; rfl
    | succ r ih => intro t; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]; rfl
  have := measures_MZ_holds p (Quot R) (fun k φ => m k (φ.comap π)) τ' u
    ⟨fun k φ ψ => hm.1 k (φ.comap π) (ψ.comap π), fun k k' θ φ ψ h => hm.2 k k' θ _ _ fun t => h _⟩
    (continuous_quot_lift _ (continuous_quot_mk.comp hτ)) hu (fun k φ => by
      obtain ⟨r, hr, h⟩ := hper k (φ.comap π)
      refine ⟨r, hr, fun t => ?_⟩
      obtain ⟨t, rfl⟩ := Quot.mk_surjective t
      rw [it]; exact h t)
    (fun k φ ψ h => H k _ _ (fun s t hr => congrArg φ (Quot.sound hr)) fun t => h _) k
    ⟨Quot.lift φ hφ, fun T => isQuotientMap_quot_mk.isOpen_preimage.1 (φ.isLocallyConstant T)⟩
  exact this

theorem k2_Z (Q : ℤ_[p] → Prop) (hc : IsClosed {t | Q t}) (h : ∀ m : ℕ, Q m) (t : ℤ_[p]) : Q t :=
  PadicInt.denseRange_natCast.induction_on t hc h

theorem k2_nat {P : Type} [Group P] [TopologicalSpace P] (c : Multiplicative ℤ_[p] →ₜ* P) (m : ℕ) : c (ofAdd (m : ℤ_[p])) = c (ofAdd 1) ^ m := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one]

variable {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F]

theorem k2_per (S : ProPSurfaceGroup p g n F) (a : F) (b : MulAut F) (hb : Continuous b) {j : ℕ} {R : Type} (φ : LocallyConstant (Fin j → F) R) :
    ∃ r, 0 < r ∧ ∀ t, φ (((fun x => a * b x) ∘ ·)^[r] t) = φ t := by
  obtain ⟨V, hV⟩ := exists_level_of_locallyConstant_pi φ φ.isLocallyConstant
  obtain ⟨r, hr, h⟩ := exists_iterate_quotient_eq_of_surjective S b.toMonoidHom hb b.surjective V
  have := finite_quotient_openNormalSubgroup V
  set τ : F → F := fun x => a * b x
  have h1 : ∀ r x, τ^[r] x = τ^[r] 1 * b^[r] x := fun r => by
    induction r with
    | zero => simp
    | succ r ih => intro x; simp only [Function.iterate_succ_apply']; rw [ih x]; simp [τ, mul_assoc]
  let π := QuotientGroup.mk' V.toSubgroup
  have h2 : ∀ m x, π (τ^[r * m] x) = π (τ^[r] 1) ^ m * π x := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro x
      rw [mul_add, mul_one, Function.iterate_add_apply, ih, h1 r x, map_mul, pow_succ, mul_assoc]
      congr 2; exact h x
  have h3 : ∀ (r : ℕ) (t : Fin j → F) i, (τ ∘ ·)^[r] t i = τ^[r] (t i) := fun r => by
    induction r with
    | zero => simp
    | succ r ih => intro t i; rw [Function.iterate_succ_apply, ih]; rfl
  refine ⟨r * Nat.card (F ⧸ V.toSubgroup), Nat.mul_pos hr Nat.card_pos, fun t => hV _ _ fun i => ?_⟩
  rw [h3]
  refine QuotientGroup.eq.1 (Eq.symm ?_)
  have := h2 (Nat.card (F ⧸ V.toSubgroup)) (t i)
  rwa [pow_card_eq_one', one_mul] at this

theorem k2_inv {j : ℕ} {R : Type} (c : Multiplicative ℤ_[p] →ₜ* F) (φ : LocallyConstant (Fin j → F) R) (h : ∀ t, φ (c (ofAdd 1) • t) = φ t) (a : ℤ_[p]) (t) :
    φ (c (ofAdd a) • t) = φ t := by
  refine k2_Z (fun a => φ (c (ofAdd a) • t) = φ t) ?_ (fun m => ?_) a
  · exact ((φ.isLocallyConstant.comp_continuous (f := fun a : ℤ_[p] => c (ofAdd a) • t)
      ((c.continuous_toFun.comp continuous_ofAdd).smul continuous_const)).isClopen_fiber _).1
  · rw [k2_nat]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, h, ih]

theorem k2_orb {R : Type} [AddCommGroup R] (c : F) (φ : LocallyConstant (Fin 1 → F) R) (h : ∀ t, φ (c • t) = φ t) :
    ∃ (U : OpenNormalSubgroup F) (m : ℕ) (ψ : LocallyConstant (Fin 1 → F) R), c ^ m ∈ U.toSubgroup ∧ (∀ u ∈ U.toSubgroup, ∀ t, ψ (u • t) = ψ t) ∧
      ∀ t, φ t = ∑ i : Fin m, ψ (c ^ i.1 • t) := by
  classical
  obtain ⟨V, hV⟩ := exists_level_of_locallyConstant_pi φ φ.isLocallyConstant
  have := finite_quotient_openNormalSubgroup V
  let π := QuotientGroup.mk' V.toSubgroup
  let Z := Subgroup.zpowers (π c)
  let ρ : F ⧸ V.toSubgroup → F ⧸ V.toSubgroup := fun x => (Quotient.mk (QuotientGroup.rightRel Z) x).out
  have hp : ∀ (i : ℕ) t, φ (c ^ i • t) = φ t := fun i => by
    induction i with
    | zero => simp
    | succ m ih => intro t; rw [pow_succ', mul_smul, h, ih]
  refine ⟨V, orderOf (π c), ⟨fun t => if π (t 0) = ρ (π (t 0)) then φ t else 0, ?_⟩, ?_, fun u hu t => ?_, fun t => ?_⟩
  · exact (((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous (continuous_apply 0)).prodMk φ.isLocallyConstant).comp fun z => if z.1 = ρ z.1 then z.2 else 0
  · rw [← QuotientGroup.eq_one_iff]
    exact (map_pow π _ _).trans (pow_orderOf_eq_one _)
  · have e : π ((u • t) 0) = π (t 0) := by
      rw [Pi.smul_apply, smul_eq_mul, map_mul, show π u = 1 from (QuotientGroup.eq_one_iff _).2 hu, one_mul]
    simp only [LocallyConstant.coe_mk, e]
    rw [hV t (u • t) fun i => by have := V.isNormal'.conj_mem _ hu (t i)⁻¹; rw [inv_inv, mul_assoc] at this; exact this]
  · simp only [LocallyConstant.coe_mk, hp, Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
    have e : ∀ i : ℕ, ρ (π c ^ i * π (t 0)) = ρ (π (t 0)) := fun i => congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 (by
      simp [Z])))
    have e2 : ρ (π (t 0)) * (π (t 0))⁻¹ ∈ Z := QuotientGroup.rightRel_apply.1 ((QuotientGroup.rightRel Z).symm' (Quotient.mk_out (s := QuotientGroup.rightRel Z) _))
    obtain ⟨i, hi⟩ := (finEquivZPowers (isOfFinOrder_of_finite (π c))).surjective ⟨_, e2⟩
    have hi : π c ^ i.1 = ρ (π (t 0)) * (π (t 0))⁻¹ := congrArg Subtype.val hi
    simp only [e]
    rw [Finset.sum_eq_single i (fun i' _ hn => if_neg fun h' => hn (Fin.ext (pow_injOn_Iio_orderOf i'.2 i.2 ?_))) (by simp), if_pos (by rw [hi]; group)]
    beta_reduce
    rw [hi, ← h']; group

variable {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)
theorem leadingMeasure_pow_mul_pow_inv (j : ℕ) (a b : P) (h : a * b⁻¹ ∈ Λ.H j) (m : ℕ) : a ^ m * (b ^ m)⁻¹ ∈ Λ.H j ∧ ∀ k ψ,
    Λ.pr j (a ^ m * (b ^ m)⁻¹) k ψ = ∑ i : Fin m, Λ.pr j (a * b⁻¹) k (gsT 1 (A.φ b ^ i.1 • ·) (continuous_const_smul _) ψ) := by
  induction m with
  | zero => exact ⟨by simp, fun k ψ => by simpa using (Λ.ker j 1 (one_mem _)).1 (one_mem _) k ψ⟩
  | succ m ih =>
    have e : a ^ (m + 1) * (b ^ (m + 1))⁻¹ = a ^ m * (b ^ m)⁻¹ * (b ^ m * (a * b⁻¹) * (b ^ m)⁻¹) := by group
    have h2 := (Λ.no j).conj_mem _ h (b ^ m)
    rw [e]
    refine ⟨mul_mem ih.1 h2, fun k ψ => ?_⟩
    rw [Λ.mul _ _ _ _ ih.1 _ h2, ih.2, Fin.sum_univ_castSucc, filtration_pr_conj₂ Λ j k ψ (gsT 1 (A.φ b ^ m • ·) (continuous_const_smul _) ψ) _ _ h fun t => by rw [map_pow]; rfl]
    rfl

theorem k2_ht (j : ℕ) (z c : Multiplicative ℤ_[p] →ₜ* P) (h : z (ofAdd 1) * (c (ofAdd 1))⁻¹ ∈ Λ.H j) (t : ℤ_[p]) : z (ofAdd t) * (c (ofAdd t))⁻¹ ∈ Λ.H j ∧
    ∀ k (φ : LocallyConstant _ _), (∀ x, φ (A.φ (c (ofAdd 1)) • x) = φ x) →
      Λ.pr j (z (ofAdd t) * (c (ofAdd t))⁻¹) k φ = PadicInt.toZModPow k t * Λ.pr j (z (ofAdd 1) * (c (ofAdd 1))⁻¹) k φ := by
  have hc : Continuous fun t : ℤ_[p] => z (ofAdd t) * (c (ofAdd t))⁻¹ :=
    (z.continuous_toFun.comp continuous_ofAdd).mul (c.continuous_toFun.comp continuous_ofAdd).inv
  refine ⟨k2_Z (fun t => z (ofAdd t) * (c (ofAdd t))⁻¹ ∈ Λ.H j) ((Λ.cl j).preimage hc) (fun m => by rw [k2_nat, k2_nat]; exact (leadingMeasure_pow_mul_pow_inv Λ j _ _ h m).1) t, fun k φ hφ =>
    k2_Z (fun t => Λ.pr j (z (ofAdd t) * (c (ofAdd t))⁻¹) k φ = PadicInt.toZModPow k t * Λ.pr j (z (ofAdd 1) * (c (ofAdd 1))⁻¹) k φ) ?_ (fun m => ?_) t⟩
  · exact isOpen_compl_iff.1 (((Λ.lc j k φ).comp_continuous hc).prodMk (isLocallyConstant_toZModPow₉ k) {y | ¬ y.1 = y.2 * Λ.pr j (z (ofAdd 1) * (c (ofAdd 1))⁻¹) k φ})
  · rw [k2_nat, k2_nat, (leadingMeasure_pow_mul_pow_inv Λ j _ _ h m).2, Finset.sum_congr rfl (g := fun _ => Λ.pr j (z (ofAdd 1) * (c (ofAdd 1))⁻¹) k φ) fun i _ => ?_]
    · simp
    congr 1; ext x
    rw [scaledTestFunction_apply, map_one, one_mul, ← map_pow, ← k2_nat]
    exact k2_inv (A.φ.comp c) φ hφ _ _

theorem k2_lim (w d : P) (h : ∀ j, ∃ f ∈ A.N, f * w * f⁻¹ * d⁻¹ ∈ Λ.H j) : ∃ f ∈ A.N, w = f * d * f⁻¹ := by
  have cl : ∀ j, IsClosed {f | f ∈ A.N ∧ f * w * f⁻¹ * d⁻¹ ∈ Λ.H j} := fun j =>
    (Λ.one ▸ Λ.cl 1).inter ((Λ.cl j).preimage (f := fun f => f * w * f⁻¹ * d⁻¹) (by fun_prop))
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => {f | f ∈ A.N ∧ f * w * f⁻¹ * d⁻¹ ∈ Λ.H j}) (fun j f hf => ⟨hf.1, Λ.anti j hf.2⟩) h (cl 0).isCompact cl
  rw [Set.mem_iInter] at hf
  refine ⟨f⁻¹, inv_mem (hf 0).1, ?_⟩
  rw [← mul_inv_eq_one.1 (Λ.sep _ fun j => (hf j).2)]; group
end ProPGrothendieck.CuspidalExtension
