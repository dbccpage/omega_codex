import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Defs
namespace ArtinAllFields.CyclicPatchedModules.TangentVariation
open EisensteinContinuation₃ MvPolynomial Matrix
variable {B R : Type} [CommRing B] [CommRing R] {f : B →+* R} {s : B →+* B} {ρ : R →+* R}

theorem principal (comm : ∀ b, ρ (f b) = f (s b)) {Z : Ideal R} {T b : B} {P : Polynomial B} (inv : P.map s = P) (h : f (b - P.eval T) ∈ Z) :
    f (s b - b) ∈ Ideal.span {f (s T - T)} ⊔ (Z ⊔ Z.map ρ) := by
  refine Submodule.mem_sup.2 ⟨_, Ideal.mem_span_singleton.2 (map_dvd f (P.sub_dvd_eval_sub (s T) T)), _,
    sub_mem (Ideal.mem_sup_right (Ideal.mem_map_of_mem ρ h)) (Ideal.mem_sup_left h), ?_⟩
  rw [comm, map_sub s, ← Polynomial.eval_map_apply, inv]
  simp only [map_sub]; ring

theorem kills {X : Type} [CommRing X] {φ : B →+* X} (comm : ∀ b, ρ (f b) = f (s b)) {𝔠 𝔓 : Ideal R} [pr : 𝔠.IsPrime] [𝔓.IsPrime] (le : 𝔠 ≤ 𝔓) {T G : B}
    (ne : f (s T - T) ∉ 𝔠) (fix : ∀ r, ρ r - r ∈ 𝔓) (ker : ∀ b, φ b = 0 → f b ∈ 𝔠 ∧ ρ (f b) ∈ 𝔠)
    (ex : ∀ b, ∃ x, ρ (f b) - f b - x * f (s T - T) ∈ 𝔠) {x} (hx : x ∈ 𝔓) (hG : ρ (f G) - f G - x * f (s T - T) ∈ 𝔠) : EisensteinContinuation₃.Kills φ s (𝔓.comap f) G := by
  choose c hc using ex
  obtain ⟨K, _, κ, z⟩ : ∃ (K : Type) (_ : Field K) (κ : R →+* K), ∀ r, κ r = 0 ↔ r ∈ 𝔓 :=
    ⟨𝔓.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  have spec {b} (x) (h : ρ (f b) - f b - x * f (s T - T) ∈ 𝔠) : κ (c b) = κ x := by
    rw [← sub_eq_zero, ← map_sub, z]
    exact le ((pr.mem_or_mem (by convert sub_mem h (hc b) using 1; ring)).resolve_right ne)
  have zero {b} (h : ρ (f b) - f b ∈ 𝔠) : κ (c b) = 0 := (spec 0 (by simpa using h)).trans κ.map_zero
  have add a b : κ (c (a + b)) = κ (c a + c b) := spec _ (by convert add_mem (hc a) (hc b) using 1; simp only [map_add]; ring)
  have mul a b : κ (c (a * b)) = κ (ρ (f a) * c b + c a * f b) := spec _ (by
    convert add_mem (𝔠.mul_mem_left (f b) (hc a)) (𝔠.mul_mem_left (ρ (f a)) (hc b)) using 1; simp only [map_mul]; ring)
  have eρ r : κ (ρ r) = κ r := by rw [← sub_eq_zero, ← map_sub, z]; exact fix r
  obtain ⟨ξ, e₁, e₂⟩ : ∃ ξ : B → DualNumber K, (∀ b, (ξ b).fst = κ (f b)) ∧ ∀ b, (ξ b).snd = κ (c b) := ⟨fun b => (κ (f b), κ (c b)), fun _ => rfl, fun _ => rfl⟩
  refine ⟨K, ‹_›, .mk' ⟨⟨ξ, by ext <;> simp [e₁, e₂, zero]⟩, fun _ _ => by ext <;> simp [e₁, e₂, mul, eρ]⟩ fun _ _ => by ext <;> simp [e₁, e₂, add],
    fun b h => TrivSqZeroExt.ext ((e₁ b).trans ((z _).2 (le (ker b h).1))) ((e₂ b).trans (zero (sub_mem (ker b h).2 (ker b h).1))),
    fun b => (e₁ b).congr_left.trans (z _), fun b h => (e₂ b).trans (zero (by simp [comm, h])),
    ⟨T, ((e₂ T).trans (spec 1 (by simp [comm]))).trans_ne (κ.map_one.trans_ne one_ne_zero)⟩, (e₂ G).trans ((spec x hG).trans ((z _).2 hx))⟩

theorem height_anti {T Z P : Ideal R} [P.IsPrime] (le : T ≤ Z) (h : Z ≤ P) :
    (P.map (Ideal.Quotient.mk Z)).height ≤ (P.map (Ideal.Quotient.mk T)).height := by
  have a := Ideal.isPrime_map_quotientMk_of_isPrime h
  have := Order.height_le_height_apply_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.factor le))
    (Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h) (PrimeSpectrum.comap_injective_of_surjective _ (Ideal.Quotient.factor_surjective le))) ⟨_, a⟩
  simp only [← PrimeSpectrum.height_eq_orderHeight] at this
  refine this.trans (Ideal.height_mono (Ideal.Quotient.mk_surjective.forall.2 fun x m => ?_))
  exact Ideal.mem_map_of_mem _ ((Ideal.mem_quotient_iff_mem h).1 m)

theorem exists_above (flat : f.Flat) {𝔓 : Ideal B} [𝔓.IsPrime] {M : Ideal R} [M.IsPrime] (le : 𝔓 ≤ M.comap f) :
    ∃ P ∈ (𝔓.map f).minimalPrimes, P.comap f = 𝔓 := by
  algebraize [f]
  have : M.LiesOver (M.comap f) := ⟨rfl⟩
  obtain ⟨Q, -, _, ⟨e⟩⟩ := Ideal.exists_ideal_le_liesOver_of_le M le
  obtain ⟨P, min, l⟩ := Ideal.exists_minimalPrimes_le (J := Q) (Ideal.map_le_of_le_comap (f := f) e.le)
  exact ⟨P, min, le_antisymm ((Ideal.comap_mono l).trans e.ge) (Ideal.le_comap_of_map_le min.1.2)⟩

variable {Λ D U X : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing D] [CommRing X] {S : Eis Λ U} {r : ℕ} {ψ : Λ →+* D} {φ : B →+* X}

theorem memAt_pow (G : S.Germ r (IsLocalRing.maximalIdeal Λ) ψ φ) {𝔤} (good : S.Good 𝔤) {a} (ha : S.dL a ∉ 𝔤)
    (gen : ∀ b, G.π b ∈ S.J → MemAt (𝔤.comap G.π) (RingHom.ker φ ⊔ Ideal.span {(S.p : B), G.u a} ⊔ ideal G.w) b) (m : ℕ) (b) (h : φ b ∈ G.𝔪 ^ m) :
    MemAt (𝔤.comap G.π) (RingHom.ker φ ⊔ 𝔤.comap G.π ^ m) b := by
  have := good.prime
  have pr : G.𝔪.IsPrime := G.frame.prime
  let τ := vecCons (S.p : B) (vecCons (G.u a) G.w)
  have dvd {x} (h : x ∈ G.𝔪) : (S.p : D) ∣ G.ρ x := Ideal.mem_span_singleton.1 <| (Ideal.span_le (I := (Ideal.span {(S.p : D)}).comap G.ρ)).2
    (Set.range_subset_iff.2 (Fin.cases (by simp) fun i => Ideal.ker_le_comap _ (G.ker.ge (Ideal.subset_span ⟨i, rfl⟩)))) h
  have J {x} (h : (S.p : D) ∣ ψ x) : x ∈ S.J := let ⟨_, u, e⟩ := G.site.generic x h; (Ideal.unit_mul_mem_iff_mem _ (not_not.1 u)).1 e
  have unit : G.γ a ∉ G.𝔪 := fun h => let ⟨c, hc⟩ := G.modp.ne
    ha (good.le (J ((G.site.prime.dvd_or_dvd ((dvd_sub_right ((dvd h).mul_right _)).1 (G.modp.prop a c))).resolve_left hc)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (G.lead a)
  let L : Fin (r + 2) → MvPolynomial (Fin (r + 2)) X :=
    vecCons (.X 0) (vecCons (C (G.γ a) * .X 1 + ∑ i, C (c i) * .X i.succ.succ) fun i => .X i.succ.succ)
  have lin : ∀ i, (L i).IsHomogeneous 1 := Fin.cases (isHomogeneous_X _ _) (Fin.cases
    ((isHomogeneous_C_mul_X _ _).add (.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _)) fun _ => isHomogeneous_X _ _)
  simp only [Function.comp] at hc
  have val : ∀ i, eval (vecCons (S.p : X) (vecCons G.t (φ ∘ G.w))) (L i) = φ (τ i) :=
    Fin.cases (by simp [L, τ]) (Fin.cases (by simp [L, τ, hc]; ring) (by simp [L, τ]))
  have coeff {m} {P : MvPolynomial _ B} (hP : P.IsHomogeneous m) (h : φ (eval τ P) ∈ G.𝔪 ^ (m + 1)) (d) : φ (P.coeff d) ∈ G.𝔪 := by
    have z := G.frame.coeff m (bind₁ L (P.map φ)) (by simpa using (hP.map φ).aeval L lin) (by
      rw [eval, eval₂Hom_bind₁]; erw [funext val]; rwa [MvPolynomial.map_eval] at h)
    obtain ⟨K, _, κ, k⟩ : ∃ (K : Type) (_ : Field K) (κ : X →+* K), ∀ r, κ r = 0 ↔ r ∈ G.𝔪 :=
      ⟨G.𝔪.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
    have e : (bind₁ L (P.map φ)).map κ = 0 := by ext d; rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact (k _).2 (z d)
    let M : Fin (r + 2) → MvPolynomial (Fin (r + 2)) K :=
      vecCons (.X 0) (vecCons (C (κ (G.γ a))⁻¹ * (.X 1 - ∑ i, C (κ (c i)) * .X i.succ.succ)) fun i => .X i.succ.succ)
    have u : C (κ (G.γ a)) * C (κ (G.γ a))⁻¹ = (1 : MvPolynomial (Fin (r + 2)) K) := by rw [← C_mul, mul_inv_cancel₀ (mt (k _).1 unit), C_1]
    have inv : ∀ i, bind₁ M ((L i).map κ) = .X i := Fin.cases (by simp [L, M]) (Fin.cases (by simp [L, M, ← mul_assoc, u]) (by simp [L, M]))
    have := congrArg (fun Q => (bind₁ M Q).coeff d) e
    simp only [map_bind₁, bind₁_bind₁, inv] at this
    simpa [CompatibilityTheory.MvPolynomial.coeff_map, k] using this
  suffices MemAt (𝔤.comap G.π) (RingHom.ker φ ⊔ ideal τ ^ m) b from this.imp fun _ h => ⟨h.1, sup_le_sup_left (Ideal.pow_right_mono
    ((Ideal.span_le (I := 𝔤.comap G.π)).2 (Set.range_subset_iff.2 fun i => good.le (J (G.comm _ ▸ dvd
      ((Ideal.mem_span_iff_exists_isHomogeneous _ _).2 ⟨_, lin i, val i⟩))))) m) _ h.2⟩
  let g := algebraMap B (Localization.AtPrime (𝔤.comap G.π))
  have loc {I x} : g x ∈ Ideal.map g I ↔ MemAt (𝔤.comap G.π) I x := IsLocalization.algebraMap_mem_map_algebraMap_iff (𝔤.comap G.π).primeCompl ..
  induction m with
  | zero => exact loc.1 (by simp [Ideal.map_top])
  | succ m ih =>
    obtain ⟨s, hs, e⟩ := ih (Ideal.pow_le_pow_right m.le_succ h)
    obtain ⟨k, hk : φ k = 0, x, hx, e⟩ := Submodule.mem_sup.1 e
    obtain ⟨P, hP, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous _ _).1 hx
    have co := coeff hP (by rw [eq_sub_of_add_eq' e, map_sub, hk, sub_zero, map_mul]; exact Ideal.mul_mem_left _ _ h)
    rw [← loc, ← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ (⟨s, hs⟩ : (𝔤.comap G.π).primeCompl) : IsUnit (g s)), ← map_mul, ← e,
      ← Ideal.mem_comap, P.as_sum, map_sum]
    refine add_mem (Ideal.mem_map_of_mem g (Ideal.mem_sup_left hk)) (sum_mem fun d hd => loc.2 ?_)
    obtain ⟨t, ht, e⟩ := gen _ (J (G.comm _ ▸ dvd (co d)))
    rw [sup_assoc, show Ideal.span {(S.p : B), G.u a} ⊔ ideal G.w = ideal τ by
      simp only [τ, ideal, range_cons, Ideal.span_union, Ideal.span_insert, sup_assoc]] at e
    obtain ⟨k, hk, x, hx, e⟩ := Submodule.mem_sup.1 e
    have mono := (Ideal.mem_span_pow_iff_exists_isHomogeneous τ _).2 ⟨monomial d 1, isWeightedHomogeneous_monomial _ _ _ (hP (CompatibilityTheory.MvPolynomial.mem_support_iff.1 hd)), rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [eval_monomial, one_mul] at mono
    rw [eval_monomial, ← mul_assoc, ← e, add_mul, pow_succ']
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hk) (Ideal.mul_mem_mul hx mono)

end ArtinAllFields.CyclicPatchedModules.TangentVariation
