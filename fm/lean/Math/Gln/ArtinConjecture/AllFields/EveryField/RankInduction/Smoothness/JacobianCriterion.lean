import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
noncomputable section
namespace ArtinAllFields.EF.Smo
open IsLocalRing ArtinSoluble.CA MvPowerSeries Function
variable {A P Q R U D : Type} [CommRing A] [CommRing P] [CommRing Q] [CommRing R] [CommRing U] [CommRing D] {n : ℕ}

abbrev PS (n : ℕ) (A : Type) := MvPowerSeries (Fin n) A

theorem sat_iff {I 𝔭 : Ideal R} [𝔭.IsPrime] {r} : r ∈ sat I 𝔭 ↔ ∃ u ∉ 𝔭, u * r ∈ I := by
  have e := IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.primeCompl (Localization.AtPrime 𝔭) I
  exact ⟨fun m => (e r).1 ((Ideal.span_le (I := (I.map _).comap (algebraMap R (Localization.AtPrime 𝔭)))).2 (fun r => (e r).2) m), fun m => Ideal.subset_span m⟩
theorem sat_fg [IsNoetherianRing R] {I K 𝔭 : Ideal R} [pr : 𝔭.IsPrime] (l : K ≤ sat I 𝔭) : ∃ u ∉ 𝔭, ∀ r ∈ K, u * r ∈ I := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian K
  choose! u a b using fun r (m : r ∈ s) => sat_iff.1 (l (Submodule.subset_span m))
  exact ⟨s.prod u, 𝔭.primeCompl.prod_mem a, (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft R (s.prod u)) I)).2 fun r m =>
    I.mem_of_dvd (mul_dvd_mul_right (s.dvd_prod_of_mem u m) r) (b r m)⟩

theorem ev (j : A →+* R) (J : Ideal R) [IsAdicComplete J R] (x : Fin n → R) (h : ∀ i, x i ∈ J) : ∃ m : PS n A →+* R, (∀ a, m (C a) = j a) ∧ ∀ i, m (X i) = x i :=
  let _ := j.toAlgebra; let ⟨m, e⟩ := exists_eval (R := A) J x h; ⟨m, m.commutes, e⟩
theorem ps_ext [IsCNL R] (F F' : PS n A →+* R) (h : ∀ i, F (X i) ∈ maximalIdeal R) (c : ∀ a, F (C a) = F' (C a)) (x : ∀ i, F (X i) = F' (X i)) (y) : F y = F' y :=
  RingHom.congr_fun (ArtinSoluble.Iwasawa.Adic.series_ext _ h c x) y
theorem X_mem [IsLocalRing A] [IsLocalRing U] {π : PS n A →+* U} (s : Surjective π) (i) : π (X i) ∈ maximalIdeal U := fun u => by
  simpa using ((IsLocalHom.of_surjective π s).1 _ u).map constantCoeff
theorem map_surj {α : P →+* A} (s : Surjective α) : Surjective (MvPowerSeries.map (σ := Fin n) α) := s.comp_left
theorem mem_map_C [IsNoetherianRing A] {I : Ideal A} {x : PS n A} (h : ∀ d, coeff d x ∈ I) : x ∈ I.map C := by
  obtain ⟨r, a, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  choose c e using fun d => (Submodule.mem_span_range_iff_exists_fun A).1 (h d)
  let g (i) : PS n A := fun d => c d i
  rw [show x = ∑ i, g i * C (a i) by ext d; simp only [map_sum, coeff_mul_C]; exact (e d).symm]
  exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Submodule.subset_span ⟨i, rfl⟩))
scoped instance isCNL_ps₂ [IsCNL A] : IsCNL (PS n A) :=
  have e : maximalIdeal (PS n A) = (maximalIdeal A).comap constantCoeff := Ideal.ext fun _ => isUnit_iff_constantCoeff.not
  have : IsAdicComplete (maximalIdeal (PS n A)) (PS n A) := by rw [e]; infer_instance
  {}
theorem exists_pres [IsCNL U] (f : A →+* U) (res : ∀ u, ∃ a, u - f a ∈ maximalIdeal U) : ∃ (n : ℕ) (π : PS n A →+* U), Surjective π ∧ ∀ a, π (C a) = f a := by
  obtain ⟨n, x, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal U))
  obtain ⟨π, c, hx⟩ := ev f (maximalIdeal U) x fun i => e.le (Submodule.subset_span ⟨i, rfl⟩)
  replace e : (Ideal.span (.range X)).map π = maximalIdeal U := by rw [Ideal.map_span, ← Set.range_comp, show π ∘ X = x from funext hx]; exact e
  refine ⟨n, π, surjective_of_mk_map_comp_surjective (I := Ideal.span (.range X)) π (haus := by rw [e]; infer_instance) (Ideal.Quotient.mk_surjective.forall.2 fun u => ?_), c⟩
  obtain ⟨a, m⟩ := res u
  exact ⟨C a, (Ideal.Quotient.eq.2 (by rwa [e, c])).symm⟩

structure Der (φ : R →+* D) (d : R → D) : Prop where
  add : ∀ x y, d (x + y) = d x + d y
  mul : ∀ x y, d (x * y) = φ x * d y + φ y * d x
structure Fn (φ : R →+* D) (K : Ideal R) (l : R → D) : Prop where
  add : ∀ x ∈ K, ∀ y ∈ K, l (x + y) = l x + l y
  mul : ∀ x, ∀ y ∈ K, l (x * y) = φ x * l y
  le : ∀ x ∈ K, φ x = 0

section
variable {φ : R →+* D} {ψ : Q →+* D} {K : Ideal R} {d d' l : R → D}
theorem Der.zero : Der φ fun _ => 0 := ⟨by simp, by simp⟩
theorem Der.lin (h : Der φ d) (k : Der φ d') (a b : D) : Der φ fun x => a * d x + b * d' x := ⟨fun _ _ => by rw [h.add, k.add]; ring, fun _ _ => by rw [h.mul, k.mul]; ring⟩
theorem Der.comp (h : Der φ d) (m : Q →+* R) (e : ∀ x, φ (m x) = ψ x) : Der ψ fun x => d (m x) := ⟨by simp [h.add], by simp [h.mul, e]⟩
theorem Der.sum (h : Der φ d) (x : Fin n → R) : d (∑ i, x i) = ∑ i, d (x i) := map_sum (AddMonoidHom.mk' d h.add) _ _
theorem der_of [Algebra A R] (E : Derivation A R R) (φ : R →+* D) : Der φ fun x => φ (E x) := ⟨by simp, by simp⟩
theorem Fn.comp (h : Fn φ K l) (m : Q →+* R) (e : ∀ x, φ (m x) = ψ x) {J : Ideal Q} (le : ∀ x ∈ J, m x ∈ K) : Fn ψ J fun x => l (m x) :=
  ⟨fun x a y b => by rw [map_add, h.add _ (le x a) _ (le y b)], fun x y b => by rw [map_mul, h.mul _ _ (le y b), e], fun x a => e x ▸ h.le _ (le x a)⟩
theorem Fn.smul (h : Fn φ K l) (u : D) : Fn φ K fun x => u * l x := ⟨fun x a y b => by rw [h.add x a y b]; ring, fun x y b => by rw [h.mul x y b]; ring, h.le⟩
theorem Fn.sub (h : Fn φ K l) (k : Der φ d) : Fn φ K fun x => l x - d x :=
  ⟨fun x a y b => by rw [h.add x a y b, k.add]; ring, fun x y b => by rw [h.mul x y b, k.mul, h.le y b]; ring, h.le⟩
def Fn.ker (h : Fn φ K l) : Ideal R where
  carrier := {x | x ∈ K ∧ l x = 0}
  zero_mem' := ⟨K.zero_mem, by simpa using h.mul 0 0 K.zero_mem⟩
  add_mem' a b := ⟨K.add_mem a.1 b.1, by rw [h.add _ a.1 _ b.1, a.2, b.2, add_zero]⟩
  smul_mem' x _ b := ⟨K.smul_mem x b.1, by rw [smul_eq_mul, h.mul _ _ b.1, b.2, mul_zero]⟩
theorem Fn.eq (h : Fn φ K l) {x y} (m : y ∈ K) (k : x - y ∈ h.ker) : l x = l y := by simpa [k.2] using h.add _ k.1 _ m

theorem glue (m : Q →+* R) (s : ∀ r, ∃ x, r - m x ∈ K) {δ} (hδ : Der (φ.comp m) δ) (h : Fn φ K l) (e : ∀ x, m x ∈ K → δ x = l (m x)) :
    ∃ d, Der φ d ∧ (∀ x, d (m x) = δ x) ∧ ∀ k ∈ K, d k = l k := by
  choose s hs using s
  obtain ⟨d, key⟩ : ∃ d : R → D, ∀ x, ∀ k ∈ K, d (m x + k) = δ x + l k := ⟨fun r => δ (s r) + l (r - m (s r)), fun x k mk => by
    have a := hs (m x + k)
    dsimp only
    obtain ⟨y, q⟩ := add_left_surjective x (s (m x + k))
    simp only [← q, map_add, add_sub_add_left_eq_sub] at a ⊢
    have b := (K.sub_mem_iff_right mk).1 a
    rw [hδ.add, e y b, add_assoc, ← h.add _ b _ a, add_sub_cancel]⟩
  have ex (r : R) : ∃ x, ∃ k ∈ K, m x + k = r := ⟨s r, _, hs r, add_sub_cancel ..⟩
  refine ⟨d, ?_, fun x => by simpa [h.ker.zero_mem.2] using key x 0 K.zero_mem, fun k a => by simpa [show δ 0 = 0 by simpa using hδ.add 0 0] using key 0 k a⟩
  constructor <;> intro r t <;> obtain ⟨x, k, a, rfl⟩ := ex r <;> obtain ⟨y, j, b, rfl⟩ := ex t <;> rw [key x k a, key y j b]
  · rw [add_add_add_comm, ← map_add, key _ _ (K.add_mem a b), hδ.add, h.add k a j b]; ring
  · rw [show (m x + k) * (m y + j) = m (x * y) + ((m x + k) * j + m y * k) by rw [map_mul]; ring, key _ _ (K.add_mem (K.mul_mem_left _ b) (K.mul_mem_left _ a)),
      h.add _ (K.mul_mem_left _ b) _ (K.mul_mem_left _ a), h.mul _ _ a, h.mul _ _ b, hδ.mul]
    simp only [map_add, h.le _ a, h.le _ b, RingHom.comp_apply]; ring
theorem Der.desc {δ} (hδ : Der ψ δ) (m : Q →+* R) (s : Surjective m) (c : ∀ x, φ (m x) = ψ x) (e : ∀ x, m x = 0 → δ x = 0) : ∃ d, Der φ d ∧ ∀ x, d (m x) = δ x :=
  (glue (φ := φ) (K := ⊥) (l := fun _ => 0) m (fun r => (s r).imp fun _ e => by simp [e]) (hδ.comp (.id _) fun x => (c x).symm) ⟨by simp, by simp, by simp⟩ e).imp
    fun _ h => ⟨h.1, h.2.1⟩
end

section
variable [IsCNL D] {φ : PS n A →+* D} (hX : ∀ i, φ (X i) ∈ maximalIdeal D)
include hX
theorem Der.ext {d d'} (h : Der φ d) (h' : Der φ d') (c : ∀ a, d (C a) = d' (C a)) (e : ∀ i, d (X i) = d' (X i)) (x) : d x = d' x := by
  refine sub_eq_zero.1 (((maximalIdeal D).iInf_pow_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top').le (Ideal.mem_iInf.2 fun k => ?_))
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, q, -⟩ := ArtinSoluble.Iwasawa.Adic.exists_decomp x
    rw [q, h.add, h'.add, c, add_sub_add_left_eq_sub, h.sum, h'.sum, ← Finset.sum_sub_distrib, pow_succ']
    exact sum_mem fun i _ => by rw [h.mul, h'.mul, e, add_sub_add_left_eq_sub, ← mul_sub]; exact Ideal.mul_mem_mul (hX i) (ih _)
theorem Der.lift {d} (h : Der φ d) (c : ∀ a, d (C a) = 0) (s : Surjective φ) : ∃ E : Derivation A (PS n A) (PS n A), ∀ x, φ (E x) = d x := by
  choose a e using fun i => s (d (X i))
  have ap (x : PS n A) : (∑ i, a i • CompatibilityTheory.MvPowerSeries.pderiv A i) x = ∑ i, a i * CompatibilityTheory.MvPowerSeries.pderiv A i x := (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => a i • CompatibilityTheory.MvPowerSeries.pderiv A i) .univ) x).trans (Finset.sum_apply ..)
  exact ⟨∑ i, a i • CompatibilityTheory.MvPowerSeries.pderiv A i, (der_of _ φ).ext hX h (by simp [ap, c]) fun i => by simp [ap, pderiv_X, Pi.single_apply, e]⟩
theorem Der.extend {δ} (h : Der (φ.comp C) δ) : ∃ d, Der φ d ∧ ∀ a, d (C a) = δ a := by
  obtain ⟨m, c, x⟩ := ev (.id D) _ _ hX
  have e := ps_ext φ (m.comp (MvPowerSeries.map (φ.comp C))) hX (by simp [c]) (by simp [x])
  obtain ⟨E, hE⟩ : ∃ E : PS n A → PS n D, ∀ x d, coeff d (E x) = δ (coeff d x) := ⟨fun x d => δ (coeff d x), fun _ _ => rfl⟩
  have su : ∀ (x : _ → A) (s : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))), δ (∑ i ∈ s, x i) = ∑ i ∈ s, δ (x i) := map_sum (AddMonoidHom.mk' δ h.add)
  refine ⟨fun x => m (E x), ⟨fun x y => ?_, fun x y => ?_⟩, fun a => (congrArg m ?_).trans (c (δ a))⟩
  · rw [← map_add]; congr 1; ext; simp [hE, h.add]
  · rw [e, e, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul, ← map_add, mul_comm _ (E x)]
    congr 1; ext d
    simp only [hE, map_add, coeff_mul, su, h.mul, coeff_map, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  · ext; simp [hE, coeff_C, apply_ite δ, show δ 0 = 0 by simpa using h.add 0 0]
end

variable [IsCNL A] {f : A →+* U} {𝔭 : Ideal U} [pr : 𝔭.IsPrime]

theorem split (h : Jacobian f 𝔭) : ∃ (n : ℕ) (π : PS n A →+* U) (E : Derivation A (PS n A) (PS n A)) (u : PS n A), Surjective π ∧ (∀ a, π (C a) = f a) ∧ π u ∉ 𝔭 ∧
    (∀ x, E x ∈ RingHom.ker π) ∧ ∀ x ∈ RingHom.ker π, E x - u * x ∈ RingHom.ker π * RingHom.ker π := by
  obtain ⟨n, c, π, e, d, s, hc, z, le, det⟩ := h
  obtain ⟨v, hv, le⟩ := sat_fg le
  set M := Matrix.of fun i k => d i (e k)
  obtain ⟨E, ap⟩ : ∃ E : Derivation A (PS n A) (PS n A), ∀ x, E x = ∑ i, M.adjugate.vecMul e i * d i x :=
    ⟨∑ i, M.adjugate.vecMul e i • d i, fun x => (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => M.adjugate.vecMul e i • d i) .univ) x).trans (Finset.sum_apply ..)⟩
  have mem (x) : E x ∈ RingHom.ker π := by simp [ap, Matrix.vecMul, dotProduct, z]
  have he (k) : E (e k) = M.det * e k := (ap _).trans (show M.vecMul (M.adjugate.vecMul e) k = _ by simp [Matrix.adjugate_mul, Matrix.vecMul_smul])
  refine ⟨n, π, v • E, M.det * v, s, RingHom.congr_fun hc, by rw [map_mul]; exact pr.mul_notMem det hv, fun x => Ideal.mul_mem_left _ v (mem x), fun x m => ?_⟩
  obtain ⟨a, q⟩ := Ideal.mem_span_range_iff_exists_fun.1 (le x m)
  have : E (v * x) - M.det * (v * x) ∈ RingHom.ker π * RingHom.ker π := by
    rw [← q, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by convert Ideal.mul_mem_mul (mem (a i)) (RingHom.mem_ker.2 (z i)) using 1; simp [he]; ring
  convert sub_mem this (Ideal.mul_mem_mul m (mem v)) using 1; simp; ring

def Strong (f : A →+* U) (φ : U →+* D) (u : D) : Prop := ∀ {P R : Type} [CommRing P] [CommRing R] [IsCNL P] [IsCNL R] (α : P →+* A) (j : P →+* R) (π : R →+* U),
  Surjective α → Surjective π → (∀ a, π (j a) = f (α a)) → ∀ {δ l}, Der ((φ.comp π).comp j) δ → Fn (φ.comp π) (RingHom.ker π) l → (∀ a, α a = 0 → δ a = l (j a)) →
    ∃ d, Der (φ.comp π) d ∧ (∀ a, d (j a) = u * δ a) ∧ ∀ x, π x = 0 → d x = u * l x

theorem strong [IsCNL U] (h : Jacobian f 𝔭) : ∃ u ∉ 𝔭, ∀ {D : Type} [CommRing D] [IsCNL D] (φ : U →+* D) [IsLocalHom φ], Strong f φ (φ u) := by
  obtain ⟨n, ρ, E, u, sρ, ρc, hu, mem, sq⟩ := split h
  refine ⟨_, hu, ?_⟩
  intro D _ _ φ _ P R _ _ _ _ α j π sα sπ c δ l hδ hl ag
  choose y hy using fun i => sπ (ρ (X i))
  obtain ⟨m, mc, mx⟩ := ev j (maximalIdeal R) y fun i u => X_mem sρ i (hy i ▸ u.map π)
  let β := MvPowerSeries.map (σ := Fin n) α
  have sβ : Surjective β := map_surj sα
  have e : ∀ x, ρ (β x) = π (m x) := ps_ext (ρ.comp β) (π.comp m) (fun i => by simpa [β] using X_mem sρ i) (by simp [β, ρc, mc, c]) (by simp [β, mx, hy])
  obtain ⟨ε, hε, εc⟩ := Der.extend (φ := (φ.comp π).comp m) (fun i => by simpa [mx, hy] using X_mem sρ i) (δ := δ) (hδ.comp (.id _) (by simp [mc]))
  have l1 := (hl.comp m (fun _ => rfl) (J := (RingHom.ker ρ).comap β) fun x k => (e x).symm.trans k).sub hε
  have le : (RingHom.ker α).map C ≤ l1.ker := Ideal.map_le_iff_le_comap.2 fun a (k : α a = 0) => ⟨by simp [β, k], by simp [mc, εc, ag a k]⟩
  obtain ⟨t, ht⟩ : ∃ t : PS n A → D, ∀ x, β x ∈ RingHom.ker ρ → t (β x) = l (m x) - ε x :=
    ⟨fun x => l (m (surjInv sβ x)) - ε (surjInv sβ x), fun x k => l1.eq (y := x) k (le (mem_map_C fun d =>
      (RingHom.sub_mem_ker_iff α).2 (congrArg (coeff d) (surjInv_eq sβ (β x)))))⟩
  have l2 : Fn (φ.comp ρ) (RingHom.ker ρ) t := by
    refine ⟨sβ.forall.2 fun x a => sβ.forall.2 fun y b => ?_, sβ.forall₂.2 fun x y b => ?_, by simp +contextual⟩
    · rw [ht x a, ht y b, ← map_add, ht _ (map_add β x y ▸ add_mem a b)]; exact l1.add x a y b
    · rw [ht y b, ← map_mul, ht _ (map_mul β x y ▸ Ideal.mul_mem_left _ _ b), RingHom.comp_apply, e]; exact l1.mul x y b
  have d1 : Der (φ.comp ρ) fun x => t (E x) := ⟨fun x y => by rw [map_add, l2.add _ (mem x) _ (mem y)], fun x y => by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, l2.add _ (Ideal.mul_mem_left _ _ (mem y)) _ (Ideal.mul_mem_left _ _ (mem x)), l2.mul _ _ (mem x), l2.mul _ _ (mem y)]⟩
  have z : RingHom.ker ρ * RingHom.ker ρ ≤ l2.ker := Ideal.mul_le.2 fun x a y b => ⟨Ideal.mul_mem_left _ _ b, by rw [l2.mul x y b, l2.le x a, zero_mul]⟩
  obtain ⟨d, hd, a, b⟩ := glue (K := RingHom.ker π) m (fun r => ((sρ.comp sβ) (π r)).imp fun x k => by simp [← e, ← k])
    (hε.lin (d1.comp β (by simp [e])) (φ (ρ u)) 1) (hl.smul (φ (ρ u))) fun x k => by
      replace k : β x ∈ RingHom.ker ρ := (e x).trans k
      rw [l2.eq (Ideal.mul_mem_left _ u k) (z (sq _ k)), l2.mul _ _ k, ht x k, RingHom.comp_apply]; ring
  refine ⟨d, hd, fun x => ?_, b⟩
  rw [← mc, a, εc, show β (C x) = algebraMap A _ (α x) from map_C .., E.map_algebraMap, l2.ker.zero_mem.2]; ring

theorem Strong.weak [IsCNL R] {φ : U →+* D} {u} (h : Strong f φ u) (j : A →+* R) (π : R →+* U) (s : Surjective π) (c : ∀ a, π (j a) = f a) {l}
    (hl : Fn (φ.comp π) (RingHom.ker π) l) : ∃ d, Der (φ.comp π) d ∧ (∀ a, d (j a) = 0) ∧ ∀ x, π x = 0 → d x = u * l x := by
  simpa only [mul_zero] using h (.id A) j π surjective_id s c .zero hl (by simp [hl.ker.zero_mem.2])

theorem of_weak [IsCNL D] [IsDomain D] {φ : U →+* D} (sφ : Surjective φ) (hk : RingHom.ker φ = 𝔭) (π : PS n A →+* U) (s : Surjective π) (hc : ∀ a, π (C a) = f a)
    (h : ∀ l, Fn (φ.comp π) (RingHom.ker π) l → ∃ u ≠ 0, ∃ d, Der (φ.comp π) d ∧ (∀ a, d (C a) = 0) ∧ ∀ x, π x = 0 → d x = u * l x) : Jacobian f 𝔭 := by
  obtain ⟨c, e, z, le⟩ : ∃ (c : ℕ) (e : Fin c → PS n A), (∀ i, π (e i) = 0) ∧ RingHom.ker π ≤ sat (.span (.range e)) (𝔭.comap π) := by
    obtain ⟨c, e, q⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker π))
    exact ⟨c, e, fun i => q.le (Submodule.subset_span ⟨i, rfl⟩), fun x m => sat_iff.2 ⟨1, Ideal.one_notMem _, by rw [one_mul]; exact q.ge m⟩⟩
  induction c with
  | zero => exact ⟨n, 0, π, e, 0, s, RingHom.ext hc, z, le, by simpa using 𝔭.one_notMem⟩
  | succ c ih =>
  have sp (i) : Ideal.span (.range e) ≤ .span (insert (e i) (.range (e ∘ i.succAbove))) :=
    Ideal.span_mono (Set.range_subset_iff.2 ((Fin.forall_iff_succAbove i).2 ⟨.inl rfl, fun k => .inr ⟨k, rfl⟩⟩))
  obtain ⟨v, hv, mv⟩ := sat_fg le
  choose! a ha using fun i x m => (Ideal.mem_span_insert' ..).1 (sp i (mv x m))
  by_cases! mi : ∃ i b, b * e i ∈ Ideal.span (.range (e ∘ i.succAbove)) ∧ b ∉ 𝔭.comap π
  · obtain ⟨i, b, k, hb⟩ := mi
    exact ih (e ∘ i.succAbove) (fun _ => z _) fun x m => sat_iff.2 ⟨b * v, (pr.comap π).mul_notMem hb hv, by
      convert sub_mem (Ideal.mul_mem_left _ b (ha i x m)) (Ideal.mul_mem_left _ (a i x) k) using 1; ring⟩
  subst hk
  have (i : Fin (c + 1)) : ∃ E : Derivation A (PS n A) (PS n A), φ (π (E (e i))) ≠ 0 ∧ ∀ k ≠ i, φ (π (E (e k))) = 0 := by
    have key {x} (m : x ∈ RingHom.ker π) (b) (k : v * x + b * e i ∈ Ideal.span (.range (e ∘ i.succAbove))) : φ (π (a i x)) = φ (π b) :=
      (RingHom.sub_mem_ker_iff (φ.comp π)).1 (mi i _ (by convert sub_mem (ha i x m) k using 1; ring))
    obtain ⟨u, hu, d, hd, dc, q⟩ := h (fun x => φ (π (a i x))) ⟨fun x m y k => by
      simpa using key (add_mem m k) (a i x + a i y) (by convert add_mem (ha i x m) (ha i y k) using 1; ring), fun x y k => by
      simpa using key (Ideal.mul_mem_left _ x k) (x * a i y) (by convert Ideal.mul_mem_left _ x (ha i y k) using 1; ring), by simp +contextual⟩
    obtain ⟨E, hE : ∀ x, φ (π _) = _⟩ := hd.lift (X_mem (π := φ.comp π) (sφ.comp s)) dc (sφ.comp s)
    refine ⟨E, ?_, fun k ne => ?_⟩ <;> rw [hE, q _ (z _)]
    · rw [key (z i) (-v) (by simp)]; simpa [hu] using hv
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ne
      rw [key (z _) 0 (by rw [zero_mul, add_zero]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))]; simp
  choose E e1 e2 using this
  refine ⟨n, _, π, e, E, s, RingHom.ext hc, z, le, ?_⟩
  rw [RingHom.mem_ker, π.map_det, φ.map_det, Matrix.det_of_upperTriangular (by exact fun i k l => e2 i k l.ne)]
  exact Finset.prod_ne_zero_iff.2 fun i _ => e1 i

end ArtinAllFields.EF.Smo
