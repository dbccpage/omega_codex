import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.TracesOfPowers

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.S
open ProPGrothendieck.IR
open Module LinearMap
open Function (Injective Surjective)
open scoped Classical
section
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {ψ : V →* ℂ_[p]} {c : V → ℂ_[p]} {k : MulAut V} {a : ℂ_[p]}
theorem mem_zc_iff_continuous_cocycle₂ : c ∈ ContinuousTwistedCocycles ψ ↔ Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := ⟨fun m => Submodule.span_induction (fun _ => id) ⟨continuous_zero, by simp⟩
  (fun a b _ _ s t => ⟨s.1.add t.1, fun u v => by simp only [Pi.add_apply, s.2, t.2]; ring⟩) (fun a b _ s => ⟨s.1.const_smul a, fun u v => by simp only [Pi.smul_apply, s.2, smul_eq_mul]; ring⟩) m, fun m => Submodule.subset_span m⟩
def lfF (o : Continuous k) (e : ψ ∘ k = ψ) : End ℂ_[p] (ContinuousTwistedCocycles ψ) := (funLeft ℂ_[p] ℂ_[p] k).restrict fun c m => mem_zc_iff_continuous_cocycle₂.2 ⟨(mem_zc_iff_continuous_cocycle₂.1 m).1.comp o, fun u v => by simp [funLeft_apply, (mem_zc_iff_continuous_cocycle₂.1 m).2, show ψ (k u) = _ from congrFun e u]⟩
omit [TopologicalSpace V] in
theorem funLeft_pow₂ (m : ℕ) : funLeft ℂ_[p] ℂ_[p] ⇑(k ^ m) = funLeft ℂ_[p] ℂ_[p] k ^ m := m.rec rfl fun m i => by rw [pow_succ, pow_succ', ← i]; rfl
theorem ue_iff_nilpotent_mod_bc : HasSingleRootOnClasses ψ k a ↔ ψ ∘ k = ψ ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, ∃ n : ℕ, ((funLeft ℂ_[p] ℂ_[p] k - a • 1) ^ n) c ∈ TwistedCoboundaries ψ := by simp only [End.pow_apply]; rfl
open Polynomial in
theorem hasSingleRootOnClasses_pow (h : HasSingleRootOnClasses ψ k a) (m : ℕ) : HasSingleRootOnClasses ψ ⇑(k ^ m) (a ^ m) := ue_iff_nilpotent_mod_bc.2 ⟨m.rec rfl fun m i => by rw [pow_succ, MulAut.coe_mul, ← Function.comp_assoc, i, h.1], fun c o => ((ue_iff_nilpotent_mod_bc.1 h).2 c o).imp fun n q => by
  obtain ⟨g, e⟩ := sub_dvd_pow_sub_pow (X : ℂ_[p][X]) (C a) m
  replace e := congrArg (fun f => aeval (funLeft ℂ_[p] ℂ_[p] k) (f ^ n)) e
  simp only [mul_comm _ g, mul_pow, map_mul, ← C_pow, map_pow _ (_ - _), map_sub, aeval_X, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one] at e
  rw [funLeft_pow₂, e]
  exact aeval_apply_smul_mem_of_le_comap q _ _ ((Submodule.span_singleton_le_iff_mem ..).2 (Submodule.subset_span (funext fun u => congrArg (· - 1) (congrFun h.1 u))))⟩
theorem exists_pow_mem_bc_of_ue_pow (o : Continuous k) (e : ψ ∘ k = ψ) {m} (h : HasSingleRootOnClasses ψ ⇑(k ^ m) a) (c : ContinuousTwistedCocycles ψ) : ∃ n : ℕ, (((lfF o e ^ m - a • 1) ^ n) c).1 ∈ TwistedCoboundaries ψ := ((ue_iff_nilpotent_mod_bc.1 h).2 _ c.2).imp fun n q => by
  rw [funLeft_pow₂] at q; exact (pow_sub_smul_pow_apply_intertwiner (ι := (ContinuousTwistedCocycles ψ).subtype) (F := lfF o e) (J := funLeft ℂ_[p] ℂ_[p] k) rfl a m n c ▸ q :)
end
theorem norm_zC₃ {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) : ‖zC p a‖ = ‖a‖ := norm_algebraMap' ℂ_[p] a.1
theorem exists_groupRing_functions_on_characters {p n : ℕ} [hp : Fact p.Prime] {A : Type} [CommGroup A] [Fintype A] [Fintype (A →* ℂ_[p]ˣ)] (ex : ∀ a : A, a ^ p ^ n = 1) {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ^ p ^ n = ‖(p : ℂ_[p])‖) : ∃ Λ : Subring ((A →* ℂ_[p]ˣ) → ℂ_[p]),
    IsCompact (SetLike.coe Λ) ∧ (∀ a, (fun φ => (φ a).1) ∈ Λ) ∧ (∀ c, (fun _ => zC p c) ∈ Λ) ∧ ∀ f ∈ Λ, (∀ φ, ‖f φ - f 1‖ ≤ ε) ∧ ‖∑ φ, f φ‖ ≤ ‖(Nat.card A : ℂ_[p])‖ := by
  let _ := (zC p).toAlgebra
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e : _ →* (A →* ℂ_[p]ˣ) → ℂ_[p] := MonoidHom.pi fun φ => (Units.coeHom _).comp φ
  let Λ := Algebra.adjoin ℤ_[p] (Set.range e)
  have Λ1 : Λ.toSubmodule = Submodule.span ℤ_[p] (Set.range e) := (Algebra.adjoin_eq_span ..).trans (congrArg _ (congrArg _ (Submonoid.closure_eq (MonoidHom.mrange e))))
  have Λ2 : IsCompact (SetLike.coe Λ) := by
    have : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
    convert isCompact_range (f := fun (a : _ → ℤ_[p]) φ => ∑ i, zC p (a i) * e i φ) (by fun_prop) using 1
    exact Set.ext fun f => ((SetLike.ext_iff.1 Λ1 f).trans (Submodule.mem_span_range_iff_exists_fun ℤ_[p])).trans (exists_congr fun a => Eq.congr_left (funext fun φ => Finset.sum_apply ..))
  have U := fun {a b : ℂ_[p]} {r} (s : ‖a‖ ≤ r) t => (IsUltrametricDist.norm_add_le_max a b).trans (max_le s t)
  have S := fun (a : ℤ_[p]) {b : ℂ_[p]} {r} (s : ‖b‖ ≤ r) => ((norm_mul (zC p a) b).trans_le (mul_le_of_le_one_left (norm_nonneg _) ((norm_zC₃ a).trans_le a.2))).trans s
  refine ⟨Λ.toSubring, Λ2, fun a => Algebra.subset_adjoin ⟨a, rfl⟩, Λ.algebraMap_mem, fun f m => Submodule.span_induction (p := fun f _ => (∀ φ, ‖f φ - f 1‖ ≤ ε) ∧ ‖∑ φ, f φ‖ ≤ _) (Set.forall_mem_range.2 fun a => ⟨fun φ => by
      have q : e a φ ^ p ^ n = 1 := congrFun ((map_pow e a _).symm.trans (ex a ▸ map_one e)) φ
      have := norm_pow_p_pow_sub_one_sub_le ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 ((norm_pow ..).symm.trans (q ▸ norm_one))).le n
      rw [q, sub_self, zero_sub, norm_neg, norm_pow, ← ε1] at this
      exact le_of_pow_le_pow_left₀ (NeZero.ne _) ε0 this, by
      obtain rfl | o := eq_or_ne a 1
      · simp [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
      obtain ⟨φ, q⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ_[p] o
      exact (congrArg norm (sum_hom_units_eq_zero ((Units.coeHom _).comp (MonoidHom.eval a)) fun z => q (Units.ext congr($z φ)))).trans_le (by simp)⟩) (by simpa using ε0)
    (fun a b _ _ s t => ⟨fun φ => by simpa [add_sub_add_comm] using U (s.1 φ) (t.1 φ), by simpa [Finset.sum_add_distrib] using U s.2 t.2⟩) (fun a b _ s => ⟨fun φ => by simpa [mul_sub] using! S a (s.1 φ), by simpa [Finset.mul_sum] using! S a s.2⟩) (Λ1.le m)⟩
theorem exists_cocycle_eq_sum_generators {p : ℕ} [Fact p.Prime] {V X I : Type} [Group V] [TopologicalSpace V] [Fintype I] {x : I → V} (dn : Dense (Subgroup.closure (Set.range x) : Set V)) {ψ : X → V →* ℂ_[p]} {Λ : Subring (X → ℂ_[p])} (Λ2 : IsCompact (SetLike.coe Λ)) (e : ∀ y, (ψ · y) ∈ Λ) (y) :
    ∃ J : I → Λ, ∀ φ, ∀ c ∈ ContinuousTwistedCocycles (ψ φ), c y = ∑ j, (J j).1 φ * c (x j) := by
  have := isCompact_iff_compactSpace.1 Λ2
  have z : ∀ φ, ∀ c ∈ ContinuousTwistedCocycles (ψ φ), c 1 = 0 := fun φ c m => by simpa using (mem_zc_iff_continuous_cocycle₂.1 m).2 1 1
  refine dn.induction (P := fun y => ∃ J : I → Λ, ∀ φ, ∀ c ∈ ContinuousTwistedCocycles (ψ φ), c y = ∑ j, (J j).1 φ * c (x j)) (fun y m => Subgroup.closure_induction_left ⟨0, by simpa using z⟩ ?_ ?_ m) ?_ y
  rotate_left
  · rintro _ ⟨i, rfl⟩ y _ ⟨J, q⟩
    exact ⟨Pi.single i 1 + (⟨_, e (x i)⟩ : Λ) • J, fun φ c m => by simp [(mem_zc_iff_continuous_cocycle₂.1 m).2, q φ c m, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, Pi.single_apply, apply_ite Subtype.val, ite_apply]⟩
  · rintro _ ⟨i, rfl⟩ y _ ⟨J, q⟩
    refine ⟨(⟨_, e (x i)⁻¹⟩ : Λ) • (J - Pi.single i 1), fun φ c m => ?_⟩
    rw [(mem_zc_iff_continuous_cocycle₂.1 m).2, eq_neg_of_add_eq_zero_left (((mem_zc_iff_continuous_cocycle₂.1 m).2 (x i)⁻¹ (x i)).symm.trans (by simp [z φ c m])), q φ c m, neg_add_eq_sub]
    simp [sub_mul, mul_sub, Finset.mul_sum, mul_assoc, Pi.single_apply, apply_ite Subtype.val, ite_apply]
  convert (isClosedMap_fst_of_compactSpace {z : V × (I → Λ) | ∀ φ, ∀ c ∈ ContinuousTwistedCocycles (ψ φ), c z.1 = ∑ j, (z.2 j).1 φ * c (x j)} (by
    simp only [Set.ofPred_forall]; exact isClosed_iInter fun φ => isClosed_iInter fun c => isClosed_iInter fun m => isClosed_eq ((mem_zc_iff_continuous_cocycle₂.1 m).1.comp continuous_fst) (continuous_finsetSum _ fun j _ =>
      (continuous_pi_iff.1 (Continuous.subtype_val (f := fun z : V × (I → Λ) => z.2 j) (by fun_prop)) φ).mul_const _))) using 1
  exact Set.ext fun y => ⟨fun ⟨J, q⟩ => ⟨(y, J), q, rfl⟩, fun ⟨z, q, e⟩ => ⟨z.2, e ▸ q⟩⟩
theorem single_level_estimate_of_ue {p n r : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) {V A : Type} [Group V] [TopologicalSpace V] [CommGroup A] [Fintype A] [Fintype (A →* ℂ_[p]ˣ)] (ex : ∀ a : A, a ^ p ^ n = 1) {x : Fin (r + 2) → V} (dn : Dense (Subgroup.closure (Set.range x) : Set V))
    {π : V →* A} (cπ : IsLocallyConstant π) (sπ : Surjective π) {k : MulAut V} (ck' : Continuous k) {c : ℤ_[p]ˣ} (u1 : HasSingleRootOnClasses 1 k (zC p c)) : let ψ := fun φ : A →* ℂ_[p]ˣ => ((Units.coeHom _).comp φ).comp π
    (∀ φ, finrank ℂ_[p] (ContinuousTwistedCocycles (ψ φ)) = if ψ φ = 1 then r + 2 else r + 1) → (∀ φ, ψ φ ∘ k = ψ φ) → (∀ φ, ∃ m ≠ 0, ∃ a, HasSingleRootOnClasses (ψ φ) ⇑(k ^ m) a) → ‖(2 * (r + 1) ^ 3 * (r + 2) ^ 2 : ℕ) * (zC p c ^ p ^ (n + (r + 2)) - 1) ^ 6‖ ≤ ‖(Nat.card A : ℂ_[p])‖ := by
  intro ψ rk fx u2
  obtain ⟨ε, ε0, ε1⟩ : ∃ ε ≥ 0, ε ^ p ^ n = ‖(p : ℂ_[p])‖ := ⟨_, by positivity, Real.rpow_inv_natCast_pow (norm_nonneg _) (NeZero.ne _)⟩
  obtain ⟨Λ, Λ2, e, Λ1, Λ3⟩ := exists_groupRing_functions_on_characters ex ε0 ε1
  choose J hJ using exists_cocycle_eq_sum_generators dn (ψ := ψ) Λ2 fun y => e _
  let ev := fun φ => (Pi.evalRingHom _ φ).comp Λ.subtype
  have hv : ∀ (z : Λ) φ, z.1 φ = ev φ z := fun _ _ => rfl
  let ι := fun φ => funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles (ψ φ)).subtype
  have i : ∀ φ, Injective (ι φ) := fun φ a b q => Subtype.ext (funext fun y => (hJ y φ _ a.2).trans ((Finset.sum_congr rfl fun j _ => congrArg _ (congrFun q j)).trans (hJ y φ _ b.2).symm))
  generalize hM : (Matrix.of fun i => J (k (x i))) = M
  have eM : ∀ φ, ((ev φ).mapMatrix M).toLin' ∘ₗ ι φ = ι φ ∘ₗ lfF ck' (fx φ) := fun φ => hM ▸ LinearMap.ext fun c => funext fun j => (hJ _ φ _ c.2).symm
  generalize hC : zC p c = C at u1 ⊢
  have C1 : ‖C‖ = 1 := by rw [← hC, norm_zC₃, PadicInt.norm_units]
  have nl : IsNilpotent (((ev 1).mapMatrix M).toLin' ^ 1 - C • 1) := End.isNilpotent_iff_of_finite.2 fun v => by
    have := Module.Finite.of_injective _ (i 1)
    obtain ⟨v, rfl⟩ := (injective_iff_surjective_of_finrank_eq_finrank ((rk 1).trans ((if_pos rfl).trans (finrank_fin_fun _).symm))).1 (i 1) v
    refine (exists_pow_mem_bc_of_ue_pow ck' (fx 1) (m := 1) (a := C) (by rw [pow_one]; exact u1) v).imp fun N q => ?_
    rw [pow_sub_smul_pow_apply_intertwiner (eM 1)]
    obtain ⟨a, q⟩ := Submodule.mem_span_singleton.1 q
    exact funext fun j => (congrFun q _).symm.trans (by simp [ψ])
  let s := fun j => ((M ^ p ^ (n + (r + 2))) ^ j).trace - 1
  have es : ∀ φ j, ev φ (s j) = (((ev φ).mapMatrix M ^ p ^ (n + (r + 2))) ^ j).trace - 1 := fun φ j => by rw [← map_pow, ← map_pow, map_sub, map_one]; exact congrArg (· - 1) (AddMonoidHom.map_trace (ev φ) _)
  have := (Λ3 _ (r * ((r + 1) ^ 2 * s 3 - 3 * (r + 1) * s 1 * s 2 + 2 * s 1 ^ 3) ^ 2 - (r - 1) ^ 2 * ((r + 1) * s 2 - s 1 ^ 2) ^ 3 : Λ).2).2
  rwa [Finset.sum_eq_single 1 (fun φ _ o => ?_) (by simp), show Subtype.val (p := (· ∈ Λ)) _ 1 = (2 * (r + 1) ^ 3 * (r + 2) ^ 2 : ℕ) * (C ^ p ^ (n + (r + 2)) - 1) ^ 6 from ?_] at this
  · have q : ∀ j ≠ 0, ev 1 (s j) = (r + 2) * (C ^ p ^ (n + (r + 2))) ^ j - 1 := fun j o => by
      rw [es, ← pow_mul, ← Matrix.trace_toLin'_eq, Matrix.toLin'_pow, trace_pow_eq_finrank_mul (mul_ne_zero (NeZero.ne _) o) (a := C ^ _) fun μ m => let ⟨v, a, b⟩ := m.exists_hasEigenvector; let ⟨N, q⟩ := nl
        congrArg (· ^ _) (by simpa [sub_eq_zero] using eq_zero_of_pow_eq_zero ((smul_eq_zero_iff_left b).1 ((pow_sub_smul_pow_apply_eigenvector (a := C) (End.mem_eigenspace_iff.1 a) 1 N).symm.trans congr($q v)))), finrank_fin_fun, pow_mul]; simp
    rw [hv]
    simp only [map_sub, map_mul, map_add, map_pow, map_natCast, map_one, map_ofNat, q, ne_eq, OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true]; push_cast; ring
  have o' : ψ φ ≠ 1 := fun q => o (MonoidHom.ext (sπ.forall.2 fun y => Units.ext congr($q y)))
  obtain ⟨m, m0, a, u⟩ := u2 φ
  obtain ⟨u, l, q⟩ := exists_trace_pow_sub_one_eq p2 ((rk φ).trans (if_neg o')) (i φ) (eM φ) (b := ⟨fun y => ψ φ y - 1, mem_zc_iff_continuous_cocycle₂.2 ⟨(cπ.comp ((Units.coeHom _).comp φ)).continuous.sub continuous_const, fun u v => by rw [map_mul]; ring⟩⟩)
    (fun q => o' (MonoidHom.ext fun y => sub_eq_zero.1 congr($(q).1 y))) (Subtype.ext (funext fun y => congrArg (· - 1) (congrFun (fx φ) y))) m0 (fun c => (exists_pow_mem_bc_of_ue_pow ck' (fx φ) u c).imp fun N q =>
      let ⟨a, q⟩ := Submodule.mem_span_singleton.1 q; Submodule.mem_span_singleton.2 ⟨a, Subtype.ext q⟩) C1 ε0 ε1.le fun i j => by
    have w : ∀ φ, (((M - (⟨_, Λ1 c⟩ : Λ) • 1) ^ (r + 2)) i j).1 φ = (((ev φ).mapMatrix M - C • 1) ^ (r + 2)) i j := fun φ => congrFun₂ ((map_pow (ev φ).mapMatrix _ _).trans (by
      rw [map_sub, ← hC]; congr 2; exact (Matrix.map_smul' _ _ _ (ev φ).map_mul).trans (congrArg _ (Matrix.map_one _ (ev φ).map_zero (ev φ).map_one)))) i j
    have z := aeval_self_charpoly (((ev 1).mapMatrix M).toLin' ^ 1 - C • 1)
    rw [nl.charpoly_eq_X_pow_finrank, Polynomial.aeval_X_pow, finrank_fin_fun, pow_one, show _ - C • 1 = ((ev 1).mapMatrix M - C • 1).toLin' by simp [End.one_eq_id], ← Matrix.toLin'_pow, map_eq_zero_iff _ (LinearEquiv.injective _)] at z
    simpa only [w, z, Matrix.zero_apply, sub_zero] using (Λ3 _ (((M - (⟨_, Λ1 c⟩ : Λ) • 1) ^ (r + 2)) i j).2).1 φ
  rw [hv]
  simp only [map_sub, map_mul, map_add, map_pow, map_natCast, map_one, map_ofNat, es, q, ne_eq, OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true]; ring
theorem single_level_statement_holds : LF := by
  intro p hp V _ _ _ _ h r τ x p2 h13 r0 cτ su dn rk k c ck kτ u1 u2
  have zn := norm_zC₃ (p := p)
  let π := fun n => ((PadicInt.toZModPow (p := p) n).toAddMonoidHom.compLeft (Fin h)).toMultiplicative.comp τ
  have π1 : ∀ n y z, π n y = π n z ↔ ∃ t, τ y = τ t ^ p ^ n * τ z := fun n y z => ⟨fun e => by
    have : ∀ i, (p : ℤ_[p]) ^ n ∣ (τ y).toAdd i - (τ z).toAdd i := fun i => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun e i))
    choose t a using this
    obtain ⟨s, q⟩ := su (.ofAdd t)
    exact ⟨s, Multiplicative.toAdd.injective (funext fun i => by simp [q, ← a])⟩, fun ⟨t, e⟩ => Multiplicative.toAdd.injective (funext fun i => by simp [π, e, show (p : ZMod (p ^ n)) ^ n = 0 from (Nat.cast_pow p n).symm.trans (ZMod.natCast_self _)])⟩
  let ψ := fun n (φ : _ →* ℂ_[p]ˣ) => ((Units.coeHom _).comp φ).comp (π n)
  have ψ1 : ∀ n φ, ψ n φ ∈ DiscFiniteOrderPoints τ := fun n φ => ⟨n, fun y o => (congrArg ((Units.coeHom _).comp φ) (show π n y = 1 from funext fun i => (PadicInt.ker_toZModPow n).ge (Ideal.mem_span_singleton.2 (o i)))).trans (map_one _)⟩
  have : ∀ n, NeZero (Monoid.exponent (Multiplicative (Fin h → ZMod (p ^ n)))) := fun n => ⟨Monoid.exponent_ne_zero_of_finite⟩
  have := fun n => @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero ((CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (Fin h → ZMod (p ^ n))) ℂ_[p]).trans_ne Nat.card_pos.ne'))
  obtain ⟨t, t0, t1, t2⟩ : ∃ t ≠ 0, (∀ y, π 1 ((k ^ t) y) = π 1 y) ∧ ‖zC p c ^ t - 1‖ ≤ ‖(p : ℂ_[p])‖ := by
    choose m m0 a u using fun φ => u2 _ (ψ1 1 φ)
    refine ⟨(p - 1) * ∏ φ, m φ, mul_ne_zero (Nat.sub_ne_zero_of_lt hp.out.one_lt) (Finset.prod_ne_zero_iff.2 fun φ _ => m0 φ), fun y => (CommGroup.forall_apply_eq_apply_iff (M := ℂ_[p]) _).1 fun φ => Units.ext ?_, ?_⟩
    · obtain ⟨s, e⟩ := (Finset.dvd_prod_of_mem m (Finset.mem_univ φ)).mul_left (p - 1)
      rw [e, pow_mul]; exact congrFun (hasSingleRootOnClasses_pow (u φ) s).1 y
    obtain ⟨s, e⟩ : (p : ℤ_[p]) ∣ c ^ ((p - 1) * ∏ φ, m φ) - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, pow_mul, ZMod.pow_card_sub_one_eq_one (c.isUnit.map _).ne_zero]; simp
    rw [← map_pow, ← map_one (zC p), ← map_sub, e, map_mul, map_natCast, norm_mul, zn]; exact mul_le_of_le_one_right (norm_nonneg _) s.2
  have kp : ∀ (j : ℕ) y z, τ y = τ z → τ ((k ^ j) y) = τ ((k ^ j) z) := fun j => j.rec (fun _ _ => id) fun j i y z e => by
    rw [pow_succ]; exact i _ _ (by simpa [mul_inv_eq_one] using kτ (y * z⁻¹) (by simp [e]))
  have t3 : ∀ (j : ℕ) y, π 1 ((k ^ (t * j)) y) = π 1 y := fun j => j.rec (fun _ => rfl) fun j i y => by rw [Nat.mul_succ, pow_add]; exact (i _).trans (t1 y)
  have fx : ∀ n y, π (n + 1) ((k ^ (t * p ^ n)) y) = π (n + 1) y := fun n => n.rec (t3 _) fun n i y => by
    obtain ⟨s, e⟩ := (π1 ..).1 (i y)
    have : ∀ j : ℕ, ∃ w, τ ((k ^ (t * (p ^ n * j))) y) = (τ w ^ p * τ s ^ j) ^ p ^ (n + 1) * τ y := fun j => j.rec ⟨1, by simp⟩ fun j ⟨w, q⟩ => by
      obtain ⟨v, o⟩ := (π1 ..).1 (t3 (p ^ n * j) s)
      refine ⟨w * v, ?_⟩
      rw [Nat.mul_succ, mul_add, pow_add, MulAut.mul_apply, kp _ _ (s ^ p ^ (n + 1) * y) (by simp [e])]
      simp only [map_mul, map_pow, q, o, pow_one, Nat.succ_eq_add_one, pow_succ _ j, mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    obtain ⟨w, q⟩ := this p
    exact (π1 ..).2 ⟨w * s, by rw [pow_succ p n, q, ← mul_pow, ← pow_mul, ← pow_succ', map_mul]⟩
  by_contra co
  have c1 : 0 < ‖zC p c ^ t - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => co (isOfFinOrder_iff_pow_eq_one.2 ⟨t, t0.bot_lt, Units.ext (by
    rwa [← map_pow, ← map_one (zC p), ← sub_eq_zero, ← map_sub, ← norm_eq_zero, zn, norm_eq_zero, sub_eq_zero] at e)⟩))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := ‖((2 * (r + 1) ^ 3 * (r + 2) ^ 2 : ℕ) : ℂ_[p])‖ * (‖(p : ℂ_[p])‖ ^ (r + 3) * ‖zC p c ^ t - 1‖) ^ 6) (mul_pos (norm_pos_iff.2 (NeZero.ne _)) (pow_pos (mul_pos (pow_pos padicComplex_norm_p_pos_lt_one.1 _) c1) _)) (padicComplex_norm_p_pos_lt_one (p := p)).2
  replace fx := fun φ => show ψ (n + 1) φ ∘ ⇑(k ^ (t * p ^ n)) = ψ _ φ from funext fun y => congrArg ((Units.coeHom _).comp φ) (fx n y)
  have cz : Continuous (PadicInt.toZModPow (p := p) (n + 1)) := ((IsLocallyConstant.iff_eventually_eq _).2 fun a => Filter.mem_of_superset (Metric.closedBall_mem_nhds a (zpow_pos (Nat.cast_pos.2 hp.out.pos) _)) fun b o =>
    sub_eq_zero.1 ((map_sub _ b a).symm.trans ((PadicInt.ker_toZModPow _).ge ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 o))))).continuous
  have := single_level_estimate_of_ue p2 (n := n + 1) (π := π (n + 1)) (fun a => Multiplicative.toAdd.injective (funext fun i => by simp [-Nat.cast_pow])) dn ((IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i => cz.comp ((continuous_apply i).comp cτ)))
    ((ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) (n + 1))).comp_left.comp su :) (Nat.rec (motive := fun j => Continuous ⇑(k ^ j)) continuous_id (fun j i => by rw [pow_succ]; exact i.comp ck) _) (c := c ^ (t * p ^ n)) (by rw [Units.val_pow_eq_pow_val, map_pow]; exact hasSingleRootOnClasses_pow u1 _)
    (fun φ => rk _ (ψ1 _ φ)) fx fun φ => (u2 _ (ψ1 _ φ)).imp fun m => .imp_right fun ⟨a, u⟩ => ⟨_, pow_right_comm k .. ▸ hasSingleRootOnClasses_pow u _⟩
  rw [show Nat.card _ = p ^ ((n + 1) * h) by simp [pow_mul], Nat.cast_pow, norm_pow, Units.val_pow_eq_pow_val, map_pow, pow_mul _ t, ← pow_mul _ (p ^ n), ← pow_add, show n + (n + 1 + (r + 2)) = 2 * n + (r + 3) by ring,
    norm_mul, norm_pow, norm_pow_sub_one_eq_lifting_exponent p2 _ _ t2, Nat.cast_pow, norm_pow, pow_add, mul_assoc (_ ^ (2 * n)), mul_pow, mul_left_comm, ← pow_mul] at this
  exact ((mul_lt_mul_of_pos_left hn (pow_pos padicComplex_norm_p_pos_lt_one.1 _)).trans_le this).not_ge ((pow_le_pow_of_le_one padicComplex_norm_p_pos_lt_one.1.le padicComplex_norm_p_pos_lt_one.2.le (by nlinarith)).trans_eq (pow_add ..))
end ProPGrothendieck.MonodromyTensorLemmas.S
