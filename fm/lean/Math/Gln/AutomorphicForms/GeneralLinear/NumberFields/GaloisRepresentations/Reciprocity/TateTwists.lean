import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Defs

open NumberField Filter RamanujanSelberg Matrix Polynomial
noncomputable section
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)

namespace Tate

theorem charpoly_smul {k : Type} [Field k] [CharZero k] {d : ℕ} (A : Matrix (Fin d) (Fin d) k) {c : k} (hc : c ≠ 0) :
    (c • A).charpoly = A.charpoly.scaleRoots c := by
  refine Polynomial.funext fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, y = c * x := ⟨c⁻¹ * y, by field_simp⟩
  rw [scaleRoots_eval_mul, Matrix.eval_charpoly, Matrix.eval_charpoly, charpoly_natDegree_eq_dim, ← det_smul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, mul_sub]

theorem pol_scale (s : Multiset ℂ) (c : ℂ) : (pol s).scaleRoots c = pol (s.map (c * ·)) := by
  unfold pol
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_scaleRoots_of_noZeroDivisors, ih, X_sub_C_scaleRoots, mul_comm a c]

theorem pol_monic (s : Multiset ℂ) : (pol s).Monic := monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem root_eq {R : Type} [CommRing R] [IsDomain R] (P : Ideal R) (hP : P.IsPrime) {n : ℕ} (hn : (n : R) ∉ P) {x y : R} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (h : x - y ∈ P) : x = y := by
  by_contra hne
  have h0 := Commute.geom_sum₂_mul (Commute.all x y) n
  rw [hx, hy, sub_self, mul_eq_zero] at h0
  have h1 := congrArg (Ideal.Quotient.mk P) (h0.resolve_right (sub_ne_zero.2 hne))
  simp only [map_sum, map_mul, map_pow, map_zero, (Ideal.Quotient.eq).2 h] at h1
  rw [geom_sum₂_self, ← map_pow, ← map_natCast (Ideal.Quotient.mk P), ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h2 := (hP.mem_or_mem h1).resolve_left hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have h3 := P.mul_mem_right y h2
  rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hy] at h3
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h3)

section
variable {G k : Type} [Group G] [Field k] {d : ℕ}
def twist (c : G →* kˣ) (m : ℤ) (r : G →* GL (Fin d) k) : G →* GL (Fin d) k where
  toFun g := Units.map (algebraMap k (Matrix (Fin d) (Fin d) k)).toMonoidHom (c g ^ m) * r g
  map_one' := by simp
  map_mul' g h := by
    refine Units.ext ?_
    rw [map_mul c, mul_zpow]
    generalize c g ^ m = x
    generalize c h ^ m = y
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]

theorem twist_val (c : G →* kˣ) (m : ℤ) (r : G →* GL (Fin d) k) (g : G) : (twist c m r g).val = (c g).val ^ m • (r g).val := by
  rw [← Units.val_zpow_eq_zpow_val, Algebra.smul_def]
  rfl

theorem stable_iff {r r' : G → GL (Fin d) k} {c : G → k} (hc : ∀ g, c g ≠ 0) (h : ∀ g, (r' g).val = c g • (r g).val) (V) : Stable r' V ↔ Stable r V := by
  simp only [Stable, h, smul_mulVec, V.smul_mem_iff (hc _)]
end

variable (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]

def cyc : GaloisGroup K →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure K) ℓ).comp (MulSemiringAction.toRingAut (GaloisGroup K) (AlgebraicClosure K))

theorem cyc_eq (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (N : ℕ) (σ : GaloisGroup K) (h𝔓 : 𝔓.IsPrime) (hℓ : (ℓ : 𝓞 (AlgebraicClosure K)) ∉ 𝔓)
    (h : ∀ x, σ • x - x ^ N ∈ 𝔓) : (cyc K ℓ σ).val = N := by
  have hp : ℓ.Prime := Fact.out
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (ℓ ^ n)
  have hs := cyclotomicCharacter.spec ℓ (n := n) (MulSemiringAction.toRingAut (GaloisGroup K) (AlgebraicClosure K) σ) ζ hζ.pow_eq_one
  let z : 𝓞 (AlgebraicClosure K) := ⟨ζ, hζ.isIntegral (pow_pos hp.pos n)⟩
  have hz : z ^ ℓ ^ n = 1 := Subtype.ext hζ.pow_eq_one
  have h1 : σ • z = z ^ N := root_eq 𝔓 h𝔓 (n := ℓ ^ n) (fun hh => hℓ (h𝔓.mem_of_pow_mem n (by simpa using hh)))
    (by rw [← smul_pow', hz, smul_one]) (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) (h z)
  have h2 : σ • ζ = ζ ^ N := congrArg Subtype.val h1
  have h3 : ζ ^ (PadicInt.toZModPow n (cyc K ℓ σ).val).val = ζ ^ N := hs.symm.trans h2
  rw [(hζ.isOfFinOrder (pow_ne_zero n hp.ne_zero)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h3
  rw [h3, map_natCast]

variable (k : Type) [Field k] [Algebra ℚ_[ℓ] k]
def chi : GaloisGroup K →* kˣ := (Units.map ((algebraMap ℚ_[ℓ] k).comp PadicInt.Coe.ringHom).toMonoidHom).comp (cyc K ℓ)

theorem chi_val (σ) : (chi K ℓ k σ).val = algebraMap ℚ_[ℓ] k (chi K ℓ ℚ_[ℓ] σ).val := rfl

theorem chi_eq (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (N : ℕ) (σ : GaloisGroup K) (h𝔓 : 𝔓.IsPrime) (hℓ : (ℓ : 𝓞 (AlgebraicClosure K)) ∉ 𝔓)
    (h : ∀ x, σ • x - x ^ N ∈ 𝔓) : (chi K ℓ k σ).val = N := by
  show ((algebraMap ℚ_[ℓ] k).comp PadicInt.Coe.ringHom) (cyc K ℓ σ).val = N
  rw [cyc_eq K ℓ 𝔓 N σ h𝔓 hℓ h, map_natCast]

theorem away : ∀ᶠ v : Pl K in cofinite, (ℓ : 𝓞 K) ∉ v.asIdeal := by
  have hp : ℓ.Prime := Fact.out
  have := Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 K)}) (by simpa using hp.ne_zero)
  refine this.subset fun v hv => ?_
  simpa [Ideal.dvd_span_singleton] using hv

variable {K ℓ}
theorem notMem {v : Pl K} (hv : (ℓ : 𝓞 K) ∉ v.asIdeal) {𝔓 : Ideal (𝓞 (AlgebraicClosure K))} (h : 𝔓.LiesOver v.asIdeal) :
    (ℓ : 𝓞 (AlgebraicClosure K)) ∉ 𝔓 := fun hh => hv (by rw [h.over, Ideal.mem_comap, map_natCast]; exact hh)

variable {k} [TopologicalSpace k] [IsTopologicalRing k] [ContinuousSMul ℚ_[ℓ] k] [CharZero k] {d : ℕ}
variable (ℓ) in
def tw (m : ℤ) (r : Rep K k d) : Rep K k d where
  toMonoidHom := twist (chi K ℓ k) m r.toMonoidHom
  continuous_toFun := by
    have h1 : Continuous (chi K ℓ k) :=
      (Units.continuous_map (f := ((algebraMap ℚ_[ℓ] k).comp PadicInt.Coe.ringHom).toMonoidHom)
        ((continuous_algebraMap ℚ_[ℓ] k).comp continuous_subtype_val)).comp (cyclotomicCharacter.continuous ℓ K (AlgebraicClosure K))
    exact ((Units.continuous_map (f := (algebraMap k (Matrix (Fin d) (Fin d) k)).toMonoidHom) (continuous_algebraMap k _)).comp (h1.zpow m)).mul r.continuous

theorem tw_val (m : ℤ) (r : Rep K k d) (σ) : (tw ℓ m r σ).val = (chi K ℓ k σ).val ^ m • (r σ).val := twist_val _ m r.toMonoidHom σ

theorem norm_ne (v : Pl K) : v.asIdeal.absNorm ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot

theorem hasPolynomial (m : ℤ) (r : Rep K k d) {v : Pl K} (hv : (ℓ : 𝓞 K) ∉ v.asIdeal) {P} (h : HasPolynomial r v P) :
    HasPolynomial (tw ℓ m r) v (P.scaleRoots ((v.asIdeal.absNorm : k) ^ m)) := by
  intro 𝔓 h1 h2 σ
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · ext1
    rw [tw_val, chi_eq K ℓ k 𝔓 1 σ h1 (notMem hv h2) (by simpa using h3), (h 𝔓 h1 h2 σ).1 h3]
    simp
  · rw [tw_val, chi_eq K ℓ k 𝔓 _ σ h1 (notMem hv h2) h3, charpoly_smul _ (zpow_ne_zero m (Nat.cast_ne_zero.2 (norm_ne v))), (h 𝔓 h1 h2 σ).2 h3]

theorem unramified (m : ℤ) (r : Rep K k d) (h : Unramified r) : Unramified (tw ℓ m r) :=
  (h.and (away K ℓ)).mono fun _ ⟨⟨_, hP⟩, hv⟩ => ⟨_, hasPolynomial m r hv hP⟩

theorem integralTraces {m m' e : ℕ} {n : ℤ} (he : m' + n = m + e) (V : Rep K ℚ_[ℓ] d) (h : IntegralTraces m V) : IntegralTraces m' (tw ℓ n V) := by
  obtain ⟨h1, b, h2⟩ := h
  refine ⟨unramified n V h1, b + e, (h2.and (away K ℓ)).mono fun v ⟨hv, hℓ⟩ σ hσ => ?_⟩
  obtain ⟨a, ha, hb⟩ := hv σ hσ
  obtain ⟨𝔓, p1, p2, p3⟩ := hσ
  have hN : (v.asIdeal.absNorm : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (norm_ne v)
  refine ⟨a * v.asIdeal.absNorm ^ e, ?_, ?_⟩
  · rw [tw_val, chi_eq K ℓ _ 𝔓 _ σ p1 (notMem hℓ p2) p3, trace_smul, smul_eq_mul, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hN, he, zpow_add₀ hN]
    push_cast
    rw [← ha, zpow_natCast, zpow_natCast]
    ring
  · rw [abs_mul, pow_add, abs_of_nonneg (a := (v.asIdeal.absNorm : ℤ) ^ e) (by positivity)]
    gcongr

theorem occurs {n : ℕ} (m : ℤ) (r : Rep K (PadicAlgCl ℓ) d) (V : Rep K ℚ_[ℓ] n) (h : Occurs r V) : Occurs (tw ℓ m r) (tw ℓ m V) := by
  obtain ⟨d', r', h⟩ := h
  refine ⟨d', twist (chi K ℓ _) m r', fun σ => ?_⟩
  rw [tw_val, tw_val, twist_val, trace_smul, trace_smul, trace_smul, ← smul_add, ← h, chi_val K ℓ (PadicAlgCl ℓ), smul_eq_mul, smul_eq_mul, map_mul, map_zpow₀]

theorem hasPol (m : ℤ) (r : Rep K (PadicAlgCl ℓ) d) (j : PadicAlgCl ℓ ≃+* ℂ) (v : Pl K) (s : Multiset ℂ) (hv : (ℓ : 𝓞 K) ∉ v.asIdeal)
    (h : HasPolynomial r v ((pol s).map (j.symm : ℂ →+* PadicAlgCl ℓ))) :
    HasPolynomial (tw ℓ m r) v ((pol (s.map ((q v : ℂ) ^ m * ·))).map (j.symm : ℂ →+* PadicAlgCl ℓ)) := by
  rw [← pol_scale, map_scaleRoots _ _ _ (by simp [(pol_monic s).leadingCoeff])]
  simpa [q] using hasPolynomial m r hv h

end Tate

open Tate in
theorem s_tate (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : St_tate K ℓ := by
  refine ⟨chi K ℓ _, fun _ m r => tw ℓ m r, chi_eq K ℓ _, fun d r => ⟨?_, fun m => ?_⟩⟩
  · rintro ⟨h, m, n, V, h1, h2⟩
    exact ⟨m, unramified _ r h, n, tw ℓ m V, integralTraces (e := 0) (by simp) V h1, occurs _ r V h2⟩
  have hs := stable_iff (fun σ => zpow_ne_zero m (chi K ℓ (PadicAlgCl ℓ) σ).ne_zero) (tw_val (ℓ := ℓ) m r)
  refine ⟨tw_val m r, ?_, ?_, ?_, ?_, fun j => ⟨fun β h => ?_, hasPol m r j⟩⟩
  · refine DFunLike.ext _ _ fun σ => Units.ext ?_
    rw [tw_val, tw_val, smul_smul, ← zpow_add₀ (Units.ne_zero _), neg_add_cancel, zpow_zero, one_smul]
  · exact fun h => ⟨h.1, fun V hV => h.2 V ((hs V).1 hV)⟩
  · intro h V hV
    obtain ⟨W, hW, hc⟩ := h V ((hs V).1 hV)
    exact ⟨W, (hs W).2 hW, hc⟩
  · rintro ⟨h, m', n, V, h1, h2⟩
    exact ⟨unramified _ r h, m' + (-m).toNat, n, tw ℓ m V, integralTraces (e := m.toNat) (by push_cast; omega) V h1, occurs _ r V h2⟩
  · exact (h.and (away K ℓ)).mono fun v hv => hasPol m r j v _ hv.2 hv.1

end GeneralLinearForms.Reciprocity
