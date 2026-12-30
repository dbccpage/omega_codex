import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Centre.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Bernstein.IwahoriDecompositionFactor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical ArtinAllFields.Cx.Lc
namespace ArtinAllFields.EF.An.Places
open CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function Sh Sh.CentralScalarChains
open ArtinSoluble (PComplete)
variable {p N : ℕ} [P : Fact p.Prime] [NeZero N] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [PComplete p R] [PComplete p R']
  (V : Places p K) (X : Side p K) (u : V.ι)

include X in
theorem two_lt : 2 < p := P.out.two_le.lt_of_ne' X.odd

def wp (j : NormalClosureIntegers (V.𝒦 u) →+* R) (w : R) : (Af K)ˣ →* Rˣ :=
  letI := (Polynomial.eval₂RingHom j w).toAlgebra
  .mk' (fun a => IsUnit.unit (a := characterPow (V.s u) R (V.π u a.val)) <| Ideal.isUnit_of_sub_one_mem_jacobson_bot _ <|
    haveI := ‹PComplete p R›.out; IsAdicComplete.le_jacobson_bot (.span {(p : R)}) <| Ideal.mem_span_singleton.2 <| dvd_of_mul_right_dvd (mul_X_dvd_wpow_sub_one (two_lt X) (a.map (V.π u).toMonoidHom)))
    fun a b => Units.ext (by simpa using characterPow_mul (two_lt X) (s := V.s u) (R := R) (a.map (V.π u).toMonoidHom) (b.map (V.π u).toMonoidHom))

section
variable (j : NormalClosureIntegers (V.𝒦 u) →+* R) (w : R) (a : (Af K)ˣ)

theorem val_wp : letI := (Polynomial.eval₂RingHom j w).toAlgebra; V.wp X u j w a = characterPow (V.s u) R (V.π u a.val) := rfl

theorem dvd_wp : p * w ∣ (V.wp X u j w a).1 - 1 := by
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  simpa [RingHom.algebraMap_toAlgebra, val_wp] using mul_X_dvd_wpow_sub_one (two_lt X) (s := V.s u) (R := R) (a.map (V.π u).toMonoidHom)

theorem map_wp (f : R →+* R') : f (V.wp X u j w a) = V.wp X u (f.comp j) (f w) a :=
  letI := (Polynomial.eval₂RingHom j w).toAlgebra
  letI := (Polynomial.eval₂RingHom (f.comp j) (f w)).toAlgebra
  map_evalAtWeight (K := V.𝒦 u) ⟨f, fun Q => Q.hom_eval₂ j f w⟩ (exists_near_pw_prod_embIn (two_lt X) (s := V.s u) (a.map (V.π u).toMonoidHom))

theorem wp_part {T : Set (Pl K)} (m : V.pl u ∈ T) : V.wp X u j w (part T a) = V.wp X u j w a :=
  Units.ext (by rw [val_wp, val_wp, (V.π_eq u (part T a).val a.val).2 (by rw [ev_part, if_pos m])])
end

variable {u} {z : (Af K)ˣ} {x : (V.𝒦 u)ˣ}

theorem val_dg0 : (dg N 0 x).val = .diagonal fun _ => x.val := rfl

theorem inc_dg_eq_sca (a : part {V.pl u} z = z) (e : V.π u z.val = x) : V.inc u (dg N 0 x) = sca N z := by
  rw [← a, ← part_scalar₂, ← inc_loc]
  exact congrArg _ (Units.ext (by rw [val_dg0, ← e]; exact (Matrix.diagonal_map (map_zero _)).symm))

variable [Algebra ℤ_[p] R]

include X in
theorem norm_eps (j : NormalClosureIntegers (V.𝒦 u) →+* R) (a : part {V.pl u} z = z) (l : ‖V.π u z.val‖ ≤ 1) {n : ℕ} (o : FixedFieldPlaces.lg (V.pl u) z = -n) :
    (∀ k : ℤ, j (normUnitPart (V.π u z.val ^ k)) = (eps p .univ R z ^ k).1) ∧ j (∏ σ, integralEmbedding σ (V.π u z.val)) = V.q u ^ n * eps p .univ R z := by
  have c := BlockExistence.isCpl V u
  have one (k : ℤ) : j (normUnitPart (V.π u z.val ^ k)) = (eps p .univ R z ^ k).1 := (BlockExistence.map_normUnitPart j (c.eps_eq' X a k)).trans (by simp only [← map_zpow]; rfl)
  suffices ∏ σ, integralEmbedding σ (V.π u z.val) = V.q u ^ n * normUnitPart (V.π u z.val ^ (1 : ℤ)) from ⟨one, by rw [this, map_mul, one]; simp⟩
  have q : (V.q u : PadicAlgCl p) ≠ 0 := by simpa [BlockExistence.q_eq V X, Ideal.absNorm_eq_zero_iff] using (V.pl u).ne_bot
  ext1
  rw [Subring.coe_mul, coe_normUnitPart, c.eps_eq' X a, zpow_one, c.eps_eq X a, ← BlockExistence.q_eq V X, ← FixedFieldPlaces.lg, o, map_mul, Algebra.norm_eq_prod_embeddings]
  simp [coe_integralEmbedding _ l]
  field_simp

theorem Good.acts {V : Places p K} (X : Side p K) {u : V.ι} {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (h : V.Good M) (θ : (Af K)ˣ →* Rˣ) (Q : R)
    (hc : ∀ (z : (Af K)ˣ) (x : (V.𝒦 u)ˣ) (n : ℕ), part {V.pl u} z = z → V.π u z.val = x → ‖x.val‖ ≤ 1 → FixedFieldPlaces.lg (V.pl u) z = -n →
      (M u).A (dg N 0 x) = (Q ^ n * θ z) • 1) {e : ℕ} {r : V.ι → Fin N → R} {a : Rˣ} {t : R} (ht : t = p ^ (e * N) * V.q u ^ N.choose 2 * Q)
    (hr : ∏ i, r u i = t * a) (z) (at_ : part {V.pl u} z = z) : Acts (V.test M e r) t ↑(a ^ FixedFieldPlaces.lg (V.pl u) z * θ z)⁻¹ (sca N z) := by
  let χ : (Af K)ˣ →* Rˣ := ((zpowersHom _ a).comp (FixedFieldPlaces.valuationLogHom (V.pl u)) * θ)⁻¹
  have eχ (z) : χ z = (a ^ FixedFieldPlaces.lg (V.pl u) z * θ z)⁻¹ := rfl
  clear_value χ
  let H : Subgroup (Af K)ˣ := ⟨⟨⟨{z | Acts (V.test M e r) t (χ z) (sca N z)}, fun a b => by simpa using Acts.mul (scalar_comm₂ _) a b⟩, Acts.strict (by simp)⟩,
    fun a => by simpa using Acts.inv (scalar_comm₂ _) a⟩
  have c := BlockExistence.isCpl V u
  have eq (x y) : ‖V.π u x‖ = ‖V.π u y‖ ↔ ArtinSoluble.Z.K.Ad.val (V.pl u) x = ArtinSoluble.Z.K.Ad.val (V.pl u) y := by simp only [le_antisymm_iff, c.le_iff p]
  obtain ⟨ϖ, ap, ep⟩ : ∃ ϖ : (Af K)ˣ, part {V.pl u} ϖ = ϖ ∧ V.π u ϖ.val = V.ϖ u := by
    obtain ⟨a, b⟩ := V.inc_spec u (dg 1 0 (V.ϖ u))
    exact ⟨(V.inc u (dg 1 0 (V.ϖ u))).det, by rw [← det_part, a], by simpa [val_dg0, -loc_inc] using congrArg (·.val 0 0) b⟩
  have lp : FixedFieldPlaces.lg (V.pl u) ϖ = -1 := by
    rw [FixedFieldPlaces.lg, (eq _ (Cx.unif (V.pl u)).val).1 (by rw [ep, c.norm_unif p (V.unif u).lt]), ← FixedFieldPlaces.lg, FixedFieldPlaces.logValuation_uniformizer, if_pos rfl]
  obtain ⟨n, y, hy, ez⟩ := split ap ((FixedFieldPlaces.sunit_iff _).2 fun v _ => by
    rw [FixedFieldPlaces.logValuation_div, ← ap, FixedFieldPlaces.lg_part_eq_ite, FixedFieldPlaces.logValuation_uniformizer]; by_cases e : v = V.pl u <;> simp [e, lp]) z
  rw [← eχ, ← at_, ez]
  refine H.mul_mem (H.zpow_mem ?_ n) ?_
  · refine acts_kos (A := V.ops M e r) ((θ ϖ)⁻¹.1 • (.ι R (u, 0) + (t * a) • 1)) (by simp [eχ, lp]; ring) (one_ind fun f => ?_)
    rw [map_smul, map_add, map_smul, map_one, FreeAlgebra.lift_ι_apply, h.ops_U, KosBC.one_map]
    change (θ ϖ)⁻¹.1 • ((_ : ℕ) • (V.hecke M u (.U N (V.ϖ u) 0)).hom f - (∏ i ∈ .Ici 0, r u i) • f + (t * a) • f) = t • (V.ind M).ρ (sca N ϖ) f
    rw [h.hecke_centre (Good.ϖ_le u) (hc ϖ _ 1 ap ep (Good.ϖ_le u) lp), V.inc_dg_eq_sca ap ep, show Finset.Ici (0 : Fin N) = .univ by ext; simp, hr, sub_add_cancel,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul]
    refine congrArg (fun c : R => c • (V.ind M).ρ (sca N ϖ) f) ?_
    rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, ht]; simp; ring
  · have ay : part {V.pl u} (part {V.pl u} y) = part {V.pl u} y := by simp [part_part]
    have ly : FixedFieldPlaces.lg (V.pl u) (part {V.pl u} y) = 0 := by simp [FixedFieldPlaces.lg_part_eq_ite, (FixedFieldPlaces.sunit_iff _).1 hy]
    obtain ⟨x, ex, nx⟩ : ∃ x : (V.𝒦 u)ˣ, V.π u (part {V.pl u} y).val = x ∧ ‖x.val‖ = 1 :=
      ⟨y.map (V.π u).toMonoidHom, c.part y, ((eq y.val 1).2 (by simpa using hy _ id)).trans (by simp)⟩
    generalize part {V.pl u} y = y at ay ly ex
    have m : dg N 0 x ∈ iwahoriSubgroup₈ _ N := by
      obtain ⟨b, m, e⟩ := Bern.exists_of_le (x := (dg N 0 x).val) (hk := (iwahoriSubgroup₈ (V.𝒦 u) N).one_mem) (V.unif u) (fun i j => by by_cases e : i = j <;> simp [val_dg0, e]; exact nx.le)
        fun _ => by simpa [val_dg0] using nx
      rwa [← Units.ext e]
    refine acts_kos (A := V.ops M e r) (algebraMap R _ (t * χ y)) (by simp) (one_ind fun f => ?_)
    rw [AlgHom.commutes]
    refine Subtype.ext (funext fun b => ?_)
    change (t * χ y) • f.1 b = t • f.1 ((sca N y)⁻¹ * b)
    rw [← congrFun (h.fixed f _ m) b, ← h.map_update_eq_rt_inc, hc y x 0 ay ex nx.le ly, PiTensorProduct.map_update_smul, V.inc_dg_eq_sca ay ex, ← map_inv, scalar_comm₂,
      update_eq_self u fun v => (1 : Module.End R (M v).M)]
    simp [eχ, ly, smul_smul]

theorem acts_crit (nil : IsNilpotent (p : R)) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (w : R) {e : ℕ} {r : V.ι → Fin N → R} {a : Rˣ}
    {t : R} (ht : t = p ^ (e * N) * V.q u ^ N.choose 2 * V.q u ^ ∑ i, 𝒱.hw i) (hr : ∏ i, r u i = t * a) (at_ : part {V.pl u} z = z) :
    Acts (V.test (V.crit 𝒱 k j w) e r) t ↑(a ^ FixedFieldPlaces.lg (V.pl u) z * (eps p .univ R z ^ (N * k u + (∑ i, 𝒱.hw i : ℕ)) * V.wp X u (j u) w z))⁻¹ (sca N z) := by
  obtain ⟨θ, eθ⟩ : ∃ θ : (Af K)ˣ →* Rˣ, ∀ z, θ z = eps p .univ R z ^ (N * k u + (∑ i, 𝒱.hw i : ℕ) : ℤ) * V.wp X u (j u) w z :=
    ⟨eps (K := K) p .univ R ^ (N * k u + (∑ i, 𝒱.hw i : ℕ) : ℤ) * V.wp X u (j u) w, fun _ => by rw [MonoidHom.mul_apply, MonoidHom.zpow_apply]⟩
  rw [← eθ]
  refine (V.good_crit 𝒱 k j (two_lt X) nil w).acts X (u := u) θ (V.q u ^ ∑ i, 𝒱.hw i) (fun z x n a e l o => ?_) ht hr z at_
  obtain ⟨b, c⟩ := V.norm_eps X (j u) a (by rwa [e]) o
  rw [V.crit_centre 𝒱 k j (two_lt X) nil w u l, ← e, map_mul, map_pow, b, c, ← V.val_wp X, eθ, zpow_add, zpow_natCast]
  refine congrArg (fun c : R => c • (1 : Module.End R (V.crit 𝒱 k j w u).M)) ?_
  push_cast; ring

end ArtinAllFields.EF.An.Places
