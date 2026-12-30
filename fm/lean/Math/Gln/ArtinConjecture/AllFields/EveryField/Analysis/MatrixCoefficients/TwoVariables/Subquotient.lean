import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.TestVectorLimit
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.ReferenceFunction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open ArtinSoluble.L.Vec (cen)
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]
  [HasQuad K] [Algebra (NormalClosureIntegers K)[X] B] [Algebra (NormalClosureIntegers K)[X] R] (P : Par N) {ρ : GL (Fin N) K → B} {Q : (NormalClosureIntegers K)[X]} {x y : GL (Fin N) K}

variable (e Q x y) in
def Rel : Prop := ∀ f (ω : AffinoidPoint K N), ‖P.coef f ω y - Q.aeval ω.w * P.coef f ω x‖ ≤ (p : ℝ)⁻¹ ^ e

theorem aeval_cyc (m : x ∈ Vec.cpt K N) (k) (w : ℂ_[p]) :
    (Polynomial.C (algebraMap (Z2 p) (NormalClosureIntegers K) (cycPow k x.val.det))).aeval w = Loc.algHom (fun _ => k) x.det :=
  (Polynomial.aeval_C ..).trans ((ClassicalWeights.inc_cycPow m.2 k).trans (ClassicalWeights.algHom_const_eq_norm_zpow k _).symm)

variable (K) in
theorem rel_lev (e) : ∃ c, ∀ x, ∀ u ∈ lev K N c, Rel e P 1 x (x * u) := by
  obtain ⟨c, hc⟩ := Crit.smooth K P.s P.𝒱 Overconvergence.two_lt
  refine ⟨e + c, fun x u hu f ω => ?_⟩
  have o := Circ.ori_mem_lev P.o hu
  have i := iwahori_le_monoid (lev_le o)
  have iff : idOrInverseTranspose P.o (x * u) ∈ iwahoriSubgroup₈ K N ↔ idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N := by rw [map_mul, mul_mem_cancel_right (lev_le o)]
  rw [map_one, one_mul]
  unfold Par.coef Par.cut
  by_cases m : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
  swap; · rw [if_neg m, if_neg (mt iff.1 m)]; simp
  rw [if_pos m, if_pos (iff.2 m), map_mul (idOrInverseTranspose P.o), show ∀ a b c d : ℂ_[p], a * b - c * d = (a - c) * b + c * (b - d) from fun _ _ _ _ => by ring]
  refine Circ.add_le (Circ.mul_le' ((Overconvergence.alg_cong (Overconvergence.mem_cpt m) hu _).2.trans (Circ.qle (by omega))) ((Crit.exists_iff.1 ⟨f, rfl⟩).1 _))
    (Circ.mul_le (Circ.norm_alg (Overconvergence.mem_cpt m) _).le ?_)
  have := Crit.pow_dvd_iff.1 ((hc e _ o (Crit.act _ _ (idOrInverseTranspose P.o x) f)).imp fun _ => sub_eq_of_eq_add') ω
  rwa [Crit.sub_apply, Crit.act_apply Overconvergence.two_lt i, Crit.act_apply Overconvergence.two_lt (iwahori_le_monoid m), Crit.act_apply Overconvergence.two_lt (iwahori_le_monoid m), AffinoidPoint.mul_mul _ (iwahori_le_monoid m) i] at this

theorem rel_cen (e z) : ∃ Q, ∀ x, Rel e P Q x (cen N F z * x) := by
  have i : idOrInverseTranspose P.o (cen N F z) ∈ iwahoriSubgroup₈ K N := Circ.mem_iwahori_of_mem_nearCen F (Circ.ori_mem_nearCen F (h := 0) P.o ⟨z⁻¹, by simp⟩)
  obtain ⟨t, le, ht⟩ : ∃ t : Kˣ, ‖(t : K)‖ ≤ 1 ∧ idOrInverseTranspose P.o (cen N F z) = dg N 0 t := by
    cases P.o
    · exact ⟨z⁻¹.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom, (Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers F _).le, Units.ext (Matrix.diagonal_transpose _)⟩
    · exact ⟨z.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom, (Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers F _).le, Units.ext rfl⟩
  obtain ⟨Q, h⟩ : ∃ Q : (NormalClosureIntegers K)[X], ∀ f, ∃ g, Crit.act P.s P.𝒱 (dg N 0 t) f = Q • f + p ^ e • g :=
    ⟨_, Crit.act_centre Overconvergence.two_lt le (exists_near_pw_prod_embIn Overconvergence.two_lt t e).choose_spec⟩
  refine ⟨.C (algebraMap (Z2 p) (NormalClosureIntegers K) (cycPow P.k (cen N F z).val.det)) * Q, fun x f ω => ?_⟩
  rw [map_mul, aeval_cyc (Overconvergence.mem_cpt i)]
  unfold Par.coef Par.cut
  rw [map_mul (idOrInverseTranspose P.o)]
  by_cases m : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
  swap; · rw [if_neg m, if_neg (mt (mul_mem_cancel_left i).1 m)]; simp
  have := Crit.pow_dvd_iff.1 ((h f).imp fun _ => sub_eq_of_eq_add') (ω.mul (idOrInverseTranspose P.o x))
  rw [← ht, Crit.sub_apply, Crit.act_apply Overconvergence.two_lt (iwahori_le_monoid i), AffinoidPoint.mul_mul _ (iwahori_le_monoid i) (iwahori_le_monoid m), Crit.smul_apply, AffinoidPoint.mul_w] at this
  rwa [if_pos m, if_pos (mul_mem i m), map_mul, map_mul, Units.val_mul, show ∀ a b c d q : ℂ_[p], a * b * c - a * q * (b * d) = a * b * (c - q * d) from fun _ _ _ _ _ => by ring,
    norm_mul, norm_mul, Circ.norm_alg (Overconvergence.mem_cpt m), Circ.norm_alg (Overconvergence.mem_cpt i), one_mul, one_mul]

theorem exists_rel (e) : ∃ Q : (Z2 p)ˣ → (NormalClosureIntegers K)[X], IsLocallyConstant Q ∧ ∀ z x, Rel e P (Q z) x (cen N F z * x) := by
  refine ⟨Classical.epsilon ∘ fun z Q => ∀ x, Rel e P Q x (cen N F z * x), .comp ?_ _, fun z => Classical.epsilon_spec (rel_cen F P e z)⟩
  obtain ⟨c, h⟩ := rel_lev K P e
  have k (a b Q x) (m : cen N F (b / a) ∈ lev K N c) (r : Rel e P Q x (cen N F a * x)) : Rel e P Q x (cen N F b * x) := fun f ω => by
    have := Circ.add_le (h (cen N F a * x) _ m f ω) (r f ω)
    rwa [map_one, one_mul, sub_add_sub_cancel, ← show cen N F (b / a) * (cen N F a * x) = cen N F a * x * cen N F (b / a) from
      Units.ext (Algebra.commutes (Vec.ofUnramifiedQuadraticIntegers F _) _), ← mul_assoc, ← map_mul, div_mul_cancel] at this
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  filter_upwards [((Vec.CoefficientExtension₂.continuous_cen (N := N) F).comp (continuous_div_right' a)).tendsto' a 1 (by simp) (basis_lev.mem c)] with b m
  exact funext fun Q => propext (forall_congr' fun x => ⟨k _ _ _ _ (by rw [← inv_div, map_inv]; exact (lev K N c).inv_mem m), k _ _ _ _ m⟩)

variable {P} (R) in
theorem Rel.hi (h : Rel e P Q x y) : P.hiIn R y - algebraMap _ R Q * P.hiIn R x ∈ maximalIdeal R ^ e := by
  refine Ideal.mem_of_dvd _ ?_ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p R) e)
  simpa [sub_eq_add_neg] using Overconvergence.coef_sum (e := e) (P.isCoef_hi (K := K) (R := R)) .univ ![1, -Q] ![y, x] (by simpa [Rel, sub_eq_add_neg] using h)

variable (R) in
theorem isCen_hi : IsCen F P (P.hiIn R) := by
  have z (x) (n : x ∉ Vec.cpt K N) : P.hiIn R x = 0 := EF.Op.LocalMeasure.eq_of_sub (maximalIdeal R) fun e => by
    simpa using Rel.hi R (show Rel e P 0 x x from fun f ω => by simp [Par.coef, Par.cut, mt (Overconvergence.mem_cpt (o := P.o)) n])
  refine ⟨.of_near (.intro Vec.RationalInterpolation.isCompact_cpt z) fun e x => ?_, Function.support_subset_iff'.2 z, fun z x => EF.Op.LocalMeasure.eq_of_mk (maximalIdeal R) fun e => ?_⟩
  · obtain ⟨c, h⟩ := rel_lev K P e
    rw [← map_mul_left_nhds_one, eventually_map]
    exact mem_of_superset (basis_lev.mem c) fun u m => by simpa using (h x u m).hi R
  · obtain ⟨Q, h⟩ := rel_cen F P e z
    have := (h 1).hi R
    rw [mul_one, Par.hiIn_one, mul_one] at this
    rw [Ideal.Quotient.eq.2 ((h x).hi R), map_mul, map_mul, Ideal.Quotient.eq.2 this]

theorem isCen_ref_wts [Algebra (Z2 p) R] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] R] (h0 : algebraMap (NormalClosureIntegers K)[X] R .X = 0) : IsCen F P (ref R P.twistedWeights) := by
  obtain ⟨𝒱, e⟩ := Loc.Weight.exists_wt (NeZero.pos N) _ P.strictAnti_wts
  obtain ⟨φ, a, k⟩ := ClassicalWeights.exists_hiIn F 𝒱 Overconvergence.two_lt P e h0
  have b := ClassicalWeights.isPrimitiveReferenceFunction_ref F 𝒱
  rw [← e, show ref (K := K) R 𝒱.wt = algebraMap _ R ∘ ref (Z2 p) 𝒱.wt from funext fun x => by
    simp only [Function.comp, ref, apply_ite (algebraMap (Z2 p) R), map_zero, Algebra.algebraMap_self_apply]]
  generalize ref (K := K) (Z2 p) 𝒱.wt = ψ at b
  have m : algebraMap _ R ∘ ψ ∈ Vec.lat K R 𝒱 := Submodule.subset_span ⟨_, b.mem, rfl⟩
  refine ⟨ClassicalWeights.cont_lat m, ClassicalWeights.supp_lat m, fun z x => ?_⟩
  have o := Par.hiIn_one (P := P) (K := K) (R := R)
  simp only [k, Function.comp] at o ⊢
  rw [← congrFun (a.neb z) 1, ClassicalWeights.act₀_apply, mul_one, map_mul] at o
  rw [← congrFun (b.neb z) x, ClassicalWeights.act₀_apply, map_mul, mul_left_comm, ← mul_assoc, o, one_mul]

variable {P}

theorem heckeFunction_one_eq_ite : P.hk ρ 1 x = if idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N then integersToAlgebraHom K B (cycPow P.k x.val.det) * ρ (idOrInverseTranspose P.o x) else 0 :=
  if_congr ⟨fun ⟨_, a, _, b, e⟩ => e ▸ mul_mem (mul_mem a (one_mem _)) b, fun m => ⟨_, m, 1, one_mem _, by rw [mul_one, mul_one]⟩⟩ rfl rfl

theorem heckeFunction_eq_zero_of_not_mem_compact (n : x ∉ Vec.cpt K N) : P.hk ρ 1 x = 0 := heckeFunction_one_eq_ite.trans (if_neg (mt Overconvergence.mem_cpt n))

variable (hρ : P.IsSub ρ)
include hρ

theorem pow_dvd_heckeFunction_sub_smul_of_rel : ∃ c, ∀ e Q x y, Rel (e + c) P Q x y → (p : B) ^ e ∣ P.hk ρ 1 y - Q • P.hk ρ 1 x := hρ.le.imp fun c h e Q x y r => by
  have (x : GL (Fin N) K) : ∃ r : (NormalClosureIntegers K)[X], ∃ y ∈ mon K N, P.hk ρ 1 x = r • ρ y ∧ ∀ f ω, P.coef f ω x = r.aeval ω.w * f (ω.mul y) := by
    simp only [heckeFunction_one_eq_ite, Par.coef, Par.cut]; split_ifs with m
    · exact ⟨.C (algebraMap (Z2 p) (NormalClosureIntegers K) (cycPow P.k x.val.det)), _, iwahori_le_monoid m, (Algebra.smul_def ..).symm, fun _ _ => by rw [aeval_cyc (Overconvergence.mem_cpt m)]⟩
    · exact ⟨0, 1, one_mem _, by simp⟩
  choose a t m u v using this
  have := h (.single (t y) (a y) - .single (t x) (Q * a x)) e (fun z i => by
    rcases Finset.mem_union.1 (Finsupp.support_sub i) with i | i <;> exact ((Finsupp.mem_support_single ..).1 i).1 ▸ m _) fun f ω => by
      rw [Finsupp.sum_sub_index fun _ _ _ => by rw [map_sub, sub_mul]]; simpa [v, mul_assoc, -Finsupp.single_mul] using r f ω
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_smul ..] at this
  simpa [u, mul_smul, -Finsupp.single_mul] using this

theorem pow_dvd_heckeFunction_mul_sub (e : ℕ) : ∃ c, ∀ x, ∀ u ∈ lev K N c, (p : B) ^ e ∣ P.hk ρ 1 (x * u) - P.hk ρ 1 x :=
  (pow_dvd_heckeFunction_sub_smul_of_rel hρ).elim fun c h => (rel_lev K P (e + c)).imp fun _ k x u m => by simpa only [one_smul] using h _ _ _ _ (k x u m)

theorem step_heckeFunction : Step p (P.hk ρ 1) := .of_near (.intro Vec.RationalInterpolation.isCompact_cpt fun _ => heckeFunction_eq_zero_of_not_mem_compact) fun e x => (pow_dvd_heckeFunction_mul_sub hρ e).elim fun c h => by
  rw [← map_mul_left_nhds_one, eventually_map]; exact mem_of_superset (basis_lev.mem c) (h x)

end ArtinAllFields.EF.An.Diag
