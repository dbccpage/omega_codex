import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Extension
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.FreeSmoothCompact
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.Companions₂.OrderRationality
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve Model)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {M : Model 𝔈 K} {𝒯 : Torus K} {t : Bool}
  {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ} {𝒱 : ArtinSoluble.L.Loc.Weight N} {I : Type}

namespace RowCoefficients
open An An.ClassicalWeights ArtinSoluble.L.Loc ArtinSoluble.L.Vec

theorem expand {R G B J : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Ring B] [Fintype J] (j : R →+* B) (S : Submodule R (G → R))
    (sat : ∀ a : R, a ≠ 0 → ∀ f, a • f ∈ S → f ∈ S) (ψ : G → J → R) (mem : ∀ i, (ψ · i) ∈ S) (T : G → B)
    (rel : ∀ (s : Finset G) (d : G → R), (∀ i, ∑ x ∈ s, d x * ψ x i = 0) → ∑ x ∈ s, j (d x) * T x = 0) :
    ∃ (n : ℕ) (f : Fin n → G → R) (v : Fin n → B), (∀ b, f b ∈ S) ∧ ∀ x, T x = ∑ b, j (f b x) * v b := by
  let _ := j.toModule
  obtain ⟨n, F⟩ := (Finsupp.linearCombination R ψ).range.smithNormalForm (Pi.basisFun R J)
  let e (x) : (Finsupp.linearCombination R ψ).range := ⟨ψ x, .single x 1, by simp⟩
  choose d hd using fun b => (F.bN b).2
  refine ⟨n, fun b x => F.bN.repr (e x) b, fun b => Finsupp.linearCombination R T (d b), fun b => sat (F.a b) (fun z => F.bN.ne_zero b (Subtype.ext (by simp [F.snf, z]))) _ ?_, fun x => ?_⟩
  · convert S.sum_mem (t := .univ) fun i _ => S.smul_mem (F.bM.coord (F.f b) fun k => if i = k then 1 else 0) (mem i) using 1
    funext x
    simpa [mul_comm] using (F.repr_apply_embedding_eq_repr_smul (e x) (i := b)).symm.trans ((F.bM.coord (F.f b)).pi_apply_eq_sum_univ (ψ x))
  · have k (d) (z : Finsupp.linearCombination R ψ d = 0) : Finsupp.linearCombination R T d = 0 :=
      rel d.support d fun i => (Finset.sum_apply i d.support fun x => d x • ψ x).symm.trans (congrFun z i)
    specialize k (.single x 1 - ∑ b, F.bN.repr (e x) b • d b)
    simp only [map_sub, map_sum, map_smul, Finsupp.linearCombination_single, one_smul, sub_eq_zero, hd] at k
    exact k ((congrArg Subtype.val (F.bN.sum_repr (e x))).symm.trans (Submodule.coe_sum ..))

theorem separate {k d G : Type} [Field k] [Fintype d] [DecidableEq d] {W : G → Matrix d d k} (top : Submodule.span k (.range W) = ⊤) {A : Matrix d d k} (ne : A ≠ 0) :
    ∃ (J : Type) (_ : Fintype J) (g : J → G), ∀ X, (∀ a b, (A * (W (g a) * X * W (g b))).trace = 0) → X = 0 := by
  obtain ⟨J, g, -, e, li⟩ := exists_linearIndependent' k W
  have z (X : Matrix d d k) (h : ∀ a, (X * W (g a)).trace = 0) : X = 0 := Matrix.ext_iff_trace_mul_right.2 fun Y => by
    simpa using LinearMap.congr_fun (LinearMap.ext_on_range (e.trans top) (f := Matrix.traceLinearMap d k k ∘ₗ .mulLeft k X) (g := 0) h) Y
  refine ⟨J, @Fintype.ofFinite _ li.finite, g, fun X h => Matrix.ext fun a b => by_contra fun n => ne (Matrix.ext fun i j => ?_)⟩
  have : A * Matrix.single j a (1 : k) * X = 0 := LinearMap.congr_fun (LinearMap.ext_on_range (e.trans top) (f := LinearMap.mulLeftRight k (A, X)) (g := 0)
    fun a => z _ fun b => by simpa [mul_assoc] using h a b) _
  exact (mul_eq_zero.1 (by simpa [Matrix.mul_apply, Matrix.single_apply, ite_and] using congrFun₂ this i b)).resolve_right n

variable (M 𝒱) in
def rows : Submodule (Z2 p) (GL (Fin N) K → Z2 p) where
  carrier := {f | f ∈ CoefficientExtension₂.integralCoefficients₂ K 𝒱 ∧ HasNebentypus M 𝒱 1 f}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => mul_zero _⟩
  add_mem' a b := ⟨Submodule.add_mem _ a.1 b.1, fun z x => (mul_add ..).trans (congrArg₂ (· + ·) (a.2 z x) (b.2 z x))⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, fun z x => (mul_left_comm _ c _).trans (congrArg (c * ·) (a.2 z x))⟩

theorem rows_sat (a : Z2 p) (ne : a ≠ 0) (f) (h : a • f ∈ rows M 𝒱) : f ∈ rows M 𝒱 := by
  have k : (fun x => inc (a * f x)) ∈ RationalInterpolation.coefs K 𝒱 := h.1
  simp only [map_mul] at k
  exact ⟨((RationalInterpolation.coefs K 𝒱).smul_mem_iff (x := fun x => inc (f x)) ((map_ne_zero_iff inc inc_inj).2 ne)).1 k, fun z x => mul_left_cancel₀ ne ((mul_left_comm ..).trans (h.2 z x))⟩

theorem rows_move {φ} (r : IsPrimitiveReferenceFunction M 𝒱 φ) (g h : GL (Fin N) K) (s : ∀ x, inc (φ (g * x * h)) ≠ 0 → x ∈ Vec.cpt K N) : (fun x => φ (g * x * h)) ∈ rows M 𝒱 := by
  obtain ⟨-, Φ, cc, e⟩ : ArtinSoluble.L.Vec.IsCoef 𝒱 fun x => inc (φ x) := r.mem
  refine ⟨show ArtinSoluble.L.Vec.IsCoef 𝒱 fun x => inc (φ (g * x * h)) from ⟨s, _, TwoAux.cc_move cc g h, funext fun x => by rw [TwoAux.coef_move, ← e]⟩, fun z x => .trans ?_ (r.hasNeb z _)⟩
  have c : g * Vec.cen N M z = Vec.cen N M z * g := Units.ext (Matrix.scalar_commute _ (Commute.all _) g.1).symm
  simp only [← mul_assoc, c]

variable (P : An.Par N)

def mat (x : GL (Fin N) K) : P.𝒱.End K (NormalClosureIntegers K) := if idOrInverseTranspose P.o x ∈ An.iwahoriSubgroup₈ K N then algebraMap (Z2 p) (NormalClosureIntegers K) (cycPow P.k x.val.det) • rho P.𝒱 (idOrInverseTranspose P.o x) else 0

variable (K) in
def toC : NormalClosureIntegers K →+* ℂ_[p] := (algebraMap (PadicAlgCl p) ℂ_[p]).comp (NormalClosureIntegers K).subtype

variable (M) in
theorem exists_top (e : 𝒱.wt = P.twistedWeights) : ∃ c : ℤ, (∀ x : GL (Fin N) K, (idOrInverseTranspose P.o x).det.1 ^ c = x.det.1 ^ P.k) ∧
    IsPrimitiveReferenceFunction M 𝒱 fun x => if idOrInverseTranspose P.o x ∈ An.iwahoriSubgroup₈ K N then cycPow 1 (hwf (fun i => P.𝒱.hw i + c) (idOrInverseTranspose P.o x).1) else 0 := by
  obtain ⟨g, c, det, h⟩ : ∃ (g : GL (Fin N) K) (c : ℤ), (∀ x : GL (Fin N) K, (idOrInverseTranspose P.o x).det.1 ^ c = x.det.1 ^ P.k) ∧ ∀ x, idOrInverseTranspose P.o x ∈ An.iwahoriSubgroup₈ K N →
      hwf (fun i => 𝒱.wt i + i) (g * x * g)⁻¹.1 = hwf (fun i => P.𝒱.hw i + c) (idOrInverseTranspose P.o x).1 := by
    simp only [e, Par.twistedWeights, sub_add_cancel]
    cases P.o
    · refine ⟨1, -P.k, fun x => ?_, fun x _ => by rw [one_mul, mul_one]; exact (highestWeightFunction_transpose _).symm⟩
      rw [show (idOrInverseTranspose false x).det.1 = x⁻¹.det.1 from Matrix.det_transpose _, map_inv, Units.val_inv_eq_inv_val, inv_zpow', neg_neg]
    · obtain ⟨g, h⟩ := exists_rev N K
      refine ⟨g, P.k, fun _ => rfl, fun x m => .trans ?_ (highestWeightFunction_inv x.mul_inv (fun n => norm_ne_zero_iff.1 ((norm_leadingMinor_of_mem_iwahori m n).trans_ne one_ne_zero)) _)⟩
      simp only [h, cond_true, neg_add']
  refine ⟨c, det, isPrimitiveReferenceFunction_of M 𝒱 P.o g ?_ fun x => ?_⟩
  · rw [map_one, if_pos (An.iwahoriSubgroup₈ K N).one_mem]; exact ClassicalWeights.isUnit_cycPow (norm_highestWeightFunction_of_mem_iwahori (An.iwahoriSubgroup₈ K N).one_mem _) _
  · split_ifs with m
    · rw [inc_cycPow (norm_highestWeightFunction_of_mem_iwahori m _), zpow_one, h x m]
    · exact map_zero _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
variable (M) in
theorem exists_coefs (e : 𝒱.wt = P.twistedWeights) : ∃ (J : Type) (_ : Fintype J) (ψ : GL (Fin N) K → J → Z2 p), (∀ i, (ψ · i) ∈ rows M 𝒱) ∧
    ∀ (s : Finset _) (d : _ → Z2 p), (∀ i, ∑ x ∈ s, d x * ψ x i = 0) → ∑ x ∈ s, algebraMap _ (NormalClosureIntegers K) (d x) • mat P x = 0 := by
  obtain ⟨c, det, r⟩ := exists_top M P e
  obtain ⟨A, hA⟩ := exists_coef_eq_norm_highestWeightFunction (K := K) P.𝒱
  obtain ⟨a, ha⟩ : ∃ a : GL (Fin N) K →* ℂ_[p]ˣ, ∀ y, (a y).1 * NormToPadicComplex (y.det.1 ^ P.𝒱.shift) = NormToPadicComplex (y.det.1 ^ c) :=
    ⟨(Loc.algHom fun _ : Emb p K => c - P.𝒱.shift).toMonoidHom.comp Matrix.GeneralLinearGroup.det, fun y =>
      (congrArg (· * _) (algHom_const_eq_norm_zpow _ y.det)).trans (by rw [← map_mul, ← zpow_add₀ y.det.ne_zero, sub_add_cancel])⟩
  obtain ⟨W, hW⟩ : ∃ W : GL (Fin N) K → P.𝒱.End K ℂ_[p], ∀ y, W y = if y ∈ An.iwahoriSubgroup₈ K N then (a y).1 • TwoAux.V P.𝒱 y else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨φ, r, eφ⟩ : ∃ φ, IsPrimitiveReferenceFunction M 𝒱 φ ∧ ∀ x, inc (φ x) = (A * W (idOrInverseTranspose P.o x)).trace := ⟨_, r, fun x => by
    rw [hW]; split_ifs with m; swap; simp
    specialize hA (idOrInverseTranspose P.o x)⁻¹
    simp only [Vec.coef, inv_inv, ← P.𝒱.highestWeightEq] at hA
    rw [inc_cycPow (norm_highestWeightFunction_of_mem_iwahori m _), zpow_one, Matrix.mul_smul, Matrix.trace_smul, hA, hwf_eq_det_pow_mul_prod_minors, hwf_eq_det_pow_mul_prod_minors, map_mul, map_mul, smul_eq_mul, ← mul_assoc, ← ha]; rfl⟩
  have em (x u v) : toC K (mat P x u v) = W (idOrInverseTranspose P.o x) u v := by
    rw [hW, mat]; split_ifs with m; swap; exact map_zero _
    have k : x ∈ Vec.cpt K N := Circ.orient_orient₂ P.o x ▸ Circ.ori_mem_cptG P.o (Circ.iw_le_cptG m)
    rw [Matrix.smul_apply, Matrix.smul_apply, ClassicalWeights.V_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ha, det, map_mul]
    refine congrArg₂ _ (inc_cycPow k.2 _) ((map_prod (toC K) _ _).trans (Finset.prod_congr rfl fun σ _ => congrFun₂ ((P.𝒱.map_ρ (toC K) _).trans (congrArg _ ?_)) (u σ) (v σ)))
    exact Matrix.ext fun i j => congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (coe_integralEmbedding σ (An.mem_integral_iff_norm_le_one.1 (mon_le (An.iwahori_le_monoid m)) i j))
  have tr (g h : An.iwahoriSubgroup₈ K N) (x) : inc (φ (idOrInverseTranspose P.o g.1 * x * idOrInverseTranspose P.o h.1)) = (A * (W g * W (idOrInverseTranspose P.o x) * W h)).trace := by
    rw [eφ]; congr 2
    simp only [map_mul, Circ.orient_orient₂, hW, g.2, h.2, if_true, mul_mem_cancel_right h.2, mul_mem_cancel_left g.2]
    split_ifs <;> simp only [smul_mul_smul_comm, Units.val_mul, mul_zero, zero_mul]
  obtain ⟨J, _, g, sep⟩ := separate (W := fun g : An.iwahoriSubgroup₈ K N => W g) (A := A) (top_unique <|
    (P.𝒱.span_loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) ((An.iwahoriSubgroup₈ K N).isOpen_of_mem_nhds (mem_of_superset (basis_lev.mem 0) fun x h => lev_le h)) ⟨1, one_mem _⟩).ge.trans <|
      Submodule.span_le.2 <| Set.forall_mem_image.2 fun y m => (Submodule.smul_mem_iff _ (a y).ne_zero).1 (Submodule.subset_span ⟨⟨y, m⟩, (hW y).trans (if_pos m)⟩))
    fun z => (r.unit.map inc).ne_zero (by rw [eφ, z, zero_mul, Matrix.trace_zero])
  refine ⟨J × J, inferInstance, fun x i => φ (idOrInverseTranspose P.o (g i.1).1 * x * idOrInverseTranspose P.o (g i.2).1), fun i => rows_move r _ _ fun x ne => ?_, fun s d z => ?_⟩
  · have m : idOrInverseTranspose P.o x ∈ An.iwahoriSubgroup₈ K N := by_contra fun m => ne (by rw [tr, hW (idOrInverseTranspose P.o x), if_neg m]; simp)
    exact Circ.orient_orient₂ P.o x ▸ Circ.ori_mem_cptG P.o (Circ.iw_le_cptG m)
  have := sep (∑ x ∈ s, inc (d x) • W (idOrInverseTranspose P.o x)) fun a b => by
    simpa only [map_sum, inc.map_mul, map_zero, tr, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using congrArg inc (z (a, b))
  refine Matrix.ext fun u v => (map_eq_zero_iff (toC K) ((algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective)).1 (.trans ?_ (congrFun₂ this u v))
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul, map_mul, em]; rfl

set_option maxHeartbeats 800000 in
theorem sum_mul_hk_eq_zero_of_linear_relation (Q : An.Piece K P.s P.𝒱) (hi : ∀ f, f ∈ Q.hi ↔ ∃ r, f - An.Crit.ofRow P.s P.𝒱 r ∈ Q.lo) (lo : ∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X : Polynomial (An.NormalClosureIntegers K)) • g)
    (s : Finset (GL (Fin N) K)) (d : _ → Z2 p) (z : ∑ x ∈ s, algebraMap _ (NormalClosureIntegers K) (d x) • mat P x = 0) : ∑ x ∈ s, integersToAlgebraHom K (Module.End (Polynomial (NormalClosureIntegers K)) Q.M) (d x) * P.hk Q.ρ 1 x = 0 := by
  have hp : 2 < p := lt_of_lt_of_le (by norm_num) (Fact.out : 7 ≤ p)
  simp only [Crit.X_dvd_iff K P.s P.𝒱 hp] at lo
  obtain ⟨ψ, e⟩ : ∃ ψ : ((Emb p K → P.𝒱.d) → NormalClosureIntegers K) →ₛₗ[Polynomial.C (R := NormalClosureIntegers K)] Q.hi, ∀ r, ψ r = Crit.ofRow P.s P.𝒱 r :=
    ⟨LinearMap.codRestrict _ ⟨⟨Crit.ofRow P.s P.𝒱, fun _ _ => by simp only [Crit.ofRow, Pi.add_apply, Polynomial.C_add, add_smul, Finset.sum_add_distrib]⟩,
      fun _ _ => by simp only [Crit.ofRow, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, mul_smul, Finset.smul_sum]⟩
      fun r => (hi (Crit.ofRow P.s P.𝒱 r)).2 ⟨r, by rw [sub_self]; exact zero_mem _⟩, fun _ => rfl⟩
  obtain ⟨q, su, eq, ρ⟩ : ∃ q : Q.hi →ₗ[Polynomial (NormalClosureIntegers K)] Q.M, Function.Surjective q ∧ (∀ f g, f.1 - g.1 ∈ Q.lo → q f = q g) ∧ ∀ x h f, Q.ρ x (q f) = q ⟨_, Q.act_hi x h _ f.2⟩ :=
    ⟨(Q.lo.comap Q.hi.subtype).mkQ, Submodule.mkQ_surjective _, fun _ _ => (Submodule.Quotient.eq (Q.lo.comap Q.hi.subtype)).2, fun x h f => by rw [show Q.ρ x = _ from dif_pos h]; rfl⟩
  have j (a r) : integersToAlgebraHom K (Module.End (Polynomial (NormalClosureIntegers K)) Q.M) a (q (ψ r)) = q (ψ (algebraMap _ (NormalClosureIntegers K) a • r)) := by rw [ψ.map_smulₛₗ, q.map_smul]; rfl
  have k (x r) : P.hk Q.ρ 1 x (q (ψ r)) = q (ψ (Matrix.vecMul r (mat P x))) := by
    rw [mat]; split_ifs with m
    · rw [Par.hk, if_pos ⟨_, m, 1, one_mem _, by simp⟩, Matrix.vecMul_smul, ← j, Module.End.mul_apply, ρ _ (An.iwahori_le_monoid m)]
      exact congrArg _ (eq _ _ ((lo _).2 fun ω z => by simp only [e, Crit.sub_apply, Crit.act_ofRow hp (An.iwahori_le_monoid m) r z, sub_self]))
    · rw [Par.hk, if_neg fun ⟨g, a, h, b, e⟩ => m (by rw [e, mul_one]; exact mul_mem a b), Matrix.vecMul_zero, ψ.map_zero, q.map_zero]; rfl
  refine LinearMap.ext (su.forall.2 fun f => ?_)
  obtain ⟨r, h⟩ := (hi f).1 f.2
  rw [eq f (ψ r) (by rwa [e]), LinearMap.sum_apply]
  simp only [Module.End.mul_apply, k, j, ← Matrix.vecMul_smul]
  rw [← map_sum, ← map_sum, ← Matrix.vecMul_sum, z, Matrix.vecMul_zero, ψ.map_zero, q.map_zero]; rfl
end RowCoefficients

theorem exists_rows (P : An.Par N) (Q : An.Piece K P.s P.𝒱) (hi : ∀ f, f ∈ Q.hi ↔ ∃ r, f - An.Crit.ofRow P.s P.𝒱 r ∈ Q.lo)
    (lo : ∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X : Polynomial (An.NormalClosureIntegers K)) • g) : ∃ (𝒱 : ArtinSoluble.L.Loc.Weight N) (n : ℕ) (f : Fin n → GL (Fin N) K → Z2 p) (v : Fin n → _),
      (∀ m, (∀ σ ∈ cmType K P.s, P.big ≤ m σ) → ∀ b, IsRow M P.s m 𝒱 (f b)) ∧ ∀ x, P.hk Q.ρ 1 x = ∑ b, An.integersToAlgebraHom K _ (f b x) * v b := by
  obtain ⟨𝒱, w⟩ := ArtinSoluble.L.Loc.Weight.exists_of_wt (NeZero.pos N) P.strictAnti_wts
  have le : 1 - 𝒱.low ≤ P.big := by obtain ⟨i, e⟩ := 𝒱.isLeast.1; linarith [P.one_le_wts_add_big i, congrFun w i]
  obtain ⟨J, _, ψ, mem, rel⟩ := RowCoefficients.exists_coefs M P w
  obtain ⟨n, f, v, h, e⟩ := RowCoefficients.expand (An.integersToAlgebraHom K _) _ RowCoefficients.rows_sat ψ mem (P.hk Q.ρ 1) fun s d z => RowCoefficients.sum_mul_hk_eq_zero_of_linear_relation P Q hi lo s d (rel s d z)
  exact ⟨𝒱, n, f, v, fun m k b => ⟨(ArtinSoluble.L.Vec.CoefficientExtension₂.gen (Z2 p) ⟨_, (h b).1⟩).2, (h b).2, fun σ s => le.trans (k σ s)⟩, e⟩

end ArtinAllFields.EF.Companions₂.OrderRationality
