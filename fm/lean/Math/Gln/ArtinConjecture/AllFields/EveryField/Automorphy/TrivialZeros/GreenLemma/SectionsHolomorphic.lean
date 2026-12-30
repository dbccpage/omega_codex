import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Cancellation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Domain
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionFarTwists
noncomputable section
open scoped Classical Matrix PowerSeries BoundedContinuousFunction
namespace ArtinAllFields.EF.Companions₂.HyperplaneSections
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Blk (weilToGalois recip)
open An (HolOn)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : L.Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ I R : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ} [Fintype I] [NormedCommRing R] [NormedAlgebra C R] [CompleteSpace R] [IsUltrametricDist R]
variable {ν σ Γ Λ' : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] [CommRing Λ'] [IsCNL Λ'] [PComplete p Λ'] {e : Λ →+* R}
local instance qp : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
local instance cnl : IsCNL (Iwasawa Λ 𝒯.G) := {}
variable (C) in
abbrev nontriv : NontriviallyNormedField C := { non_trivial := (NormedField.exists_one_lt_norm ℂ_[p]).elim fun x h => ⟨algebraMap _ _ x, by simpa⟩ }

theorem exists_hol [TopologicalSpace Γ] [CompactSpace Γ] (pt : IsPoint e) {w : Γ → ν → Iwasawa Λ 𝒯.G} (h : IsCont (Iwasawa Λ 𝒯.G) w) :
    ∃ z : Chars 𝒯.G C → Γ →ᵇ (ν → R), Chars.Hol z ∧ ∀ χ g, z χ g = pt.evHom χ ∘ w g := by
  refine ⟨fun χ => .mkOfCompact ⟨fun g => pt.evHom χ ∘ w g, continuous_pi fun i => CohomologyPosition.GeneratorProjection.cont (pt.isPoint_evHom χ) h (.proj i)⟩,
    Chars.hol_iff.2 fun r r0 r1 ε e0 => ?_, fun _ _ => rfl⟩
  choose P hP using fun a : ν → Iwasawa Λ 𝒯.G => Chars.hol_iff.1 (Chars.Hol.pi (f := fun (χ : Chars 𝒯.G C) i => ev e (a i) χ) fun i => pt.hol_ev (a i)) r r0 r1 ε e0
  obtain ⟨M, s, s0, s1, H⟩ := pt.exists_forall
  obtain ⟨k, le⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left s0) (max_lt s1 r1)).const_mul M).eventually_le_const (u := ε) (by simpa)).exists
  obtain ⟨v, lc, near⟩ : ∃ v : Γ → ν → Iwasawa Λ 𝒯.G, IsLocallyConstant v ∧ ∀ g i, w g i - v g i ∈ maximalIdeal _ ^ k := by
    obtain ⟨s, hs⟩ := (Ideal.Quotient.mk_surjective (I := maximalIdeal (Iwasawa Λ 𝒯.G) ^ k)).hasRightInverse
    exact ⟨fun g i => s (Ideal.Quotient.mk _ (w g i)), (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
      (eventually_all.2 fun i => isCont_self_iff.1 (h.apply i) k g).mono fun _ h => funext fun i => congrArg s (Ideal.Quotient.eq.2 (h i)),
      fun g i => Ideal.Quotient.eq.1 (hs _).symm⟩
  obtain ⟨T, sub⟩ : ∃ T, ∀ g, (P (v g)).support ⊆ T := (lc.comp fun a => (P a).support).range_finite.bddAbove.imp fun _ h g => h ⟨g, rfl⟩
  refine ⟨.onFinset T (fun x => .mkOfCompact ⟨fun g => P (v g) x, (lc.comp (P · x)).continuous⟩) fun x => not_imp_comm.1 fun n =>
    BoundedContinuousFunction.ext fun g => Finsupp.notMem_support_iff.1 fun m => n (sub g m), fun χ m => (BoundedContinuousFunction.norm_le e0.le).2 fun g => ?_⟩
  specialize hP (v g) χ m
  rw [Chars.poly, Finsupp.sum_of_support_subset _ (sub g) _ (by simp), ← dist_eq_norm] at hP
  rw [Chars.poly, Finsupp.onFinset_sum _ (by simp), BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.sum_apply, ← dist_eq_norm]
  refine (dist_triangle_max _ _ _).trans (max_le ((dist_pi_le_iff e0.le).2 fun i => ?_) hP)
  show dist (pt.evHom χ (w g i)) (pt.evHom χ (v g i)) ≤ _
  rw [dist_eq_norm, ← map_sub]
  rw [Iwasawa.maximalIdeal_eq (p := p)] at near
  exact (norm_ev_of_mem (le_max_of_le_left s0) (H _ (le_max_left s r)) (Chars.ball_mono (le_max_right s r) m) k _ (near g i)).trans le

variable (e) in
def Has (x : 𝒯.E.𝔸 Λ) (f : Chars 𝒯.G C → R) : Prop := x.IsOver ∧ ∀ᶠ χ in 𝒯.E.near C, 𝒯.E.val e x χ = f χ

section
variable (pt : IsPoint e) {x y : 𝒯.E.𝔸 Λ} {f g : Chars 𝒯.G C → R}
include pt
theorem has_alg (a : Iwasawa Λ 𝒯.G) : Has e (algebraMap _ _ a) fun χ : Chars 𝒯.G C => pt.evHom χ a :=
  ⟨Bdry.isOver_algebraMap a, (𝒯.E.val_algebraMap pt).mono fun _ h => h a⟩
theorem Has.mul (a : Has e x f) (b : Has e y g) : Has e (x * y) fun χ => f χ * g χ :=
  ⟨a.1.mul b.1, by filter_upwards [a.2, b.2, 𝒯.E.val_mul pt a.1 b.1] with χ a b c; rw [c, a, b]⟩
theorem Has.add (a : Has e x f) (b : Has e y g) : Has e (x + y) fun χ => f χ + g χ :=
  ⟨a.1.add b.1, by filter_upwards [a.2, b.2, 𝒯.E.val_add pt a.1 b.1] with χ a b c; rw [c, a, b]⟩
theorem has_sum {x : Γ → _} {f : Γ → Chars 𝒯.G C → R} (s) (h : ∀ i, Has e (x i) (f i)) : Has e (∑ i ∈ s, x i) (∑ i ∈ s, f i ·) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [map_zero, Finset.sum_empty] using has_alg (𝒯 := 𝒯) (C := C) pt 0
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add pt k
theorem has_prod {x : Γ → _} {f : Γ → Chars 𝒯.G C → R} (s) (h : ∀ i, Has e (x i) (f i)) : Has e (∏ i ∈ s, x i) (∏ i ∈ s, f i ·) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [map_one, Finset.prod_empty] using has_alg (𝒯 := 𝒯) (C := C) pt 1
  | cons i s _ k => simpa only [Finset.prod_cons] using (h i).mul pt k
theorem has_spec (φ : Λ' →+* Λ) [IsLocalHom φ] {x : 𝒯.E.𝔸 Λ'} (o : x.IsOver) : Has (C := C) e (𝒯.E.spec φ x) (𝒯.E.val (e.comp φ) x) :=
  ⟨Edge.isOver_map φ 𝒯.E.isHom_id o, 𝒯.E.val_spec pt φ o⟩
end

variable [NormOneClass R]
theorem val_comp {ι : Λ →+* C} (h : IsPoint ι) (x : 𝒯.E.𝔸 Λ) (χ : Chars 𝒯.G C) : 𝒯.E.val ((algebraMap C R).comp ι) x χ = algebraMap _ R (𝒯.E.val ι x χ) := by
  unfold Edge.val Bdry.val
  split_ifs
  · rw [(algebraMap_isometry C R).isClosedEmbedding.map_tsum]
    refine tsum_congr fun k => ?_
    rw [smul_eq_mul, map_mul, Algebra.smul_def]
    exact congrArg _ (h.map_ev (Algebra.ofId C R) (continuous_algebraMap _ _) _ χ).symm
  · simp

variable (𝔈) (γ : Path 𝒯 t C m) (first : Prop) {Q : Type} [CommRing Q]
structure Frac (ι : Λ →+* C) (q : 𝒯.E.𝔸 Λ →+* Q) (x : Q) where
  (e e' : 𝒯.E.𝔸 Λ)
  (f f' : 𝒯.hol t C m C)
  isOverBoth : e.IsOver ∧ e'.IsOver
  ne : e' ≠ 0
  eq : x * q e' = q e
  jet : γ.jetHom C f' ≠ 0
  dvd : γ.jetHom C f' ∣ γ.jetHom C f
  low : first ∨ f'.1 γ.χ ≠ 0
  far : ∀ᶠ y in 𝒯.far 𝔈 t C m, f.1 y.2 * 𝒯.E.val ι e' y.2 = f'.1 y.2 * 𝒯.E.val ι e y.2

def PosGood (res : R →ₐ[C] C) (U : K.fixingSubgroup → Matrix ν ν R) : Prop :=
  ∃ (d r o : ℕ) (β : Module.Basis (Fin d) C R) (V : MatRep K.fixingSubgroup (ν × Fin d) C) (z : Fin r → Chars 𝒯.G C → K.fixingSubgroup →ᵇ (ν × Fin d → C))
    (f : cmType K t × ν → Fin r → Chars 𝒯.G C → C), (∀ g a a', V g a a' = Algebra.leftMulMatrix β (U g a.1 a'.1) a.2 a'.2) ∧ (first ∨ o = 0) ∧
    (∀ l, HolOn .univ (z l) ∧ ∀ χ, ⇑(z l χ) ∈ Blk.cocycles fun g => (χ (𝒯.π g) : C) • V g) ∧ (∀ j l, HolOn (𝒯.hyp t C m) (f j l) ∧ .X ^ o ∣ γ.jet (f j l)) ∧
    (∀ᶠ y in 𝒯.far 𝔈 t C m, ∀ j, InPos t V y.2 ⇑(∑ l, f j l y.2 • z l y.2)) ∧
    ∀ (a : _ → C) (y : ν → C), (∀ g x, ∑ j, ∑ l, ∑ s, a j * (γ.jet (f j l)).coeff o * res (β s) * z l γ.χ g (x, s) = ((γ.χ (𝒯.π g) : C) • (U g).map res *ᵥ y - y) x) → a = 0

variable {𝔈 γ first}
theorem combine [IsDomain Λ'] (pt : IsPoint e) {ι : Λ' →+* C} (pι : IsPoint ι) (inj : Function.Injective ι) {ψ : Λ' →+* Λ} [IsLocalHom ψ]
    (com : e.comp ψ = (algebraMap C R).comp ι) {q : 𝒯.E.𝔸 Λ →+* Q} (hq : Function.Injective q) {τ : I → Q} (h : ∀ i, Frac 𝔈 γ first ι (q.comp (𝒯.E.spec ψ)) (τ i)) :
    ∃ (o : ℕ) (F : Option I → 𝒯.hol t C m C), (first ∨ o = 0) ∧ (∀ i, .X ^ o ∣ γ.jetHom C (F i)) ∧ (γ.jetHom C (F none)).coeff o ≠ 0 ∧
      ∀ x : Option I → 𝒯.E.𝔸 Λ, (∀ i, (x i).IsOver) → q (x none) + ∑ i, τ i * q (x (some i)) = 0 → ∀ᶠ y in 𝒯.far 𝔈 t C m, ∑ i, (F i).1 y.2 • 𝒯.E.val e (x i) y.2 = 0 := by
  obtain ⟨F, hF⟩ : ∃ F : Option I → 𝒯.hol t C m C, ∀ a, F a = ∏ i, if a = some i then (h i).f else (h i).f' := ⟨_, fun _ => rfl⟩
  have ne : γ.jetHom C (F none) ≠ 0 := by simp [hF, Finset.prod_eq_zero_iff, Frac.jet]
  refine ⟨(γ.jetHom C (F none)).order.toNat, F, or_iff_not_imp_left.2 fun n => ?_, fun a => PowerSeries.X_pow_order_dvd.trans ?_, PowerSeries.coeff_order ne, fun x o rel => ?_⟩
  · by_contra pos
    have := PowerSeries.coeff_of_lt_order_toNat _ (Nat.pos_of_ne_zero pos)
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hF, map_prod, map_prod, Finset.prod_eq_zero_iff] at this
    obtain ⟨i, -, z⟩ := this
    exact (h i).low.resolve_left n ((γ.jet_zero (h i).f'.2).symm.trans z)
  · rw [hF, hF, map_prod, map_prod]; exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => by rw [if_neg nofun]; split <;> simp [Frac.dvd]
  have H (a : Option I) := has_prod (C := C) pι (x := fun i => if a = some i then (h i).e else (h i).e') .univ fun i =>
    ⟨by split <;> simp only [(h i).isOverBoth], .of_forall fun _ => rfl⟩
  have S := has_sum (C := C) pt .univ fun a => (has_spec pt ψ (H a).1).mul pt ⟨o a, .of_forall fun _ => rfl⟩
  rw [hq (a₁ := Finset.sum _ _) (a₂ := 0) ?_] at S
  · refine cancel pι inj (H none).1 (Finset.prod_ne_zero_iff.2 fun i _ => (h i).ne) (fun a => (F a).2) (fun a => (𝒯.E.overFun_val pt (o a)).1) ?_
    filter_upwards [Torus.far_near.eventually (S.2.and ((𝒯.E.val_zero pt).and (eventually_all.2 fun a => (H a).2))), eventually_all.2 fun i => (h i).far] with y ⟨s, z, v⟩ far
    rw [← smul_zero ((F none).1 y.2), ← z, s, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [com, val_comp pι, ← Algebra.smul_def, smul_smul, v, hF, SubmonoidClass.coe_finsetProd, Finset.prod_apply, ← Finset.prod_mul_distrib]
    refine congrArg (· • _) (Finset.prod_congr rfl fun i _ => (mul_comm ..).trans ?_)
    by_cases c : a = some i <;> simp only [c, reduceCtorEq, if_true, if_false, far]
  rw [map_zero, ← mul_zero (q (𝒯.E.spec ψ (∏ i, (h i).e'))), ← rel, map_sum, Fintype.sum_option, mul_add, Finset.mul_sum]
  refine congrArg₂ _ (map_mul ..) (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_mul, ← mul_assoc, mul_comm _ (τ a), show ∀ y, τ a * y = (∏ i, if a = i then τ i else 1) * y by simp]
  simp only [map_prod, ← Finset.prod_mul_distrib, Option.some.injEq]
  exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => by split; exacts [(h i).eq.symm, (one_mul _).symm])

variable [NormedAlgebra (PadicAlgCl p) R] [IsScalarTower (PadicAlgCl p) C R] [Module.Finite C R]

theorem halves {ρ : Blk.ContinuousWeilRep K R ν} (h : Blk.Cut ρ 0) (t) : IsCompl (Blk.pos ρ 0 t) (Blk.pos ρ 0 !t) := by cases t; exacts [h.isCompl.symm, h.isCompl]

open ArtinSoluble.L.Blk in
theorem pos_restrict (Ψ : (σ → C) ≃ₗ[C] ν → R) {r : K.fixingSubgroup →ₜ* Matrix σ σ C} {r' : K.fixingSubgroup →ₜ* Matrix ν ν R} (eq : ∀ g v, Ψ (r g *ᵥ v) = r' g *ᵥ Ψ v)
    {ρ : ContinuousWeilRep K C σ} {ρ' : ContinuousWeilRep K R ν} (h : ∀ w, r (weilToGalois w) = ρ w) (h' : ∀ w, r' (weilToGalois w) = ρ' w) (c : Cut ρ 0) (c' : Cut ρ' 0)
    {z} (hz : z ∈ cocycles r) (m : ofGal ρ' (fun g => Ψ (z g)) ∈ pos ρ' 0 t) : ofGal ρ z ∈ pos ρ 0 t := by
  have coc {z} (hz : z ∈ cocycles r) : (fun g => Ψ (z g)) ∈ cocycles r' := ⟨Ψ.toLinearMap.continuous_on_pi.comp hz.1, fun _ _ => by simp only [hz.2, map_add, eq]⟩
  obtain ⟨X, hX⟩ : ∃ X : Matrix ν σ R, ∀ v, Ψ v = X *ᵥ algebraMap C R ∘ v := ⟨.of fun i k => Ψ (Pi.single k 1) i, fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    ext; simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]; simp [Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]⟩
  let ρ₁ : ContinuousWeilRep K R σ := ⟨(algebraMap C R).mapMatrix.toMonoidHom.comp ρ.toMonoidHom, ρ.continuous.matrix_map (continuous_algebraMap _ _)⟩
  have ov : Blk.Over (algebraMap C R) ρ ρ₁ := ⟨⟨continuous_algebraMap _ _, fun u => (IsScalarTower.algebraMap_apply (PadicAlgCl p) C R u.1).symm⟩, fun _ _ _ => rfl⟩
  have per : IsPeriod (X.map (algebraMap R (Per p R))) ρ₁ ρ' := fun w i k => by
    simp only [Matrix.map_apply, smul_algebraMap, ← ov.eq]
    simpa [hX, h, h', Algebra.smul_def, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using congrArg (algebraMap R (Per p R)) (congrFun (eq (weilToGalois w) (Pi.single k 1)) i)
  have push {z t} (hz : z ∈ cocycles r) (m : ofGal ρ z ∈ pos ρ 0 t) : ofGal ρ' (fun g => Ψ (z g)) ∈ pos ρ' 0 t := by
    have := per.mul_pos (ov.map_pos (M := 1) (e := 0) (by simp) m)
    rw [add_zero, ofGal, ov.map_cls (gal_mem h hz), per.mul_cls (ov.mem (gal_mem h hz))] at this
    exact Set.mem_of_eq_of_mem (congrArg (cls ρ') (funext₂ fun w i => by simp [hX, Matrix.mulVec, dotProduct, Per.map_algebraMap])) this
  obtain ⟨a, ha, b, hb, s⟩ := Submodule.mem_sup.1 (Submodule.eq_top_iff'.1 (halves c t).sup_eq_top (ofGal ρ z))
  obtain ⟨y, hy, rfl⟩ := exists_ofGal h b
  have k := push (t := t) (sub_mem hz hy) (by rwa [add_right_cancel (((ofGal_add h (sub_mem hz hy) hy).symm.trans (congrArg _ (sub_add_cancel ..))).trans s.symm)])
  rw [show (fun g => Ψ (z g)) = (fun g => Ψ ((z - y) g)) + fun g => Ψ (y g) by ext; simp, ofGal_add h' (coc (sub_mem hz hy)) (coc hy), Submodule.add_mem_iff_right _ k] at m
  obtain ⟨v, e⟩ := (ofGal_eq_zero h' (coc hy)).1 (Submodule.disjoint_def.1 (halves c' t).1 _ m (push hy hb))
  rwa [← s, (ofGal_eq_zero h hy).2 ⟨Ψ.symm v, fun g => Ψ.injective (by simp [e, eq])⟩, add_zero]

def twistByChar (χ : Chars 𝒯.G C) (U : K.fixingSubgroup →ₜ* Matrix ν ν R) : K.fixingSubgroup →ₜ* Matrix ν ν R :=
  ⟨⟨⟨fun g => (χ (𝒯.π g) : C) • U g, by simp⟩, by simp [smul_smul, mul_comm]⟩, (Units.continuous_val.comp (χ.comp 𝒯.π).continuous).smul U.continuous⟩

theorem posGood_of (res : R →ₐ[C] C) (U : K.fixingSubgroup →ₜ* Matrix ν ν R) (z : cmType K t × ν → I → Chars 𝒯.G C → K.fixingSubgroup →ᵇ (ν → R))
    (hol : ∀ j i, Chars.Hol (z j i)) (coc : ∀ j i χ, ⇑(z j i χ) ∈ Blk.cocycles (twistByChar χ U)) {o : ℕ} (F : I → 𝒯.hol t C m C) (low : first ∨ o = 0) (dvd : ∀ i, .X ^ o ∣ γ.jet (F i).1)
    (far : ∀ᶠ y in 𝒯.far 𝔈 t C m, ∀ j, Blk.ofGal ((twistByChar y.2 U).comp weilToGalois) (∑ i, (F i).1 y.2 • ⇑(z j i y.2)) ∈ Blk.pos _ 0 t)
    (ind : ∀ (a : _ → C) (y : ν → C), (∑ j, a j • ∑ i, (γ.jet (F i).1).coeff o • fun g => res ∘ z j i γ.χ g) = (fun g => (γ.χ (𝒯.π g) : C) • (U g).map res *ᵥ y - y) → a = 0) :
    PosGood 𝔈 γ first res U := by
  let _ := nontriv C
  obtain ⟨d, ⟨β⟩⟩ : ∃ d, Nonempty (Module.Basis (Fin d) C R) := ⟨_, ⟨Module.finBasis C R⟩⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ν → R) ≃L[C] ν × Fin d → C, ∀ v a, Φ v a = β.repr (v a.1) a.2 :=
    ⟨((LinearEquiv.piCongrRight fun _ => β.equivFun).trans (LinearEquiv.curry C C ν (Fin d)).symm).toContinuousLinearEquiv, fun _ _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : K.fixingSubgroup →ₜ* Matrix (ν × Fin d) (ν × Fin d) C, ∀ g a a', V g a a' = Algebra.leftMulMatrix β (U g a.1 a'.1) a.2 a'.2 :=
    let f := (Matrix.compAlgEquiv ν (Fin d) C C).toAlgHom.comp (Algebra.leftMulMatrix β).mapMatrix
    ⟨⟨f.toMonoidHom.comp U.toMonoidHom, f.toLinearMap.continuous_of_finiteDimensional.comp U.continuous⟩, fun _ _ _ => rfl⟩
  have eq (χ : Chars 𝒯.G C) (g v) : Φ (twistByChar χ U g *ᵥ v) = twistByChar χ V g *ᵥ Φ v := by
    show Φ (((χ (𝒯.π g) : C) • U g) *ᵥ v) = ((χ (𝒯.π g) : C) • V g) *ᵥ _
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, map_smul]; congr 1; ext a
    simp [hΦ, hV, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ← Algebra.leftMulMatrix_mulVec_repr]
  obtain ⟨L, hL⟩ : ∃ L : (K.fixingSubgroup →ᵇ (ν → R)) →L[C] K.fixingSubgroup →ᵇ (ν × Fin d → C), ∀ z g, L z g = Φ (z g) :=
    ⟨Φ.toContinuousLinearMap.compLeftContinuousBounded _, fun _ _ => rfl⟩
  have coc' (j i χ) : ⇑(L (z j i χ)) ∈ Blk.cocycles (twistByChar χ V) := ⟨(L _).continuous, fun g h => by simp only [hL, (coc j i χ).2, map_add, eq]⟩
  obtain ⟨r, ⟨n⟩⟩ := Finite.exists_equiv_fin ((cmType K t × ν) × I)
  have j0 : γ.jet (fun _ => (0 : C)) = 0 := by rw [γ.jet_const, map_zero]
  refine ⟨d, r, o, β, V.toMonoidHom, fun l χ => L (z (n.symm l).1 (n.symm l).2 χ), fun j l => if (n.symm l).1 = j then (F (n.symm l).2).1 else fun _ => 0, hV, low,
    fun l => ⟨.of_hol ((hol _ _).map L), coc' _ _⟩, fun j l => ?_, ?_, fun a y h => ind a y (funext₂ fun g x => .trans ?_ (h g x))⟩
  · beta_reduce; split; exacts [⟨(F _).2, dvd _⟩, ⟨Torus.holOn_const 0, by simp [j0]⟩]
  · obtain ⟨ζ, ff⟩ := 𝒯.far_far 𝔈 t C m
    have cut : ∀ᶠ x in 𝒯.E.far C, ∀ ρ : Blk.ContinuousWeilRep K C _, (∀ w, ρ w = ((𝒯.E.θ ζ x.1 * x.2) (onUnits 𝒯.π (recip w)) : C) • V (weilToGalois w)) → Blk.Cut ρ 0 :=
      𝒯.isLocal.cut (by have : 7 ≤ p := Fact.out; omega) ζ (V.comp weilToGalois)
    have cut' : ∀ᶠ x in 𝒯.E.far C, ∀ ρ : Blk.ContinuousWeilRep K R _, (∀ w, ρ w = ((𝒯.E.θ ζ x.1 * x.2) (onUnits 𝒯.π (recip w)) : C) • U (weilToGalois w)) → Blk.Cut ρ 0 :=
      𝒯.isLocal.cut (by have : 7 ≤ p := Fact.out; omega) ζ (U.comp weilToGalois)
    filter_upwards [far, ff.eventually cut, ff.eventually cut'] with y far c c' j
    simp only [mul_div_cancel, Blk.onUnits_recip] at c c'
    have k : ∑ i, (F i).1 y.2 • ⇑(L (z j i y.2)) ∈ Blk.cocycles (twistByChar y.2 V) := sum_mem fun i _ => Submodule.smul_mem _ _ (coc' ..)
    rw [← n.sum_comp, Fintype.sum_prod_type_right]
    simp only [n.symm_apply_apply, ite_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, BoundedContinuousFunction.coe_sum]
    exact ⟨k, fun ρ h => pos_restrict Φ.symm.toLinearEquiv (r := twistByChar y.2 V) (r' := twistByChar y.2 U) (ρ' := (twistByChar y.2 U).comp weilToGalois) (fun g v => Φ.injective (by simp [eq])) h (fun _ => rfl)
      (c _ fun w => (h w).symm) (c' _ fun _ => rfl) k (Set.mem_of_eq_of_mem (congrArg _ (funext fun g => by simp [hL])) (far j))⟩
  · have k (v : R) : ∑ s, res (β s) * β.repr v s = res v := by conv_rhs => rw [← β.sum_repr v, map_sum]; simp only [map_smul, smul_eq_mul, mul_comm _ (res _)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hL, hΦ, k]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rw [← n.sum_comp, Fintype.sum_prod_type_right]
    simp [apply_ite γ.jet, j0, apply_ite (PowerSeries.coeff o)]

theorem exists_half {k J : Type} [Field k] [Fintype J] (card : Fintype.card J = Fintype.card σ) {z : Bool × σ → Bool × σ → k} (li : LinearIndependent k z) (n : σ → Bool × σ → k) :
    ∃ s : J → _, LinearIndependent k fun j => (Submodule.span k (Set.range n)).mkQ (z (s j)) := by
  have le : Module.finrank k (Submodule.span k (Set.range n)) ≤ _ := finrank_range_le_card n
  generalize Submodule.span k (Set.range n) = W at le
  obtain ⟨f, mem, -, ind⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range (W.mkQ ∘ z))
  choose s hs using mem
  obtain rfl := funext hs
  refine (Function.Embedding.nonempty_of_card_le (α := J) ?_).elim fun e => ⟨s ∘ e, ind.comp e e.injective⟩
  rw [Fintype.card_fin, Set.range_comp, Submodule.span_image, li.span_eq_top_of_card_eq_finrank' (by simp), Submodule.map_top, W.range_mkQ, finrank_top]
  have := W.finrank_quotient_add_finrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_bool] at this; omega

def cv (φ : Λ' →+* Λ) [IsLocalHom φ] (c : Form Γ ν (𝒯.E.𝔸 Λ')) : (Γ → ν → Iwasawa Λ 𝒯.G) →ₗ[Iwasawa Λ 𝒯.G] 𝒯.E.𝔸 Λ :=
  ⟨⟨fun w => ∑ a ∈ c.support, 𝒯.E.spec φ (c a) * algebraMap _ _ (w a.1 a.2), by simp [mul_add, Finset.sum_add_distrib]⟩, by simp [Algebra.smul_def, Finset.mul_sum, mul_left_comm]⟩

set_option maxHeartbeats 600000 in
theorem posGood {Λ₀ : Type} [CommRing Λ₀] [IsCNL Λ₀] [PComplete p Λ₀] [IsDomain Λ'] [Algebra (Iwasawa Λ 𝒯.G) Q] (pt : IsPoint e) {ι : Λ' →+* C} (pι : IsPoint ι)
    (inj : Function.Injective ι) {ψ : Λ' →+* Λ} [IsLocalHom ψ] (com : e.comp ψ = (algebraMap C R).comp ι) (q : 𝒯.E.𝔸 Λ →ₐ[Iwasawa Λ 𝒯.G] Q) (hq : Function.Injective q)
    (φ : Λ₀ →+* Λ) [IsLocalHom φ] {j} (hj : (e.comp φ).comp j = algebraMap (Blk.Unr p) R) {V : MatRep K.fixingSubgroup ν Λ₀} (ct : V.Cont Λ₀) {c : σ → _}
    (fp : IsFarPos t j 𝒯.E 𝒯.π V c) (card : Fintype.card (cmType K t × ν) = Fintype.card σ) (res : R →ₐ[C] C) (ctr : Iwasawa Λ 𝒯.G →+* C)
    (hc : ∀ a, res (ev e a γ.χ) = ctr a) {d : Bool × σ → _} (cond : IsCond (ctr.comp (Iwasawa.mapCoeff _ φ)) (locTw 𝒯.π V) d)
    (n : σ → contCocycles (Iwasawa Λ 𝒯.G) ((locTw 𝒯.π V).map (Iwasawa.mapCoeff _ φ)).lin ∅) (𝓖 : Set Q)
    (good : ∀ x ∈ 𝓖, Nonempty (Frac 𝔈 γ first ι (q.toRingHom.comp (𝒯.E.spec ψ)) x))
    (rel : ∀ z : contCocycles (Iwasawa Λ₀ 𝒯.G) (locTw 𝒯.π V).lin ∅, ∃ (s : _) (w : contCocycles (Iwasawa Λ 𝒯.G) ((locTw 𝒯.π V).map (Iwasawa.mapCoeff _ φ)).lin ∅) (τ : σ → Q),
      ctr s ≠ 0 ∧ (∀ g i, w.1 g i = s * Iwasawa.mapCoeff _ φ (z.1 g i)) ∧ (∀ k, τ k ∈ Submodule.span (Iwasawa Λ 𝒯.G) 𝓖) ∧ ∀ l, q (cv φ (c l) w.1) = ∑ k, τ k * q (cv φ (c l) (n k).1)) :
    PosGood 𝔈 γ first res fun g => (V g).map (e.comp φ) := by
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
  let U : K.fixingSubgroup →ₜ* Matrix ν ν R := ⟨V.map (e.comp φ), continuous_matrix fun i k => CohomologyPosition.GeneratorProjection.cont (pt.comp φ) (ct i k) .id⟩
  have hW (χ : Chars 𝒯.G C) (g) : ((locTw 𝒯.π V).map (Iwasawa.mapCoeff _ φ) g).map (pt.evHom χ) = twistByChar χ U g := by
    ext i k
    have (W : MatRep K.fixingSubgroup ν (Iwasawa Λ₀ 𝒯.G)) (f : _ →+* Iwasawa Λ 𝒯.G) : W.map f g i k = f (W g i k) := rfl
    rw [Matrix.map_apply, this, show locTw 𝒯.π V g i k = Iwasawa.of Λ₀ (𝒯.π g) * algebraMap Λ₀ (Iwasawa Λ₀ 𝒯.G) (V g i k) from rfl,
      show twistByChar χ U g i k = (χ (𝒯.π g) : C) • e (φ (V g i k)) from rfl]
    rw [RingHom.map_mul, RingHom.map_mul, Iwasawa.mapCoeff_of, Iwasawa.mapCoeff_algebraMap]; simp [ev_algebraMap (p := p), ev_of (p := p), Algebra.smul_def]
  have cyc₀ : ∀ l y, (d l).val (fun g => ((locTw 𝒯.π V).map (Iwasawa.mapCoeff 𝒯.G φ) g).map ctr *ᵥ y - y) = 0 := cond.cycle
  generalize (locTw 𝒯.π V).map (Iwasawa.mapCoeff 𝒯.G φ) = W at n rel hW cyc₀
  have cyc (l y) : (d l).val (fun g => (γ.χ (𝒯.π g) : C) • (U g).map res *ᵥ y - y) = 0 := .trans (congrArg _ (funext fun g => by
    rw [← Matrix.smul_mulVec]; congr 2; ext i k
    exact (map_smul res _ _).symm.trans ((congrArg res (congrFun₂ (hW γ.χ g) i k)).symm.trans (hc _)))) (cyc₀ l y)
  obtain ⟨z₀, un⟩ := cond.indep
  choose s z τ s0 hz mem rel using fun i => rel (z₀ i)
  let D : (K.fixingSubgroup → ν → C) →ₗ[C] Bool × σ → C := .pi fun l => Det.formValueLinear (d l)
  obtain ⟨P, hP⟩ : ∃ P : contCocycles (Iwasawa Λ 𝒯.G) W.lin ∅ →ₛₗ[ctr] Bool × σ → C, ∀ w, P w = D fun g i => ctr (w.1 g i) :=
    ⟨D.comp (σ₁₂ := ctr) ⟨⟨fun w g i => ctr (w.1 g i), fun _ _ => funext₂ fun _ _ => map_add ctr _ _⟩, fun _ _ => funext₂ fun _ _ => map_mul ctr _ _⟩, fun _ => rfl⟩
  obtain ⟨sel, li⟩ := exists_half card (z := fun i => P (z i)) (by
    convert (Matrix.linearIndependent_cols_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 un)).units_smul fun i => .mk0 _ (s0 i) with i
    simp only [hP, hz, map_mul]; exact D.map_smul (ctr (s i)) _) fun k => P (n k)
  obtain ⟨T, sub, le⟩ := Submodule.subset_span_finite_of_subset_span (R := Iwasawa Λ 𝒯.G) (s := 𝓖) (t := Finset.univ.image (Function.uncurry τ)) (by
    intro x m; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m; exact mem _ _)
  choose b hb using fun i k => Submodule.mem_span_finset'.1 (le (a := τ i k) (Finset.mem_image.2 ⟨(i, k), Finset.mem_univ _, rfl⟩))
  obtain ⟨o, F, low, dvd, ne, H⟩ := combine pt pι inj com (q := q.toRingHom) hq fun x : T => (good x (sub x.2)).some
  let w (i) (a : Option T) : contCocycles (Iwasawa Λ 𝒯.G) W.lin ∅ := a.elim (-z i) fun a => ∑ k, b i k a • n k
  choose Z hol hZ using fun w : contCocycles (Iwasawa Λ 𝒯.G) W.lin ∅ => exists_hol (C := C) pt w.2.2
  have coc (w χ) : ⇑(Z w χ) ∈ Blk.cocycles (twistByChar χ U) := ⟨(Z w χ).continuous, fun g h => by
    rw [hZ, hZ, hZ, w.2.1, ← hW]; exact funext fun i => (map_add ..).trans (congrArg _ ((pt.evHom χ).map_mulVec ..))⟩
  refine posGood_of res U (fun j a => Z (w (sel j) a)) (fun _ _ => hol _) (fun _ _ => coc _) F low dvd (eventually_all.2 fun j => ?_) fun a y h => ?_
  · generalize sel j = i
    have has (l a) : Has (C := C) e (cv φ (c l) (w i a).1) _ := has_sum pt (c l).support fun x => (has_spec pt φ (fp.isOver l x)).mul pt (has_alg pt ((w i a).1 x.1 x.2))
    obtain ⟨ζ, ff⟩ := 𝒯.far_far 𝔈 t C m
    have ev {P} (h : 𝒯.E.Far (C := C) P) : ∀ᶠ x in 𝒯.E.far C, P x.1 x.2 := h
    filter_upwards [ff.eventually (ev (fp.far C R ζ _ (pt.comp φ) hj)), Torus.far_near.eventually (eventually_all.2 fun l => eventually_all.2 fun a => (has l a).2),
      eventually_all.2 fun l => H _ (fun a => (has l a).1) (by
        simp only [w, Option.elim, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Submodule.coe_neg, Submodule.coe_sum, Submodule.coe_smul, map_neg, map_sum, map_smul, rel, ← hb,
          neg_add_eq_zero, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]; exact Finset.sum_comm)] with y far v zero
    simp only [mul_div_cancel] at far
    refine ((far.2 ((twistByChar y.2 U).comp weilToGalois) fun _ => rfl).2 _ (sum_mem fun a _ => Submodule.smul_of_tower_mem _ _ (coc ..))).2 (funext fun l => .trans ?_ (zero l))
    simp only [v, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, hZ]; exact Finset.sum_comm
  have k (w) : D (fun g => res ∘ Z w γ.χ g) = P w := by simp only [hZ, hP, ← hc]; rfl
  have n0 (k) : (Submodule.span C (Set.range fun k => P (n k))).mkQ (P (n k)) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨k, rfl⟩)
  have := congrArg (Submodule.span C (Set.range fun k => P (n k))).mkQ ((congrArg D h).trans (c := 0) (funext (cyc · y)))
  simp only [map_sum, map_smul, k] at this
  simp only [Fintype.sum_option, w, Option.elim, map_sum, P.map_smulₛₗ, map_smul, n0, smul_zero, Finset.sum_const_zero, add_zero, map_neg, map_zero, smul_neg,
    Finset.sum_neg_distrib, neg_eq_zero, smul_smul] at this
  exact funext fun j => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 li _ this j)).resolve_right ne

end ArtinAllFields.EF.Companions₂.HyperplaneSections
