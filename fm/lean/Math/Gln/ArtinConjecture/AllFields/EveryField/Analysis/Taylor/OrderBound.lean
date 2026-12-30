import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Taylor.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ReferenceFunction
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.An.MeasureTaylorSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open scoped MC Diag
open ArtinSoluble.L.Loc (Curve Model Z2)
open MC (𝕆)
variable {p N n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {R : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [Algebra (Z2 p) R] {C : Companions₂.CompleteFieldOverPadicComplex p} {s : Bool} {b : ℤ} {ω : Rˣ} {ι : 𝕆 R →+* C} (pt : IsPt p ι)
local notation "𝐙" => Multiplicative ℤ_[p]
local instance : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C

omit [Algebra (Z2 p) R] in
theorem coeff_smul {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {β : 𝕆 R} (h : β - 1 ∈ maximalIdeal _) (c : R) (Θ k) :
    (tay p G h (c • Θ)).coeff k = c • (tay p G h Θ).coeff k := by
  rw [← algebraMap_smul (𝕆 R) c, Algebra.smul_def, RingHom.map_mul, tay_alg, PowerSeries.coeff_C_mul, ← Algebra.smul_def, algebraMap_smul]

section
variable {F : Model 𝔈 K} {φ : GL (Fin N) K → R} {m : Emb p K → ℤ} (rigid : ∀ σ ∈ cmType K s, b ≤ m σ)

variable (F s b φ ω) in
def Van (𝒯 : Torus K) (x : BanachAlgebraPoint p R C) (Q : Prop) (δ : Chars Kˣ C) (Θ : MC.𝔸 R 𝒯.G) : Prop :=
  ∃ f, 𝒯.Continues F s b φ ω Θ x f ∧ (Q → ∀ χ : Chars 𝒯.G C, χ.comp 𝒯.S.π = δ → f χ = 0)

theorem coef_zero {𝒯 : Torus K} {x : BanachAlgebraPoint p R C} {f : Chars (more 𝒯).G C → x.A} {δ} (h : ∀ χ : Chars _ C, χ.comp (more 𝒯).S.π = δ → f χ = 0) (z : C) (k) (χ : Chars 𝒯.G C)
    (e : χ.comp 𝒯.S.π = δ) : coef p (fun t => f (χ.coprod (nu p (z + t)))) k = 0 := by
  simp only [fun ν => h (χ.coprod ν) (e ▸ ContinuousMonoidHom.ext (coprod_π χ ν))]; exact congrFun ser_zero.eq k

theorem Van.coeff {𝒯 : Torus K} {x : BanachAlgebraPoint p R C} {Q δ Θ} (h : Van s b ω F φ (more 𝒯) x Q δ Θ) (hφ : EF.Op.IsCont (maximalIdeal R) φ) {β} (hβ : β - 1 ∈ maximalIdeal R) {z : C} (hz : ‖z - 1‖ < 1)
    (e : x.baseRingHom₂ β = algebraMap C _ z) (k) : Van s b ω F φ 𝒯 x Q δ ((tay p 𝒯.G (small_𝕆 hβ) Θ).coeff k) :=
  h.elim fun _ h => ⟨_, continues_tay hβ hφ h.1 hz e k, fun q => coef_zero (h.2 q) z k⟩

include rigid

theorem holOn {𝒯 : Torus K} {x : BanachAlgebraPoint p R C} {Θ f} (h : 𝒯.Continues F s b φ ω Θ x f) : HolOn (hyp C 𝒯.S.π (cmType K s) m) f := by
  obtain ⟨_, _, _, -, -, -, co⟩ := h; exact co.hol m rigid

variable {𝒯 : Companions₂.Torus K} (γ : Companions₂.Path 𝒯 s C m)

omit rigid in
theorem hyp_eq : 𝒯.hyp s C m = hyp C 𝒯.an.S.π (cmType K s) m := by rw [Companions₂.Torus.hyp, ← 𝒯.π₀]

theorem jet_map {x : BanachAlgebraPoint p R C} {Θ f} (h : (more 𝒯.an).Continues F s b φ ω Θ x f) {β} (hβ : β - 1 ∈ maximalIdeal R) {z : C} (hz : ‖z - 1‖ < 1) (e : x.baseRingHom₂ β = algebraMap C _ z)
    (r : x.A →A[C] C) (k) : γ.jet (r ∘ fun χ => coef p (fun t => f (χ.coprod (nu p (z + t)))) k) = γ.jet fun χ => coef p (fun t => (r ∘ f) (χ.coprod (nu p (z + t)))) k :=
  γ.jet_congr fun χ i => congrFun (Ser.eq (a := r ∘ coef p fun t => f (χ.coprod (nu p (z + t)))) fun t l =>
    (((hol_coef hz x.pt.point (small_𝕆 hβ) e (coprod_hyp (𝒯 := 𝒯.an)) (holOn rigid h)).1 χ (hyp_eq.le i) t l).map r r.continuous).congr_fun fun _ => (map_smul r ..).symm).symm k

theorem jet_scale {Θ Θ' f f'} (h : 𝒯.an.Continues (C := C) F s b φ ω Θ ⟨C, ι, pt⟩ f) (h' : 𝒯.an.Continues (C := C) F s b φ ω Θ' ⟨C, ι, pt⟩ f') (c c' : R) (e : c • Θ = c' • Θ') :
    .C (ι (algebraMap R _ c)) * γ.jet f = .C (ι (algebraMap R _ c')) * γ.jet f' := by
  obtain ⟨⟨M, -⟩, -⟩ := id h
  have a := ContinuationRules.continues_smul h M 1 (algebraMap R _ c)
  have a' := ContinuationRules.continues_smul h' M 1 (algebraMap R _ c')
  have one (χ : Chars 𝒯.G C) := ev_algebraMap (p := p) (ι.comp (MC.𝕆.of R)) 1 χ
  simp only [map_one] at one
  simp only [map_one, one_mul, algebraMap_smul, one, mul_one, e] at a a'
  rw [← γ.jet_const, ← γ.jet_const, ← γ.jet_mul (Companions₂.Torus.holOn_const _) ((holOn rigid h).mono hyp_eq.le), ← γ.jet_mul (Companions₂.Torus.holOn_const _) ((holOn rigid h').mono hyp_eq.le)]
  exact γ.jet_congr fun χ i => ContinuationRules.continues_unique a a' ⟨m, rigid, hyp_eq.le i⟩

omit rigid in
include pt in
theorem ord_near {f : Chars (𝒯.G × 𝐙) C → C} (h : HolOn (hyp C (more 𝒯.an).S.π (cmType K s) m) f) (o : ¬ PowerSeries.X ^ n ∣ γ.jet fun χ => f (χ.coprod (nu p 1))) :
    ∀ᶠ z : C in 𝓝 1, ¬ PowerSeries.X ^ n ∣ γ.jet fun χ => f (χ.coprod (nu p z)) := by
  have mem (χ) (i : χ ∈ 𝒯.hyp s C m) := coprod_hyp (𝒯 := 𝒯.an) χ (hyp_eq.le i)
  have ho (ν : Chars 𝐙 C) : HolOn (𝒯.hyp s C m) fun χ => f (χ.coprod ν) := by
    have := h.affine (ν.comp (.snd 𝒯.G 𝐙)) (.fst 𝒯.G 𝐙)
    simp only [mul_comm (ν.comp _)] at this
    exact this.mono fun χ i => mem χ i ν
  have hz : ‖(1 : C) - 1‖ < 1 := by simp
  obtain ⟨U, l, a, c, le⟩ := γ.jet_le (A := C)
  obtain ⟨M, bd⟩ := (h _ (Set.image2_subset_iff.2 fun χ i _ _ => mem χ (l i) _) (affinoid (p := p) hz a)).unif.bdd (affinoid hz a).unif
  simp only [PowerSeries.X_pow_dvd_iff, not_forall] at o ⊢
  obtain ⟨k, lt, ne⟩ := o
  filter_upwards [eventually_norm_sub_lt 1 (rad p C).1, ((((tendsto_norm_sub_self (1 : C)).div_const ‖(p : C)‖).mul_const M).mul_const (c ^ k)).eventually_lt_const
    (lt_of_eq_of_lt (by simp) (norm_pos_iff.2 ne))] with z u v
  refine ⟨k, lt, fun e => v.not_ge (le_of_eq_of_le ?_ (le _ _ ((ho (nu p z)).sub (ho (nu p 1)) U l a) (fun χ i => ?_) k))⟩
  · rw [show (γ.jet fun χ => f (χ.coprod (nu p z)) - f (χ.coprod (nu p 1))) = (γ.jet fun χ => f (χ.coprod (nu p z))) - γ.jet fun χ => f (χ.coprod (nu p 1)) from
      map_sub (γ.jetHom C) ⟨_, ho _⟩ ⟨_, ho _⟩, map_sub, e, zero_sub, norm_neg]
  · simpa only [add_sub_cancel, add_zero] using ((hol_coef hz pt.point (β := 1) (by simp) (by simp) mem h).1 χ (l i)).lip (Set.forall_mem_image2.1 bd χ i) u.le

theorem ord_tay (hφ : EF.Op.IsCont (maximalIdeal R) φ) (Θ : MC.𝔸 R (𝒯.G × 𝐙))
    (o : ∀ (c : R) f, ι (algebraMap R _ c) ≠ 0 → 𝒯.an.Continues (C := C) F s b φ ω (c • push _ (.fst 𝒯.G 𝐙) Θ) ⟨C, ι, pt⟩ f → ¬ PowerSeries.X ^ n ∣ γ.jet f) :
    ∀ᶠ z : C in 𝓝 1, (∃ (c : R) (f : _), ι (algebraMap R _ c) ≠ 0 ∧ (more 𝒯.an).Continues (C := C) F s b φ ω (c • Θ) ⟨C, ι, pt⟩ f) →
      ∀ β (hβ : β - 1 ∈ maximalIdeal R), ι (algebraMap R _ β) = z → ∀ (c : R) f, ι (algebraMap R _ c) ≠ 0 →
      𝒯.an.Continues (C := C) F s b φ ω (c • (tay p 𝒯.G (small_𝕆 hβ) Θ).coeff 0) ⟨C, ι, pt⟩ f → ¬ PowerSeries.X ^ n ∣ γ.jet f := by
  refine eventually_imp_distrib_left.2 fun ⟨c, f, ne, h⟩ => ?_
  have eq {β} (hβ : β - 1 ∈ maximalIdeal R) {z : C} (hz : ‖z - 1‖ < 1) (e : ι (algebraMap R _ β) = z) :
      (γ.jet fun χ => coef p (fun t => f (χ.coprod (nu p (z + t)))) 0) = γ.jet fun χ => f (χ.coprod (nu p z)) := γ.jet_congr fun χ i =>
    ((hol_coef hz pt.point (small_𝕆 hβ) e (coprod_hyp (𝒯 := 𝒯.an)) (holOn rigid h)).1 χ (hyp_eq.le i)).zero.trans (by rw [add_zero])
  have one := continues_tay (β := 1) (by simp) hφ h (z := 1) (by simp) (by simp) 0
  rw [tay_zero _ (map_one _), AlgHom.map_smul_of_tower] at one
  replace o := o c _ ne one
  rw [eq (β := 1) (by simp) (by simp) (by simp)] at o
  filter_upwards [ord_near pt γ (holOn rigid h) o, eventually_norm_sub_lt 1 one_pos] with z o hz β hβ e c' f' ne' h' d
  refine o ((ne'.isUnit.map PowerSeries.C).dvd_mul_left.1 ?_)
  rw [← eq hβ hz e, jet_scale pt rigid γ (continues_tay hβ hφ h hz e 0) h' c' c (by rw [coeff_smul, smul_comm])]
  exact d.mul_left _
end

variable {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {X T : F.Lev}

theorem isAt_more {𝒯 : Torus u.K} {π} (h : 𝒯.IsGlobalTwistAt T π) {Q} {l : T.LevelClassGroup →ₜ* 𝐙} (t : MC.Tame X.set Q l) : (more 𝒯).IsGlobalTwistAt T (π.prod l) := by
  have (e) (g : F.G) (m : ↑g ∈ (B.place e).D) : l (cl F.G T.set g) = 1 := by rw [cl_coe]; exact t.1 _ (X.isLevel.2 (B.place_mem e)) g m
  exact ⟨fun w => Prod.ext (h.here w) (this u.emb (B.loc F.K u.emb _) (B.mem_D.2 ⟨_, rfl⟩)), fun v n g m => Prod.ext (h.away v n g m) (this _ ⟨g, m.2⟩ ((B.place v.emb).I_le_D m.1))⟩

set_option maxHeartbeats 600000 in
theorem ord_of_le [HasQuad u.K] {𝒯 : Companions₂.Torus u.K} {M : Model 𝔈 u.K} {w : Fin N → ℤ} {m : Emb p u.K → ℤ} (rigid : ∀ σ ∈ cmType u.K s, b ≤ m σ) {γ : Companions₂.Path 𝒯 s C m} {r : Companions₂.Retr 𝒯 X T} {Θ}
    (hφ : EF.Op.IsCont (maximalIdeal R) (ref (K := u.K) R w)) (o : Companions₂.HasOrderLEAlong M w (algebraMap R _ ω) (r.edge s M w Θ) ι γ n) (c : R) (f) (ne : ι (algebraMap R _ c) ≠ 0)
    (h : 𝒯.an.Continues (C := C) M s b (ref R w) ω (c • push _ r.φ Θ) ⟨C, ι, pt⟩ f) : ¬ PowerSeries.X ^ (n + 1) ∣ γ.jet f := by
  obtain ⟨ε, α, t, ht, un, sc, co⟩ := h
  obtain rfl : t = Blk.primeUnit₂ := Units.ext ht
  have ct : EF.Op.IsCont (maximalIdeal _) (algebraMap R (𝕆 R) ∘ ref (K := u.K) R w) := hφ.map _ (map_nonunit _)
  obtain ⟨sc, co⟩ := ContinuationRules.cont_map (S := 𝒯.S₀) (S' := 𝒯.S) pt.point 𝒯.hom (DFunLike.congr_fun 𝒯.π₀) (.id (𝕆 R)) (fun _ => rfl) co sc ct pt.point (.id C C) (fun _ => rfl) (.of_forall fun _ _ => rfl)
  have rf : RingHom.id (𝕆 R) ∘ algebraMap R (𝕆 R) ∘ ref (K := u.K) R w = ref _ w := ContinuationRules.comp_reference (j := algebraMap R (𝕆 R)) ContinuationRules.z2_𝕆
  rw [rf] at sc
  have ext : Companions₂.Ext (C := C) s m M w (algebraMap R _ ω) (Edge.map 𝒯.hom (.id (𝕆 R)) (ε.m.edge ε.θ)) ι 1 f := by
    refine ⟨Companions₂.Torus.holOn_const 1, co.hol m rigid, b, _, _, rigid, sc, co.isOver, (co.value.filter_mono ((Companions₂.Torus.far_le rigid).trans inf_le_left)).mono fun y e => e.trans ?_⟩
    rw [Pi.one_apply, one_smul, mapCoeff_id, push_id, ← algebraMap_smul (𝕆 R) ω.val, Algebra.smul_def, ev_single (p := p), map_pow, Units.val_pow_eq_pow_val, ← 𝒯.π₀]
  rw [Companions₂.Retr.edge] at o; split_ifs at o with k
  · obtain ⟨g, f', e, a, o⟩ := o
    have e' := Companions₂.Ext.smul (C := C) (A := ⟨C⟩) e pt (algebraMap (𝕆 R) _ (algebraMap R _ c))
    rw [← IsScalarTower.algebraMap_apply (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)] at e'
    rw [ContinuationRules.edge_eq ε k.some un (algebraMap R _ c) (algebraMap_smul ..).symm, Algebra.smul_def, map_mul, ContinuationRules.map_const, RingHom.id_apply] at ext
    refine (ext.hasOrderLEAlong_iff pt).1 ⟨g, _, e', a, fun d => o ((ne.isUnit.map PowerSeries.C).dvd_mul_left.1 ?_)⟩
    simp only [ev_algebraMap (p := p)] at d
    rwa [← γ.jet_const, ← γ.jet_mul (Companions₂.Torus.holOn_const _) e.2.1]
  · have e := Companions₂.Ext.smul (C := C) (A := ⟨C⟩) ext pt (algebraMap (𝕆 R) _ 0)
    simp only [ev_algebraMap (p := p)] at e
    simp only [map_zero, zero_mul] at e
    exact ((e.hasOrderLEAlong_iff pt).1 o (by rw [γ.jet_const, map_zero]; exact dvd_zero _)).elim

end ArtinAllFields.EF.An.MeasureTaylorSeries
