import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.AdicIntegral
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Laurent
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open Two.Aux
open scoped PowerSeries
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]

theorem map_mem_pow {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') {I : Ideal A} {J : Ideal A'} (le : I ≤ J.comap f) {x} (m : x ∈ I ^ e) : f x ∈ J ^ e :=
  J.le_comap_pow f e (Ideal.pow_right_mono le e m)

theorem pure_inc {G : Type} [CommGroup G] [TopologicalSpace G] (𝔞 : Ideal (Iwasawa R G)) (a) (h : MC.inc R G a ∈ 𝔞.map (mapCoeff G (algebraMap R _))) :
    a ∈ 𝔞.map (mapCoeff G PowerSeries.C) := by
  obtain ⟨l, ret, lin⟩ : ∃ l : 𝕆 R →+ R⟦X⟧, (∀ s, l (MC.𝕆.of R s) = s) ∧ ∀ x r, l (x * algebraMap R _ r) = l x * .C r :=
    ⟨.mk' (fun x => .mk fun k => x.coeff k) fun x y => by ext k; simp [(MC.𝕆.isLinear_coeff _).map_add], fun s => by ext k; simp [MC.𝕆.coeff_of],
      fun x r => by rw [mul_comm, ← Algebra.smul_def]; ext k; simp [(MC.𝕆.isLinear_coeff _).map_smul, mul_comm]⟩
  have mul (y : MC.𝔸 R G) (x : Iwasawa R G) : mapAdd G l (y * mapCoeff G (algebraMap R _) x) = mapAdd G l y * mapCoeff G PowerSeries.C x := Iwasawa.ext fun U => by
    simp only [map_mul, proj_mapAdd, proj_mapCoeff]
    induction proj U x using Level.induction with
    | add _ _ a b => simp only [map_add, mul_add, a, b]
    | single g r => induction proj U y using Level.induction with
      | add _ _ a b => simp only [map_add, add_mul, a, b]
      | single => simp [lin]
  obtain ⟨k, c, g, e⟩ := Submodule.mem_span_set'.1 h
  rw [show a = mapAdd G l (MC.inc R G a) from ext_coeff fun U g => by rw [coeff_proj_mapAdd, MC.inc, coeff_proj_mapCoeff, ret], ← e, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨x, m, e⟩ := (g i).2
  rw [← e, smul_eq_mul, mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ m)

scoped instance complete : IsAdicComplete ((diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R)) (Two 𝒯.E R) := Bdry.isAdicComplete (I := diagonalIdeal 𝒯.E R) (elt 𝒯.E R) (Ideal.fg_of_isNoetherianRing _)

variable (R) in
theorem isUnit_of_elt : IsUnit (Two.of 𝒯.E R (elt 𝒯.E R)) := Bdry.isUnit_T (diagonalIdeal 𝒯.E R) (elt 𝒯.E R)

theorem of_const (a : R) : Two.of 𝒯.E R (algebraMap R _ a) = algebraMap R _ a := (IsScalarTower.algebraMap_apply R _ (Bdry (diagonalIdeal 𝒯.E R) (elt 𝒯.E R)) a).symm

variable (R) in
theorem here_le : 𝒯.E.𝕀 R ≤ ((diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R)).comap (maps 𝒯 R).here := Ideal.map_le_iff_le_comap.2 fun a m => by
  rw [Ideal.mem_comap, Ideal.mem_comap, Two.Maps.here_of, ← map_I]; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m)

variable {𝒯} (m : Two.Maps 𝒯.E R 𝒯.d)

theorem away_const (a : R) : m.away (algebraMap R _ a) = algebraMap R _ a := by rw [← MC.𝕆.of_C, m.away_of, ← of_const]; rfl
theorem mc_const (a : R) : m.mc (algebraMap R _ a) = algebraMap R _ a := by rw [← away_const m, m.mc_away 𝒯.d_eq]; rfl
theorem mc_of (a) : m.mc (Two.of _ _ a) = MC.inc R _ (tw R 𝒯.d a) := m.mc_of a
theorem mc_comp : m.mc.comp (Two.of _ _) = (MC.inc R _).comp (tw R 𝒯.d) := RingHom.ext m.mc_of

theorem mc_le : (diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R) ≤ (maximalIdeal _).comap m.mc := by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, mc_comp]; exact map_mc R 𝒯.d_eq

theorem mem_of_mc {J : Ideal R} {x} (h : m.mc x ∈ J.map (algebraMap R _)) : x ∈ J.map (algebraMap R _) := EF.Op.LocalMeasure.krull ((diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R)) fun n => by
  obtain ⟨k, a, d⟩ : ∃ (k : ℕ) (a : MC.𝕀 R 𝒯.G), x * Two.of 𝒯.E R (elt 𝒯.E R) ^ k - Two.of 𝒯.E R a ∈ (diagonalIdeal 𝒯.E R ^ n).map (Two.of 𝒯.E R) := MC.BoundaryRing₂.bdry_dense (diagonalIdeal 𝒯.E R) (elt 𝒯.E R) n x
  have mp {A A' : Type} [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A'] (f : A →+* A') (h : ∀ a, f (algebraMap R _ a) = algebraMap R _ a) (I : Ideal A) :
      (J.map (algebraMap R A) ⊔ I ^ n).map f = J.map (algebraMap R _) ⊔ I.map f ^ n := by
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_map, show f.comp _ = _ from RingHom.ext h]
  have e₁ := mp (mapCoeff 𝒯.G PowerSeries.C) (mapCoeff_algebraMap _) (𝒯.E.I R)
  have e₂ := mp (tw R 𝒯.d) (fun r => tw_alg R 𝒯.d (.C r)) (diagonalIdeal 𝒯.E R)
  replace h := (mp (m.mc.comp (Two.of _ _)) (fun a => by rw [RingHom.comp_apply, of_const, mc_const]) (diagonalIdeal 𝒯.E R)).ge (Ideal.mem_sup_left h)
  replace d := Ideal.map_mono (le_sup_right (a := J.map (algebraMap R _))) d
  rw [map_I] at e₁; rw [map_tw R 𝒯.d_eq] at e₂; rw [← mp _ (of_const 𝒯)]; rw [← Ideal.map_map] at h
  generalize J.map (algebraMap R _) ⊔ diagonalIdeal 𝒯.E R ^ n = 𝔟 at *
  have := Ideal.mem_map_of_mem m.mc d
  rw [map_sub, m.mc.map_mul, Submodule.sub_mem_iff_right _ (Ideal.mul_mem_right _ _ h), Ideal.map_map, mc_comp, ← Ideal.map_map, e₂, ← e₁, Ideal.map_map, inc_comp, mc_of] at this
  exact (Ideal.mul_unit_mem_iff_mem _ ((isUnit_of_elt 𝒯 R).pow k)).1 ((Submodule.sub_mem_iff_left _
    (Ideal.mem_map_of_mem _ ((Ideal.comap_map_of_bijective _ (tw_bij R 𝒯.d)).le (e₂.ge (e₁.le (pure_inc _ _ this)))))).1 d)

theorem exists_mc {Θ} {θ : ℕ → Two 𝒯.E R} (h : ∀ e, Θ - m.mc (θ e) ∈ (maximalIdeal R ^ e).map (algebraMap R _)) : ∃ x, Θ = m.mc x := by
  refine (EF.Op.LocalMeasure.exists_lim ((diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R)) θ fun a b l => ?_).imp fun x k => EF.Op.LocalMeasure.eq_of_sub (maximalIdeal _) fun e => ?_
  · have := sub_mem (Ideal.map_mono (Ideal.pow_le_pow_right l) (h b)) (h a)
    rw [sub_sub_sub_cancel_left, ← map_sub] at this
    refine Ideal.map_le_iff_le_comap.2 (fun _ => map_mem_pow _ fun r i => ?_) (mem_of_mc m this)
    rw [Ideal.mem_comap, ← of_const]; exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ i))
  · rw [← sub_add_sub_cancel _ (m.mc (θ e)), ← map_sub]
    exact add_mem (Ideal.map_le_iff_le_comap.2 (fun _ => map_mem_pow (algebraMap R (MC.𝔸 R 𝒯.G)) (J := maximalIdeal _)
      fun r i => map_nonunit (algebraMap (𝕆 R) (MC.𝔸 R 𝒯.G)) _ (map_nonunit (algebraMap R _) r i)) (h e))
      (map_mem_pow _ (mc_le m) (k e))

variable {F} in
theorem ext_of_smul [Algebra (Z2 p) R] {s} {φ : GL (Fin N) K → R} {a : R} {Θ} (reg : IsRegular a) (x : 𝒯.Ext F s φ (a • Θ)) : Nonempty (𝒯.Ext F s φ Θ) := by
  have := mem_of_mc x.m (J := .span {a}) (x := x.θ)
  simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
  obtain ⟨θ, e⟩ := this (x.unit.dvd_mul_left.1 ⟨Θ, x.eq.symm.trans (Algebra.smul_def ..)⟩)
  have : Module.Flat R (MC.𝔸 R 𝒯.G) := .trans R (𝕆 R) _
  exact ⟨x.m, θ, x.u, x.unit, x.supp, x.vec, Module.Flat.isSMulRegular_of_isRegular reg (x.eq.trans (by rw [e, map_mul, mc_const, mul_left_comm, ← Algebra.smul_def]))⟩

end ArtinAllFields.EF.An.Diag
