import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Coefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.HahnBanach
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open ArtinSoluble.L.Vec (cen)
open _root_.ArtinAllFields.Cx (integ)
open _root_.ArtinAllFields.Kron (IsDist)
open _root_.ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.EF.Op (meas adic IsCont)
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]

theorem sat_of {O V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [PComplete p O] [AddCommGroup V] [Module O V] {M : Submodule O V}
    (h : ∀ v, p • v ∈ M → v ∈ M) : Sat M := fun r n => by
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible n i
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton'.1 (i.maximalIdeal_eq.le (PComplete.mem_maximalIdeal p O))
  clear n; induction k with
  | zero => exact fun v => (M.smul_mem_iff_of_isUnit (by simp)).1
  | succ k ih => exact fun v m => h v (by rw [← Nat.cast_smul_eq_nsmul O, ← e, mul_smul]; exact M.smul_mem c (ih _ (by rwa [← mul_smul, mul_assoc, ← pow_succ])))

variable (p) in
theorem torsionFree (O V : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [PComplete p O] [AddCommGroup V] [Module O V] [IsAddTorsionFree V] :
    Module.IsTorsionFree O V := .of_smul_eq_zero fun r v e => or_iff_not_imp_left.2 fun n =>
  sat_of (p := p) (M := ⊥) (fun _ e => (smul_eq_zero.1 ((Submodule.mem_bot O).1 e)).resolve_left (Fact.out : p.Prime).ne_zero) r n v e

theorem exists_linearMap_eq_pow_mul_of_dvr {O V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [PComplete p O] [AddCommGroup V] [Module O[X] V] (_ : IsAddTorsionFree V) [Algebra O[X] R]
    {M : Submodule O[X] V} {f : V → R} (h : Lin M ⊥ f) (sat : ∀ v, p • v ∈ M → v ∈ M) {a : R} {m : ℕ} (nil : ∀ v : V, (.X ^ (m + 1) : O[X]) • v = 0)
    (flat : ∀ b, algebraMap O[X] R .X ^ m * b = 0 → algebraMap O[X] R .X ∣ a * b) : ∃ g : V →ₗ[O[X]] R, ∀ v ∈ M, g v = a ^ (m + 1) * f v := by
  let _ := Module.compHom V (algebraMap O O[X])
  let _ := Algebra.compHom R (algebraMap O O[X])
  have : IsScalarTower O O[X] V := .of_compHom ..
  have : IsScalarTower O O[X] R := .of_compHom ..
  have := torsionFree p O V
  exact h.extend_poly (sat_of (p := p) sat) nil flat

variable [Algebra (Z2 p) R] [HasQuad K] [Algebra (NormalClosureIntegers K)[X] B] [Algebra (NormalClosureIntegers K)[X] R] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] R] {P : Par N} {ρ : GL (Fin N) K → B} (hρ : P.IsSub ρ)
include hρ

section
variable {𝒯 F} {Z : ℤ → (𝒯.G → Pole p (F.Idx N) → B) → R ⧸ maximalIdeal R ^ e} {Θ : MC.𝔸 R 𝒯.G} (h : HasDiag 𝒯 F P ρ Z Θ)
include h

theorem HasDiag.lift : ∃ z : ℤ → (𝒯.G → Pole p (F.Idx N) → B) →+ R, (∀ i a t, z i (integersToAlgebraHom K B a • t) = a • z i t) ∧ (∀ᶠ i in atBot, z i = 0) ∧
    ∀ i t, IsTest F P ρ 𝒯.S t → Ideal.Quotient.mk _ (z i t) = Z i t := by
  suffices ∀ i, ∃ z : (𝒯.G → Pole p (F.Idx N) → B) →+ R, (∀ a t, z (integersToAlgebraHom K B a • t) = a • z t) ∧ ((∀ t, IsTest F P ρ 𝒯.S t → Z i t = 0) → z = 0) ∧
      ∀ t, IsTest F P ρ 𝒯.S t → Ideal.Quotient.mk _ (z t) = Z i t by choose z a b c using this; exact ⟨z, a, h.pole.mono b, c⟩
  intro i
  by_cases n : ∀ t, IsTest F P ρ 𝒯.S t → Z i t = 0
  · exact ⟨0, by simp, fun _ => rfl, fun t h => (n t h).symm⟩
  obtain ⟨M, m, sat⟩ := hρ.exists_saturated_submodule_isTest F 𝒯.S
  let _ := Module.compHom B (integersToAlgebraHom K B)
  have : IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] B := .of_algebraMap_smul fun _ _ => Algebra.smul_def ..
  have := hρ.free
  have := torsionFree p (Z2 p) B
  choose f hf using fun t => Ideal.Quotient.mk_surjective (Z i t)
  obtain ⟨g, k⟩ := Lin.exists_linear (M := M.restrictScalars (Z2 p)) (J := maximalIdeal R ^ e) (f := f) (fun r x a y b => by
    have := h.lin i (algebraMap _ _ r) x y ((m x).1 a) ((m y).1 b)
    simp only [algebraMap_smul, ← hf] at this
    exact Ideal.Quotient.eq.1 this) (sat_of (p := p) sat)
  exact ⟨g.toAddMonoidHom, g.map_smul, n.elim, fun t h => (Ideal.Quotient.eq.2 (k t ((m t).2 h))).trans (hf t)⟩

set_option maxHeartbeats 600000 in
theorem HasDiag.exists_two [IsAddTorsionFree R] {v} (tw : IsTw (R := Z2 p) N 𝒯 F P.s v) {χ : (Z2 p)ˣ →* R} (c : IsCont (maximalIdeal R) χ) (hχ : ∀ z, χ z = P.hiIn R (cen N F z)) :
    ∃ θ, Θ - unit (fun W => MC.measureRingMap (algebraMap (Z2 p) R) (v W)) χ * (maps 𝒯 R).mc θ ∈ (maximalIdeal R ^ e).map (algebraMap R _) ∧
      ∀ (ℓ : 𝒯.E.𝔸 (𝕆 R) →ₗ[𝕆 R] 𝕆 R) ℓ₀, IsCts ℓ → IsCts ℓ₀ → (∀ x, ℓ (𝒯.E.spec (algebraMap (Z2 p) (𝕆 R)) x) = algebraMap (Z2 p) _ (ℓ₀ x)) →
        ∀ k, Ideal.Quotient.mk _ ((ℓ ((maps 𝒯 R).edge θ)).coeff k) = Z k (vec 𝒯 F P ρ ℓ₀) := by
  obtain ⟨z, lin, pole, eq⟩ := h.lift hρ
  refine (exists_theta 𝒯 F hρ e z lin pole).imp fun θ H => ⟨?_, fun ℓ ℓ₀ a b base k => ?_⟩
  · obtain ⟨Q, hQ, rel, d⟩ := diagVec_eq 𝒯 F hρ tw e
    obtain ⟨M, m, -⟩ := hρ.exists_saturated_submodule_isTest F 𝒯.S
    have sm (i) (b : (NormalClosureIntegers K)[X]) (t) (T : IsTest F P ρ 𝒯.S t) :
        Ideal.Quotient.mk (maximalIdeal R ^ e) (z i (b • t)) = Ideal.Quotient.mk _ (algebraMap _ R b) * Ideal.Quotient.mk _ (z i t) := by
      have o := (m 0).1 M.zero_mem
      rw [eq _ _ T, eq _ _ ((m _).1 (M.smul_mem b ((m t).2 T))), ← add_zero (b • t), h.lin _ _ _ _ T o, ← eq _ _ o, map_zero, map_zero, add_zero, Algebra.smul_def]; rfl
    have := (tw.centralMeasure_map_aux R).unit_sub c (algebraMap (NormalClosureIntegers K)[X] R) hQ (J := maximalIdeal R ^ e) fun z => by simpa only [hχ, mul_one, Par.hiIn_one] using (rel z 1).hi R
    rw [← Submodule.add_mem_iff_left _ (Ideal.mul_mem_right ((maps 𝒯 R).mc θ) _ this), sub_mul, sub_add_sub_cancel, MC.mem_map_iff]
    intro U g k
    choose L f hL using fun x => fam_mc 𝒯 U g (MC.measureRingMap (algebraMap (Z2 p) R) x)
    replace H (y) := H _ (f y) (ell 𝒯 U g · y) (fun k x => by
      rw [hL, ← RingHom.comp_apply (maps 𝒯 R).mc, ← diagonalRingHom₂, dia_spec_eq_amap_dia, ← map_mul, cf_apply, MC.measureRingMap, coeff_proj_mapCoeff, MC.𝕆.coeff_map]; rfl) k
    have (i k : ℤ) := ((eq i _ (isTest_diagVec 𝒯 F hρ U g k)).symm.trans (small_of_dvd (p := p) (z i) (pi_dvd_iff.2 fun c => pi_dvd_iff.2 (d U g k c))))
    simp only [map_sum, fun i b k y => sm i b (vec 𝒯 F P ρ (ell 𝒯 U g k y)) (hρ.test_meas F 𝒯.S (isCts_ell 𝒯 U g k y))] at this
    rw [show ∀ x : MC.𝔸 R 𝒯.G, MC.co x U g k = coA U g k x from fun _ => rfl]
    rw [map_sub, ← Ideal.Quotient.eq, Finset.sum_mul, map_sum, map_sum]
    refine (h.eq U g k).trans ?_
    simp only [this]
    refine (finsum_sum_comm _ _ fun b _ => (H _).1.subset (Function.support_mul_subset_right ..)).trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [← mul_finsum' _ _ (H _).1, ← (H _).2, hL, smul_mul_assoc, LinearMap.map_smul]; rfl
  · obtain ⟨L, f, hL⟩ := fam_edge 𝒯 a
    rw [← hL, (H L f (fun k => if k = 0 then ℓ₀ else 0) (fun k x => ?_) k).2, finsum_eq_single _ k fun i n => ?_, if_pos (sub_self k)]
    · exact eq _ _ (hρ.test_meas F 𝒯.S b)
    · obtain ⟨t, V, sum⟩ := vec_sum 𝒯 F hρ e
      rw [if_neg (by omega), small_of_dvd (p := p) (z i) (b := 0) (pi_dvd_iff.2 fun c => pi_dvd_iff.2 fun α => by simpa using sum 0 c α), map_zero, map_zero]
    · rw [hL, Two.Maps.edge_here 𝒯.d_eq, show 𝒯.E.spec (algebraMap R (𝕆 R)) (𝒯.E.spec (algebraMap (Z2 p) R) x) = 𝒯.E.spec (algebraMap (Z2 p) (𝕆 R)) x from
        Edge.map_map _ 𝒯.E.isHom_id 𝒯.E.isHom_id _ 𝒯.E.isHom_id x, base, show algebraMap _ (𝕆 R) (ℓ₀ x) = _ from (MC.𝕆.of_C (algebraMap _ R (ℓ₀ x))).symm, MC.𝕆.coeff_of, PowerSeries.coeff_C]
      split_ifs <;> first | omega | simp
end

set_option maxHeartbeats 600000 in
theorem exists_form [IsAddTorsionFree R] [Algebra (NormalClosureIntegers K)[X] (𝕆 R)] [IsScalarTower (NormalClosureIntegers K)[X] R (𝕆 R)] {Θ : MC.𝔸 R 𝒯.G} {m : ℕ} {a : R}
    (nil : algebraMap (NormalClosureIntegers K)[X] B .X ^ (m + 1) = 0) (flat : ∀ b, algebraMap (NormalClosureIntegers K)[X] R .X ^ m * b = 0 → algebraMap (NormalClosureIntegers K)[X] R .X ∣ a * b)
    {ι : Type} {H : ι → GL (Fin N) K → B} (hH : ∀ j, IsHecke (P.J K) (P.hk ρ 1) (H j)) (n : ι → ℕ) (b : ι → R)
    (h : ∀ e : ℕ, ∃ Z, HasDiag (I := maximalIdeal R ^ e) 𝒯 F P ρ Z Θ ∧
      ∀ j i t, IsTest F P ρ 𝒯.S t → n j * Z i (conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) (H j) t) = b j • Z i t) :
    ∃ (Z : (𝒯.G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] 𝕆 R) (θ : _), HasBdry F P ρ 𝒯.S Z θ ∧ (∀ j, Eig F P ρ 𝒯.S Z (H j) (n j) (algebraMap R _ (b j))) ∧
      ∀ φ, IsCen F P φ → ∃ x : 𝒯.Ext F P.s φ (a ^ (m + 1) • Θ), x.m.edge x.θ = θ := by
  choose Z h eig using h
  obtain ⟨v, tw⟩ := exists_isTw N 𝒯 F (Z2 p) P.s
  obtain ⟨χ, c, hχ⟩ : ∃ χ : (Z2 p)ˣ →* R, IsCont (maximalIdeal R) χ ∧ ∀ z, χ z = P.hiIn R (cen N F z) :=
    have k := isCen_hi F R P
    ⟨⟨⟨fun z => P.hiIn R (cen N F z), by rw [map_one, Par.hiIn_one]⟩, fun _ _ => by simp only [map_mul, k.eq]⟩,
      ⟨.of_compactSpace _, fun e => (k.cont.2 e).comp_continuous (Vec.CoefficientExtension₂.continuous_cen F)⟩, fun _ => rfl⟩
  choose y mc ed using fun e => (h e).exists_two hρ tw c hχ
  replace tw := tw.centralMeasure_map_aux R
  obtain ⟨Θ', eq⟩ := (tw.isUnit c).dvd (a := Θ)
  simp only [eq, ← mul_sub, Ideal.unit_mul_mem_iff_mem _ (tw.isUnit c)] at mc
  obtain ⟨θ, rfl⟩ := exists_mc _ mc
  have (e : ℕ) (t) : ∃ x : 𝕆 R, IsTest F P ρ 𝒯.S t → ∀ k, Ideal.Quotient.mk _ (coO k x) = Z e k t := by
    obtain ⟨z, -, pole, eq⟩ := (h e).lift hρ
    exact ((MC.𝕆.exists_iff (c := (z · t))).2 fun _ => pole.mono fun i h => by simp [h]).imp fun x h T k => (congrArg _ (h k)).trans (eq k t T)
  choose S hS using this
  have near {e : ℕ} {x y : 𝕆 R} (h : ∀ k, Ideal.Quotient.mk (maximalIdeal R ^ e) (coO k x) = Ideal.Quotient.mk _ (coO k y)) : x - y ∈ maximalIdeal _ ^ e :=
    mem_pow.2 fun k => MC.BoundaryRing₂.coeff_sub k x y ▸ Ideal.Quotient.eq.1 (h k)
  obtain ⟨L, lim, -⟩ := exists_limit (𝕆 R) (atTop : Filter ℕ)
  replace lim (x : ℕ → 𝕆 R) (y) (h : ∀ e, x e - y ∈ maximalIdeal _ ^ e) := lim x y fun k => (eventually_ge_atTop k).mono fun e l => Ideal.pow_le_pow_right l (h e)
  have two {x y : ℕ → 𝕆 R} (h : ∀ e, x e - y e ∈ maximalIdeal _ ^ e) : L x = L y := by rw [← sub_eq_zero, ← map_sub]; exact lim _ _ (by simpa using h)
  obtain ⟨M, mem, sat⟩ := hρ.exists_saturated_submodule_isTest F 𝒯.S
  obtain ⟨g, hg⟩ : ∃ g : (𝒯.G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] 𝕆 R, ∀ t ∈ M, g t = algebraMap R _ a ^ (m + 1) * L (S · t) := by
    refine exists_linearMap_eq_pow_mul_of_dvr (p := p) (by have := hρ.free; infer_instance) (fun Q t i u j => sub_eq_zero.2 ?_) sat (fun t => funext₂ fun c α => ?_) fun x z => ?_
    · rw [← algebraMap_smul R Q (L _), ← L.map_smul_of_tower, ← L.map_add]
      refine two fun e => near fun k => ?_
      rw [hS e _ ((mem _).1 (M.add_mem (M.smul_mem Q i) j)), Pi.add_apply, Pi.smul_apply, map_add, LinearMap.map_smul, algebraMap_smul]
      rw [mem] at i j
      rw [(h e).lin _ _ _ _ i j, ← hS e _ i, ← hS e _ j]; rfl
    · rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, map_pow, nil, zero_mul]; rfl
    · rw [IsScalarTower.algebraMap_apply _ R (𝕆 R)] at z ⊢
      rw [← map_pow, ← Algebra.smul_def] at z
      rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span, ← Algebra.smul_def, MC.𝕆.mem_map_iff]
      exact fun k => (MC.𝕆.isLinear_coeff k).map_smul a x ▸ Ideal.mem_span_singleton.2 (flat (coO k x) (by simpa using congrArg (coO k) z))
  have smul (r : R) (x) : (maps 𝒯 R).edge (r • x) = algebraMap R (𝕆 R) r • (maps 𝒯 R).edge x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← away_const (maps 𝒯 R), Two.Maps.edge_away 𝒯.d_eq]
  simp only [mem] at hg
  refine ⟨g, (maps 𝒯 R).edge (a ^ (m + 1) • θ), fun ℓ ℓ₀ u w base => ?_, fun j t T => ?_, fun φ k =>
    ⟨⟨maps 𝒯 R, a ^ (m + 1) • θ, _, tw.isUnit c, tw.supp_unit c, fun α => tw.vec α c k.cont k.supp (by simpa only [hχ] using k.eq), ?_⟩, rfl⟩⟩
  · have T := hρ.test_meas F 𝒯.S w
    rw [hg _ T, smul, ℓ.map_smul, map_pow, smul_eq_mul, lim _ (ℓ ((maps 𝒯 R).edge θ)) fun e => ?_]
    rw [← sub_sub_sub_cancel_right _ _ (ℓ ((maps 𝒯 R).edge (y e))), ← ℓ.map_sub, ← RingHom.map_sub]
    refine sub_mem (near fun k => (hS e _ T k).trans (ed e ℓ ℓ₀ u w base k).symm) ?_
    have := mem_of_mc (J := maximalIdeal R ^ e) (x := θ - y e) (maps 𝒯 R) (by rw [map_sub]; exact mc e)
    rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map] at this
    refine Submodule.smul_induction_on this (fun r i x _ => ?_) fun _ _ a b => ?_
    · rw [smul, ℓ.map_smul]; exact Ideal.mul_mem_right _ _ (map_mem_pow _ (map_nonunit _) i)
    · rw [map_add, map_add]; exact add_mem a b
  · have T' := hρ.test_conv F 𝒯.S (hH j) T
    rw [hg _ T, hg _ T', mul_left_comm, mul_left_comm (algebraMap R _ (b j)), ← nsmul_eq_mul, ← Algebra.smul_def, ← map_nsmul, ← L.map_smul_of_tower]
    refine congrArg _ (two fun e => near fun k => ?_)
    rw [Pi.smul_apply, Pi.smul_apply, map_nsmul, map_nsmul, LinearMap.map_smul, hS e _ T', nsmul_eq_mul, eig e j k t T, ← hS e _ T]; rfl
  · rw [eq, Algebra.smul_def, Algebra.smul_def, map_mul, mc_const, mul_left_comm]

end ArtinAllFields.EF.An.Diag
