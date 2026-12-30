import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.ContinuousForms
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.CentralMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Subquotient
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Extension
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
open Two.Aux
open scoped EF.Op.Weak
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]

scoped instance alg : Algebra (𝕆 R) (Two 𝒯.E R) := (maps 𝒯 R).away.toAlgebra
scoped instance tower : IsScalarTower R (𝕆 R) (Two 𝒯.E R) := .of_algebraMap_eq fun a => (away_const _ a).symm

def Fam (L : Two 𝒯.E R →ₗ[𝕆 R] 𝕆 R) : Prop := ∀ k, IsContinuousForm₂ 𝒯 (coO k ∘ₗ L.restrictScalars R)

theorem coeff_mono (L : Two 𝒯.E R →ₗ[𝕆 R] 𝕆 R) (k i c x) :
    (L (Two.of _ _ (mono R i c) * (maps 𝒯 R).here x)).coeff k = (L ((maps 𝒯 R).here (𝒯.E.univ R c * x))).coeff (k - i) := by
  rw [← MC.BoundaryRing₂.coeff_shift, mul_comm (L _), ← smul_eq_mul _ (L _), ← L.map_smul, mono, RingHom.map_mul, RingHom.map_mul, ← (maps 𝒯 R).away_of, ← mapCoeff_of PowerSeries.C, ← (maps 𝒯 R).here_of,
    mul_assoc, (MC.𝕆.of R).map_pow]; rfl

theorem fam_mc (U q) (v : MC.𝔸 R 𝒯.G) : ∃ L, Fam 𝒯 L ∧ ∀ x, L x = cf U q (v * (maps 𝒯 R).mc x) := by
  refine ⟨cf U q ∘ₗ .mulLeft _ v ∘ₗ (AlgHom.mk (maps 𝒯 R).mc ((maps 𝒯 R).mc_away 𝒯.d_eq)).toLinearMap, fun k => ⟨fun e => ?_, fun x e => ?_⟩, fun _ => rfl⟩
  · exact (coeff_small (𝕆 R) U e).imp fun n h x m => mem_pow.1 (h _ (Ideal.mul_mem_left _ v (map_mem_pow _ (mc_le (maps 𝒯 R)) m)) q) k
  refine (small_inc (e := e) U (cf U q ∘ₗ .mulLeft _ v ∘ₗ .mulRight _ ((maps 𝒯 R).mc x)) (fun a z => by simp [cf_apply, z]) k).imp fun j h a m => ?_
  change coO k (cf U q (v * (maps 𝒯 R).mc _)) ∈ _
  have := (tw_bij R 𝒯.d).2.isLocalHom
  rw [(maps 𝒯 R).mc.map_mul, mc_of]; exact h _ (map_mem_pow _ (map_nonunit (tw R 𝒯.d)) m)

theorem fam_edge {ℓ : 𝒯.E.𝔸 (𝕆 R) →ₗ[𝕆 R] 𝕆 R} (c : IsCts ℓ) : ∃ L, Fam 𝒯 L ∧ ∀ x, L x = ℓ ((maps 𝒯 R).edge x) := by
  refine ⟨ℓ ∘ₗ (AlgHom.mk (maps 𝒯 R).edge ((maps 𝒯 R).edge_away 𝒯.d_eq)).toLinearMap, fun k => ⟨fun e => ?_, fun x e => ?_⟩, fun _ => rfl⟩
  · refine (c e).1.imp fun n h x m => mem_pow.1 (h _ (map_mem_pow (maps 𝒯 R).edge (Ideal.map_le_iff_le_comap.2 fun a m => ?_) m)) k
    rw [Ideal.mem_comap, Ideal.mem_comap, Two.Maps.edge_of]; exact (map_edge 𝒯.E R).le (Ideal.mem_map_of_mem _ m)
  obtain ⟨U, u⟩ := (c e).2 ((maps 𝒯 R).edge x)
  refine (small_inc (e := e) U (ℓ ∘ₗ .mulRight _ ((maps 𝒯 R).edge x) ∘ₗ (IsScalarTower.toAlgHom ..).toLinearMap) (fun a z => u a ((Iwasawa.ker_proj U).le z)) k).imp fun j h a m => ?_
  change coO k (ℓ ((maps 𝒯 R).edge _)) ∈ _
  rw [(maps 𝒯 R).edge.map_mul, Two.Maps.edge_of]; exact h a m

def ell (U : OpenSubgroup 𝒯.G) (g : 𝒯.G) (k : ℤ) (v : MC.𝔸 R 𝒯.G) : 𝒯.E.𝔸 R →ₗ[R] R := coA U g k ∘ₗ .mulLeft R v ∘ₗ (AlgHom.mk (diagonalRingHom₂ 𝒯 R) (dia_algebraMap 𝒯)).toLinearMap

theorem ell_apply (U g k) (v : MC.𝔸 R 𝒯.G) (x) : ell 𝒯 U g k v x = (cf U g (v * (maps 𝒯 R).mc ((maps 𝒯 R).here x))).coeff k := rfl

theorem isCts_ell (U g k) (v : MC.𝔸 R 𝒯.G) : IsCts (ell 𝒯 U g k v) := fun e => by
  obtain ⟨L, c, h⟩ := fam_mc 𝒯 U g v
  simp only [ell_apply, ← h]
  refine ⟨((c k).nil e).imp fun n h x m => h _ (map_mem_pow _ (here_le 𝒯 R) m), fun x => ((c k).small ((maps 𝒯 R).here x) e).elim fun j h =>
    (cont_univ (PowerSeries R) 𝒯.G j).imp fun V u a m => ?_⟩
  rw [(maps 𝒯 R).here.map_mul, Two.Maps.here_of]
  exact h _ (Ideal.mem_comap.1 (augIdeal_le.2 (fun g m => by rw [Ideal.mem_comap, map_sub, map_one, mapCoeff_of]; exact u g m) m))

variable [Algebra (Z2 p) R]

variable (R) in
theorem null_meas (s) (V : Set (GL (Fin N) K)) : Tendsto (meas F s 𝒯.S R · V) cofinite (𝓝 0) := by
  have m := EF.Op.isMeas F s N 𝒯.S R
  by_cases t : Kron.IsTest .univ V
  · exact Tendsto.congr (fun α => (EF.Op.adic_ite (m.dist α) t 1).trans (mul_one _)) (EF.Op.LocalMeasure.null_mu F s 𝒯.S R (.of_isSchwartz (.ite t 1)))
  · simpa only [m.junk _ _ t] using tendsto_const_nhds

theorem pole_ell (U g) (v : MC.𝔸 R 𝒯.G) (s) (V : Set (GL (Fin N) K)) (e : ℕ) : ∀ᶠ k in atBot, ∀ c α, ell 𝒯 U g k v (𝒯.E.univ R c * meas F s 𝒯.S R α V) ∈ maximalIdeal R ^ e := by
  obtain ⟨L, f, h⟩ := fam_mc 𝒯 U g v
  obtain ⟨t, out, -⟩ := (exists_sum 𝒯 (null_meas 𝒯 F R s V) 0).choose_spec _ (f 0) e
  choose j hj using fun α => (f 0).small ((maps 𝒯 R).here (meas F s 𝒯.S R α V)) e
  filter_upwards [eventually_le_atBot (-(t.sup j : ℕ) : ℤ)] with k l c α
  rw [ell_apply, ← h, show k = 0 - (-k).toNat by omega, ← coeff_mono]
  by_cases m : α ∈ t
  exacts [hj α _ (mono_mem ((Finset.le_sup m).trans (by omega)) c), out α m _]

theorem finsum_of_range {A : Type} [AddCommGroup A] {f : ℤ → A} {n : ℕ} {y} (z : ∀ i < -(n : ℤ), f i = 0) (h : ∀ᶠ j in atTop, y = ∑ i ∈ .range j, f ((i : ℕ) - n)) :
    f.support.Finite ∧ y = ∑ᶠ i, f i := by
  obtain ⟨j, h⟩ := eventually_atTop.1 h
  have : f.support ⊆ (Finset.range j).image fun i : ℕ => (i - n : ℤ) := fun i m => by
    obtain ⟨i, rfl⟩ : ∃ k : ℕ, i = k - n := ⟨(i + n).toNat, by have := mt (z i) m; omega⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (not_le.1 fun l => m (by simpa [Finset.sum_range_succ, ← h i l] using h (i + 1) (by omega))))
  exact ⟨(Finset.finite_toSet _).subset this, by rw [finsum_eq_sum_of_support_subset _ this, Finset.sum_image fun _ _ _ _ => by simp, ← h j le_rfl]⟩

variable [HasQuad K] [Algebra (NormalClosureIntegers K)[X] B] (P : Par N) (ρ : GL (Fin N) K → B)

def vec (ℓ : 𝒯.E.𝔸 (Z2 p) →ₗ[Z2 p] Z2 p) (c : 𝒯.G) (α : Pole p (F.Idx N)) : B :=
  padicIntegral p (fun V => integersToAlgebraHom K B (ℓ ((𝒯.E.univ (Z2 p) c : 𝒯.E.𝔸 (Z2 p)) * meas F P.s 𝒯.S (Z2 p) α V))) (P.hk ρ 1)

variable {P ρ} (hρ : P.IsSub ρ)
include hρ

theorem vec_sum (e : ℕ) : ∃ (t : Finset B) (V : B → _), ∀ ℓ c α,
    (p : B) ^ e ∣ vec 𝒯 F P ρ ℓ c α - ∑ b ∈ t, integersToAlgebraHom K B (ℓ ((𝒯.E.univ (Z2 p) c : 𝒯.E.𝔸 (Z2 p)) * meas F P.s 𝒯.S (Z2 p) α (V b))) * b :=
  let ⟨g, s, k⟩ := step_heckeFunction hρ e
  ⟨_, (g ⁻¹' {·}), fun ℓ _ α => (step_heckeFunction hρ).pow_dvd_padicIntegral_sub_sum (isPadicallyComplete_of_isAdicComplete hρ.complete) (integersToAlgebraHom K B) ((((EF.Op.isMeas F P.s N 𝒯.S _).dist α).const_mul _).map ℓ.toAddMonoidHom) s k⟩

theorem exists_theta [IsAddTorsionFree R] (e : ℕ) (z : ℤ → (𝒯.G → Pole p (F.Idx N) → B) →+ R) (lin : ∀ i a t, z i (integersToAlgebraHom K B a • t) = a • z i t) (pole : ∀ᶠ i in atBot, z i = 0) :
    ∃ θ, ∀ L, Fam 𝒯 L → ∀ ℓ : ℤ → 𝒯.E.𝔸 (Z2 p) →ₗ[Z2 p] Z2 p, (∀ k x, (L ((maps 𝒯 R).here (𝒯.E.spec (algebraMap (Z2 p) R) x))).coeff k = algebraMap _ R (ℓ k x)) → ∀ k,
      (fun i => Ideal.Quotient.mk (maximalIdeal R ^ e) (z i (vec 𝒯 F P ρ (ℓ (k - i))))).support.Finite ∧
      Ideal.Quotient.mk (maximalIdeal R ^ e) ((L θ).coeff k) = ∑ᶠ i, Ideal.Quotient.mk _ (z i (vec 𝒯 F P ρ (ℓ (k - i)))) := by
  obtain ⟨n, pole⟩ : ∃ n : ℕ, ∀ i < -(n : ℤ), z i = 0 := (eventually_atBot.1 pole).elim fun n h => ⟨(-n).toNat, fun i _ => h i (by omega)⟩
  obtain ⟨t, V, sum⟩ := vec_sum 𝒯 F hρ e
  choose θ h using fun b => exists_rep 𝒯 (null_meas 𝒯 F R P.s (V b)) fun i =>
    { toFun w := z (i - n) fun c α => integersToAlgebraHom K B (w α c) * b
      map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul]; exact (z _).map_add _ _
      map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]; exact lin .. }
  obtain ⟨y, hy⟩ := ((MC.BoundaryRing₂.isUnit_of_X (R := R)).pow n).smul_bijective.2 (∑ b ∈ t, θ b)
  refine ⟨y, fun L f ℓ base k => finsum_of_range (n := n) (fun i l => by rw [pole i l]; rfl) ?_⟩
  filter_upwards [t.eventually_all.2 fun b _ => h b _ (f (k + n)) (fun i α c => ℓ (k - (i - n)) ((𝒯.E.univ (Z2 p) c : 𝒯.E.𝔸 (Z2 p)) * meas F P.s 𝒯.S (Z2 p) α (V b)))
    (fun α i c => (coeff_mono 𝒯 L ..).trans (by
      rw [← base, map_mul (𝒯.E.spec _), spec_meas, sub_sub_eq_add_sub, show 𝒯.E.spec (algebraMap (Z2 p) R) (𝒯.E.univ (Z2 p) c) = 𝒯.E.univ R c from
        ((𝒯.E.extends_spec _).eq _).trans (congrArg _ (mapCoeff_of _ c))])) e] with j H
  rw [show (L y).coeff k = (coO (k + n) ∘ₗ L.restrictScalars R) (∑ b ∈ t, θ b) by
    rw [← hy]; change _ = (L (_ • y)).coeff _; rw [L.map_smul, smul_eq_mul, mul_comm, MC.BoundaryRing₂.coeff_shift, add_sub_cancel_right], map_sum, map_sum, Finset.sum_congr rfl H, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ← map_sum]
  exact (small_of_dvd (p := p) _ (pi_dvd_iff.2 fun c => pi_dvd_iff.2 fun α => by simp only [Pi.sub_apply, Finset.sum_apply]; exact sum _ c α)).symm

theorem map_diagVec {W : Type} [AddCommGroup W] [Module (Z2 p) W] (q : B →+ W) (lin : ∀ a b, q (integersToAlgebraHom K B a * b) = a • q b) (nil : ∀ b, p ^ e • q b = 0) (U g k c α) :
    q (diagVec 𝒯 F P ρ U g k c α) = ArtinAllFields.Cx.integ (fun V => (inf 𝒯 (Z2 p) ((𝒯.E.univ (Z2 p) c : 𝒯.E.𝔸 (Z2 p)) * EF.Op.meas F P.s 𝒯.S (Z2 p) α V)).coeff k)
      fun x : GL (Fin N) K => if c / 𝒯.S.π x.det / g ∈ U then q (P.hk ρ 1 x) else 0 := by
  have s := (smooth_mk (N := N) 𝒯 U).comp (↑c / · = ↑g)
  simp only [Function.comp_def, ← QuotientGroup.mk_div, QuotientGroup.eq_iff_div_mem, OpenSubgroup.mem_toSubgroup] at s
  refine (((step_heckeFunction hρ).ite s).map_pint_eq_integ q nil (isPadicallyComplete_of_isAdicComplete hρ.complete) lin
    (((((EF.Op.isMeas F P.s N 𝒯.S _).dist α).const_mul _).map (inf 𝒯 (Z2 p)).toAddMonoidHom).map (coO k).toAddMonoidHom)).trans ?_
  simp only [apply_ite q, map_zero]; rfl

theorem diagVec_eq {v} (h : IsTw (R := Z2 p) N 𝒯 F P.s v) (e : ℕ) : ∃ (Q : (Z2 p)ˣ → (NormalClosureIntegers K)[X]) (hQ : IsSch .univ Q), (∀ z x, Rel e P (Q z) x (cen N F z * x)) ∧
    ∀ U g k c α, (p : B) ^ e ∣ diagVec 𝒯 F P ρ U g k c α - (∑ b ∈ hQ.finite.toFinset, b • vec 𝒯 F P ρ (ell 𝒯 U g k (v (Q ⁻¹' {b})))) c α := by
  obtain ⟨n, hn⟩ := pow_dvd_heckeFunction_sub_smul_of_rel hρ
  obtain ⟨Q, hQ, rel⟩ := exists_rel F P (e + n)
  replace hQ : IsSch .univ Q := EF.Op.LocalMeasure.isSch_of_isLocallyConstant hQ
  refine ⟨Q, hQ, fun z x f ω => (rel z x f ω).trans (Circ.qle (by omega)), fun U g k c α => ?_⟩
  obtain ⟨W, _, _, q, ker⟩ : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (NormalClosureIntegers K)[X] W) (q : B →ₗ[(NormalClosureIntegers K)[X]] W), ∀ {a b}, q a = q b ↔ (p : B) ^ e ∣ a - b :=
    ⟨_, _, _, Submodule.mkQ _, (Submodule.Quotient.eq _).trans (mem_iff_dvd (NormalClosureIntegers K)[X])⟩
  let _ := Module.compHom W (Polynomial.C.comp (algebraMap (Z2 p) (NormalClosureIntegers K)))
  have : SMulCommClass (NormalClosureIntegers K)[X] (Z2 p) W := ⟨fun a _ => smul_comm a (Polynomial.C (R := NormalClosureIntegers K) _)⟩
  have lin (a b) : q (integersToAlgebraHom K B a * b) = a • q b := (congrArg q (Algebra.smul_def ..).symm).trans (q.map_smul ..)
  have nil (b) : p ^ e • q b = 0 := by rw [← map_nsmul, ← q.map_zero, ker]; simp
  have s := (step_heckeFunction hρ).isSchwartz_comp_of_step q.toAddMonoidHom nil
  replace s : IsSch (Vec.cpt K N) fun x => q (P.hk ρ 1 x) := ⟨s.1, s.2, Function.support_subset_iff'.2 fun x n => by rw [heckeFunction_eq_zero_of_not_mem_compact n, map_zero]⟩
  refine ker.1 ((map_diagVec 𝒯 F hρ q.toAddMonoidHom lin nil ..).trans (.trans (finsum_congr fun w => ?_)
    ((h.integ_nu α ((coA U g k).toAddMonoidHom.comp (.mulLeft (diagonalRingHom₂ 𝒯 (Z2 p) (𝒯.E.univ (Z2 p) c)))) s hQ fun z x => (ker.2 (hn _ _ _ _ (rel z x))).trans (q.map_smul ..)).trans ?_)))
  · obtain rfl | n := eq_or_ne w 0
    · rw [smul_zero, smul_zero]
    refine congrArg (MC.𝕆.coeff k · • w) (.trans (congrArg (fun V => inf 𝒯 _ (_ * meas F P.s 𝒯.S _ α V)) ?_) (proj_nu 𝒯 F _ P.s α (s.fibre n) U c g).symm)
    ext x; by_cases m : c / 𝒯.S.π x.det / g ∈ U <;> simp [m, n.symm]
  · simp only [Finset.sum_apply, Pi.smul_apply, map_sum, q.map_smul]
    refine Finset.sum_congr rfl fun b _ => congrArg _ (.trans ?_ ((step_heckeFunction hρ).map_pint_eq_integ q.toAddMonoidHom nil (isPadicallyComplete_of_isAdicComplete hρ.complete) lin
      ((((EF.Op.isMeas F P.s N 𝒯.S _).dist α).const_mul _).map (ell 𝒯 U g k (v (Q ⁻¹' {b}))).toAddMonoidHom)).symm)
    exact congrArg (ArtinAllFields.Cx.integ · _) (funext fun V => congrArg (coA U g k) ((mul_left_comm ..).trans (congrArg (v _ * ·) ((diagonalRingHom₂ 𝒯 _).map_mul ..).symm)))

theorem isTest_diagVec (U g k) : IsTest F P ρ 𝒯.S (diagVec 𝒯 F P ρ U g k) := by
  refine isTest_of_near (isPadicallyComplete_of_isAdicComplete hρ.complete) (fun e => ?_) fun b h => hρ.complete.haus' b fun e => SModEq.zero.2 ((mem_iff_dvd _).2 (h e))
  obtain ⟨v, h⟩ := exists_isTw N 𝒯 F (Z2 p) P.s
  obtain ⟨Q, _, -, d⟩ := diagVec_eq 𝒯 F hρ h e
  obtain ⟨M, m, -⟩ := hρ.exists_saturated_submodule_isTest F 𝒯.S
  exact ⟨_, (m _).1 (M.sum_mem fun b _ => M.smul_mem b ((m _).2 (hρ.test_meas F 𝒯.S (isCts_ell 𝒯 U g k (v (Q ⁻¹' {b})))))), d U g k⟩

theorem pole_diagVec (U g) (e : ℕ) : ∀ᶠ k in atBot, ∀ c α, (p : B) ^ e ∣ diagVec 𝒯 F P ρ U g k c α := by
  obtain ⟨v, h⟩ := exists_isTw N 𝒯 F (Z2 p) P.s
  obtain ⟨Q, hQ, -, d⟩ := diagVec_eq 𝒯 F hρ h e
  obtain ⟨t, V, sum⟩ := vec_sum 𝒯 F hρ e
  filter_upwards [hQ.finite.toFinset.eventually_all.2 fun a _ => t.eventually_all.2 fun b _ => pole_ell 𝒯 F U g (v (Q ⁻¹' {a})) P.s (V b) e] with k H c α
  simp only [dvd_iff_dvd_of_dvd_sub (d U g k c α), Finset.sum_apply, Pi.smul_apply]
  refine Finset.dvd_sum fun a i => ?_
  rw [Algebra.smul_def]
  refine dvd_left ((dvd_iff_dvd_of_dvd_sub (sum ..)).2 (Finset.dvd_sum fun b j => Dvd.dvd.mul_right ?_ b)) _
  rw [← map_natCast (integersToAlgebraHom K B), ← map_pow]; refine map_dvd _ ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← Vec.maximalIdeal_Z2]; exact H a i b j c α

end ArtinAllFields.EF.An.Diag
