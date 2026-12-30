import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.GhostComponents.Presentation
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.GhostComponents.NilpotentPoints
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.FlatSections
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic

open NumberField MvPolynomial Filter
noncomputable section
namespace TranscendenceDegreeOne.E.GW
open MumfordTateTateForms.LG Classical MumfordTateTateForms.AW PeriodBoundConeSystems
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
theorem map_tensorPower_apply {r m : ℕ} {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (A : Matrix (Fin m) (Fin m) S) (x : (Fin r → Fin m) → S) (t) :
    f (slotwiseTensorAction (fun _ => A) x t) = slotwiseTensorAction (fun _ => A.map f) (fun s => f (x s)) t := by simp [slotwiseTensorAction]
def satur {S : Type} [CommRing S] (R : Subring S) : Subring S where
  carrier := {f | ∃ m : ℕ, m ≠ 0 ∧ m * f ∈ R}
  mul_mem' := fun ⟨i, a, b⟩ ⟨j, c, d⟩ => ⟨i * j, mul_ne_zero a c, by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_mem b d⟩
  add_mem' := fun ⟨i, a, b⟩ ⟨j, c, d⟩ => ⟨i * j, mul_ne_zero a c, by
    convert add_mem (mul_mem (natCast_mem R j) b) (mul_mem (natCast_mem R i) d) using 1; push_cast; ring⟩
  neg_mem' := fun ⟨i, a, b⟩ => ⟨i, a, by simpa using b⟩
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
theorem fac_ne (β : Fin n →₀ ℕ) : fac β ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _
theorem fac_add (α β : Fin n →₀ ℕ) : fac (β + α) = (∏ i, (β i + α i).choose (α i)) * fac β * fac α := by
  simp only [fac, ← Finset.prod_mul_distrib, Nat.add_choose_mul_factorial_mul_factorial, Finsupp.add_apply]
def cA (h : Φ.Fam l) : ℂ →+* AnalyticFunctionRing h := (cst Φ).codRestrict _ (const_mem_analyticSubring h)
def Fr (h : Φ.Fam l) (B : Mx g ℂ) : Mx g (AnalyticFunctionRing h) := Matrix.of (fun a a' => (⟨fun τ => Φ.per τ a a', isAnalytic_restrict h (h.an.2.1 a a')⟩ : AnalyticFunctionRing h)) * B.map (cA h)
def eA (h : Φ.Fam l) (τ : Φ.T) : AnalyticFunctionRing h →+* ℂ := (Pi.evalRingHom _ τ).comp (AnalyticFunctionRing h).subtype
theorem Fr_ev (h : Φ.Fam l) (B) (τ : Φ.T) : (Fr h B).map (eA h τ) = Φ.per τ * B := by rw [Fr, Matrix.map_mul]; rfl
theorem Fr_ser (h : Φ.Fam l) (B) (τ : Φ.T) (a a') : serHom h τ (Fr h B a a') = Φ.ser τ fun y => (Φ.per y * B) a a' := by
  rw [← ser_res h _ τ.2]
  exact congrArg (fun f => Φ.ser τ (ext Φ f)) (funext fun y => congrFun (congrFun (Fr_ev h B y) a) a')
theorem exists_nabla_of_family (h : Φ.Fam l) {u} (hu : IsFlatFrameDerivatives (Φ := Φ) (K := K) u) (δ) (α : Fin n →₀ ℕ) : ∃ (m : ℕ) (r : Matrix (TensorIndex₃ g δ) (TensorIndex₃ g δ) (RegK Φ K)), m ≠ 0 ∧
    ∀ z (D : NodeJetData Φ K z) (e : TensorCoordinates₂ g δ K) t β, m * ((∏ i, (β i + α i).choose (α i) : ℕ) * MvPowerSeries.coeff (β + α) (D.f e t)) =
      MvPowerSeries.coeff β (∑ t', D.s (r t t') * D.f e t') := by
  let U : Mx g (PS n (satur (RegK Φ K))) := fun a a' β => ⟨fun τ => MvPowerSeries.coeff β (serHom h τ (Fr h (Φ.per τ)⁻¹ a a')), fac β, fac_ne β, by
    convert (u β a a').2 using 1
    funext τ
    rw [hu, ← Fr_ser h]; rfl⟩
  choose m m0 hm using fun x : TensorIndex₃ g δ × TensorIndex₃ g δ => (MvPowerSeries.coeff α (∏ s, U (x.1 s) (x.2 s))).2
  have hr : ∀ x : TensorIndex₃ g δ × TensorIndex₃ g δ, ((∏ x, m x : ℕ) : BaseFunction Φ) * (MvPowerSeries.coeff α (∏ s, U (x.1 s) (x.2 s))).1 ∈ RegK Φ K := fun x => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ x), Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ _) (hm x)
  refine ⟨∏ x, m x, fun t t' => ⟨_, hr (t, t')⟩, Finset.prod_ne_zero_iff.2 fun x _ => m0 x, fun z D e t β => ?_⟩
  generalize ∏ x, m x = M at hr
  let G : TensorCoordinates₂ g δ (AnalyticFunctionRing h) := slotwiseTensorAction (fun _ => Fr h (Φ.per z)⁻¹) fun t => cA h (e t)
  have c : ∀ (τ : Φ.T) x, serHom h τ (cA h x) = .C x := fun τ x => ser_cst h x τ
  have g0 : ∀ t, serHom h z (G t) = Cx.toC (D.f e t) := fun t => by
    rw [map_tensorPower_apply, NodeJetData.f, map_tensorPower_apply]
    congr 1
    · funext _; ext1 a a'; exact (Fr_ser h _ _ a a').trans (D.J_eq a a').symm
    · funext s; rw [c, MvPowerSeries.map_C]; rfl
  have g1 : ∀ (τ : Φ.T), G = slotwiseTensorAction (fun _ => Fr h (Φ.per τ)⁻¹) fun t => cA h (eA h τ (G t)) := fun τ => by
    have : Fr h (Φ.per z)⁻¹ = Fr h (Φ.per τ)⁻¹ * (Φ.per τ * (Φ.per z)⁻¹).map (cA h) := by
      rw [Fr, Fr, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul_cancel_left _ _ (per_det h τ.2).isUnit]
    refine (congrArg (fun A => slotwiseTensorAction (fun _ => A) _) this).trans ((tensorPower_mul₃ _ _ _).trans (congrArg _ (funext fun s => ?_)))
    rw [map_tensorPower_apply (eA h τ), Fr_ev, map_tensorPower_apply]; rfl
  let R : TensorIndex₃ g δ → AnalyticFunctionRing h := fun t' => ⟨_, regularSubring_le_analyticSubring h (hr (t, t'))⟩
  have g2 : (M : AnalyticFunctionRing h) * ⟨_, coordDeriv_mem_analyticSubring h α (G t).2⟩ = fac α * ∑ t', R t' * G t' := Subtype.ext (funext fun τ => by
    have k : ∀ t' : TensorIndex₃ g δ, eA h τ (R t') = M * MvPowerSeries.coeff α (∏ s, serHom h τ (Fr h (Φ.per τ)⁻¹ (t s) (t' s))) := fun t' =>
      by
        have := MvPowerSeries.coeff_map ((Pi.evalRingHom (fun _ => ℂ) τ).comp (satur (RegK Φ K)).subtype) α (∏ s, U (t s) (t' s))
        rw [map_prod] at this
        exact congrArg ((M : ℂ) * ·) this.symm
    show (M : ℂ) * (fac α * MvPowerSeries.coeff α (serHom h τ (G t))) = eA h τ (fac α * ∑ t', R t' * G t')
    rw [map_mul, map_natCast, map_sum, congrFun (g1 τ) t, slotwiseTensorAction, map_sum, map_sum, mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun t' _ => ?_)
    rw [map_mul (serHom h τ), map_mul (eA h τ), c, MvPowerSeries.coeff_mul_C, k, map_prod, mul_assoc])
  have g3 : (fac β : ℂ) * MvPowerSeries.coeff β (serHom h z ⟨_, coordDeriv_mem_analyticSubring h α (G t).2⟩) = fac (β + α) * MvPowerSeries.coeff (β + α) (serHom h z (G t)) :=
    congrFun (coordinateDeriv_coordinateDeriv h β α (G t).2) z
  have g4 := congrArg (fun x => MvPowerSeries.coeff β (serHom h z x)) g2
  simp only [← nsmul_eq_mul, map_nsmul] at g4
  simp only [nsmul_eq_mul] at g4
  have g5 : serHom h z (∑ t', R t' * G t') = Cx.toC (∑ t', D.s ⟨_, hr (t, t')⟩ * D.f e t') := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [map_mul, map_mul, g0, D.s_eq]; rfl
  refine (algebraMap K ℂ).injective (mul_left_cancel₀ (a := ((fac α * fac β : ℕ) : ℂ)) (by exact_mod_cast mul_ne_zero (fac_ne α) (fac_ne β)) ?_)
  rw [g0, fac_add, MvPowerSeries.coeff_map] at g3
  rw [g5, MvPowerSeries.coeff_map] at g4
  rw [map_mul, map_mul, map_natCast, map_natCast]
  push_cast at g3 ⊢
  linear_combination M * -g3 + fac β * g4
variable {v : Plc K} {L : Lcl v} {z : Φ.T} {D : NodeJetData Φ K z}
abbrev WittSeriesIdeal (n : ℕ) (v : Plc K) (w M : ℕ) : Ideal (WittVector v.p.1 (PS n v.k)) := VI _ _ w ⊔ Ideal.span (Set.range fun i => WittVector.teichmuller _ (.X i ^ M))
theorem mem_one {q : ℕ} [Fact q.Prime] {S : Type} [CommRing S] {x : WittVector q S} : x ∈ VI q S 1 ↔ WittVector.constantCoeff x = 0 := by
  simp [mem_verschiebungIdeal_iff]
theorem ex_psi (E : JetsIntegralAt L D) (w M : ℕ) : ∃ ψ : PS n L.O →+* _ ⧸ WittSeriesIdeal n v w M, (∀ P, ψ (pat E.y P) = Ideal.Quotient.mk _ (E.te P)) ∧ (∀ F, Van (M + w) F → ψ F = 0) ∧
    ∀ F, Ideal.Quotient.mk _ (WittVector.teichmuller _ (L.dn F)) - ψ F ∈ (VI _ _ 1).map (Ideal.Quotient.mk (WittSeriesIdeal n v w M)) := by
  let π := Ideal.Quotient.mk (WittSeriesIdeal n v w M)
  let s := (WittVector.map (MvPowerSeries.C (σ := Fin n))).comp L.s
  have s0 : ∀ a, WittVector.constantCoeff (s a) = .C (L.ρ a) := fun a => by simp [s, L.s_eq]
  have x0 : ∀ i, π (WittVector.teichmuller _ (.X i)) ^ M = 0 := fun i => by
    rw [← map_pow, ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
  have nil : ∀ i, π (WittVector.teichmuller _ (.C (L.ρ (E.y i)) + .X i) - s (E.y i)) ^ (M + w) = 0 := fun i => by
    rw [← add_sub_cancel (WittVector.teichmuller _ (MvPowerSeries.X i)) (_ - _), map_add]
    refine (Commute.all _ _).add_pow_add_eq_zero_of_pow_eq_zero (x0 i) ?_ |> fun k => pow_eq_zero_of_le (Nat.sub_le _ 1) k
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (pow_mem_verschiebungIdeal (q0 v) (mem_one.2 (by rw [map_sub, map_sub, s0]; simp)) w))
  obtain ⟨ψ, a, b⟩ := ex_ev (M + w) (π.comp s) _ nil
  have c : ∀ P, ψ (pat E.y P) = π (E.te P) := fun P => DFunLike.congr_fun (ringHom_ext (f := ψ.comp (pat E.y).toRingHom) (g := π.comp (eval₂Hom s _))
    (fun x => (congrArg ψ (taylorAt_C _ x)).trans ((a x).trans (congrArg π (eval₂Hom_C _ _ _).symm))) fun i => by simp [taylorAt_X, a, b]) P
  have d := fun F => van_span (L := M + w) (F := F) ψ fun i => by rw [b, nil]
  refine ⟨ψ, c, d, fun F => ?_⟩
  let π' := Ideal.Quotient.mk ((VI _ _ 1).map π)
  have k : RingHom.ker (WittVector.constantCoeff (p := v.p.1) (R := PS n v.k)) ≤ RingHom.ker (π'.comp π) := fun x m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (mem_one.2 m))
  have su : Function.Surjective (WittVector.constantCoeff (p := v.p.1) (R := PS n v.k)) := fun x => ⟨.teichmuller _ x, rfl⟩
  have e := RingHom.liftOfSurjective_comp_apply _ su ⟨_, k⟩
  generalize RingHom.liftOfSurjective _ su ⟨_, k⟩ = θ at e
  have e' : ∀ x, θ x = π' (π (.teichmuller _ x)) := fun x => e (.teichmuller _ x)
  obtain ⟨P, hP⟩ := ex_trunc (M + w) F
  have p1 := van_span (θ.comp L.dn) (fun i => by
    rw [RingHom.comp_apply, MvPowerSeries.map_X, e', ← map_pow, pow_add, x0, zero_mul, map_zero]) hP
  have p2 := d _ hP
  have p3 : (θ.comp L.dn).comp coeToMvPowerSeries.ringHom = (π'.comp ψ).comp coeToMvPowerSeries.ringHom := ringHom_ext
    (fun x => by simpa [a, s0] using e (s x)) fun i => by
      have := e (WittVector.teichmuller _ (.C (L.ρ (E.y i)) + .X i) - s (E.y i))
      rw [map_sub, s0] at this
      simpa [b] using this
  rw [map_sub, sub_eq_zero] at p1 p2
  exact Ideal.Quotient.eq.1 ((e' _).symm.trans (p1.trans ((DFunLike.congr_fun p3 P).trans (congrArg π' p2.symm))))
theorem s_of (E : JetsIntegralAt L D) {f F} (e : Φ.ser z (ext Φ f.1) = Cx.toC (L.up F)) : E.s f = F := MvPowerSeries.ext fun β =>
  Subtype.ext ((algebraMap K ℂ).injective (by simpa [← D.s_eq, ← E.s_eq] using congrArg (MvPowerSeries.coeff β) e))
theorem exists_wittVector_regular_function [Fact l.Prime] (h : Std Φ K l) (k : MumfordTateTateForms.ee (1 / (16 * l)) ∈ K) (w) (r : RegK Φ K) : ∃ C, ∀ (v : Plc K) (L : Lcl v), ∃ x, FD v.p.1 w (RegularFunctionsOfLinearDegree Φ K) C x ∧
    ∀ z (D : NodeJetData Φ K z) (E : JetsIntegralAt L D) M, Ideal.Quotient.mk _ (WittVector.map (L.dn.comp E.s) x) = (ex_psi E w M).choose (E.s r) := by
  obtain ⟨fil, κ, y, hκ, hy, -, H⟩ := regular_functions_from_approx_generators _ _ _ l Φ K h.1 h.2 h.3 k
  obtain ⟨s, u, F, hF⟩ := (H r).2 w
  choose m hm using fun f => (H f).1
  refine ⟨(∑ i, m (Sum.elim y u i)) * F.totalDegree, fun v L => ?_⟩
  let ι : 𝓞 K →+* L.O := (algebraMap _ K).codRestrict _ fun a => (L.mem _).2 ⟨a, 1, (Ideal.ne_top_iff_one _).1 v.max.ne_top, by simp⟩
  obtain ⟨Z, Q, d, e⟩ := ex_int _ (L.int · w) (F.map ι)
  refine ⟨aeval (fun i => .teichmuller _ (Sum.elim y u i)) Z, (FD.aeval fil Z _ _ fun i j _ => ?_).mono fil
    (Nat.mul_le_mul_left _ (d.trans (Finset.sup_mono (support_map_subset _ _)))), fun z D E M => ?_⟩
  · cases j with
    | zero => simpa using fil.1 (Finset.single_le_sum (f := fun i => m (Sum.elim y u i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hm _)
    | succ j => rw [WittVector.teichmuller_coeff_pos _ _ _ j.succ_pos]; exact zero_mem _
  obtain ⟨a, -, c⟩ := (ex_psi E w M).choose_spec
  generalize (ex_psi E w M).choose = ψ at a c
  have := hF _ _ (ψ.comp E.s) _ fun i => c (E.s (u i))
  have z0 : (VI _ _ 1).map (Ideal.Quotient.mk (WittSeriesIdeal n v w M)) ^ w ≤ ⊥ := by
    have : ∀ j, VI v.p.1 (PS n v.k) 1 ^ j ≤ VI _ _ j := fun j => by
      induction j with
      | zero => exact verschiebungIdeal_zero.ge.trans' le_top
      | succ j i => rw [pow_succ]; exact (Ideal.mul_mono_left i).trans (verschiebungIdeal_mul_le (q0 v) _ _)
    rw [← Ideal.map_pow, ← Ideal.map_quotient_self]
    exact Ideal.map_mono ((this w).trans le_sup_left)
  have k1 : (ψ.comp E.s).comp κ = (ψ.comp MvPowerSeries.C).comp ι := RingHom.ext fun x => congrArg ψ (s_of E (by
    rw [show (κ x).1 = cst Φ _ from funext (hκ x), ser_cst h.1, MvPowerSeries.map_C, MvPowerSeries.map_C]; rfl))
  have k2 : ∀ i, E.s (y i) = .C (E.y i) + .X i := fun i => s_of E (by
    rw [hy, chartSeries_coordinate h.1, ← D.y_eq, ← E.y_eq]; simp)
  have q : (v.p.1 : _ ⧸ WittSeriesIdeal n v w M) ^ w = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (qw v w))
  have := sub_eq_zero.1 (Ideal.mem_bot.1 (z0 this))
  rw [k1, ← eval₂_map, e, ← coe_eval₂Hom, map_add, ev_int, map_mul, eval₂Hom_C, map_pow, map_natCast, q, zero_mul, add_zero] at this
  refine Eq.trans ?_ this
  rw [hom_int, hom_int]
  congr 2
  funext i
  rw [WittVector.map_teichmuller]
  cases i with
  | inr i => rfl
  | inl i =>
    have := a (X i)
    rw [taylorAt_X, ← k2, JetsIntegralAt.te, eval₂_X] at this
    refine Eq.trans ?_ this.symm
    simp [k2]
end GW
open GW MumfordTateTateForms.LG MumfordTateTateForms.AW Classical
theorem flat_section_witt_holds : FlatSectionWittStatement := fun K₀ n g l _ Φ K f a b k δ w => by
  obtain ⟨X⟩ := f.cover K a b 1
  obtain ⟨_, fl⟩ := flatFrameAtMovingPoint_holds _ _ _ l Φ K f a b k
  choose u u1 _ u2 using fl _ X
  choose m r m0 hr using exists_nabla_of_family (u := fun β a a' => ⟨_, u1 β a a'⟩) f u2 δ
  choose C x hx hx' using fun r => exists_wittVector_regular_function ⟨f, a, b⟩ k w r
  have fil := filtration_regularDegree (⟨f, a, b⟩ : Std Φ K l)
  obtain ⟨B, hB⟩ := ((Finsupp.finite_of_degree_le (σ := Fin n) w).image fun α => m α + ∑ t, ∑ t', C (r α t t')).bddAbove
  refine ⟨B, (eventually_gt_atTop B).mono fun q hq v e L => ?_⟩
  have : ∀ α : Fin n →₀ ℕ, ∃ c d : ℤ, α.degree < w → c * m α + d * v.p.1 ^ w = 1 := fun α => by
    by_cases l : α.degree < w
    · have : m α < v.p.1 := by have := hB ⟨α, l.le, rfl⟩; simp only at this; omega
      obtain ⟨c, d, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_of_lt_prime (m0 α) this v.p.2).symm.pow_right w)
      exact ⟨c, d, fun _ => by exact_mod_cast e⟩
    · exact ⟨0, 0, fun k => absurd k l⟩
  choose c d hc using this
  refine ⟨fun α t t' => if α.degree < w then c α * x (r α t t') v L else 0, fun α t t' => ?_, fun z D E e' M M' P α t cut l l' => ?_⟩
  · dsimp only
    split_ifs with l
    · refine ((FD.int fil _).mul fil (hx _ v L)).mono fil (le_trans ?_ (hB ⟨α, l.le, rfl⟩))
      have := (Finset.single_le_sum (f := fun t' => C (r α t t')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t')).trans
        (Finset.single_le_sum (f := fun t => ∑ t', C (r α t t')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
      simp only at this ⊢; omega
    · exact fun i _ => by simp
  obtain ⟨p1, p2, -⟩ := (ex_psi E w M').choose_spec
  have p3 := fun r => hx' r v L z D E M'
  generalize (ex_psi E w M').choose = ψ at p1 p2 p3
  have := p2 (m α * pat E.y (MumfordTateTateForms.AS.hd α (P t)) - ∑ t', E.s (r α t t') * pat E.y (P t')) (van_map (f := L.O.subtype) Subtype.val_injective fun β hβ => by
    have c1 := cut t (β + α) fun i => by have := hβ i; have := Finsupp.le_degree i α; rw [Finsupp.add_apply]; omega
    have c2 : Van M (∑ t', D.s (r α t t') * (L.up (pat E.y (P t')) - D.f e' t')) := (vanI n M K).sum_mem fun t' _ => Ideal.mul_mem_left _ _ (cut t')
    have c2 := c2 β fun i => by have := hβ i; omega
    simp only [mul_sub, Finset.sum_sub_distrib] at c2
    rw [map_sub, sub_eq_zero] at c1 c2
    rw [map_sub, map_sub, map_sum, ← nsmul_eq_mul, map_nsmul, map_nsmul, MvPowerSeries.coeff_map, coeff_taylorAt_hasseDeriv, map_mul, map_natCast, ← MvPowerSeries.coeff_map,
      c1, nsmul_eq_mul, hr, ← c2]
    simp only [map_mul, E.s_eq, sub_self])
  have q : (v.p.1 : _ ⧸ WittSeriesIdeal n v w M') ^ w = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (qw v w))
  have o := congrArg (Int.cast : ℤ → _ ⧸ WittSeriesIdeal n v w M') (hc α l')
  push_cast at o
  rw [q, mul_zero, add_zero] at o
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [if_pos l', map_sub, map_sum, map_mul, map_intCast, map_natCast, p1, p3, mul_assoc, ← Finset.mul_sum] at this ⊢
  linear_combination c α * this - _ * o

theorem approx_generators_and_flat_section_and_witt : RegularFunctionsFromApproxGenerators ∧ FlatSectionWittStatement ∧ WitnessStatement := ⟨regular_functions_from_approx_generators, flat_section_witt_holds, witt_nilpotent_points⟩
end TranscendenceDegreeOne.E
