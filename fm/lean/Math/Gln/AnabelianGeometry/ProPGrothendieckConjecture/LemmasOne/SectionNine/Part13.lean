import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.GaloisAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part06

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf Filter
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S (ro ro_apply_eq_sum PeriodsOfPower Cov qb disjoint_periods_ker_funLeft exists_ro_comp_injective_and_spanning not_linearIndependent_logarithms cov_pi exists_quaternion_algHom_of_anticommute exists_quaternion_algHom_smul_mem_range)
open scoped Quaternion
section
variable {l : ℕ} [Fact l.Prime] {K R E Z G Γ T : Type} [Field K] [Algebra ℚ_[l] K] [CommRing R] [Algebra K R] [AddCommGroup E] [Module ℚ_[l] E] [AddCommGroup Z] [Module ℚ_[l] Z] [Fintype T] {m n : ℤ}
  {φ : ℍ[ℚ_[l], m, 0, n] →ₐ[ℚ_[l]] End ℚ_[l] E} {lg : E →+ R} {q : ℍ[ℚ_[l], m, 0, n]} {𝓕 : Filter G} {t : G → End ℚ_[l] E} {g : G → End ℚ_[l] Z} {LG : Γ → Z →+ R} {L : AddSubgroup (Z →ₗ[ℚ_[l]] E)} {Eg : Z → Prop}
  {I : Fin 2 → End ℚ_[l] E} {N : ℕ} {J : T → Z →ₗ[ℚ_[l]] E} {J' : T → E →ₗ[ℚ_[l]] Z}
theorem quaternion_comp_mem (st : ∀ y ∈ L, ∀ i, I i ∘ₗ y ∈ L) {y} (o : y ∈ L) (c) : qb I c ∘ₗ y ∈ L := by
  fin_cases c
  exacts [o, st y o 0, st y o 1, st _ (st y o 1) 0]
theorem fullSpacePeriods_c0 (h : ∀ x, φ x = ∑ c, ![x.re, x.imI, x.imJ, x.imK] c • qb I c) (N0 : (N : ℚ_[l]) ≠ 0) (h2 : ∀ z, Eg z → N • z = ∑ s, J' s (J s z)) (la : ∀ s, J s ∈ L) (eq : ∀ s, ∀ᶠ σ in 𝓕, J' s ∘ₗ t σ = g σ ∘ₗ J' s)
    (sc : ∀ γ z (c : ℚ_[l]), LG γ (c • z) = algebraMap K R (algebraMap ℚ_[l] K c) * LG γ z) (pp : ∀ s γ, LG γ ∘ J' s ∈ ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.P2 K φ lg q)
    (rg : ∀ s, ∀ j ∈ L, PadicSections.G.LocalCurveModels.IsInSaturation (AddSubgroup.closure {1, I 0, I 1, I 0 * I 1}) (j ∘ₗ J' s)) : Cov K φ lg q 𝓕 t g LG (L : Set (Z →ₗ[ℚ_[l]] E)) Eg := by
  obtain ⟨-, -, -, q4⟩ := exists_quaternion_algHom_smul_mem_range (Z := Z) h
  refine ⟨T, inferInstance, J, fun s => (N : ℚ_[l])⁻¹ • J' s, fun z o => ?_, fun s => ⟨la s, (eq s).mono fun σ o => ?_, fun γ => ?_, fun j o => ?_⟩⟩
  · have e := h2 z o
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l]] at e
    exact ((eq_inv_smul_iff₀ N0).2 e).trans Finset.smul_sum
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, o]
  · rw [show LG γ ∘ ((N : ℚ_[l])⁻¹ • J' s) = algebraMap ℚ_[l] K (N : ℚ_[l])⁻¹ • (LG γ ∘ J' s) from funext fun x => (sc γ _ _).trans (Algebra.smul_def _ _).symm]
    exact Submodule.smul_mem _ _ (pp s γ)
  · rw [LinearMap.comp_smul]
    exact q4 _ _ (rg s j o)
theorem log_comp_mem_of_smul_eq_sum (h : ∀ x, φ x = ∑ c, ![x.re, x.imI, x.imJ, x.imK] c • qb I c) (N0 : (N : ℚ_[l]) ≠ 0) (jj : ∀ s, J s ∘ₗ J' s = N • LinearMap.id) (sc : ∀ z (c : ℚ_[l]), lg (c • z) = algebraMap K R (algebraMap ℚ_[l] K c) * lg z)
    (pp : ∀ s c, lg ∘ (qb I c ∘ₗ J s) ∘ J' s ∈ ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.P2 K φ lg q) {j : Z →ₗ[ℚ_[l]] E} (j0 : j ≠ 0) (w : N • j = ∑ s, j ∘ₗ J' s ∘ₗ J s) (x) : lg ∘ φ x ∈ ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.P2 K φ lg q := by
  obtain ⟨s⟩ : Nonempty T := not_isEmpty_iff.1 fun _ => j0 ((smul_eq_zero.1 ((Nat.cast_smul_eq_nsmul ℚ_[l] N j).trans (w.trans (Fintype.sum_empty _)))).resolve_left N0)
  have t (z) : J s (J' s z) = (N : ℚ_[l]) • z := (LinearMap.congr_fun (jj s) z).trans (Nat.cast_smul_eq_nsmul ..).symm
  rw [show lg ∘ φ x = ∑ c, algebraMap ℚ_[l] K (![x.re, x.imI, x.imJ, x.imK] c / N) • (lg ∘ (qb I c ∘ₗ J s) ∘ J' s) from funext fun z => by
    rw [comp_apply, h, LinearMap.sum_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pi.smul_apply, comp_apply, comp_apply, LinearMap.comp_apply, t, LinearMap.smul_apply, LinearMap.map_smul (qb I c), Algebra.smul_def (algebraMap ℚ_[l] K _) (lg _), ← sc, smul_smul, div_mul_cancel₀ _ N0]]
  exact sum_mem fun c _ => Submodule.smul_mem _ _ (pp s c)
end
variable {l : ℕ} [Fact l.Prime] {Ω κ F W A : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [AddCommGroup W] [Module ℚ_[l] W] [FiniteDimensional ℚ_[l] W] [Fintype A] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} (Λ : AbsoluteGenusZero.N.Lw b a ε k)
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ} {S : Sv Λ.P r} (X : PadicSections.G.LocalCurveModels.ModelInDiscsAtInfinity M τ S.C) {m n : ℤ} (φ : ℍ[ℚ_[l], m, 0, n] →ₐ[ℚ_[l]] End ℚ_[l] Λ.E.toSv.Z) (q : ℍ[ℚ_[l], m, 0, n])
instance pkA : Algebra k.1 Λ.R := Λ.P.al.toAlgebra
def pkT : Λ.R →ₐ[k.1] ℂ_[l] := ⟨Λ.P.θ, fun c => (Λ.P.cs c).1⟩
variable (l) in
def pkF : Filter (Au l) := ⟨{s | HoldsOnOpenSubgroup₂ (· ∈ s)}, ⟨⟨⊥, inferInstance⟩, fun _ _ => trivial⟩, fun h e => h.imp fun _ o σ g => e (o σ g), ev_and⟩
theorem eventually_filter_of_eventually {p : Au l → Prop} (h : HoldsOnOpenSubgroup₂ p) : ∀ᶠ σ in pkF l, p σ := h
def QuaternionRelations : Prop := m ≠ 0 ∧ n ≠ 0 ∧ Λ.Y.I 0 * Λ.Y.I 0 = m ∧ Λ.Y.I 1 * Λ.Y.I 1 = n ∧ Λ.Y.I 0 * Λ.Y.I 1 = -(Λ.Y.I 1 * Λ.Y.I 0) ∧ (∀ x, φ x = ∑ c, ![x.re, x.imI, x.imJ, x.imK] c • qb Λ.Y.I c) ∧
  ∃ i, φ q = Λ.Y.I i ∧ ∀ d : k.1, ∃ e, lg0 _ e = 0 ∧ Λ.E.V.lg (0, 0) (Λ.Y.I i e) ≠ Λ.P.al d * Λ.E.V.lg (0, 0) e
theorem exists_qd_of_nl (nl : ProPGrothendieckLemmas.TorsionRankAndQuaternionAction) : ∃ m n φ q, QuaternionRelations (m := m) (n := n) Λ φ q := by
  have nl := nl l Ω κ b a ε k Λ
  obtain ⟨-, ⟨e, e0, e1⟩, nl⟩ := nl
  have rq := r_q Λ
  obtain ⟨c, m, hm⟩ := rq
  have s (i) : Λ.Y.I i * Λ.Y.I i = m i := LinearMap.ext fun e => ((hm i).2 e).trans (End.intCast_apply _ _).symm
  have q0 := exists_quaternion_algHom_of_anticommute (s 0) (s 1) (LinearMap.ext c)
  obtain ⟨φ, h⟩ := q0
  have ex : ∃ i e, lg0 Λ.E.toSv e = 0 ∧ lg0 Λ.E.toSv (Λ.Y.I i e) ≠ 0 := by
    by_contra! o
    exact e0 (nl e e1 (o · e e1) (o 0 _ (o 1 e e1)))
  obtain ⟨i, e, u, v⟩ := ex
  have q1 := (exists_quaternion_algHom_smul_mem_range (Z := ℚ_[l]) h).1 i
  obtain ⟨q, hq⟩ := q1
  exact ⟨_, _, φ, q, (hm 0).1, (hm 1).1, s 0, s 1, LinearMap.ext c, h, i, hq, fun d => ⟨e, u, fun o => v (r_e0 (by rw [o, map_mul, r_th (S := Λ.E.toSv), u, map_zero]; exact mul_zero _))⟩⟩
variable {Λ φ q} {g : Au l → End ℚ_[l] W}
theorem pe_lg_comp_of_galois_equivariant {y : W →ₗ[ℚ_[l]] S.Z} (h : ∀ σ, IsIsometryFixingField k σ → y ∘ₗ g σ = S.V.g σ ∘ₗ y) (γ) : Λ.P.IsPeriod₂ g ((S.V.lg γ).comp y.toAddMonoidHom) := fun x =>
  have o := (S.V.pe γ).1 (y x); ⟨o.1, fun c => (congrArg (S.V.lg γ) (y.map_smul c x)).trans (o.2.1 c), fun σ u => (congrArg (S.V.lg γ) (LinearMap.congr_fun (h σ u) x)).trans (o.2.2 σ u)⟩
theorem li_iff_linearIndependent {T : Type} [Fintype T] {w : T → W →+ Λ.R} : Λ.P.PeriodsIndependent w ↔ LinearIndependent k.1 fun t => ⇑(w t) := by
  rw [Fintype.linearIndependent_iff]
  exact forall_congr' fun c => imp_congr (.trans (forall_congr' fun x => by rw [Finset.sum_apply]; rfl) funext_iff.symm) funext_iff
theorem mem_of_eq_two_term_log {w : Λ.E.toSv.Z → Λ.R} {i} (e : φ q = Λ.Y.I i) (h : ∃ c : Fin 2 → k.1, ∀ e, w e = Λ.P.al (c 0) * Λ.E.V.lg (0, 0) e + Λ.P.al (c 1) * Λ.E.V.lg (0, 0) (Λ.Y.I i e)) : w ∈ ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.P2 k.1 φ (Λ.E.V.lg (0, 0)) q :=
  h.elim fun c o => Submodule.mem_span_pair.2 ⟨c 0, c 1, funext fun x => by rw [e]; exact (o x).symm⟩
variable (Q : QuaternionRelations Λ φ q)
include Q
theorem commute_galois_action (σ) (o : IsIsometryFixingField k σ) : ∀ x, Commute (Λ.E.V.g σ) (φ x) := (exists_quaternion_algHom_smul_mem_range (Z := ℚ_[l]) Q.2.2.2.2.2.1).2.1 _ fun i => (hG4 l Λ.f 0 k Λ.ρ Λ.R Ω κ Ω Λ.B Λ.P b a ε Λ.E Λ.Y).2.2.2.1 σ i o
theorem fullSpacePeriods_cov (up : ProPGrothendieckLemmas.PullbacksCommuteWithFrobenius) (p0 : ProPGrothendieckLemmas.P0) (bl : ∃ n u u' N, PadicSections.G.LocalCurveModels.IsRationalDualBasisFamily (n := n) M k τ a u u' N) : Cov k.1 φ (Λ.E.V.lg (0, 0)) q (pkF l) Λ.E.V.g S.V.g S.V.lg (InducedHomLattice X Λ.E) (fun z => S.V.π z = ((ε : ℤ) * l) ^ Λ.f • z) ∧
    ∀ j ∈ InducedHomLattice X Λ.E, (∀ i, Λ.Y.I i ∘ₗ j ∈ InducedHomLattice X Λ.E) ∧ (∀ σ, IsIsometryFixingField k σ → j ∘ₗ S.V.g σ = Λ.E.V.g σ ∘ₗ j) ∧ (j ≠ 0 → ∀ x, Λ.E.V.lg (0, 0) ∘ φ x ∈ ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.P2 k.1 φ (Λ.E.V.lg (0, 0)) q) := by
  obtain ⟨-, -, -, -, -, h, i, e, v⟩ := Q
  have p1 := fun w o => mem_of_eq_two_term_log e (p0 l Ω κ b a ε k Λ F M τ r S X w bl o i v)
  have u0 := up l Ω κ b a ε k Λ F M τ r S X
  have u2 := u0.2 bl
  obtain ⟨n, u, u', N, bl⟩ := bl
  have hu := hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X n u u' N bl
  obtain ⟨_, _, _, J, J', h1, h2, -, w⟩ := hu
  have N0 : (N : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (bl (X.w 0).1).1.1.ne'
  have lu (s) : J' s ∈ RationalPullbacks Λ.Y X := ⟨u0.1 _ _ _ _ (h1 s).1 (h1 s).2.1, fun j o => (w j o).2.2.2 s⟩
  have la (s) : J s ∈ InducedHomLattice X Λ.E := AddSubgroup.subset_closure ⟨_, _, (h1 s).2.2.1⟩
  exact ⟨fullSpacePeriods_c0 h N0 h2 la (fun s => eventually_filter_of_eventually ⟨k, u2 _ (lu s)⟩) (fun γ z => ((S.V.pe γ).1 z).2.1) (fun s γ => p1 _ (.inl ⟨_, lu s, γ, rfl⟩)) fun s j o => (lu s).2 j o,
    fun j o => ⟨(w j o).2.1, (w j o).2.2.1, fun j0 => log_comp_mem_of_smul_eq_sum h N0 (fun s => ((h1 s).2.2.2.1 s).trans (if_pos rfl)) (fun z => ((Λ.E.V.pe (0, 0)).1 z).2.1)
      (fun s c => p1 _ (.inr ⟨_, quaternion_comp_mem (fun y o => (w y o).2.1) (la s) c, _, lu s, rfl⟩)) j0 (w j o).1⟩⟩
set_option maxHeartbeats 1000000 in
theorem periods_dependent_and_equivariant_maps_factor (p0 : ∀ x, Λ.E.V.lg (0, 0) ∘ φ x ∈ ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.P2 k.1 φ (Λ.E.V.lg (0, 0)) q) (fr : finrank ℚ_[l] W = 2 * Fintype.card A) (dt : ∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (g σ).det = chi σ ^ Fintype.card A) {j : W →ₗ[ℚ_[l]] A → Λ.E.toSv.Z}
    (je : ∀ σ, IsIsometryFixingField k σ → ∀ v x, j (g σ v) x = Λ.E.V.g σ (j v x)) (ji : ∀ r, ro φ r ∘ₗ j = 0 → r = 0) : Disjoint (PeriodsOfPower k.1 A φ (Λ.E.V.lg (0, 0)) q) (LinearMap.funLeft k.1 Λ.R j).ker ∧
      (∀ w : Option A → W → Λ.R, (∀ s, w s ∈ (PeriodsOfPower k.1 A φ (Λ.E.V.lg (0, 0)) q).map (LinearMap.funLeft k.1 Λ.R j) ∧ ∀ v, pkT Λ (w s v) = 0) → ¬ LinearIndependent k.1 w) ∧ ∀ y : W →ₗ[ℚ_[l]] _, (∀ σ, IsIsometryFixingField k σ → y ∘ₗ g σ = Λ.E.V.g σ ∘ₗ y) → ∃ r, y = ro φ r ∘ₗ j := by
  have bd := fun T [Fintype T] w => hBd l Λ.f k Λ.ρ Λ.R W T Λ.P g w fun σ o => bijective_of_det_eq_chi_pow _ _ σ (dt σ o)
  let R := LinearMap.lcomp ℚ_[l] _ j ∘ₗ ro (A := A) φ
  have re (r σ) (o : IsIsometryFixingField k σ) : R r ∘ₗ g σ = Λ.E.V.g σ ∘ₗ R r := LinearMap.ext fun v => (ro_apply_eq_sum ..).trans (.trans (Finset.sum_congr rfl fun x _ => (congrArg (φ (r x)) (je σ o v x)).trans (LinearMap.congr_fun (commute_galois_action Q σ o _).eq _).symm)
    ((congrArg (Λ.E.V.g σ) (ro_apply_eq_sum φ r (j v))).trans (map_sum _ _ _)).symm)
  let B := finBasisOfFinrankEq ℚ_[l] (A → ℍ[ℚ_[l], m, 0, n]) (n := Fintype.card A * 4) (by simp [finrank_pi_fintype, QuaternionAlgebra.finrank_eq_four])
  have li := B.linearIndependent.map' R (LinearMap.ker_eq_bot'.2 ji)
  have c3 := (frobenius_and_independent_periods_of_cover hC3 hG4 Λ.E Λ.Y _ li).2
  obtain ⟨J, c, lj⟩ := c3
  have b0 := bd J _ (fun s => pe_lg_comp_of_galois_equivariant (S := Λ.E.toSv) (re (B s)) _) lj
  obtain ⟨b1, b2⟩ := b0
  rw [Fintype.card_fin, ← Fintype.card_coe] at c
  refine ⟨disjoint_periods_ker_funLeft p0 (fun s : J => B s) (by omega) (li_iff_linearIndependent.1 lj), fun w o u => ?_, fun y o => by_contra fun u => ?_⟩
  · have this (s) : ∃ w' : W →+ Λ.R, w' = w s ∧ Λ.P.IsPeriod₂ g w' := by
      have os := (o s).1
      obtain ⟨x, t, e⟩ := os
      rw [← e]
      clear e
      induction t using Submodule.span_induction with
      | mem _ t => exact t.elim fun x e => ⟨_, congrArg (LinearMap.funLeft k.1 Λ.R j) e, pe_lg_comp_of_galois_equivariant (S := Λ.E.toSv) (y := φ (![1, q] x.2) ∘ₗ .proj x.1 ∘ₗ j) (fun σ o => LinearMap.ext fun v => (congrArg (φ _) (je σ o v _)).trans (LinearMap.congr_fun (commute_galois_action Q σ o _).eq _).symm) _⟩
      | zero => exact ⟨0, rfl, fun _ => ⟨zero_mem _, fun _ => (mul_zero _).symm, fun _ _ => (map_zero _).symm⟩⟩
      | add _ _ _ _ s t => exact s.elim fun s x => t.elim fun t y => ⟨s + t, congrArg₂ (· + ·) x.1 y.1, fun v => ⟨add_mem (x.2 v).1 (y.2 v).1, fun c => (congrArg₂ (· + ·) ((x.2 v).2.1 c) ((y.2 v).2.1 c)).trans (mul_add ..).symm,
          fun σ o => (congrArg₂ (· + ·) ((x.2 v).2.2 σ o) ((y.2 v).2.2 σ o)).trans (map_add ..).symm⟩⟩
      | smul d _ _ s => exact s.elim fun s x => ⟨(AddMonoidHom.mulLeft (Λ.P.al d)).comp s, congrArg (d • ·) x.1, fun v => ⟨mul_mem ⟨_, (Λ.P.cs d).2.1⟩ (x.2 v).1, fun c => (congrArg (_ * ·) ((x.2 v).2.1 c)).trans (mul_left_comm ..),
          fun σ o => (congrArg₂ (· * ·) ((Λ.P.ga σ o).2.2.1 d).symm ((x.2 v).2.2 σ o)).trans (map_mul ..).symm⟩⟩
    choose w' e t using this
    obtain rfl := funext e
    have := (b2 _ (by omega) dt).2 _ w' (fun s => ⟨t s, (o s).2⟩) (li_iff_linearIndependent.2 u)
    simp at this
  have c4 := (frobenius_and_independent_periods_of_cover hC3 hG4 Λ.E Λ.Y _ (li.option (x := y) fun t => ((Submodule.span_le (p := R.range)).2 (Set.range_comp_subset_range _ _) t).elim fun r e => u ⟨r, e.symm⟩)).2
  obtain ⟨J, c, lj⟩ := c4
  have := (bd J _ (fun ⟨s, _⟩ => pe_lg_comp_of_galois_equivariant (S := Λ.E.toSv) (by cases s; exacts [o, re _]) _) lj).1
  rw [Fintype.card_option, Fintype.card_fin, ← Fintype.card_coe] at c
  omega
end ProPGrothendieck.ProPGrothendieckLemmas.L
