import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.CentralTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.EpsilonFactorProduct
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.FunctionalEquation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.AnticyclotomicTwist

noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
open Ultra Polynomial

theorem eval_le {P : ℂ_[p][X]} (h : ∀ i, ‖P.coeff i‖ ≤ 1) (o : P.eval 1 = 0) {z} (m : z ∈ U p) : ‖P.eval z‖ ≤ ‖z - 1‖ := by
  have le : ‖z‖ ≤ 1 := by simpa [(mem_U.1 m).le] using IsUltrametricDist.norm_add_le_max (z - 1) 1
  rw [← sub_zero (P.eval z), ← o, eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [one_pow, ← mul_sub, ← geom_sum_mul, ← mul_assoc, norm_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (h i) (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => (norm_pow z j).trans_le (pow_le_one₀ (norm_nonneg _) le)))

variable {D : Setting p} [IsIso D.B] {S S₀ : Set (Place p)} {q w : Place p} {ψ : Ch D.K} {ψ' : ℕ → GQ → ℂ_[p]} {c : ℕ → GQ} {u : ℕ → QPlace}

variable (S q ψ) in
structure Pol : Prop where
  level : IsLevel D.K.toSubgroup S
  mem : q ∈ S
  deep : q.IsDeep D.K
  inert : D.c • q ∈ q.prime D.K
  only : ∀ w ∈ S, D.c • w ∈ w.prime D.K → w ∈ q.prime D.K
  unr : Z.UnrOut S ψ
  dual : ∀ g : D.GK, ArtinSoluble.C.cyc p (toAbsoluteGalois p g) = ψ (D.cK g) * ψ g
  small : ∀ g : D.GK, g.1 ∈ D.Kω → (ψ g).1 ∈ U p

theorem Pol.move (h : Pol S q ψ) (m : w ∈ q.prime D.K) : Pol S w ψ := by
  have e := Place.prime_eq_of_mem m
  obtain ⟨g, m, rfl⟩ := m
  obtain ⟨x, a, b⟩ := h.inert
  exact ⟨h.level, h.level.stable g m _ h.mem, h.deep.smul m, e.ge ⟨_, D.K.toSubgroup.mul_mem (D.conj_mem_K D.c_mem_F m) a, by simp [mul_smul, b]⟩,
    e.symm ▸ h.only, h.unr, h.dual, h.small⟩

theorem ae_U {f : ℕ → ℂ_[p]} {z} (l : Tendsto f NatHyperfilter (𝓝 z)) (h : z ∈ U p) : ∀ᶠ m in NatHyperfilter, f m ∈ U p := (l.sub_const 1).norm.eventually_lt_const h

theorem Pol.central (h : Pol S (.ofSeq p u) ψ) (li : IsLift D.B ψ ψ' k) {G} (hG : IsFieldSeq D.K.toSubgroup G) (e : D.c⁻¹ * ofSeq p c ∈ D.K) :
    ∀ᶠ m in NatHyperfilter, Central D.B (ψ' m) (c m) Qb.conj (u m) (G m) := by
  obtain ⟨S', hS⟩ := hG.exists_setSeq h.level.1
  have jj : ofSeq p (const _ Qb.conj) = complexConjugation p := rfl
  have sm {s} (m : ofSeq p s ∈ D.Kω) := ae_U (li.lim s (D.Kω_le_K m)) (h.small _ m)
  have act (s v) : Place.ofSeq p (s • v) = ofSeq p s • Place.ofSeq p v := Eq.symm (by first | exact (Place.ofSeq_smul ..).symm | exact Place.ofSeq_smul .. | exact Place.smul_ofSeq ..)
  have ine (v : ℕ → QPlace) : D.c • Place.ofSeq p v ∈ (Place.ofSeq p v).prime D.K ↔ ∀ᶠ m in NatHyperfilter, c m • v m ∈ Z.primeOf (G m) (v m) := by
    refine .trans ?_ (hG.prime v (c • v))
    rw [act, ← (Place.isPrimeSet_prime D.K.toSubgroup _).stable.smul_mem_iff (D.conj_mem_K D.c_mem_F e)]; simp [mul_smul]
  refine .mp ?unram <| ((ine u).1 h.inert).mp <| .mp ?inert <| .mp ?inertia <| .mp ?dual <| .mp ?mu <| .mp ?comm <| .mp ?invol <| .mono ?notMem fun _ => Central.mk
  case unram =>
    refine los fun v => los_eventually_forall fun s I => NatHyperfilter.eventually_not.2 fun m => D.c_notMem_E (D.K_le_E ?_)
    have m : D.c⁻¹ * ofSeq p s ∈ D.K := by simpa [mul_assoc] using D.K.toSubgroup.mul_mem e ((hG (c⁻¹ * s)).2 m)
    have k : ofSeq p s ∈ D.K := D.Kω_le_K (D.K1_le_Kω (D.K1_unram _ ⟨Z.ofSeq_mem_I I, (mul_mem_cancel_left (inv_mem D.c_mem_F)).1 (D.K_le_F m)⟩))
    exact inv_mem_iff.1 ((mul_mem_cancel_right k).1 m)
  case notMem =>
    refine NatHyperfilter.eventually_not.2 fun m => D.c_notMem_E ?_
    have m : ofSeq p c ∈ D.E.E := D.E_eq.ge ((Z.toGQ_ofSeq_mem_iff_eventually D.B.E c).2 m)
    exact inv_mem_iff.1 ((mul_mem_cancel_right m).1 (D.K_le_E e))
  case invol =>
    refine ((hG (const _ Qb.conj * const _ Qb.conj)).1 (by rw [map_mul, jj, complexConjugation_sq₂]; exact one_mem _)).mp (.mono ?_ fun _ => Invol.mk)
    refine los_eventually_forall fun s m => (hG (const _ Qb.conj * s * (const _ Qb.conj)⁻¹)).1 ?_
    simp only [map_mul, map_inv]; exact D.conj_mem_K (conj_mem_F D) ((hG s).2 m)
  case comm =>
    refine (hG (c * const _ Qb.conj * c⁻¹ * (const _ Qb.conj)⁻¹)).1 ?_
    simp only [map_mul, map_inv, jj]
    simpa [mul_assoc] using mul_mem (D.conj_mem_K D.c_mem_F (mul_mem e (D.conj_mem_K (conj_mem_F D) (inv_mem e)))) (D.c_central _ (conj_mem_F D))
  case mu =>
    refine los_eventually_forall fun s m => ae_U ((ArtinSoluble.C.Mix.MixedFunctionalEquation.continuous_cyc.tendsto (toAbsoluteGalois p (ofSeq p s))).comp (by rw [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit s)) ?_
    rw [ArtinSoluble.C.Mix.MixedFunctionalEquation.cyc_eq]; exact U.zp (CentralTwist.dvd_of_toZMod (D.eps_K _ ((hG s).2 m)))
  case dual =>
    filter_upwards [(li.unique (FamilyFunctionalEquation.Dual.lift (h := fun _ => D.conj_mem_K D.c_mem_F) h.dual li e) hG).2] with m e g mem
    rw [e mem, div_mul_cancel_right₀ (by simp [ArtinSoluble.C.Mix.MixedFunctionalEquation.cyc_eq]), inv_inv]
  case inertia => exact los fun v => los_eventually_forall fun s m => Z.los_eventually_imp fun I => sm (D.K1_le_Kω (D.K1_unram _ ⟨Z.ofSeq_mem_I I, D.K_le_F ((hG s).2 m)⟩))
  refine los_eventually_forall fun v i => ?_
  obtain ⟨a, b⟩ := of_inert D ((ine v).2 i)
  rw [← jj, ← act, (hG.prime v).not_mem] at a
  refine a.and (.and (los_eventually_forall fun s m => Z.los_eventually_imp fun d => sm (b _ ((hG s).2 m) (Z.ofSeq_mem_D d))) (Z.los_eventually_imp fun n => ?_))
  filter_upwards [(hS.not_mem v).1 fun m => ((hG.prime u).not_mem v).2 n (h.only _ m ((ine v).2 i)), li.isChar hG hS h.level.2 h.unr] with m n c using c.unr _ n

theorem level_diff (h : IsLevel D.K.toSubgroup S) (n : q ∉ pPlaces p) : IsLevel D.K.toSubgroup (S \ q.prime D.K) :=
  ⟨h.1.diff (Place.isPrimeSet_prime _ _).stable, fun _ m => ⟨h.2 m, fun ⟨_, a, e⟩ => n (((isLevel_pPlaces _).stable.smul_mem_iff a).1 (e.symm ▸ m))⟩⟩

theorem Pol.frob (h : Pol S q ψ) (un : ∀ g : D.GK, g.1 ∈ q.I → ψ g = 1) {φ : D.GK} (f : q.IsFrob D.K φ) : (ψ φ).1 = 1 := by
  obtain ⟨x, m, e⟩ := h.inert
  have g := f.conj (G.Fld.nm_of_mem_Kc₂ (mul_mem (inv_mem (D.setting_le_conjugationFixedField m)) D.conjugation_mem_conjugationFixedField))
  rw [mul_smul, ← e, inv_smul_smul, f.isFrob_iff] at g
  have := un (φ⁻¹ * (⟨x, m⟩⁻¹ * D.cK φ * ⟨x, m⟩)) (by simpa [mul_assoc] using g.1)
  simp only [map_mul, map_inv, inv_mul_cancel_comm, inv_mul_eq_one] at this
  have d := (h.dual φ).symm
  rw [← this, ArtinSoluble.C.Mix.MixedFunctionalEquation.cyc_eq, show Cheb.padicCyclotomicCharacter₂ p (toAbsoluteGalois p φ) = 1 from h.deep.2 ⟨f.mem_D, φ.2⟩] at d
  exact (mul_self_eq_one_iff.1 (d.trans (by simp))).resolve_right fun e => U.neg_one D.B.odd (e ▸ h.small φ ((of_inert D h.inert).2 _ φ.2 f.mem_D))

end ArtinSoluble.L.Fam.RootNumber₂
