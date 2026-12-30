import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.LimitValuesVanish
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.TameLocalExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Sign.Equation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Sign.RootNumber
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
open Ultra Polynomial

theorem Central.normalizedLValue_eq {c j q M S} (h : Central B χ c j q π.G) (hπ : IsBasic B W π) (pol : π.Polarised c) (tor : ∀ v, ToralAt π v M) (odd : Odd M)
    (hχ : HasWt B π.G χ (centralCriticalWeights B W t)) (two : 2 ∣ π.G.relIndex (B.E ⊓ grp B.F₀)) (four : 4 ∣ π.G.relIndex (grp B.F₀))
    (ram : ¬ ∀ g ∈ π.G, g ∈ q.I → χ g = 1) (hS : Z.IsFinitePlaceSet π.G S) (un : ∀ v ∉ S, π.Unr v) (per) : NormalizedLValue B per (twist B π χ) S = 0 := by
  have le := hπ.le_E
  have un : ∀ᶠ v in almostAll, π.Unr v := ((hS.finite.eventually_cofinite_notMem.filter_mono atTop_le_cofinite).comap _).mono
    fun v n => un v fun m => n ⟨v, m, rfl⟩
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨η, _, -, av⟩ := exists_hecke (K := π.K) hχ
  have d := isDual hP tor un
  have t0 := Aut.isTwist hχ
  have t1 := Aut.isTwist (π := RootNumber₂.dual hP) (wt_dual hχ le)
  rw [NormalizedLValue, zero_of_root (K := π.K) t0.field (t0.field.trans_le le) (Aut.isType (t0.field.trans_le hπ.le_E₀)) (Aut.critical hπ hχ weights_critical)
    (isDual_shift d t0 t1) (Z.PartialLFunctionIdentity.isConj t1 t0 (conj_dual pol d) h.dual) (gamInf_eq hπ hχ weights_critical centralCriticalWeights_mul weights_conj_mul four) (t0.field ▸ hS), map_zero, mul_zero]
  intro f fin e one
  have := h.prod_mem (K := π.K) le hπ.le_E₀ ⟨fun g => (pol.field g).2, pol.sq⟩ hχ av centralCriticalWeights_mul two ram fin π.odd
    (fun v => by rw [e, e]; exact eps_pair rfl le pol tor hχ av odd un h.dual v) fun v i => (e v).trans (eps_inert rfl le pol tor hχ av h.notMem (h.unram v) i)
  rw [one, map_neg, map_one] at this
  exact U.neg_one B.odd this

theorem H_one {c} (le : π.G ≤ B.E) (pol : π.Polarised c) (n : c ∉ B.E) (unram : ∀ i ∈ v.I, c⁻¹ * i ∉ π.G) (e : π.pl (c • v) = π.pl v) :
    (π.H B.ι v).eval 1 = 0 := by
  obtain ⟨a, N, z, eu, -, -, o, -⟩ := (Partner.locEx p B.toZ IsIso.out π v le (inert_ne le n e)).2 (pol.unr v e)
  obtain ⟨i, o⟩ := o c pol (mt (@le c) n) e
  have : ((a.map (·⁻¹)).map (1 - ·)).prod * (a.map Neg.neg).prod = (a.map (1 - ·)).prod := by
    rw [Multiset.map_map, ← Multiset.prod_map_mul]
    exact congrArg _ (Multiset.map_congr rfl fun x m => by simp [sub_mul, ne_of_mem_of_not_mem m z])
  rw [i, Multiset.prod_map_neg, o unram, N, Z.Form.N, π.odd.neg_one_pow, mul_one, mul_neg_one, CharZero.neg_eq_self_iff] at this
  simpa [Z.Form.H, eu, ofRoots, eval_multiset_prod] using this

variable {D : Setting p} [IsIso D.B] {S S₀ : Set (Place p)} {q w : Place p} {ψ : Ch D.K} {ψ' : ℕ → GQ → ℂ_[p]} {c : ℕ → GQ} {u : ℕ → QPlace}

theorem Pol.eq_zero (h : Pol S q ψ) (li : IsLift D.B ψ ψ' (centralCriticalWeights D.B W t)) {π C} (hπ : IsLim D.B W D.K π (S \ q.prime D.K) C)
    (pol : ∀ c, D.c⁻¹ * ofSeq p c ∈ D.K → ∀ᶠ m in NatHyperfilter, (π m).Polarised (c m)) {per a} (val : HasL D.B π per S ψ a)
    (bdd : Z.UnrOut (S \ q.prime D.K) ψ → ∃ y, HasL D.B π per (S \ q.prime D.K) ψ y) : a = 0 := by
  obtain ⟨c, e⟩ := exists_near D.K D.c
  have hG := hπ.field
  by_cases un : Z.UnrOut (S \ q.prime D.K) ψ
  · obtain ⟨u, m⟩ := Z.exists_ofSeq_mem_prime D.K q
    obtain ⟨S', hS⟩ := hG.exists_setSeq hπ.level.1
    obtain ⟨y, hy⟩ := bdd un
    obtain ⟨φ, f', f⟩ := hG.exists_frob u
    have n : Place.ofSeq p u ∉ S \ q.prime D.K := (·.2 m)
    have l := li.lim φ f.1
    rw [(h.move m).frob (un _ n) f] at l
    have z : Tendsto (fun m => ((twist D.B (π m) (ψ' m)).H D.B.ι (u m)).eval 1) NatHyperfilter (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.1 l)
      filter_upwards [(h.move m).central li hG e, pol c e, hπ.basic, li.alg _ hG, f', li.isChar hG hS hπ.level.2 un, (hS.not_mem u).1 n, hπ.rat u n,
        ae_U l (one_mem _)] with m h pol b wt f ch n rat mem
      have i := (Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.2 h.fix).symm
      rw [twist_H b.le_E wt (inert_ne b.le_E h.notMem i) (ch.unr _ n) f, eval_comp, eval_C_mul, eval_X, mul_one]
      exact eval_le (fun i => let ⟨z, a, e⟩ := rat i; e ▸ (norm_algebraMap' ℂ_[p] z).trans_le a.2) (H_one b.le_E pol h.notMem (h.unram _) i) mem
    have hT := hS.union (hG.prime u)
    rw [Place.prime_eq_of_mem m, Set.diff_union_of_subset (by rintro _ ⟨g, a, rfl⟩; exact h.level.stable g a _ h.mem)] at hT
    refine ((val _ _ _ li hT).unique (((hasLim_const_iff.2 z).mul (hy _ _ _ li hS)).congr ?_)).trans (by simp)
    filter_upwards [hπ.basic, li.alg _ hG, (hS.not_mem u).1 n, isLev_seq hπ.level hG hS] with m b wt n lev
    exact (normalizedLValue_insert b wt weights_critical lev n).symm
  obtain ⟨S', hS⟩ := hG.exists_setSeq h.level.1
  refine by_contra fun ne => un (LimitFieldTwists.unr_of_lim hπ.level.stable li.lim fun u s n mem I => ?_)
  by_cases m : Place.ofSeq p u ∈ q.prime D.K
  swap
  · filter_upwards [(hS.not_mem u).1 (n ⟨·, m⟩), li.isChar hG hS h.level.2 h.unr, (hG s).1 mem] with m n c mem using c.unr _ n _ mem (I m)
  refine (NatHyperfilter.em _).resolve_right fun ram => ne (((val _ _ _ li hS).unique ((hasLim_const_iff.2 (tendsto_const_nhds (x := 0))).congr ?_)).trans (by simp))
  obtain ⟨_, tor⟩ := hπ.toral
  have F₀ : IsFieldSeq D.B.E₀.toSubgroup fun _ => grp D.B.F₀ := Z.toGQ_ofSeq_mem_iff_eventually ⟨_, D.B.F₀.fixingSubgroup_isOpen⟩
  have F₁ : IsFieldSeq (D.B.LimitFieldOfE ⊓ D.B.E₀).toSubgroup fun _ => D.B.E ⊓ grp D.B.F₀ := Z.toGQ_ofSeq_mem_iff_eventually (D.B.E ⊓ ⟨_, D.B.F₀.fixingSubgroup_isOpen⟩)
  have unr : ∀ᶠ m in NatHyperfilter, ∀ v ∉ S' m, (π m).Unr v := los_eventually_forall fun v h => hπ.unr v ((hS.not_mem v).2 h ·.1)
  filter_upwards [(h.move m).central li hG e, pol c e, hπ.basic, li.alg _ hG, tor, F₀.relIndex hG, F₁.relIndex hG, ram, (hG s).1 mem, hS.isFinPl hG h.level.1, unr]
    with m h pol b wt tor i4 i2 ram mem fin unr
  exact (h.normalizedLValue_eq b pol tor D.p_odd.pow wt (i2 ▸ two_dvd D) (i4 ▸ four_dvd D) (fun h => ram (h _ mem (I m))) fin unr per).symm

end ArtinSoluble.L.Fam.RootNumber₂
