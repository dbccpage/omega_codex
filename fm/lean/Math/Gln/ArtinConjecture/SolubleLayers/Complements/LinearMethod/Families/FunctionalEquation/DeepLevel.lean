import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.DeepGammaFactors
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.FunctionalEquation.Equation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.TameLocalExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {L : LimitField p} [B.Over L.toSubgroup] {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {X : Z.Family B.toZ L A} {S U : Set (Place p)} [lev : Fact (IsLevel L.toSubgroup S)]
  {ν : Ch L} {per : ℤ → ℂ_[p]}
open Ultra
open C.Mix.MixedFunctionalEquation renaming sq → sets
open C.Mix.MixedFunctionalEquation (sq_spec sq_eq)

open Classical in
theorem tame {K : IntermediateField ℚ Qb} [NumberField K] (le : grp K ≤ B.E) {v τ φ} (f : Z.IsFrob (grp K) v φ) (ne : v.char ≠ p) (I : τ ∈ v.I ⊓ grp K)
    (gen : v.char ≠ p → τ ∈ v.I ⊓ grp K → ∀ (χ : GQ → ℂ_[p]) n, Z.IsChar (v.D ⊓ grp K) .univ χ →
      (∀ g ∈ v.I ⊓ grp K, χ g ^ p ^ n = 1) → χ τ = 1 → ∀ g ∈ v.I ⊓ grp K, χ g = 1) (per N) :
    ∃ (g : Polynomial ℂ_[p]) (d : GQ) (c : ℂ_[p]), ((∀ i, g.coeff i ∈ Z.WittSubring p) ∧ g.eval 1 = -1) ∧ d ∈ grp K ∧
      ∀ (π : Form) (γ : Fin N → GQ → ℂ_[p]) n S a u, π.N = N → π.G = grp K → π.IsSumAt B.ι v γ → (∀ i, ∀ x ∈ v.I ⊓ grp K, γ i x ^ p ^ n = 1) →
        π.IsBracket S ∅ (π.bracket S ∅) → Z.IsFinitePlaceSet (grp K) S → v ∉ S → Rel B π S per a u →
        (π.H B.ι v).eval 1 = (∏ i, if γ i τ = 1 then 1 - γ i φ else 1) ∧
        Rel B π (S ∪ Z.primeOf (grp K) v) per ((∏ i, if γ i τ = 1 then C.cyc p φ - γ i φ else 1) * a) ((∏ i, γ i d * c * g.eval (γ i τ)) * u) := by
  obtain ⟨g, d, c, g1, g2, hd, -, -, h⟩ := Partner.tame Z.Form.FC.llc Partner.locWell Partner.twEx p B.toZ IsIso.out K v τ φ le ne I f (gen ne I)
  refine ⟨g, d, c, ⟨g1, g2⟩, hd.2, ?_⟩
  rintro π γ n S a u rfl eG s
  rw [← eG] at le f ⊢
  intro o b fin nv r
  obtain ⟨e0, _, _, _, e1, e2, _, h⟩ := h π γ n eG s o
  have := r.insert le b fin nv h
  rw [e1, e2, ← Z.PartialLFunctionIdentity.q_eq, Z.PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, ← cyc_frob ne f] at this
  simpa [e0, Polynomial.eval_prod, ← Finset.prod_filter] using this

variable (hX : AllLims W X) (unr : Z.UnrOut (pPlaces p) ν)
include hX unr

theorem Deep.insert (h : Deep W t X S U ν per) (hU : IsLevel L U) {w} (nU : w ∉ U) (tor : X.Toral w) : Deep W t X S (U ∪ w.prime L) ν per := by
  classical
  obtain ⟨dp, v, τ, δ, hv, I, hτ, δ1, tor⟩ := tor
  rw [← Place.prime_eq_of_mem hv]
  obtain ⟨nU, dp⟩ : Place.ofSeq p v ∉ U ∧ (Place.ofSeq p v).IsDeep L := let ⟨_, a, e⟩ := hv; e ▸ ⟨mt (hU.stable.smul_mem_iff a).1 nU, dp.smul a⟩
  have np := mt (@hU.2 _) nU
  obtain ⟨o, ho, -⟩ := exists_trivial B L ⊥
  have hG : IsFieldSeq L.toSubgroup fun m => grp (o m).K := ho.field
  obtain ⟨φ, φ1, φ2⟩ := hG.exists_frob v
  have T := (ho.basic.and (φ1.and ((char_ne np).and ((I.and ((hG τ).1 hτ.1.2)).and (generates np hG hτ))))).mono fun m h =>
    tame (K := (o m).K) h.1.le_E h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 per X.N
  obtain ⟨g, T⟩ := T.choice
  obtain ⟨d, T⟩ := T.choice
  obtain ⟨c, T⟩ := T.choice
  have hd := (hG d).2 (T.mono fun _ h => h.2.1)
  choose e e1 e2 using fun i => exists_gauss X (T.mono fun _ h => h.1) (y := algebraMap A _ (δ i) * Iwasawa.of A (toCl L.toSubgroup S ⟨_, hτ.1.2⟩))
    fun u => δ1 i (by simpa using u.map (Iwasawa.aug A _))
  obtain ⟨b, b1, h⟩ := h
  refine ⟨(∏ i, Iwasawa.of A (toCl _ S ⟨_, hd⟩) * e i) * b, (IsUnit.prod_univ_iff.2 fun i => ((Group.isUnit _).map _).mul (e1 i)).mul b1, fun x hx => ?_⟩
  obtain ⟨κ, h⟩ := h x hx
  obtain ⟨γ, γ1, γ2⟩ := tor x hx
  obtain ⟨y, ex, hπ⟩ := hX x hx
  have pt : IsPoint x := ex ▸ isPoint y
  refine ⟨fun m => (∏ i, γ m i (d m) * c m * ν ⟨_, hd⟩) * κ m, fun χ χ' k li cr ⟨n, un⟩ bd => ?_⟩
  obtain ⟨y, a, u, h1, h2, h3, h4⟩ := h χ χ' k li cr ⟨n, un⟩ bd
  have lim (s h) : HasLim (fun m => (ν ⟨_, h⟩).1⁻¹ * χ' m (s m)) (pt.evHom χ (Iwasawa.of A (toCl _ S ⟨ofSeq p s, h⟩))) := by
    rw [show pt.evHom χ (Iwasawa.of A _) = _ from ev_of x _ χ, hasLim_const_iff]
    simpa [tw] using (li.lim s h).const_mul (ν ⟨_, h⟩).1⁻¹
  have alg (a) : pt.evHom χ (algebraMap A _ a) = x a := ev_algebraMap ..
  have h3 := (HasLim.prod .univ fun i _ => (lim d hd).mul (e2 i x hx _ (pt.isPoint_evHom χ) alg (fun m => (γ m i * χ' m) (τ m)) (by
    simpa only [map_mul, alg, unr _ np ⟨_, hτ.1.2⟩ hτ.1.1, Units.val_one, inv_one, one_mul, Pi.mul_apply] using (γ2 i).mul (lim τ hτ.1.2)))).mul
      (w := pt.evHom χ b) h3
  simp only [← map_mul (pt.evHom χ), ← map_prod (pt.evHom χ)] at h3
  have eG := hG.unique hπ.field
  have fac (i) : ∃ z, ∀ q, HasLim q 1 → HasLim (fun m => if (γ m i * χ' m) (τ m) = 1 then q m - (γ m i * χ' m) (φ m) else 1) z := by
    obtain ⟨z, hz⟩ := exists_hasLim (a := fun m => γ m i (φ m)) (C := 1) ((γ1.and (φ1.and eG)).mono fun m ⟨s, ⟨a, f, f1, f2⟩, e⟩ =>
      (norm_char ((v m).isClosed_D.inter (X.π x m).K.fixingSubgroup_isClosed) (s.1.1 i)
        ⟨((v m).D.mul_mem_cancel_left (inv_mem (pow_mem f1.mem_D _))).1 ((v m).I_le_D f2), e.ge a⟩).le)
    rcases NatHyperfilter.em fun m => (γ m i * χ' m) (τ m) = 1 with k | k
    · exact ⟨_, fun q h => (h.sub (hz.mul (hasLim_const_iff.2 (li.lim φ φ2.1)))).congr (k.mono fun _ h => (if_pos h).symm)⟩
    · exact ⟨1, fun _ _ => HasLim.one.congr (k.mono fun _ h => (if_neg h).symm)⟩
  choose z fac using fac
  have q : HasLim (fun m => C.cyc p (φ m)) 1 := by
    have e : Cheb.padicCyclotomicCharacter₂ p (toAbsoluteGalois p (ofSeq p φ)) = 1 := (φ2.isDeep_iff np).1 dp
    rw [← (algebraMap ℂ_[p] _).map_one, hasLim_const_iff]
    exact (C.Mix.MixedFunctionalEquation.continuous_cyc.tendsto' _ _ (by rw [← toAbsGaloisRat_ofSeq (p := p), C.Mix.MixedFunctionalEquation.cyc_eq, e]; simp)).comp (tendsto_ultralimit φ)
  have h1 := (HasLim.prod .univ fun i _ => fac i _ .one).mul h1
  refine ⟨_, _, _, And.imp h1.congr (fun h => ⟨(HasLim.prod .univ fun i _ => fac i _ q).mul h2, h3, h⟩) (eventually_and.1 ?_)⟩
  filter_upwards [T, γ1, h4, eG, hπ.basic, X.rank x hx, li.alg _ hπ.field, sq_eq ((sq_spec hU.1).union (hG.prime v)),
    isLev_seq hU hG (sq_spec hU.1), ((sq_spec hU.1).not_mem v).1 nU, char_ne np,
    (li.zpow (p ^ n : ℕ)).isChar hG setSeq_p le_rfl (by rwa [zpow_natCast])] with m T ⟨s, j, o⟩ r eG b rk wt eU lev nv ne un
  have tw := Aut.isTwist wt
  obtain ⟨e, r⟩ := T.2.2 _ _ (j + n) _ _ _ ((twist_N b.le_E wt).trans rk) (tw.field.trans eG)
    (((Partner.locEx p B.toZ IsIso.out _ _ b.le_E ne).1 _ _ tw).1 _ _ s) (fun i g h => by
      have : χ' m g ^ p ^ n = 1 := (zpow_natCast _ _).symm.trans (un.unr _ ne g h.2 h.1)
      rw [Pi.mul_apply, mul_pow, pow_add, pow_mul, pow_mul', this, o i g (eG ▸ h), one_pow, one_pow, one_mul]) (Aut.isBracket b wt cr (eG ▸ lev)) lev.1 nv r
  rw [eU]
  refine ⟨by rw [← eG, normalizedLValue_insert b wt cr (eG ▸ lev) nv, e], (congrArg _ ?_).mp r⟩
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  simp only [Pi.mul_apply, mul_assoc, mul_inv_cancel_left₀ (Units.ne_zero _), mul_left_comm (c m)]

theorem deep (tor : ∀ w ∈ S, w ∉ pPlaces p → X.Toral w) : Deep W t X S S ν per := by
  have := (C.Mix.MixedFunctionalEquation.induct (fun U => pPlaces p ⊆ U ∧ Deep W t X S U ν per) (isLevel_pPlaces L.toSubgroup).1 lev.1.1
    (fun w _ => (Z.exists_ofSeq_mem_prime L w).imp fun _ h => And.intro h trivial) ⟨le_rfl, 1, isUnit_one, fun x hx => ?_⟩
    fun U v hU _ m n _ h => ⟨h.1.trans Set.subset_union_left, h.2.insert hX unr ⟨hU, h.1⟩ n (tor _ m (mt (@h.1 _) n))⟩).2
  · rwa [Set.union_eq_right.2 lev.1.2] at this
  obtain ⟨y, rfl, hπ⟩ := hX x hx
  have lv := isLevel_pPlaces L.toSubgroup
  refine ⟨1, fun χ χ' k li cr _ ⟨z, h⟩ => ?_⟩
  have h := h _ _ _ li (sq_spec lv.1)
  refine ⟨z, _, fun _ => 1, h, h, (congrArg _ ((isPoint y).evHom χ).map_one).mpr .one, ?_⟩
  filter_upwards [hπ.basic, li.alg _ hπ.field, sq_eq (setSeq_p (p := p)), isLev_seq lv hπ.field (sq_spec lv.1)] with m b wt e lev
  rw [mul_one]
  exact rel_base e (Aut.isBracket b wt cr lev)

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
