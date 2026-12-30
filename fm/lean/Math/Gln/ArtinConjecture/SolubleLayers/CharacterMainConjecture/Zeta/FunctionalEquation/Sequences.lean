import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitFields.Sequences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure

noncomputable section
namespace ArtinSoluble.C.Mix.MixedFunctionalEquation
open Z Filter Topology Ultra
open PadicHodge (Qp Γ)
open Cheb (padicCyclotomicCharacter₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {S T U I J : Set (Place p)} {χ ψ : Twist K}
  {X Y : ℕ → GQ → ℂ_[p]} {k : GQ → ℤ} {v : ℕ → QPlace}

def sq (S : Set (Place p)) : ℕ → Set QPlace := Classical.epsilon (IsSetSeq S)

theorem sq_spec (h : IsPrimeSet K S) : IsSetSeq S (sq S) :=
  let ⟨_, _, k⟩ := Zeta.LimitFieldCharacters.exists_fields K; Classical.epsilon_spec (k.exists_setSeq h)

theorem sq_eq {S'} (h : IsSetSeq S S') : ∀ᶠ m in NatHyperfilter, sq S m = S' m := IsSetSeq.unique (Classical.epsilon_spec (p := IsSetSeq S) ⟨_, h⟩) h

theorem induct (P : Set (Place p) → Prop) {Q : (ℕ → QPlace) → Prop} (hI : IsPrimeSet K I) (hJ : IsPrimeSet K J)
    (hQ : ∀ w ∈ J, ∃ v, Place.ofSeq p v ∈ w.prime K ∧ Q v) (h0 : P I)
    (h : ∀ U v, IsPrimeSet K U → U ⊆ I ∪ J → Place.ofSeq p v ∈ J → Place.ofSeq p v ∉ U → Q v → P U → P (U ∪ (Place.ofSeq p v).prime K)) :
    P (I ∪ J) := by
  have sub {U : Set (Place p)} (h : IsPrimeSet K U) {w} (hw : w ∈ U) : w.prime K ⊆ U := by rintro _ ⟨g, hg, rfl⟩; exact h.1 g hg w hw
  obtain ⟨n, w, w1, w2⟩ := hJ.exists_reps
  suffices ∀ s : Finset (Fin n), ∃ U, IsPrimeSet K U ∧ I ⊆ U ∧ U ⊆ I ∪ J ∧ (∀ i ∈ s, w i ∈ U) ∧ P U by
    obtain ⟨U, a, b, c, d, e⟩ := this .univ
    rwa [← c.antisymm (Set.union_subset b fun x hx => let ⟨i, h⟩ := w2 x hx; sub a (d i (by simp)) h)]
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨I, hI, by simpa⟩
  | insert i s _ ih =>
    obtain ⟨U, a, b, c, d, e⟩ := ih
    simp only [Finset.forall_mem_insert]
    by_cases m : w i ∈ U
    · exact ⟨U, a, b, c, ⟨m, d⟩, e⟩
    obtain ⟨v, hv, q⟩ := hQ _ (w1 i)
    have m' : w i ∈ (Place.ofSeq p v).prime K := by rw [Place.prime_eq_of_mem hv]; exact Place.mem_prime_self ..
    have j := sub hJ (w1 i) hv
    exact ⟨_, a.union (Place.isPrimeSet_prime ..), b.trans Set.subset_union_left, Set.union_subset c ((sub hJ j).trans Set.subset_union_right),
      ⟨.inr m', fun i h => .inl (d i h)⟩, h U v a c j (fun h => m (sub a h m')) q e⟩

def cc (χ : Twist K) : K.toSubgroup →* ℂ_[p] := (algebraMap (Qp p) ℂ_[p]).toMonoidHom.comp ((Units.coeHom _).comp χ.toMonoidHom)

theorem cc_apply (g) : cc χ g = algebraMap (Qp p) ℂ_[p] (χ g).1 := rfl
theorem continuous_cc (χ : Twist K) : Continuous (cc χ) := by rw [funext cc_apply]; fun_prop
theorem cc_eq_one {g} : cc χ g = 1 ↔ χ g = 1 := by rw [cc_apply, FaithfulSMul.algebraMap_eq_one_iff, Units.val_eq_one]
theorem cc_ne (χ : Twist K) (g) : cc χ g ≠ 0 := ((Group.isUnit g).map _).ne_zero

structure Alg (B : Base p) (k : GQ → ℤ) (χ : Twist K) (X : ℕ → GQ → ℂ_[p]) : Prop where
  lim : ∀ s (h : ofSeq p s ∈ K.toSubgroup), Tendsto (fun m => X m (s m)) NatHyperfilter (𝓝 (cc χ ⟨_, h⟩))
  pro : ∀ g, ‖(χ g : Qp p) - 1‖ < 1
  alg : ∀ᶠ m in NatHyperfilter, IsAlg B (fixedGrp K) (X m) k
  const : ∃ n > 0, ∃ χ₀ : GQ → ℂ_[p], ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp K, X m g ^ n = χ₀ g

variable (K T X) in
abbrev HasLevelEventually : Prop := ∀ᶠ m in NatHyperfilter, Z.IsChar (fixedGrp K) (sq T m) (X m)

theorem Alg.isAlgSeq (h : Alg B k χ X) (hT : IsLevel K T) (l : HasLevelEventually K T X) : IsAlgSeq B T χ k (sq T) X :=
  ⟨sq_spec hT.1, fun s m => hasLim_const_iff.2 (h.lim s m), l.and h.alg, h.const⟩

theorem of_algSeq {S'} (h : IsAlgSeq B T χ k S' X) (pt : IsPt T χ) : Alg B k χ X ∧ HasLevelEventually K T X :=
  ⟨⟨fun s m => hasLim_const_iff.1 (h.lim s m), pt.pro, h.alg.mono fun _ h => h.2, h.const⟩,
    (h.alg.and (sq_eq h.level)).mono fun _ h => h.2 ▸ h.1.1⟩

theorem cyc_eq (g) : cyc p g = algebraMap ℚ_[p] ℂ_[p] ((padicCyclotomicCharacter₂ p g).1 : ℚ_[p]) := by
  rw [Algebra.algebraMap_eq_smul_one]; rfl

theorem continuous_cyc : Continuous (cyc p) := by
  rw [funext cyc_eq]
  have : Continuous fun g => (padicCyclotomicCharacter₂ p g).1 := Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ Qb)
  exact (continuous_algebraMap _ _).comp' (continuous_subtype_val.comp' this)

theorem Alg.dual (h : Alg B k χ X) (op : IsOpen (fixedGrp K : Set GQ)) (pt : IsPt T ψ)
    (e : ∀ g, (χ g * ψ g : Qp p) = (ArtinSoluble.eps p g : ℤ_[p]) • 1) : Alg B (1 - k) ψ fun m => cyc p / X m := by
  obtain ⟨n, n0, χ₀, c⟩ := h.const
  refine ⟨fun s m => ?_, pt.pro, h.alg.mono fun m a => ?_, n, n0, cyc p ^ n / χ₀, c.mono fun m h g hg => by simp [div_pow, h g hg]⟩
  · have := ((continuous_cyc.tendsto _).comp (tendsto_ultralimit s)).div (h.lim s m) (cc_ne _ _)
    rwa [show cyc p (ulim s) = cc χ ⟨_, m⟩ * cc ψ ⟨_, m⟩ by
      rw [cc_apply, cc_apply, ← map_mul, e, ← Algebra.algebraMap_eq_smul_one, cyc_eq, ← toAbsGaloisRat_ofSeq (p := p)]; rfl,
      mul_div_cancel_left₀ _ (cc_ne _ _)] at this
  · simpa [div_eq_mul_inv, sub_eq_add_neg] using (isAlg_cyc.res le_top op).mul (a.zpow (-1))

variable (fixed : IsFixedField K.toSubgroup)
include fixed

theorem mem_fixed {g : 𝔾 p} : toAbsoluteGalois p g ∈ fixedGrp K ↔ g ∈ K.toSubgroup := by
  simpa using K.toSubgroup.mul_mem_cancel_right (y := g) (fixed (g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g)) (by simp))

theorem isOpen_fixed : IsOpen (fixedGrp K : Set GQ) := by
  rw [← (IsQuotientMap.of_surjective_continuous (fun g => ⟨_, toAbsGaloisRat_ofAbsGaloisRat g⟩) (map_continuous (toAbsoluteGalois p))).isOpen_preimage,
    show toAbsoluteGalois p ⁻¹' (fixedGrp K : Set GQ) = K from Set.ext fun _ => mem_fixed fixed]
  exact K.isOpen

theorem fieldSeq : IsFieldSeq K.toSubgroup fun _ => fixedGrp K :=
  fun s => (mem_fixed fixed).symm.trans (toGQ_ofSeq_mem_iff_eventually ⟨_, isOpen_fixed fixed⟩ s)

theorem sq_add (h : IsPrimeSet K S) (v) : ∀ᶠ m in NatHyperfilter, sq (S ∪ (Place.ofSeq p v).prime K) m = sq S m ∪ primeOf (fixedGrp K) (v m) :=
  sq_eq ((sq_spec h).union ((fieldSeq fixed).prime v))

theorem sq_lev (h : IsLevel K S) : ∀ᶠ m in NatHyperfilter, IsLev p (fixedGrp K) (sq S m) := Zeta.LimitFieldCharacters.ae_lev (fieldSeq fixed) (sq_spec h.1) h

theorem level_cyc_div (hT : IsLevel K T) (l : HasLevelEventually K T X) : HasLevelEventually K T fun m => cyc p / X m := by
  filter_upwards [l, sq_lev fixed hT] with m h lev
  exact ⟨continuous_cyc.continuousOn.div h.cont fun g hg z => by simpa [h.one, z] using h.mul g hg _ (inv_mem hg), by simp [cyc_eq, h.one],
    fun a ha b hb => by simp only [Pi.div_apply, h.mul a ha b hb, cyc_eq, map_mul, Units.val_mul, PadicInt.coe_mul, div_mul_div_comm],
    fun v hv i a b => by simp [h.unr v hv i a b, cyc_eq, Cheb.padicCyclotomicCharacter_inertia (mt (lev.above v) hv) b]⟩

theorem char_ne (h : Place.ofSeq p v ∉ pPlaces p) : ∀ᶠ m in NatHyperfilter, (v m).char ≠ p := by
  filter_upwards [sq_lev fixed (isLevel_pPlaces _), ((sq_spec (isLevel_pPlaces K.toSubgroup).1).not_mem v).1 h] with m a using mt (a.above _)

theorem tendsto_deep (np : Place.ofSeq p v ∉ pPlaces p) (h : (Place.ofSeq p v).IsDeep K) :
    Tendsto (fun m => ((v m).char : ℂ_[p]) ^ Z.resDeg (fixedGrp K) (v m)) NatHyperfilter (𝓝 1) := by
  obtain ⟨φ, a, b⟩ := (fieldSeq fixed).exists_frob v
  have e : padicCyclotomicCharacter₂ p (toAbsoluteGalois p (ofSeq p φ)) = 1 := (b.isDeep_iff np).1 h
  have e : cyc p (ulim φ) = 1 := by rw [← toAbsGaloisRat_ofSeq (p := p), cyc_eq, e]; simp
  have := ((continuous_cyc.tendsto' _ _ e).comp (tendsto_ultralimit φ)).inv₀ one_ne_zero
  rw [inv_one] at this
  refine this.congr' ?_
  filter_upwards [a, char_ne fixed np] with m ⟨_, f, f1, f2⟩ ne
  have := Cheb.padicCyclotomicCharacter_inertia ne f2
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  refine inv_eq_of_mul_eq_one_right ?_
  simpa [cyc_eq, ← this, mul_pow] using
    congrArg (fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] a ^ Z.resDeg (fixedGrp K) (v m)) (Cheb.padicCyclotomicCharacter_frobenius ne f1)

namespace Alg
variable (h : Alg B k χ X)
include h

theorem near_one : ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp K, ‖X m g - 1‖ < 1 := los_eventually_forall fun s hs =>
  ((h.lim s ((fieldSeq fixed s).2 hs)).sub_const 1).norm.eventually_lt_const (by
    rw [cc_apply, ← map_one (algebraMap (Qp p) ℂ_[p]), ← map_sub, norm_algebraMap']; exact h.pro _)

theorem le_one : ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp K, ‖X m g‖ ≤ 1 := (h.near_one fixed).mono fun m h g hg => by
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h g hg).le norm_one.le)

theorem unr (u : ∀ᶠ m in NatHyperfilter, ∀ i ∈ fixedGrp K, i ∈ (v m).I → X m i = 1) (g : K.toSubgroup) (hg : ↑g ∈ (Place.ofSeq p v).I) : cc χ g = 1 := by
  rw [Place.I_ofSeq] at hg
  refine by_contra fun n => limSub_subset (K.isOpen.isOpenMap_subtype_val _
    (isOpen_ne_fun (continuous_cc χ) (continuous_const (y := 1)))).isClosed_compl ?_ hg ⟨g, n, rfl⟩
  rintro s hs ⟨⟨_, m⟩, n, rfl⟩
  exact n (tendsto_nhds_unique (h.lim s m) (tendsto_const_nhds.congr' ((u.and ((fieldSeq fixed s).1 m)).mono fun m h => (h.1 _ h.2 (hs m)).symm)))

theorem isPt (hT : IsLevel K T) (l : HasLevelEventually K T X) : IsPt T χ := by
  refine ⟨fun w hw g hg => ?_, h.pro⟩
  obtain ⟨v, a, ha, e⟩ := exists_ofSeq_mem_prime K w
  have nv : Place.ofSeq p v ∉ T := e ▸ mt (hT.stable.smul_mem_iff ha).1 hw
  have := h.unr fixed (v := v) ((l.and (((sq_spec hT.1).not_mem v).1 nv)).mono fun m h => h.1.unr _ h.2) (⟨a, ha⟩ * g * ⟨a, ha⟩⁻¹)
    (by rw [← e, Place.mem_I_smul]; simpa [mul_assoc] using hg)
  rwa [cc_eq_one, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this

theorem exists_twist (hS : IsLevel K S) (hT : IsLevel K T) (l : HasLevelEventually K T X) (pt : IsPt T ψ) (fin : IsOfFinOrder (ψ / χ))
    (e : ∀ w ∈ S, ∀ g : K.toSubgroup, ↑g ∈ w.D → ψ g = χ g) :
    ∃ Y, Alg B k ψ Y ∧ HasLevelEventually K T Y ∧ ∀ᶠ m in NatHyperfilter, ∀ v ∈ sq S m, ∀ g ∈ v.D ⊓ fixedGrp K, Y m g = X m g := by
  obtain ⟨N, N0, hN⟩ := PointsOnArcs.fin_iff.1 fin
  have hN (g) : cc (ψ / χ) g ^ N = 1 := by rw [← map_pow, cc_eq_one, map_pow, hN]
  have one {g} (h : ψ g = χ g) : cc (ψ / χ) g = 1 := cc_eq_one.2 (div_eq_one.2 h)
  have : DiscreteTopology (Polynomial.nthRootsFinset N (1 : ℂ_[p])) := @Finite.instDiscreteTopology _ _ _ (Finite.of_fintype _)
  have lc : IsLocallyConstant (cc (ψ / χ)) := ((IsLocallyConstant.iff_continuous _).2
    ((continuous_cc (ψ / χ)).subtype_mk (p := (· ∈ Polynomial.nthRootsFinset N 1)) fun g => (Polynomial.mem_nthRootsFinset N0 _).2 (hN g))).comp Subtype.val
  obtain ⟨ν, ν1, ν2⟩ := exists_charSeq _ lc (fun w hw g hg => one ((pt.unr w hw g hg).trans ((h.isPt fixed hT l).unr w hw g hg).symm))
    (fieldSeq fixed) (sq_spec hT.1)
  have ν3 : ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp K, ν m g ^ N = 1 :=
    los_eventually_forall fun s hs => (ν2 s ⟨_, (fieldSeq fixed s).2 hs⟩ rfl).mono fun _ e => e ▸ hN _
  obtain ⟨n, n0, χ₀, c⟩ := h.const
  refine ⟨X * ν, ⟨fun s m => ?_, pt.pro, ?_, n * N, by positivity, χ₀ ^ N, ?_⟩, (l.and ν1).mono fun _ h => h.1.mul' h.2,
    los_eventually_forall fun v hv => los_eventually_forall fun s hs => ?_⟩
  · have := (h.lim s m).mul (tendsto_const_nhds.congr' (EventuallyEq.symm (ν2 s ⟨_, m⟩ rfl)))
    rwa [cc_apply, cc_apply, ← map_mul, ← Units.val_mul, ← ContinuousMonoidHom.mul_apply, mul_div_cancel] at this
  · filter_upwards [h.alg, ν1, ν3] with m a b c
    simpa using a.mul (.of_finite (isOpen_fixed fixed) ⟨b.cont, b.one, b.mul, by simp⟩ N0 c)
  · filter_upwards [c, ν3] with m a b g hg
    rw [Pi.mul_apply, Pi.mul_apply, mul_pow, pow_mul, pow_mul', a g hg, b g hg]; simp
  · filter_upwards [ν2 s ⟨_, (fieldSeq fixed s).2 (hs.mono fun _ h => h.2)⟩ rfl] with m a
    rw [Pi.mul_apply, Pi.mul_apply, a, one (e _ ((sq_spec hS.1 v).2 hv) _ (ofSeq_mem_D (hs.mono fun _ h => h.1))), mul_one]

theorem exists_local (v : QPlace) : ∃ χ₀, IsAlg B (fixedGrp K) χ₀ k ∧ ∀ᶠ m in NatHyperfilter, ∀ g ∈ v.D ⊓ fixedGrp K, X m g = χ₀ g := by
  suffices ∀ᶠ m in NatHyperfilter, ∀ g : ↥(v.D ⊓ fixedGrp K), X m g = cc χ ⟨ofAbsGaloisRat p g, g.2.2⟩ from
    let ⟨m, a, b⟩ := (h.alg.and this).exists; ⟨_, a, this.mono fun _ c g hg => (c ⟨g, hg⟩).trans (b _).symm⟩
  refine los fun s => ?_
  have m : ofSeq p (s ·) ∈ K.toSubgroup := (fieldSeq fixed _).2 (.of_forall fun m => (s m).2.2)
  have l := tendsto_ultralimit fun m => ofAbsGaloisRat p (s m)
  rw [(Place.bijOn_ofQ v).1.injOn ((Place.ofQ p v).isClosed_D.mem_of_tendsto l (.of_forall fun m => Place.ofAbsGaloisRat_mem_D_ofQ.2 (s m).2.1))
    (ofSeq_mem_D (v := fun _ => v) (.of_forall fun m => (s m).2.1))
    (tendsto_nhds_unique (((map_continuous (toAbsoluteGalois p)).tendsto _).comp l) (by simpa [Function.comp_def, toAbsGaloisRat_ofSeq] using tendsto_ultralimit _))] at l
  have l : Tendsto (fun m => (⟨ofAbsGaloisRat p (s m), (s m).2.2⟩ : K.toSubgroup)) NatHyperfilter (𝓝 ⟨_, m⟩) := tendsto_subtype_rng.2 l
  have l := (h.lim _ m).div (((continuous_cc χ).tendsto _).comp l) (cc_ne _ _)
  rw [div_self (cc_ne _ _)] at l
  obtain ⟨n, n0, χ₀, c⟩ := h.const
  have e (g) (hg : g ∈ fixedGrp K) : cc χ ⟨ofAbsGaloisRat p g, hg⟩ ^ n = χ₀ g :=
    tendsto_nhds_unique ((h.lim (fun _ => g) hg).pow n) (tendsto_const_nhds.congr' (c.mono fun _ h => (h g hg).symm))
  filter_upwards [c, l ((((Polynomial.nthRootsFinset n (1 : ℂ_[p])).finite_toSet.diff (t := {1})).isClosed).compl_mem_nhds (by simp))] with m a b
  refine eq_of_div_eq_one (by_contra fun ne => b ⟨(Polynomial.mem_nthRootsFinset n0 _).2 ?_, ne⟩)
  rw [Pi.div_apply, div_pow, a _ (s m).2.2, ← e _ (s m).2.2]
  exact div_self (pow_ne_zero _ (cc_ne _ _))

end Alg
end ArtinSoluble.C.Mix.MixedFunctionalEquation
