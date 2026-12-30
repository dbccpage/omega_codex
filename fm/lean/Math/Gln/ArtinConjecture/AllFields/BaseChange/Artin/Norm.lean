import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Expansion
import Gln.ArtinConjecture.AllFields.BaseChange.Artin.CharacterTwistNorm
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing CharacterTwistNorm
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {n : ℕ} {O W R B : Type} [CommRing O] [IsCoef p O]
  [CommRing W] [IsCoef p W] [CommRing R] [CommRing B] {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Θ₀ : S.BoundedMeasures 𝔰} {ρ : Pt O (S.Tor (n + 1)) W}

def IsNormOf (ψ : F.G → ZMod p) (θ Θ₀ : S.BoundedMeasures 𝔰) : Prop :=
  ∀ T ≥ S, ∀ (R : Type) [CommRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R), S.Over 𝔰 y.fst →
    ∀ (z : R) (η : T.LevelClassGroup →* Rˣ), ∑ i ∈ .range p, z ^ i = 0 → (∀ g, (η (T.toCl g) : R) = z ^ (ψ g).val) →
      Θ₀.val T y = ∏ i ∈ .range p, θ.val T (y.twist ((η ^ i).comp (.snd _ _)))

namespace UniversalTwistPairs
theorem pComplete_of_over {x : Pt O (S.Tor (n + 1)) R} (h : S.Over 𝔰 x) : PComplete p R :=
  have := h.1; .of_mem ((S.eis O _).map x) (map_natCast x p ▸ Ideal.mem_map_of_mem x Lev.p_mem_eis)

theorem twist_pow {ψ : F.G → ZMod p} {c : T.LevelClassGroup →* Multiplicative (ZMod p)} (hc : ∀ g, ψ g = (c (T.toCl g)).toAdd) {z : R} {η : T.LevelClassGroup →* Rˣ}
    (hz : z ^ p = 1) (e : ∀ g, (η (T.toCl g) : R) = z ^ (ψ g).val) (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (i : ℕ) :
    y.twist ((η ^ i).comp (.snd _ _)) = tw (z ^ i) (c.comp (.snd _ _)) y := twist_eq (pow_pow hz i) fun a => by
  have := e (T.out a.2)
  rw [hc, T.toCl_out] at this
  exact (congrArg (· ^ i) this).trans (pow_right_comm _ _ _)

theorem exists_val [IsNoetherianRing B] (θ : S.BoundedMeasures 𝔰) (c : T.LevelClassGroup →* Multiplicative (ZMod p)) {v : Pt O (S.Tor (n + 1) × T.LevelClassGroup) B} (o : S.Over 𝔰 v.fst) :
    ∃ r, ∀ (R : Type) [CommRing R] (g : B →+* R), S.Over 𝔰 (v.map g).fst → ∀ z : R, ∑ i ∈ .range p, z ^ i = 0 →
      g r = ∏ i ∈ .range p, θ.val T (tw (z ^ i) (c.comp (.snd _ _)) (v.map g)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = Polynomial.X ^ p - Polynomial.C (1 : B) := ⟨_, rfl⟩
  have mo : q.Monic := hq ▸ Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
  have rt : AdjoinRoot.root q ^ p = 1 := by simpa [sub_eq_zero] using congrArg (AdjoinRoot.mk q) hq.symm
  have o' : S.Over 𝔰 (v.fst.map (AdjoinRoot.of q)) :=
    ⟨by rw [AdicCompletionLimits.ideal_map]; exact complete_of_finite o.1 (RingHom.finite_algebraMap.2 mo.finite_adjoinRoot), fun a m => (o.2 a m).map (AdjoinRoot.of q)⟩
  obtain ⟨f, e⟩ := AdjoinRoot.mk_surjective (θ.val T (tw (AdjoinRoot.root q) (c.comp (.snd _ _)) (v.map (AdjoinRoot.of q))))
  refine (exists_norm p f 1).imp fun r h R _ g k z hz => (h R g z 1 hz (by simp)).trans (Finset.prod_congr rfl fun i _ => ?_)
  have := pComplete_of_over o'
  have := pComplete_of_over k
  have zi := pow_pow (CharacterTwistNorm.pow_eq_one hz) i
  have ev : q.eval₂ g (z ^ i) = 0 := by simp [hq, zi]
  have t := tw_map (c := c.comp (.snd _ _)) (x := v.map (AdjoinRoot.of q)) rt (AdjoinRoot.lift g _ ev)
  rw [Pt.map_map, AdjoinRoot.lift_root, AdjoinRoot.lift_comp_of] at t
  rw [← t, θ.val_map, ← e, AdjoinRoot.lift_mk, mul_one]
  · rwa [Pt.fst, tw_pull_one rt fun _ => map_one c, Pt.map_pull]
  · rwa [t, Pt.fst, tw_pull_one zi fun _ => map_one c]
end UniversalTwistPairs
open UniversalTwistPairs

theorem exists_normOf {ψ} (hψ : ψ ∈ S.homs (ZMod p)) (hθ : Th.IsKatz θ) :
    ∃ Θ₀, IsNormOf ψ θ Θ₀ ∧ ∀ T (h : S.DeepLE T), Reduces Θ₀ p h.le := by
  have := hθ.seed.prime
  have cl (T : F.Lev) : ∃ c : T.LevelClassGroup →* Multiplicative (ZMod p), S ≤ T → ∀ g, ψ g = (c (T.toCl g)).toAdd := by
    by_cases h : S ≤ T
    exacts [(T.mem_homs_iff.1 (S.homs_mono h hψ)).imp fun _ k _ => k, ⟨1, fun k => (h k).elim⟩]
  choose c hc using cl
  choose B _ v pair o lift using Lev.BoundedMeasures.exists_pair 𝔰
  have := fun T => (pair T).noetherian
  choose r hr using fun T => exists_val θ (c T) (o T)
  obtain ⟨Θ, e⟩ := Lev.BoundedMeasures.exists_of_pair pair r
  have k (T : F.Lev) (R : Type) [CommRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (h : S.Over 𝔰 y.fst) (z : R) (hz : ∑ i ∈ .range p, z ^ i = 0) :
      Θ.val T y = ∏ i ∈ .range p, θ.val T (tw (z ^ i) ((c T).comp (.snd _ _)) y) := by
    obtain ⟨g, rfl⟩ := lift T R y h
    rw [Θ.val_map _ _ _ (o T) h, e, hr T R g h z hz]
  refine ⟨Θ, fun T le R _ y h z η hz hη => ?_, fun T d R _ y h ker => ?_⟩
  · simp only [twist_pow (hc T le) (CharacterTwistNorm.pow_eq_one hz) hη, k T R y h z hz]
  · rw [k T R y h 1 (by simpa using ker Lev.p_mem_eis)]
    simpa only [one_pow, tw_one, Finset.prod_const, Finset.card_range, pow_one] using (reduces_of_isKatz hθ d R y h ker).pow_pow (n := p)

theorem IsNormOf.isNm_expand {ψ} (h : IsNormOf ψ θ Θ₀) (hρ : S.Near ρ) (le : ρ.centre ≤ 𝔰) (i) (hT : S ≤ T) {c : T.LevelClassGroup →* Multiplicative (ZMod p)}
    (hc : ∀ g, ψ g = (c (T.toCl g)).toAdd) : IsTwistNorm c (expand θ ρ i T) (expand Θ₀ ρ i T) := fun R _ _ g z hz => by
  have z1 := CharacterTwistNorm.pow_eq_one hz
  have e (g) : (chrOf z c (T.toCl g) : R) = z ^ (ψ g).val := by rw [coe_chrOf z1, hc]
  have o : S.Over 𝔰 ((atChar ρ i T).map g).fst := by rw [Pt.fst, Pt.map_pull, ← Pt.fst, atChar_fst, Pt.map_map]; exact over_coef hρ le _
  rw [← map_expand Θ₀ hρ le i g, h T hT R _ o z _ hz e]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [twist_pow hc z1 e, tw_comp (pow_pow z1 k), map_expand θ hρ le]
  intro a
  rw [atChar_eq, shift_of, MonoidHom.coe_snd]; exact ⟨_, rfl⟩

end ArtinAllFields.BaseChange₃
