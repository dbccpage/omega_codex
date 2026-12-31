import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule IsLocalRing
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.FiniteOrderCorrection

theorem pigeon {T : Type*} [Finite T] (R : ℕ → T → Prop) (anti : ∀ a b t, a ≤ b → R b t → R a t)
    (h : ∀ b, ∃ t, R b t) : ∃ t, ∀ b, R b t := by
  by_contra c
  push Not at c
  choose f hf using c
  cases nonempty_fintype T
  obtain ⟨t, ht⟩ := h (Finset.univ.sup f)
  exact hf t (anti _ _ t (Finset.le_sup (Finset.mem_univ t)) ht)

theorem big_out (P : Ideal Zb) (hP : P.IsMaximal) : ∃ c : ℕ, ∀ l : ℕ, l.Prime → c < l → (l : Zb) ∉ P := by
  by_cases e : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P
  · obtain ⟨p, pp, hp⟩ := e
    refine ⟨p, fun l hl hlt hm => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have co : IsCoprime (p : ℤ) (l : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes pp hl).2 hlt.ne)
    obtain ⟨a, b, hab⟩ := co.map (Int.castRingHom Zb)
    rw [← hab]
    simp only [eq_intCast, Int.cast_natCast]
    exact P.add_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ hm)
  · push Not at e
    exact ⟨0, fun l hl _ => e l hl⟩

variable {l : ℕ} [Fact l.Prime]

theorem red_one (j : Qb →+* Ql l) {m e : Qbˣ} {w : (kl l)ˣ}
    (h1 : ∃ o : Ol l, (o : Ql l) = j m ∧ (w : kl l) * residue (Ol l) o = 1)
    (h2 : ∃ o : Ol l, (o : Ql l) = j e ∧ residue (Ol l) o = (w : kl l)) :
    ‖j (((m * e : Qbˣ) : Qb) - 1)‖ < 1 := by
  obtain ⟨o, ho, ha⟩ := h1
  obtain ⟨o', ho', hb⟩ := h2
  have e1 : ((o * o' - 1 : Ol l) : Ql l) = j (((m * e : Qbˣ) : Qb) - 1) := by
    simp [ho, ho']
  rw [← e1]
  apply LocalLiftingRing.res_iff.1
  rw [map_sub, map_mul, hb, mul_comm, ha, map_one, sub_self]

def zr (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l :=
  haveI : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  ZMod.castHom (dvd_refl l) (kl l)

theorem zk_eq_zr (a : ZMod l) : zk l a = zr l a := by
  simp [zk, zr, ZMod.natCast_val]

theorem red_root (j : Qb →+* Ql l) {m e : Qbˣ} {w : (kl l)ˣ} (c : ZMod l) (a : ℤ) (q : ℕ)
    (hq : c ^ 2 - a * c + q = 0)
    (h1 : ∃ o : Ol l, (o : Ql l) = j m ∧ zk l c * ((w : kl l) * residue (Ol l) o) = 1)
    (h2 : ∃ o : Ol l, (o : Ql l) = j e ∧ residue (Ol l) o = (w : kl l)) :
    ‖j (((m * e : Qbˣ) : Qb)⁻¹ ^ 2 - a * ((m * e : Qbˣ) : Qb)⁻¹ + q)‖ < 1 := by
  obtain ⟨o, ho, ha⟩ := h1
  obtain ⟨o', ho', hb⟩ := h2
  rw [zk_eq_zr, ← hb] at ha
  have hm : IsUnit (o * o') := by
    apply (residue_ne_zero_iff_isUnit _).1
    rw [map_mul]
    intro h0
    have : zr l c * (residue (Ol l) o' * residue (Ol l) o) = 0 := by
      rw [mul_comm (residue (Ol l) o'), h0, mul_zero]
    rw [ha] at this
    exact one_ne_zero this
  obtain ⟨u, hu⟩ := hm
  have e1 : ((u : Ol l) : Ql l) = j ((m * e : Qbˣ) : Qb) := by
    rw [hu]; simp [ho, ho']
  have e2 : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = j (((m * e : Qbˣ) : Qb)⁻¹) := by
    rw [map_inv₀, ← e1]
    apply eq_inv_of_mul_eq_one_left
    rw [← Subring.coe_mul, ← Units.val_mul]
    simp
  have e3 : residue (Ol l) ((u⁻¹ : (Ol l)ˣ) : Ol l) = zr l c := by
    have r1 : residue (Ol l) (u : Ol l) * residue (Ol l) ((u⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have r2 : residue (Ol l) (u : Ol l) * zr l c = 1 := by
      rw [hu, map_mul, ← ha]; ring
    have hne : residue (Ol l) (u : Ol l) ≠ 0 := left_ne_zero_of_mul_eq_one r1
    exact mul_left_cancel₀ hne (r1.trans r2.symm)
  generalize ((u⁻¹ : (Ol l)ˣ) : Ol l) = t at e2 e3
  have e4 : ((t ^ 2 - (a : Ol l) * t + (q : Ol l) : Ol l) : Ql l) =
      j (((m * e : Qbˣ) : Qb)⁻¹ ^ 2 - a * ((m * e : Qbˣ) : Qb)⁻¹ + q) := by
    rw [map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, ← e2]; simp
  rw [← e4]
  apply LocalLiftingRing.res_iff.1
  have e5 := congrArg (zr l) hq
  simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_zero] at e5
  simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, e3]
  exact e5
end ModularityOverCMFields.FiniteOrderCorrection
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule IsLocalRing
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.FiniteOrderCorrection
open ModularityOverCMFields.M
variable {k : Fld} [NumberField k]

structure LocalReductionDataAtPrime (W : WeierstrassCurve Qb) (Φ : Finset (k →+* Qb)) (N₀ : ℕ) (μ₀ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ) (l : ℕ) [Fact l.Prime]
    (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ) (ω : WeilDeligneTheory.IdeleGroup₄ k →* (kl l)ˣ) (e : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ) : Prop where
  typ : HasModLCharacterType k W Φ N₀ l j χ
  unit : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)) (a : ℤ) (b : (v.adicCompletion k)ˣ), P.IsMaximal →
    P.under (𝓞 k) = v.asIdeal → (l : Zb) ∉ P → GoodAt k W P a → Valued.v (b : v.adicCompletion k) = 1 →
    ∃ o : Ol l, (o : Ql l) = j (μ₀ (WeilDeligneTheory.R.atF v b)) ∧ (ω (WeilDeligneTheory.R.atF v b) : kl l) * residue (Ol l) o = 1
  unif : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)) (φ : G) (b : (v.adicCompletion k)ˣ), P.IsMaximal →
    P.under (𝓞 k) = v.asIdeal → (l : Zb) ∉ P → (∃ a, GoodAt k W P a) → IsFrob k P φ →
    Valued.v (b : v.adicCompletion k) = WithZero.exp (-1 : ℤ) →
    ∃ o : Ol l, (o : Ql l) = j (μ₀ (WeilDeligneTheory.R.atF v b)) ∧
      (zk l (χ φ : ZMod l)) * ((ω (WeilDeligneTheory.R.atF v b) : kl l) * residue (Ol l) o) = 1
  red : ∀ x, ∃ o : Ol l, (o : Ql l) = j (e x) ∧ residue (Ol l) o = (ω x : kl l)

theorem isAlgebraicIdeleCharacter_mul (hZ : EqZeroOfSmallAtInfinitelyManyPrimes) (W : WeierstrassCurve Qb) (Φ : Finset (k →+* Qb)) (N₀ : ℕ) (μ₀ e : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ)
    (U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k)) (hUo : IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k))) (hU1 : ∀ u ∈ U, μ₀ u = 1) (hU2 : ∀ u ∈ U, e u = 1)
    (hp : ∀ x : kˣ, (μ₀ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) (hp2 : ∀ x : kˣ, e (WeilDeligneTheory.principalIdele₄ k x) = 1)
    (hL : ∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ) (ω : WeilDeligneTheory.IdeleGroup₄ k →* (kl l)ˣ),
      b < l ∧ LocalReductionDataAtPrime W Φ N₀ μ₀ l j χ ω e) : IsAlgebraicIdeleCharacter k W Φ (μ₀ * e) := by
  refine ⟨⟨U, hUo, fun u hu => by rw [MonoidHom.mul_apply, hU1 u hu, hU2 u hu, one_mul]⟩, fun x => ?_, ?_⟩
  · rw [MonoidHom.mul_apply, hp2, mul_one, hp]
  intro P v a hP hv hg b
  obtain ⟨c, hc⟩ := big_out P hP
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · refine Units.ext (sub_eq_zero.1 (hZ _ fun B => ?_))
    obtain ⟨l, fl, j, χ, ω, hlt, hD⟩ := hL (max B c)
    refine ⟨l, fl, j, (le_max_left _ _).trans_lt hlt, ?_⟩
    exact red_one j (hD.unit P v a b hP hv (hc l fl.out ((le_max_right _ _).trans_lt hlt)) hg hb) (hD.red _)
  · refine hZ _ fun B => ?_
    obtain ⟨l, fl, j, χ, ω, hlt, hD⟩ := hL (max B c)
    refine ⟨l, fl, j, (le_max_left _ _).trans_lt hlt, ?_⟩
    have nl := hc l fl.out ((le_max_right _ _).trans_lt hlt)
    obtain ⟨φ, hφ⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob (WeilDeligneTheory.Pt.mk k inferInstance v P hP hv)
    exact red_root j _ a (normOfPlaceUnder k P) (hD.typ.frob P a φ hP hg nl hφ)
      (hD.unif P v φ b hP hv nl ⟨a, hg⟩ hφ hb) (hD.red _)
end ModularityOverCMFields.FiniteOrderCorrection
namespace ModularityOverCMFields.M
open ModularityOverCMFields.FiniteOrderCorrection in
theorem muTwOf : MuTwOf := by
  intro hO hC hZ k _ W Φ N₀ B₀ μ₀ hov hN hG hU hp hu hF
  obtain ⟨U, b₀, hUo, hU1, key⟩ := hO k W Φ N₀ B₀ μ₀ hov hN hG hU hp hu
  have fC := hC k U hUo
  set S := U ⊔ (WeilDeligneTheory.principalIdele₄ k).range with hS
  have h0 : Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S) ≠ 0 := Nat.card_pos.ne'
  have : NeZero (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S)) := ⟨h0⟩
  let eo : (WeilDeligneTheory.IdeleGroup₄ k ⧸ S →* rootsOfUnity (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S)) Qb) → (WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ) := fun η =>
    (Subgroup.subtype _).comp (η.comp (QuotientGroup.mk' S))
  have he : ∀ η, ∀ u ∈ S, eo η u = 1 := fun η u hu => by
    have : (QuotientGroup.mk' S) u = 1 := (QuotientGroup.eq_one_iff u).2 hu
    simp only [eo, MonoidHom.comp_apply, this, map_one]
  have : Finite (WeilDeligneTheory.IdeleGroup₄ k ⧸ S →* rootsOfUnity (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S)) Qb) :=
    Finite.of_injective (fun f => (f : WeilDeligneTheory.IdeleGroup₄ k ⧸ S → rootsOfUnity (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S)) Qb)) DFunLike.coe_injective
  obtain ⟨η, hη⟩ := pigeon (fun b η => ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ)
      (ω : WeilDeligneTheory.IdeleGroup₄ k →* (kl l)ˣ), b < l ∧ LocalReductionDataAtPrime W Φ N₀ μ₀ l j χ ω (eo η))
    (fun a b t hab ⟨l, fl, j, χ, ω, hlt, hD⟩ => ⟨l, fl, j, χ, ω, hab.trans_lt hlt, hD⟩) fun b => by
      obtain ⟨l, fl, j, χ, hlt, hs, ht⟩ := hF (max b (max b₀ (Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S))))
      have l1 : b < l := (le_max_left _ _).trans_lt hlt
      have l2 : b₀ < l := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlt
      have l3 : Nat.card (WeilDeligneTheory.IdeleGroup₄ k ⧸ S) < l := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt
      obtain ⟨ω, w1, w2, w3, w4⟩ := key l j χ l2 hs ht
      have hk : S ≤ ω.ker := sup_le (fun u hu => w1 u hu) (by rintro _ ⟨x, rfl⟩; exact w2 x)
      obtain ⟨η, hη⟩ := lift_root j (QuotientGroup.lift S ω hk) l3
      exact ⟨η, l, fl, j, χ, ω, l1, ht, w3, w4, fun x => hη (x : WeilDeligneTheory.IdeleGroup₄ k ⧸ S)⟩
  exact ⟨μ₀ * eo η, isAlgebraicIdeleCharacter_mul hZ W Φ N₀ μ₀ (eo η) U hUo hU1 (fun u hu => he η u (le_sup_left (a := U) hu)) hp
    (fun x => he η _ (le_sup_right (b := (WeilDeligneTheory.principalIdele₄ k).range) ⟨x, rfl⟩)) hη⟩
end ModularityOverCMFields.M
end
end
