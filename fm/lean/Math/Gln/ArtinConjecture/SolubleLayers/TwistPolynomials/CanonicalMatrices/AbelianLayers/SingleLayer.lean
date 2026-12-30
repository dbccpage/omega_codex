import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.Characters
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.Permutation
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Ample
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Domination
noncomputable section
namespace ArtinSoluble.G.Can.Exp
open R Ctx Charts Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L : D.Layer} {χ χ₀ : C.UnitValuedFunctions} {M M' : LimitField p}
  {N : Subgroup L.Gal} {Q : Finset D.Probe} {ι κ κ' : Type}

theorem Fix.prime_iff (f : Fix M N) (ab : L.Abelian) (hQ : L.Splits Q) (q q' : Q) (g g' : D.GK) :
    g'.1 • q'.1.w ∈ (g.1 • q.1.w).prime M ↔ q = q' ∧ (L.toGal g)⁻¹ * L.toGal g' ∈ N := by
  rw [ab.mul_comm]
  constructor
  · rintro ⟨m, hm, e⟩
    let k : D.GK := g'⁻¹ * (⟨m, f.le hm⟩ * g)
    have hk : k.1 • q.1.w = q'.1.w := by simp [k, mul_smul, e]
    obtain rfl : q = q' := Subtype.ext (hQ.distinct q q.2 q' q'.2 ⟨k, k.2, hk⟩)
    have e : L.toGal g' = L.toGal (⟨m, f.le hm⟩ * g) := L.toGal_eq.2 (hQ.split q q.2 ⟨hk, k.2⟩)
    rw [e, map_mul, mul_inv_cancel_right]
    exact ⟨rfl, (f.mem _).1 hm⟩
  · rintro ⟨rfl, h⟩
    exact ⟨_, (f.mem (g' * g⁻¹)).2 h, by simp [mul_smul]⟩

variable (M) in
structure Lists (π : Q × L.Gal → κ) (w : κ → Place p) : Prop where
  le : M ≤ D.K
  ex : ∀ k, ∃ (q : Q) (g : D.GK), π (q, L.toGal g) = k ∧ g.1 • q.1.w = w k
  ker : ∀ (q q' : Q) (g g' : D.GK), g'.1 • q'.1.w ∈ (g.1 • q.1.w).prime M ↔ π (q, L.toGal g) = π (q', L.toGal g')

section
variable {π : Q × L.Gal → κ} {w : κ → Place p} {π' : Q × L.Gal → κ'} {w' : κ' → Place p} (h : Lists M π w)
include h

theorem Lists.mem (k) : w k ∈ Setting.primesUnderProbes Q := let ⟨q, g, _, e⟩ := h.ex k; ⟨q, q.2, g, g.2, e⟩

theorem Lists.iff (q : Q) (g : D.GK) (k) : g.1 • q.1.w ∈ (w k).prime M ↔ k = π (q, L.toGal g) := by
  obtain ⟨q', g', rfl, e⟩ := h.ex k
  rw [← e, h.ker]

theorem Lists.distinct : Distinct M w := fun i j => by
  obtain ⟨q, g, rfl, e⟩ := h.ex j
  exact e ▸ (h.iff q g i).1

theorem Lists.above (h' : Lists M' π' w') (ρ : κ' → κ) (hρ : ∀ z, ρ (π' z) = π z) : Over M M' w w' ρ := by
  refine ⟨h.distinct, h'.distinct, fun a => ?_, ?_⟩
  · obtain ⟨q, g, rfl, e⟩ := h'.ex a
    exact e ▸ (h.iff q g _).2 (hρ _)
  · rintro i _ ⟨m, hm, rfl⟩
    obtain ⟨q, g, -, e⟩ := h.ex i
    rw [← e, ← mul_smul]
    exact ⟨_, (h'.iff q (⟨m, h.le hm⟩ * g) _).2 rfl⟩
end

theorem exists_lists {Δ : Type} [Group Δ] {f : L.Gal →* Δ} (hf : Function.Surjective f) (h : Fix M f.ker) (ab : L.Abelian)
    (hQ : L.Splits Q) : ∃ w, Lists (Q := Q) M (Prod.map id f) w := by
  choose s hs using hf.comp L.toGal_surjective
  exact ⟨fun k => (s k.2).1 • k.1.1.w, h.le, fun k => ⟨k.1, s k.2, Prod.ext rfl (hs _), rfl⟩,
    fun q q' g g' => by rw [h.prime_iff ab hQ]; simp [inv_mul_eq_one]⟩

theorem Fit.artin (h : Fit L χ) (hQ : L.Splits Q) (e) (Δ : Type) [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
    (f : L.Gal →* Δ) (hf : Function.Surjective f) (le : f.ker ≤ (omG C L).ker) :
    ∃ b : (L.Gal →* C.Oˣ) → Finset (Q × Δ) → C.Ω, (∀ x, b x ∅ = 1) ∧
      (∀ t, ev (layerTwistPolynomial C χ L Q e) (t ∘ Prod.map id f) = 0 ↔ ∃ x, ev (b x) t = 0) ∧
      ∀ x t, ev (b x) (t ∘ Prod.fst) = 0 ↔
        ∃ y : L.Gal →* C.Oˣ, (∀ g ∈ f.ker, y g = x g) ∧ ev (groundTwistPolynomial C (χ * toGlobalCharacter y) Q e) t = 0 := by
  classical
  obtain ⟨M, hM⟩ := exists_fix f.ker
  obtain ⟨w, hw⟩ := exists_lists hf hM h.abelian hQ
  refine ⟨fun x => C.P M C.inc (χ * toGlobalCharacter x) w e, fun x => by simp [Ctx.P, (h.reg_fix hM le x).A_empty],
    fun t => ?_, fun x t => ?_⟩
  · have hL : Lists L.U id fun z : Q × L.Gal => (L.marked z.1 z.2).w :=
      ⟨L.le_K, fun k => ⟨k.1, L.lift k.2, by simp, rfl⟩, fun q q' g g' => by
        rw [fix_U.prime_iff h.abelian hQ]; simp [inv_mul_eq_one]⟩
    simpa using h.zeros hQ hM fix_U bot_le bot_le (.inr (hM.mono fix_Kω le))
      (hw.above hL (Prod.map id f) fun _ => rfl) hw.mem hL.mem 1 e t
  · obtain ⟨w', hω⟩ := exists_lists (M := D.Kω) (QuotientGroup.mk'_surjective (omG C L).ker)
      (by rw [QuotientGroup.ker_mk']; exact fix_Kω) h.abelian hQ
    have hK : Lists (L := L) D.K Prod.fst fun q : Q => q.1.w :=
      ⟨le_rfl, fun q => ⟨q, 1, rfl, one_smul _ _⟩, fun q q' g g' => by rw [fix_K.prime_iff h.abelian hQ]; simp⟩
    refine (h.zeros hQ fix_Kω hM le le (.inr le_rfl) (hω.above hw (Prod.map id (f.liftOfSurjective hf
      ⟨QuotientGroup.mk' (omG C L).ker, by rwa [QuotientGroup.ker_mk']⟩)) (by simp)) hω.mem hw.mem x e (t ∘ Prod.fst)).trans ?_
    simp only [h.zeros hQ fix_K fix_Kω le_top le_rfl (.inl ⟨rfl, rfl⟩) (hK.above hω Prod.fst fun _ => rfl) hK.mem hω.mem]
    exact ⟨fun ⟨y, h1, z, h2, h3⟩ => ⟨z, fun g hg => (h2 g (le hg)).trans (h1 g hg), h3⟩,
      fun ⟨y, h1, h2⟩ => ⟨y, h1, y, fun _ _ => rfl, h2⟩⟩

theorem isField_groundField : IsFld D D.K := IsLayer.isFld (.inl rfl)

theorem inertia_testPrime_le (q : D.Probe) : q.w.I ≤ D.K := TwistRankBound.line_I (probe_line_and_inert q .K).1

theorem lines_of_splits (hQ : L.Splits Q) : Lines D D.K (fun q : Q => q.1.w) id :=
  ⟨fun q => (probe_line_and_inert q.1 .K).1, fun q => inertia_testPrime_le q.1, fun q q' h => Subtype.ext (hQ.distinct q q.2 q' q'.2 h),
    fun q => (probe_line_and_inert q.1 .K).2⟩

theorem eventually_dominates {w : ι → Place p} (h : C.Nice D.K χ₀ w) (Q : Finset D.Probe) :
    ∀ᶠ χ in big C, C.Nice D.K χ (fun q : D.Probe => q.w) ∧ C.Dominates D.K (Setting.primesUnderProbes Q) χ χ₀ :=
  mem_generate_of_mem ⟨χ₀, Q, ⟨⟨h.twist, h.reg, fun q =>
    h.anti.through h.twist isField_groundField (probe_line_and_inert q .K).1 (inertia_testPrime_le q) (probe_line_and_inert q .K).2⟩, h.good, h.anti⟩, rfl⟩

variable (Q χ) in
abbrev two (η : Bool → C.UnitValuedFunctions) (k : Bool × Bool × Finset Q) : C.O := C.A D.K (χ * η k.1) (fun q : Q => q.1.w) k.2.1 k.2.2

theorem eventually_dom (hQ : L.Splits Q) (h : C.Nice D.K χ₀ fun q : Q => q.1.w) {η : Bool → C.UnitValuedFunctions}
    (h1 : ∀ b, C.IsFin D.K (η b)) (h2 : ∀ b, C.Reg D.K (χ₀ * η b)) (h3 : ∀ b, ∀ g ∈ L.U, η b g = 1) :
    ∀ᶠ χ in big C, (∀ b, C.Reg D.K (χ * η b)) ∧ Dom (two χ Q η) (two χ₀ Q η) := by
  refine (eventually_dominates h Q).mono fun χ d => ⟨fun b => d.2.reg _ le_rfl _ (h1 b) (h2 b),
    d.2.dom (Bool × Bool × Finset Q) (fun _ => D.K) (η ·.1) (·.2.1) (fun k => (fun q : Q => q.1.w) '' k.2.2)
      fun k => ⟨le_rfl, h1 _, h2 _, Set.toFinite _, ?_⟩⟩
  rintro _ ⟨q, -, rfl⟩
  exact ⟨⟨q, q.2, 1, one_mem _, one_smul _ _⟩, through_mul h.twist.isChar (h.through q) (hQ.split q q.2) L.le_K le_rfl (h3 _)⟩

theorem spec_eq {R R' : Type} [CommRing R] [CommRing R'] {x : ι → R} {y : ι → R'} (h : Spec x y) (i j) (e : x i = x j) :
    y i = y j := by simpa [e, sub_eq_zero] using h (.X i - .X j)

variable (L Q χ) in
structure Gen : Prop extends Fit L χ where
  splits : L.Splits Q
  card : enough (rk D D.K) ≤ Fintype.card Q
  base : ∀ H : Bool → Pair Q C.κ, (∀ b, SkewPair id (rk D D.K) (H b)) →
    Spec (fun k => C.red (two χ Q (cond · C.om 1) k)) fun k => polys (H k.1) k.2
  sep : ∀ x : Bool → L.Gal →* C.Oˣ, (∀ b, x b (sg L) = 1) → x false ≠ x true →
    ¬ InC (rk D D.K) (fun e => groundTwistPolynomial C (χ * toGlobalCharacter (x e)) Q e).uncurry ∧
      ∀ e, groundTwistPolynomial C (χ * toGlobalCharacter (x false)) Q e ≠ groundTwistPolynomial C (χ * toGlobalCharacter (x true)) Q e

variable (C) in
theorem eventually_gen (sf : L.Safe) (ab : L.Abelian) (hQ : L.Splits Q) (en : enough (rk D D.K) ≤ Fintype.card Q) :
    ∀ᶠ χ in big C, Gen L χ Q := by
  have hL : IsLayer D L.U := .inr ⟨L, sf, rfl⟩
  have gal : IsGaloisExt D.K.toSubgroup L.U := ⟨L.le_K, fun g hg => hL.conj_mem g (D.setting_le_conjugationFixedField hg)⟩
  have ln := lines_of_splits hQ
  obtain ⟨χ₀, n₀, r₀, s₀⟩ := C.base ln (c' := id) Function.injective_id (fun _ => rfl) fun q => (hQ.mono le_top).split q q.2
  obtain ⟨ψ, t1, -, d1, a1, g1, m1, -⟩ := exists_dominates (χ := fun _ : Unit => χ₀) isField_groundField ln
    (fun _ => ⟨n₀.twist, n₀.reg.nondeg, n₀.through⟩) (cSet_ram isField_groundField hL.isFld gal).finite
    (fun v hv => ⟨not_inert le_rfl (by by_contra! k; exact hv (hL.unram v k.1 k.2)),
      fun q k => hv fun g hg => PlaceDescent.split_prime gal k (hQ.split q q.2) ⟨v.I_le_D hg.1, hg.2⟩⟩) PlaceDescent.bdd_empty
  have : Finite (L.Gal →* C.Oˣ) := let _ : CommGroup L.Gal := { mul_comm := ab.mul_comm }; finite_dual
  have sep : ∀ᶠ χ in big C, ∀ x : Bool → L.Gal →* C.Oˣ, (∀ b, x b (sg L) = 1) → x false ≠ x true →
      ¬ InC (rk D D.K) (fun e => groundTwistPolynomial C (χ * toGlobalCharacter (x e)) Q e).uncurry ∧
        ∀ e, groundTwistPolynomial C (χ * toGlobalCharacter (x false)) Q e ≠ groundTwistPolynomial C (χ * toGlobalCharacter (x true)) Q e := by
    refine eventually_all.2 fun x => eventually_all.2 fun hx => eventually_all.2 fun ne => ?_
    obtain ⟨g, h1, h2⟩ : ∃ g, omG C L g = 1 ∧ x false g ≠ x true g := by
      obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 ne
      rcases omega_eq_one_or_mul_involution C g with e | e <;> exact ⟨_, e, by simpa [hx] using hg⟩
    obtain ⟨g, rfl⟩ := L.toGal_surjective g
    obtain ⟨v, φ, l, gd, -, hI, hφ, -, e⟩ := exists_good_line hL ((omega_toGal_eq_one_iff g).1 h1) PlaceDescent.bdd_empty
    have fr : v.IsFrob D.K (C.φ v) := (C.isDeep l).isFrob
    have ch b := isChar_and_isFin_toCh le_rfl (.inl (hx b))
    obtain ⟨χ₁, n₁, r₁, k1, k2⟩ := (C.ample (.inl rfl)).separates (v := v) (η := fun b => toGlobalCharacter (x b)) (.inl rfl) ln
      (fun _ => inf_le_right) en (fun b => ⟨(ch b).1, (ch b).2, ⟨fun g hg _ => toCh_eq_one_of_mem _ g (hI hg),
        fun g hg _ => toCh_eq_one_of_mem _ g (PlaceDescent.I_le_smul hL.isFld.conj_mem hI hg)⟩,
        fun u hu g h1 h2 => toCh_eq_one_of_mem _ g (hL.unram u (fun k => not_inert le_rfl (.inl k) hu)
          (fun k => not_inert le_rfl (.inr k) hu) ⟨h1, h2⟩),
        fun q g h1 h2 => toCh_eq_one_of_mem _ g (hQ.split q q.2 ⟨h1, h2⟩)⟩) l gd inf_le_right (by
      simp only [toCh_eq_apply_toGal _ fr.mem]
      rwa [← (L.toGal_eq (g := g) (h := ⟨_, fr.mem⟩)).2 (by simpa [mul_assoc] using mul_mem e (hI (hφ.isFrob_iff.1 fr).1))])
    refine (eventually_dom hQ n₁ (fun b => (ch b).2) r₁ fun b => toCh_eq_one_of_mem _).mono fun χ d => ?_
    have s := d.2.spec C.inc
    exact ⟨fun k => k1 fun f hf => (s.comp fun k : Bool × Finset Q => (k.1, k)) f (k f hf),
      fun e k => k2 e (funext fun J => C.inc_injective (spec_eq s (false, e, J) (true, e, J) (congrFun k J)))⟩
  filter_upwards [sep, eventually_dom hQ n₀ isFin_cond (Bool.forall_bool.2 ⟨by simpa using n₀.reg, r₀⟩) cond_triv,
    eventually_dominates ⟨(PlaceDescent.passes_of_dominates (d1 ()) t1 n₀.toPasses).1, g1 fun _ => n₀.good, a1 fun _ => n₀.anti⟩ Q]
    with χ h1 h2 h3
  refine ⟨⟨sf, ab, h3.1.twist.isChar, h3.1.through, fun v _ => (em _).imp_right fun k => h3.2.moves v (m1 v k), h2.1⟩, hQ, en,
    fun H hH => (h2.2.spec C.red).trans (((s₀ _ _ (hH false) (hH true)).comp
      fun k : Bool × Bool × Finset Q => cond k.1 (.inr k.2) (.inl k.2)).congr ?_ ?_), h1⟩ <;>
    rintro ⟨_ | _, e, J⟩ <;> simp [Ctx.P, two]

variable (L Q χ) in
def Has (G : Ker D C.Ω) (t : Bool) (x η : L.Gal →* C.Oˣ) : Prop :=
  pminor (L.block Q (G t L) fun g => C.inc (x g)) = groundTwistPolynomial C (χ * toGlobalCharacter η) Q t

namespace Gen
variable (h : Gen L χ Q)
include h

theorem nontrivial : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.1 (by have := h.card; unfold enough at this; omega)

theorem inj {x y : L.Gal →* C.Oˣ} (hx : x (sg L) = 1) (hy : y (sg L) = 1) {t}
    (e : groundTwistPolynomial C (χ * toGlobalCharacter x) Q t = groundTwistPolynomial C (χ * toGlobalCharacter y) Q t) : x = y :=
  by_contra fun ne => (h.sep (cond · y x) (Bool.forall_bool.2 ⟨hx, hy⟩) ne).2 t e

variable {U : Pair Q C.κ} (hU : IsUniv id (rk D D.K) U)

include hU in
theorem full (x : L.Gal →* C.Oˣ) : Spec (C.P D.K C.red (χ * toGlobalCharacter x) fun q : Q => q.1.w).uncurry (polys U) := by
  obtain ⟨y, b, e, rfl⟩ := exists_branch x
  rw [(h.red_eq e b).2 Q h.splits]
  exact (h.base (fun _ => U) fun _ => hU.toSkewPair).comp (Prod.mk b)

include hU in
theorem toArtin (t) : letI : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
    Artin C.toValues (omG C L) (sg L) (fun x => C.A D.K (χ * toGlobalCharacter x) (fun q : Q => q.1.w) t)
      (C.A L.U χ (fun z : Q × L.Gal => (L.marked z.1 z.2).w) t) := by
  let _ : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
  obtain ⟨k, hk⟩ := exists_pow C L
  have nz : ∀ i j, i ≠ j → br (pminor (U t)) i j ≠ 0 := fun i j e => by
    simp [bracket_principalMinor _ e, hU.ne_zero (fun _ => rfl) t (a := j) e, hU.ne_zero (fun _ => rfl) t (a := i) e.symm]
  refine ⟨omega_involution_eq_neg_one, involution_mul_self, omega_eq_one_or_mul_involution C, fun x g e => PlaceDescent.red_root (k := k) (by rw [← map_pow, hk g e, map_one]),
    fun x => (h.reg_K x).A_empty _ _, fun x => ?_, fun x y => ?_,
    fun x y hx hy e => h.inj hx hy (t := t) (congrArg (C.inc ∘ ·) e), h.artin h.splits t⟩
  · exact (connected_of_bracket_ne_zero (pminor_empty _) fun X ⟨i, hi⟩ ⟨j, hj⟩ => ⟨i, hi, j, Finset.mem_compl.1 hj,
      nz i j (by rintro rfl; exact Finset.mem_compl.1 hj hi)⟩).of_spec ((h.full hU x).comp (Prod.mk t))
  · have ne : C.P D.K C.red (χ * 1) (fun q : Q => q.1.w) t ≠ C.P D.K C.red (χ * C.om) (fun q : Q => q.1.w) t := fun e => by
      have s := h.base (cond · 0 U) (Bool.forall_bool.2 ⟨hU.toSkewPair, fun _ _ _ => by simp, by simp [diff]⟩)
      obtain ⟨i, j, ne⟩ := h.nontrivial
      refine nz i j ne ?_
      rw [show pminor (U t) = pminor 0 from funext fun J => spec_eq s (false, t, J) (true, t, J) (congrFun e J),
        bracket_principalMinor _ ne]
      simp
    change C.P D.K C.red (χ * toGlobalCharacter x) _ t = C.P D.K C.red (χ * toGlobalCharacter y) _ t ↔ _
    obtain ⟨x, b, e, rfl⟩ := exists_branch x
    obtain ⟨y, b', e', rfl⟩ := exists_branch y
    rw [(h.red_eq e b).2 Q h.splits, (h.red_eq e' b').2 Q h.splits]
    rw [mul_one] at ne
    cases b <;> cases b' <;> simp [e, e', omega_involution_eq_neg_one, ne, ne.symm]

theorem toSol {G : Ker D C.Ω} (s : Solves C χ G L Q) (t) : letI : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
    Sol C.toValues (C.A D.K (χ * toGlobalCharacter (1 : L.Gal →* C.Oˣ)) (fun q : Q => q.1.w) t)
    (C.A L.U χ (fun z : Q × L.Gal => (L.marked z.1 z.2).w) t) (L.on Q (G t L)) := by
  let _ : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
  refine ⟨fun q q' => s.inv t q q.2 q' q'.2, s.poly t, ?_, fun i j => ?_⟩
  · simp only [map_one, mul_one χ, blk, MonoidHom.one_apply, Units.val_one]; exact s.base t
  · simp only [blk, Matrix.of_apply, MonoidHom.one_apply, Units.val_one, map_one, mul_one, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_bijective (fun g => (L.cGal g)⁻¹) (Function.Involutive.bijective fun g => by simp) _ _ fun g => ?_).symm
    rw [← s.skew t (i, 1) (j, g)]
    refine (s.inv t j j.2 i i.2 (L.cGal g)⁻¹ (L.cGal g) (L.cGal 1)).symm.trans ?_
    rw [inv_mul_cancel, map_one, mul_one]; rfl

theorem exists_exp {G : Ker D C.Ω} (s : Solves C χ G L Q) {n : ℕ} [NeZero n] {τ : L.Gal} {y : L.Gal →* C.Oˣ}
    (e : y (sg L) = 1) (hτ : IsPrimitiveRoot (y τ) n) (hn : ∀ g, y g ^ n = 1) :
    ∃ m : ℕ, m.Coprime n ∧ Has L χ Q G false y (y ^ m) ∧ ∀ x : L.Gal →* C.Oˣ, x (sg L) = 1 → x τ = 1 → (∀ g, x g ^ n = 1) →
      ∀ t b, Has L χ Q G t (x * cond b (omG C L) 1) (x ^ m * cond b (omG C L) 1) := by
  let _ : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
  have := h.nontrivial
  have h2 : (2 : C.κ) ≠ 0 := Ring.two_ne_zero ((ringChar.eq _ p).trans_ne D.p_ne_two)
  obtain ⟨U, hU⟩ := exists_univ (c := (id : Q → Q)) h2 (fun _ => rfl) (rk D D.K)
  have ar := h.toArtin hU
  have sol := h.toSol s
  choose m cop hy hx using fun t => (ar t).exists_exp (sol t) e hτ hn
  have rank := rank_blk_le ar sol (hU.general h2 (fun _ => rfl) (even_rk le_rfl) (by simpa using h.card)) (h.full hU) (by
    by_contra! k
    obtain ⟨a, b, hab⟩ := (le_rank_iff _ _).1 k
    refine hab (s.rank _ a b ((rk_eq le_rfl L.le_K).trans_lt ?_))
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.lt_succ_self _) y
  have eq : y ^ m false = y ^ m true := by_contra fun ne =>
    (h.sep (y ^ m ·) (by simp [e]) ne).1 fun f hf => by
      have : (fun e => groundTwistPolynomial C (χ * toGlobalCharacter (y ^ m e)) Q e).uncurry = polys fun t => blk (L.on Q (G t L)) y :=
        funext fun k => (congrFun (hy k.1) k.2).symm
      rw [this]; exact hf _ _ rank
  refine ⟨m false, cop _, hy _, fun x h1 h2 h3 t b => ?_⟩
  rw [show x ^ m false = x ^ m t by
    cases t
    exacts [rfl, MonoidHom.ext fun g => pow_eq_pow_of_modEq (hτ.eq_orderOf ▸ pow_eq_pow_iff_modEq.1 congr($eq τ)) (h3 g)]]
  cases b
  · rw [cond_false, mul_one, mul_one]; exact hx t x h1 h2 h3
  · exact (ar t).mul_ω (sol t) h1 (hx t x h1 h2 h3)

end Gen
end ArtinSoluble.G.Can.Exp
