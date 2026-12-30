import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open ProPGrothendieck.CurveTowers Multiplicative Polynomial
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt mem_level_iff_pow_dvd isOpen_level_of_continuous)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup)
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {N H V D O S W : Subgroup P} {E y : P → ℤ_[p]} {a d : P} {γ c : MulAut P} {τ : P →* Multiplicative ℤ_[p]} {n : ℕ}
theorem exists_cyclotomic_annihilated_not_dvd_on_ker (l1 : N ≤ S) (l2 : W ≤ S) (n1 : normalizesSubgroup S W) (g : ∀ d ∈ S, γ d ∈ S) (g1 : ∀ d ∈ W, γ d ∈ W) (tg : ∀ d, τ (γ d) = τ d) (r : ¬ p ∣ W.relIndex S) (pn : ¬ p ∣ n) (n0 : n ≠ 1)
    (h : E ∈ pmC p N S) (z : ∀ d ∈ S, autPolynomialEnd γ (cyclotomic n ℤ) E d = 0) (m : d ∈ S) (u : E d ≠ 0) : ∃ E ∈ pmC p N S, (∀ d ∈ S, autPolynomialEnd γ (cyclotomic n ℤ) E d = 0) ∧ ∃ d ∈ W, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ E d := by
  obtain ⟨j, y, e, d, m, u⟩ := exists_eq_prime_pow_mul_not_dvd_on (H := S) m u
  have p0 : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have hy := mem_pmC_of_eq_mul h l1 p0 e
  replace z : ∀ d ∈ S, autPolynomialEnd γ (cyclotomic n ℤ) y d = 0 := fun d m => (mul_eq_zero.1 ((autPolynomialEnd_eq_const_mul g e _ d m).symm.trans (z d m))).resolve_left p0
  refine ⟨y, hy, z, by_contra fun o => padicInt_not_dvd_mul (padicInt_not_dvd_natCast_of_not_dvd pn) (padicInt_not_dvd_mul (padicInt_not_dvd_natCast_of_not_dvd r) u) ?_⟩
  push Not at o
  rw [← padicHomOn_map_pow hy m]
  have x := pow_relIndex_mem_of_normalizesSubgroup n1 m
  generalize d ^ _ = d at x
  obtain ⟨Ψ, eΨ⟩ := cyclotomic_dvd_geom_sum_of_dvd ℤ (dvd_refl n) n0
  have a := autPolynomialEnd_apply_eq_zero g z Ψ d (l2 x)
  rw [← autPolynomialEnd_mul, mul_comm, ← eΨ] at a
  have := Finset.dvd_sum fun i (_ : i ∈ Finset.range n) => show (p : ℤ_[p]) ∣ autPolynomialEnd γ (X ^ i - 1) y d from (autPolynomialEnd_X_pow_sub_one (E := y) (γ := γ) i d).symm ▸ dvd_apply_pow_sub_of_dvd_apply_sub (E := y) g1 (fun d x => by
    rw [sub_eq_add_neg, ← padicHomOn_map_inv hy (l2 x), ← hy.2.1 _ (g d (l2 x)) _ (inv_mem (l2 x))]
    exact o _ (mul_mem (g1 d x) (inv_mem x)) (by simp [tg])) i d x
  simp only [autPolynomialEnd, map_sum, LinearMap.sum_apply, Finset.sum_apply] at a
  simpa [autPolynomialEnd, -map_pow, a] using this
omit [TopologicalSpace P] in
theorem kp_bot_of_maps_to (k : ∀ d ∈ H, c d ∈ H) : StabilisesSubgroupJointly c ⊥ H := fun d m => ⟨k d m, fun s o => by simpa [show s = 1 from o] using m⟩
theorem cellAuxiliaryStatement_of (pg : TamePartOfMap) (cm : ComplementsStatement₂) : CellAuxiliaryStatement := by
  rintro p hp X c τ I n q ct tc cI kI - ⟨t0, i0, e0⟩ pn n1 O z k N ⟨⟨-, kL, kO, lO, r⟩, kN, ⟨-, -, l1, -, fk, -⟩, l4, on, -, -, b, mb, hb⟩
  have p0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have f := fewClassesModPrime_of_fr X
  choose! σ eσ using fun d (m : d ∈ LevelSubgroupAt τ k) => mem_level_iff_pow_dvd.1 m
  have h : σ ∈ pmC p N (LevelSubgroupAt τ k) := mem_pmC_of_eq_mul (E := fun d => (τ d).toAdd) ⟨(continuous_toAdd.comp ct).continuousOn, fun a _ b _ => congrArg toAdd (map_mul τ a b), fun d m => congrArg toAdd (l4 m)⟩ (l1.trans lO) p0 eσ
  have es : ∀ a ∈ LevelSubgroupAt τ k, ∀ d ∈ LevelSubgroupAt τ k, τ a = τ d ↔ σ a = σ d := fun a x d y => by rw [← toAdd.injective.eq_iff, eσ a x, eσ d y, mul_right_inj' p0]
  have m0 : t0 ^ p ^ k ∈ LevelSubgroupAt τ k := mem_level_iff_pow_dvd.2 (by simp [e0])
  have u0 : ¬ (p : ℤ_[p]) ∣ σ ((t0 ^ p ^ k) ^ O.toSubgroup.relIndex (LevelSubgroupAt τ k)) := by
    rw [padicHomOn_map_pow h m0, mul_left_cancel₀ p0 ((eσ _ m0).symm.trans (show _ = _ * 1 by simp [e0])), mul_one]; exact padicInt_not_dvd_natCast_of_not_dvd r
  have m1 := pow_relIndex_mem_of_normalizesSubgroup (normalizesSubgroup_of_kp kO) m0
  obtain ⟨W, oW, l3, kW, w, ⟨T, mT, uT⟩, ph⟩ := exists_subgroup_isolating_class_mod_prime f q O.isOpen l1 lO kO kN (fun d m => (kL d m).1) r h (fun d m => (es _ (kL d m).1 d m).1 (tc d)) m1 u0
  have l5 : N ≤ W := fun d m => w d (l1 m) fun E k => k.2.2 d m ▸ dvd_zero _
  have su : ∀ u ∈ LevelSubgroupAt τ k, ∃ v ∈ W, τ v = τ u := fun u m => let ⟨v, a, b⟩ := pmC_surjOn_of_not_dvd (W.isClosed_of_isOpen oW) (mem_pmC_of_le h (l3.trans lO)) mT uT (σ u); ⟨v, a, (es _ (lO (l3 a)) u m).2 b⟩
  have dc : ∀ u ∈ O.toSubgroup, ∃ d ∈ I ⊓ (O.toSubgroup ⊓ τ.ker), u * d⁻¹ ∈ W := fun u m => by
    obtain ⟨v, a, b⟩ := su u (lO m)
    have x : v⁻¹ * u ∈ O.toSubgroup ⊓ τ.ker := ⟨O.toSubgroup.mul_mem (inv_mem (l3 a)) m, by simp [b]⟩
    obtain ⟨d, i, y⟩ := on.2 _ x
    exact ⟨d, ⟨i, (O.toSubgroup ⊓ τ.ker).inv_mem_iff.1 ((mul_mem_cancel_left x).1 (on.1 y))⟩, by simpa [mul_assoc] using mul_mem a (l5 y)⟩
  have n3 : normalizesSubgroup O.toSubgroup W := fun d m s x => normalizesSubgroup_of_kp kW d m s (lO x)
  have := normal_subgroupOf_of_normalizesSubgroup n3
  have := finiteIndex_of_isOpen_subgroup₂ oW
  obtain ⟨S, lS, g0, mg0, e1, e2, -, kS, -, l2, rS⟩ := cm p X c ⟨LevelSubgroupAt τ k, isOpen_level_of_continuous ct⟩ O ⟨q, kL, kO, lO, r⟩ ⟨W, oW⟩ l3 ⟨oW.preimage continuous_subtype_val, normal_subgroupOf_of_normalizesSubgroup n3, IsPGroup.exists_card_eq (G := _ ⧸ W.subgroupOf O.toSubgroup) fun a => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨1, (QuotientGroup.eq_one_iff (a ^ p ^ 1)).2 (w _ (a ^ p ^ 1).2 fun E k => show _ ∣ E (a ^ p ^ 1) by rw [padicHomOn_map_pow k a.2, pow_one]; exact dvd_mul_right _ _)⟩⟩ kW
  obtain rfl : S.toSubgroup ⊓ O.toSubgroup = W := congrArg OpenSubgroup.toSubgroup e1
  replace lS : S.toSubgroup ≤ LevelSubgroupAt τ k := lS
  obtain ⟨d, md, wd⟩ := dc g0 mg0
  obtain ⟨g, qg, hg, -⟩ := pg p X c d q
  have cK : IsClosed (τ.ker : Set X.P) := isClosed_singleton.preimage ct
  have kK : ∀ d ∈ O.toSubgroup ⊓ τ.ker, c d ∈ O.toSubgroup ⊓ τ.ker := fun d m => ⟨(kO d m.1).1, (tc d).trans m.2⟩
  have mg := (hg (I ⊓ (O.toSubgroup ⊓ τ.ker)) (cI.inter (O.isClosed.inter cK))).2 (kp_bot_of_maps_to fun d m => ⟨(kI d m.1).1, kK d m.2⟩) md
  have gS := (hg _ S.isClosed).1 (kp_bot_of_maps_to fun x m => by simpa [mul_assoc] using normalizesSubgroup_self _ (kS x m).1 _ wd.1)
  have eg : ∀ d, (MulAut.conj g * c) d = g * c d * g⁻¹ := fun _ => rfl
  refine ⟨S, l5.trans l2, kW, e2, ⟨l3, fun u m => let ⟨d, a, b⟩ := dc u m; ⟨d, a.2, b⟩⟩, g, mg.1, mg.2, ?_⟩
  simp only [← eg]
  generalize MulAut.conj g * c = γ at *
  have kg : ∀ {H}, StabilisesSubgroupJointly c (LevelSubgroupAt τ k) H → StabilisesSubgroupJointly γ (LevelSubgroupAt τ k) H := fun a d m => ⟨eg d ▸ (a _ (a d m).1).2 g (lO mg.2.1), (a d m).2⟩
  have tg : ∀ d, τ (γ d) = τ d := fun d => by simp [eg, tc]
  have g1 := fun d m => (gS d m).1
  have n4 : normalizesSubgroup S.toSubgroup (S.toSubgroup ⊓ O.toSubgroup) := fun d m s x => normalizesSubgroup_of_kp kW d m s (lS x)
  refine ⟨⟨qg, gS, fun d m => ⟨(kg kW d m).1, fun s x => (kW d m).2 s (lS x)⟩, l2, rS⟩, ?_⟩
  obtain ⟨E, hE, zE, d0, m0, u1⟩ := exists_cyclotomic_annihilated_ne_zero f fk qg oW l5 l2 l3 lS lO (kg kW) (kg kN) (kg kO) g1 rS h (fun d m => (es _ (lS (g1 d m.1)) d (lS m.1)).1 (tg d)) mT uT w (n := n) (by omega) mb.1 fun l s m x => by
    obtain ⟨o, mo, eo⟩ : ∃ o ∈ O.toSubgroup ⊓ τ.ker, (γ ^ l) b = o * (c ^ l) b * o⁻¹ := l.rec ⟨1, one_mem _, by simp⟩ fun l ⟨o, a, e⟩ =>
      ⟨g * c o, mul_mem mg.2 (kK o a), by simp [pow_succ', e, eg, mul_assoc]⟩
    obtain ⟨v, a, e⟩ := su s (lS m)
    refine hb l (v * s⁻¹ * o) (by simp [MonoidHom.mem_ker, e, show τ o = 1 from mo.2]) fun e' k d ed => ?_
    obtain ⟨E, hE, y⟩ := exists_padicHomOn_eq_toAdd l1 e' k.2.1 k.2.2
    refine y d ▸ ph d ?_ (((es _ (lO d.2) 1 (one_mem _)).1 ?_).trans (h.2.2 1 (one_mem _))) E hE
    · convert mul_mem a ((kW _ (mul_mem (n4 _ (inv_mem x) s m) (inv_mem a))).2 b (lO mb.1)) using 1
      rw [ed, eo]; group
    rw [ed, map_mul, map_mul, map_mul, map_inv, mul_inv_cancel_comm, apply_pow_apply_eq_of_invariant tc, map_inv, mul_inv_cancel, map_one]
  obtain ⟨E, hE, zE, d0, m0, k0, u1⟩ := exists_cyclotomic_annihilated_not_dvd_on_ker (l5.trans l2) l2 n4 g1 (fun d m => (kg kW d m).1) tg rS pn n1.ne' hE zE m0 u1
  obtain ⟨t2, m2, e2⟩ := pmC_surjOn_of_not_dvd (H := I ⊓ O.toSubgroup) (cI.inter O.isClosed) (mem_pmC_of_le h (inf_le_right.trans lO)) ⟨pow_mem (pow_mem i0 _) _, m1⟩ u0 1
  obtain ⟨d2, a2, b2⟩ := dc t2 m2.2
  have e3 : (τ (t2 * d2⁻¹)).toAdd = p ^ k := by simp [show τ d2 = 1 from a2.2.2, eσ _ (lO m2.2), e2]
  have i3 : t2 * d2⁻¹ ∈ I := mul_mem m2.1 (inv_mem a2.1)
  generalize t2 * d2⁻¹ = t at b2 e3 i3
  let A := fun a => {E // E ∈ pmC p N (S.toSubgroup ⊓ LevelSubgroupAt τ (k + a)) ∧ ∀ d ∈ S.toSubgroup ⊓ LevelSubgroupAt τ (k + a), autPolynomialEnd γ (cyclotomic n ℤ) E d = 0}
  choose F hF eF using fun a (E : A a) => exists_cyclotomic_annihilated_eq_sum_conj_next_level f fk qg ct tg oW l5 l2 l3 l4 n4 (fun d m s x => normalizesSubgroup_of_kp kN d m s (lS x)) g1 (fun d m => (kg kN d m).1) rS pn (pow_mem b2 (p ^ a)) (by simp [e3, pow_add, mul_comm]) E.2.1 E.2.2
  obtain ⟨e, rfl, he⟩ : ∃ e : ℕ → X.P → ℤ_[p], e 0 = E ∧ ∀ a, e a ∈ pmC p N (S.toSubgroup ⊓ LevelSubgroupAt τ (k + a)) ∧ (∀ d ∈ S.toSubgroup ⊓ LevelSubgroupAt τ (k + a), autPolynomialEnd γ (cyclotomic n ℤ) (e a) d = 0) ∧
      ∀ d ∈ S.toSubgroup ⊓ LevelSubgroupAt τ (k + (a + 1)), e a d = ∑ i ∈ Finset.range p, e (a + 1) ((t ^ (i * p ^ a))⁻¹ * d * t ^ (i * p ^ a)) := by
    let e : ∀ a, A a := fun a => a.rec ⟨E, mem_pmC_of_le hE inf_le_left, fun d m => zE d m.1⟩ fun a E => ⟨F a E, hF a E, fun d m => (eF a E d m).1⟩
    refine ⟨fun a => (e a).1, rfl, fun a => ⟨(e a).2.1, (e a).2.2, fun d m => ?_⟩⟩
    simp only [pow_mul']
    exact (eF a (e a) d m).2
  obtain ⟨s, hs⟩ : ∃ s : S.toSubgroup →* Multiplicative ℤ_[p], ∀ d, (s d).toAdd = σ d := ⟨pmH (mem_pmC_of_le h lS), fun _ => rfl⟩
  have lv : ∀ a, ∀ d ∈ LevelSubgroupAt s a, d.1 ∈ S.toSubgroup ⊓ LevelSubgroupAt τ (k + a) := fun a d m => ⟨d.2, mem_level_iff_pow_dvd.2 (by rw [eσ _ (lS d.2), pow_add, ← hs]; exact mul_dvd_mul_left _ (mem_level_iff_pow_dvd.1 m))⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : S.toSubgroup →* S.toSubgroup, ∀ d, (κ d).1 = γ d := ⟨(γ.toMonoidHom.comp S.toSubgroup.subtype).codRestrict S.toSubgroup fun d => g1 d d.2, fun _ => rfl⟩
  have eκ : ∀ i d, (κ^[i] d).1 = (γ ^ i) d := fun i d => i.rec rfl fun i o => by rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply, ← o, hκ]
  obtain ⟨d1, i1, y1⟩ := on.2 d0 ⟨m0.2, k0⟩
  have s1 : d1 ∈ S.toSubgroup ⊓ τ.ker := inv_mem_iff.1 (((S.toSubgroup ⊓ τ.ker).mul_mem_cancel_left ⟨m0.1, k0⟩).1 ⟨l2 (l5 y1), l4 y1⟩)
  refine ⟨s, ⟨t, b2.1⟩, fun a d => e a d, κ, fun d => ⟨hs d ▸ eσ _ (lS d.2), hκ d⟩, i3, ⟨toAdd.injective ((hs _).trans ?_), fun a => ⟨?_, ?_, ?_⟩⟩, ⟨⟨d1, s1.1⟩, i1, toAdd.injective ((hs _).trans ?_), fun x => u1 ?_⟩, fun a d m => ⟨(he a).1.2.2 d, ?_⟩⟩
  · exact mul_left_cancel₀ p0 ((eσ _ (lS b2.1)).symm.trans (e3.trans (mul_one _).symm))
  · exact (he a).1.1.comp continuous_subtype_val.continuousOn (lv a)
  · exact fun x m y o => (he a).1.2.1 _ (lv a x m) _ (lv a y o)
  · exact fun d m => (he a).2.2 d (lv _ d m)
  · exact ((es _ (lS s1.1) 1 (one_mem _)).1 (s1.2.trans τ.map_one.symm)).trans (h.2.2 1 (one_mem _))
  · rw [← inv_mul_cancel_right d0 d1, hE.2.1 _ (l2 (l5 y1)) _ s1.1, hE.2.2 _ y1, zero_add]; exact x
  simp only [eκ]
  exact (autPolynomialEnd_apply _ _).symm.trans ((he a).2.1 d (lv a d m))
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
