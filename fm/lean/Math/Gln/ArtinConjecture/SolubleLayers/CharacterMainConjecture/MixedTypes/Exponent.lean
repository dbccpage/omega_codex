import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Germs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GaloisFormGerms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Levels
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponent

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ χ' ψ : K.toSubgroup →* (𝕌 p)ˣ} {a b : ℕ}

variable (t) in
structure Input : Prop where
  odd : p ≠ 2
  good : t.Good
  germs : IsGerms t (thetaZeroGerms t)
  pole : ∀ {K T}, At (K := K) t T 1 → t.HasPole K T
  zero : ∀ {K T}, At (K := K) t T 1 → t.IsZero K T (t.zero K T)

variable (t) in
def Adm (χ : K.toSubgroup →* (𝕌 p)ˣ) : Prop := χ ≠ 1 ∧ ∀ D ∈ special t, ∃ g : K.toSubgroup, ↑g ∈ D ∧ orderOf (χ g) = orderOf χ

variable (t W) in
def IsExp (χ : K.toSubgroup →* (𝕌 p)ˣ) (a : ℕ) : Prop :=
  ¬ p ∣ a ∧ ∀ T, Lev t T χ → ∃ r ≠ 0, Rel t (nT t T χ) r (thetaZeroGerms t K T χ) (xiGerms t W K T (χ ^ a))

theorem Input.prod_lead (H : Input t) (hL : L.toSubgroup ≤ K.toSubgroup) (e : ∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1)
    (k : IsCh T ψ) (h : At t T χ) (h' : At t T χ') {n : ℕ} {r}
    (s : Rel t n r (thetaZeroGerms t L T (χ.comp (Subgroup.inclusion hL))) (xiGerms t W L T (χ'.comp (Subgroup.inclusion hL))))
    (o : ∑ i ∈ range (orderOf ψ), (gm t (xiGerms t W K T (χ' * ψ ^ i))).order ≤ n) :
    ∃ (r' : 𝕌 p) (d : _), ‖r'‖ = ‖r‖ ∧ d ≠ 0 ∧ Lead n (∏ i ∈ range (orderOf ψ), gm t (xiGerms t W K T (χ' * ψ ^ i))) d ∧
      Lead n (∏ i ∈ range (orderOf ψ), gm t (thetaZeroGerms t K T (χ * ψ ^ i))) (algebraMap _ _ r' * d) := by
  have gx := isGerms_xiGerms W H.odd H.good
  obtain ⟨r', nr, R⟩ := Rel.sim (n := n) (r := r) (by exact fun l hl => s _ (comp_mem hL subset_rfl hl)) (sim_symm (H.germs.artin h L hL ψ k e)) (sim_symm (gx.artin h' L hL ψ k e))
  obtain ⟨d, h1, h2⟩ := ((Rep.prod _ fun i => rep_gm H.germs (at_of h (h.toIsCh.mul (k.pow i)) le_rfl)).rel
    (Rep.prod _ fun i => rep_gm gx (at_of h (h'.toIsCh.mul (k.pow i)) le_rfl))).1 R
  refine ⟨r', d, nr, ?_, h2, h1⟩
  rintro rfl
  rw [← order_prod] at o
  exact n.not_succ_le_self (Nat.cast_le.1 ((nat_le_order _ _ (Nat.forall_lt_succ_right.2 (lead_iff.1 h2))).trans o))

variable (t) in
structure Reg (T : Set (Place p)) (χ ψ : K.toSubgroup →* (𝕌 p)ˣ) : Prop extends At t T χ where
  dir : ∃ l ∈ V t K T, l ≠ 1
  reg : ∀ w ∈ etale t T, ¬ w.IsDeep K → ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ψ g = 1 ∧ χ g ≠ 1

theorem Reg.lev (h : Reg t T χ ψ) : Lev t T χ :=
  ⟨h.toAt, fun w hw e => by by_contra d; obtain ⟨g, a, b, c⟩ := h.reg w hw d; exact c (e g a), h.dir⟩

theorem Reg.of (h : Reg t T χ ψ) (c : IsCh T χ') (k : ∀ g, ψ g = 1 → χ g ≠ 1 → χ' g ≠ 1) : Reg t T χ' ψ :=
  ⟨at_of h.toAt c le_rfl, h.dir, fun w hw d => (h.reg w hw d).imp fun g ⟨a, b, c⟩ => ⟨a, b, k g b c⟩⟩

theorem Reg.lev_res (h : Reg t T χ ψ) (hL : L.toSubgroup ≤ K.toSubgroup) (e : ∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1) :
    Lev (K := L) t T (χ.comp (Subgroup.inclusion hL)) :=
  ⟨⟨h.toIsCh.res hL, fun g hg => h.le g (hL hg), h.et⟩, fun w hw k => Place.IsDeep.mono (by
    by_contra d; obtain ⟨g, a, b, c⟩ := h.reg w hw d; exact c (k ⟨g, (e g).2 b⟩ a)) hL, dir_mono hL subset_rfl h.dir⟩

theorem Input.C8_2 (H : Input t) (hL : L.toSubgroup ≤ K.toSubgroup) (e : ∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1)
    (k : IsCh T ψ) (R : Reg t T χ ψ) {g : K.toSubgroup} (g1 : eps p g = 1) (g2 : ψ g = 1) (g3 : χ g ≠ 1)
    (ha : IsExp t W χ a) (hb : IsExp (K := L) t W (χ.comp (Subgroup.inclusion hL)) b) : χ g ^ a = χ g ^ b := by
  have h := R.toIsCh
  let 𝒳 := insert (χ ^ a) ((fun i : ℕ => χ ^ b * ψ ^ i) '' range (orderOf ψ))
  have nt : ∀ ν ∈ 𝒳, ∀ g, ψ g = 1 → χ g ≠ 1 → ν g ≠ 1 := by
    rintro _ (rfl | ⟨i, -, rfl⟩) g g2 g3 e
    exacts [g3 ((h.pow_iff ha.1 g).1 e), g3 ((h.pow_iff hb.1 g).1 (by simpa [g2] using e))]
  obtain ⟨U, sp⟩ := exists_separates W (𝒳 := 𝒳) H.odd H.good R.le h.level (((range _).finite_toSet.image _).insert _)
    (fun ν hν => (R.of (by obtain rfl | ⟨i, -, rfl⟩ := hν; exacts [h.pow a, (h.pow b).mul (k.pow i)]) (nt ν hν)).lev) g g1 fun ν hν => nt ν hν g g2 g3
  have hU := lev_mono R.lev sp.level sp.subset sp.deep
  have aU := fun i => at_of hU.toAt (hU.toIsCh.pow i) le_rfl
  obtain ⟨r, r0, h1⟩ := ha.2 U hU
  obtain ⟨d, l1, l2⟩ := ((rep_gm H.germs hU.toAt).rel (rep_gm (isGerms_xiGerms W H.odd H.good) (aU a))).1 h1
  have a1 := Same.init ⟨_, _, l1, l2, assoc_iff.2 ⟨r, r0, rfl⟩⟩ (by rw [sp.order _ (.inl rfl), nT_eq_of_ker_eq (h.pow_iff ha.1)])
  obtain ⟨r, r0, h2⟩ := hb.2 U (lev_mono (R.lev_res hL e) (sp.level.mono hL) sp.subset fun w hw => (sp.deep w hw).mono hL)
  obtain ⟨r', d, nr, d0, l2, l1⟩ := H.prod_lead (W := W) hL e (k.mono sp.level sp.subset) hU.toAt (aU b) h2 (by
    rw [sum_congr rfl fun i hi => sp.order _ (.inr ⟨i, hi, rfl⟩), ← Nat.cast_sum, Nat.cast_le, ← nT_eq_of_ker_eq ((h.res hL).pow_iff hb.1)]
    exact sum_trivialZeros_le H.good R.le sp.level hL _ _ _ (fun i hi j hj e => pow_injOn_Iio_orderOf (mem_range.1 hi) (mem_range.1 hj) (mul_left_cancel (a := χ ^ b) e))
      fun i g => by simp [(e (Subgroup.inclusion hL g)).1 g.2])
  have a2 := Same.init ⟨_, _, l1, l2, assoc_iff.2 ⟨r', norm_ne_zero_iff.1 (nr ▸ norm_ne_zero_iff.2 r0), rfl⟩⟩ (order_of_lead l2 d0).le
  rw [map_prod, map_prod] at a2
  have d := (dvd_prod_of_mem _ (mem_range.2 k.orderOf_pos)).trans a2.dvd
  rw [pow_zero ψ, mul_one χ] at d
  obtain ⟨i, hi, d⟩ := (sp.prime _ (.inl rfl)).exists_mem_finset_dvd (a1.symm.dvd.trans d)
  have m : χ ^ b * ψ ^ i ∈ 𝒳 := .inr ⟨i, hi, rfl⟩
  simpa [g2] using DFunLike.congr_fun (sp.inj _ (.inl rfl) _ m ((sp.prime _ (.inl rfl)).associated_of_dvd (sp.prime _ m) d)) g

theorem isCh_union_ramified (h : IsCh T χ) (hU : IsLevel K U) : IsCh (U ∪ {w ∈ T | ¬ TrivOn χ w.I}) χ :=
  ⟨hU.union ⟨fun g hg w hw => ⟨h.level.stable g hg w hw.1, fun t => hw.2 fun x hx => by
    simpa using t ((⟨g, hg⟩ : K.toSubgroup) * x * ⟨g, hg⟩⁻¹) (Place.mem_I_smul.2 (by simpa [mul_assoc] using hx))⟩,
    h.level.finite.subset (Set.image_mono fun _ h => h.1)⟩, h.isOpen, h.pow_eq, fun w hw => by_contra fun t => t (h.unr w fun a => hw (.inr ⟨a, t⟩))⟩

open Classical in
variable (W) in
theorem Input.exists_exact (H : Input t) (h : At t T χ) (nt : χ ≠ 1 → ∀ D ∈ special t, ¬ TrivOn χ D) :
    ∃ U, At t U χ ∧ (∀ w ∈ U \ T, w.IsDeep K) ∧ (∃ l ∈ V t K U, l ≠ 1) ∧
      ∃ l ∈ V t K U, ¬ X ^ (nT t U χ + if χ = 1 then 0 else 1) ∣ xiGerms t W K U χ l := by
  obtain ⟨S, hS, d, et, l, hl, l1, n⟩ := exists_exact_order W H.odd H.good h.le fun _ a b => H.pole ⟨.one a, h.le, b⟩
  have d' : ∀ w ∈ S \ T, w.IsDeep K := fun w hw => d w ⟨hw.1, fun a => hw.2 (h.level.pPlaces_subset a)⟩
  have a1 : At (K := K) t S 1 := ⟨.one hS, h.le, et⟩
  split_ifs with c
  · subst c; exact ⟨S, a1, d', ⟨l, hl, l1⟩, l, hl, by rwa [nT_one_eq_nPrimes]⟩
  have m : Lev t _ χ := ⟨at_of a1 (isCh_union_ramified h.toIsCh hS) Set.subset_union_left, fun w hw e => d w
    ⟨hw.1.resolve_right fun k => k.2 fun g hg => e g (w.I_le_D hg), fun k => nt c _ (.inr ⟨w, ⟨k, hw.2⟩, rfl⟩) e⟩,
    dir_mono le_rfl Set.subset_union_left ⟨l, hl, l1⟩⟩
  obtain ⟨g, a, b⟩ := not_forall₂.1 (nt c _ (.inl rfl))
  obtain ⟨U, sp⟩ := exists_separates W H.odd H.good h.le m.level (Set.finite_singleton χ) (by rintro _ rfl; exact m) g a (by simpa)
  have hU := lev_mono m sp.level sp.subset sp.deep
  obtain ⟨l, hl⟩ := not_forall.1 (mt PolyFn.ext (order_eq_nat.1 (sp.order χ rfl)).1)
  refine ⟨U, hU.toAt, fun w hw => by_contra fun n => n (sp.deep w ⟨hw.1, fun a => a.elim (fun a => n (d' w ⟨a, hw.2⟩)) (hw.2 ·.1)⟩),
    hU.dir, l, l.2, fun k => hl ?_⟩
  rw [← rep_gm (isGerms_xiGerms W H.odd H.good) hU.toAt l] at k
  simpa using X_pow_dvd_iff.1 k (nT t U χ) (by simp)

abbrev gens (χ : K.toSubgroup →* (𝕌 p)ˣ) : Finset ℕ := (range (orderOf χ)).filter fun i => ¬ p ∣ i

theorem Adm.dvd (ad : Adm t χ) (h : IsCh T χ) : p ∣ orderOf χ := by
  obtain ⟨n, hn⟩ := h.orderOf_eq
  exact hn ▸ dvd_pow_self p (by rintro rfl; exact ad.1 (orderOf_eq_one_iff.1 hn))

theorem Adm.one_mem (ad : Adm t χ) (h : IsCh T χ) : 1 ∈ gens χ :=
  have pp := (Fact.out : p.Prime)
  mem_filter.2 ⟨mem_range.2 (pp.one_lt.trans_le (Nat.le_of_dvd h.orderOf_pos (ad.dvd h))), pp.not_dvd_one⟩

variable (W) in
theorem Input.class_number (H : Input t) (ad : Adm t χ) (h : Lev t T χ) : ∃ S U r, T ⊆ S ∧ (∀ w ∈ U \ T, w.IsDeep K) ∧
    Separates t S U W ((fun i : ℕ => χ ^ i) '' gens χ) ∧ ‖(r : 𝕌 p)‖ = 1 ∧
    Lead (∑ i ∈ gens χ, nT t U (χ ^ i)) (∏ i ∈ gens χ, gm t (thetaZeroGerms t K U (χ ^ i))) (algebraMap _ _ r * ∏ i ∈ gens χ, init (gm t (xiGerms t W K U (χ ^ i)))) ∧
    Lead (∑ i ∈ gens χ, nT t U (χ ^ i)) (∏ i ∈ gens χ, gm t (xiGerms t W K U (χ ^ i))) (∏ i ∈ gens χ, init (gm t (xiGerms t W K U (χ ^ i)))) := by
  classical
  have ch := h.toIsCh
  have nt : ∀ i : ℕ, χ ^ i ≠ 1 → ∀ D ∈ special t, ¬ TrivOn (χ ^ i) D := fun i hi D hD t => by
    obtain ⟨g, a, b⟩ := ad.2 D hD
    exact hi (orderOf_dvd_iff_pow_eq_one.1 (b ▸ orderOf_dvd_of_pow_eq_one (t g a)))
  choose Y cY dY vY eY using fun i => H.exists_exact W (at_of h.toAt (ch.pow i) le_rfl) (nt i)
  have d1 : ∀ w ∈ (T ∪ ⋃ i ∈ range (orderOf χ), Y i) \ T, w.IsDeep K := fun w hw => by
    obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.1 (hw.1.resolve_left hw.2)
    exact dY i w ⟨hi, hw.2⟩
  have h1 := lev_mono h (isLevel_biUnion h.level (range (orderOf χ)) fun i _ => (cY i).level) Set.subset_union_left d1
  obtain ⟨g, g1, g2⟩ := ad.2 _ (.inl rfl)
  obtain ⟨U, sp⟩ := exists_separates W (𝒳 := (fun i : ℕ => χ ^ i) '' gens χ) H.odd H.good h.le h1.level ((gens χ).finite_toSet.image _)
    (by rintro _ ⟨i, hi, rfl⟩
        exact ⟨at_of h1.toAt (h1.toIsCh.pow i) le_rfl, fun w hw e => h1.deep w hw fun g hg => (ch.pow_iff (mem_filter.1 hi).2 g).1 (e g hg), h1.dir⟩) g g1
    (by rintro _ ⟨i, hi, rfl⟩ e; exact ad.1 (orderOf_eq_one_iff.1 (by rw [← g2, (ch.pow_iff (mem_filter.1 hi).2 g).1 e, orderOf_one])))
  have hU := h1.toIsCh.mono sp.level sp.subset
  have a1 := at_of h1.toAt (.one sp.level) sp.subset
  have ex : ∀ i : ℕ, ∃ o : ℕ, (gm t (xiGerms t W K U (χ ^ i))).order = o ∧ o < nT t U (χ ^ i) + if χ ^ i = 1 then 0 else 1 := fun i => by
    have := steps_order (sp.steps (Y (i % orderOf χ)) (fun w hw => .inr (Set.mem_iUnion₂.2 ⟨_, mem_range.2 (Nat.mod_lt i ch.orderOf_pos), hw⟩))
      (cY _).level (vY _)) (isGerms_xiGerms W H.odd H.good) (cY _) (at_of a1 (hU.pow _) le_rfl) (eY _)
    rw [pow_mod_orderOf χ] at this
    obtain ⟨o, ho⟩ := ENat.ne_top_iff_exists.1 this.ne_top
    exact ⟨o, ho.symm, Nat.cast_lt.1 (ho.trans_lt this)⟩
  choose o eo lo using ex
  have cls : ∀ k : ℕ, ∃ (n : ℕ) (r : 𝕌 p) (d : _), ‖r‖ = 1 ∧ d ≠ 0 ∧ Lead n (∏ i ∈ range (orderOf (χ ^ k)), gm t (xiGerms t W K U (χ ^ (k * i)))) d ∧
      Lead n (∏ i ∈ range (orderOf (χ ^ k)), gm t (thetaZeroGerms t K U (χ ^ (k * i)))) (algebraMap _ _ r * d) := fun k => by
    obtain ⟨L, hL, e⟩ := (hU.pow k).exists_field
    have r : ∀ i : ℕ, 1 * (χ ^ k) ^ i = χ ^ (k * i) := fun i => by ext; simp [pow_mul]
    have aL : At (K := L) t U 1 := ⟨.one (sp.level.mono hL), fun g hg => h.le g (hL hg), a1.et⟩
    obtain ⟨u, nu, pl⟩ := Mix.pole W H.odd H.good aL.le aL.level (H.pole aL)
    have := H.prod_lead (W := W) hL e (hU.pow k) a1 a1 pl
    simp only [r, eo, nu] at this
    refine ⟨_, this ?_⟩
    rw [← Nat.cast_sum, Nat.cast_le, ← nT_one_eq_nPrimes (M := (𝕌 p)ˣ)]
    refine Nat.le_sub_one_of_lt (lt_of_lt_of_le ?_ (sum_trivialZeros_le H.good h.le sp.level hL _ (range (orderOf (χ ^ k))) (fun i => (χ ^ k) ^ i)
      (fun i hi j hj => pow_injOn_Iio_orderOf (mem_range.1 hi) (mem_range.1 hj)) fun i g => by
        rw [MonoidHom.pow_apply, (e (Subgroup.inclusion hL g)).1 g.2]; simp))
    simp only [← pow_mul χ]
    refine sum_lt_sum (fun i _ => ?_) ⟨0, mem_range.2 (hU.pow k).orderOf_pos, by simpa using lo 0⟩
    have := lo (k * i); split_ifs at this <;> omega
  have pp := (Fact.out : p.Prime)
  have pN := ad.dvd ch
  have split : ∀ f : ℕ → (PolyFn (𝕌 p) (V t K U))⟦X⟧, ∏ i ∈ range (orderOf χ), f i = (∏ i ∈ range (orderOf (χ ^ p)), f (p * i)) * ∏ i ∈ gens χ, f i := fun f => by
    rw [← prod_filter_mul_prod_filter_not _ (p ∣ ·) f, orderOf_pow_of_dvd pp.ne_zero pN, ← prod_image (mul_right_injective₀ pp.ne_zero).injOn]
    congr 2; ext i
    simp only [mem_filter, mem_range, mem_image, Nat.lt_div_iff_mul_lt' pN]
    exact ⟨fun ⟨a, j, e⟩ => ⟨j, e ▸ a, e.symm⟩, fun ⟨j, a, e⟩ => ⟨e ▸ a, j, e.symm⟩⟩
  have a1 := cls 1
  simp only [one_mul] at a1
  rw [pow_one χ, split, split] at a1
  obtain ⟨n, r, d, nr, d0, x1, z1⟩ := a1
  obtain ⟨m, r', d', nr', d0', x2, z2⟩ := cls p
  have x3 := Lead.prod (gens χ) fun i hi => show Lead (nT t U (χ ^ i)) (gm t (xiGerms t W K U (χ ^ i))) (init (gm t (xiGerms t W K U (χ ^ i)))) by
    simpa [sp.order _ ⟨i, hi, rfl⟩] using lead_init (gm t (xiGerms t W K U (χ ^ i)))
  obtain rfl := Nat.cast_injective ((order_of_lead x1 d0).symm.trans
    (order_of_lead (x2.mul x3) (mul_ne_zero d0' (prod_ne_zero_iff.2 fun i hi => (sp.prime _ ⟨i, hi, rfl⟩).ne_zero))))
  obtain rfl := x1.unique (x2.mul x3)
  have ne := mul_ne_zero ((map_ne_zero (algebraMap (𝕌 p) _)).2 (ne_of_norm nr')) d0'
  obtain ⟨c, z3, e⟩ := lead_cancel z2 ne z1
  refine ⟨_, U, r / r', Set.subset_union_left, fun w hw => by_contra fun n => n (sp.deep w ⟨hw.1, fun a => n (d1 w ⟨a, hw.2⟩)⟩), sp, by simp [nr, nr'], ?_, x3⟩
  convert z3 using 1
  exact mul_left_cancel₀ ne (by rw [← e, mul_mul_mul_comm, ← map_mul, mul_div_cancel₀ _ (ne_of_norm nr')])

variable (W) in
theorem Input.C8_1_level (H : Input t) (ad : Adm t χ) (h : Lev t T χ) : ∃ a ∈ gens χ,
    ∀ S ⊆ T, Lev t S χ → ∃ r ≠ 0, Rel t (nT t S χ) r (thetaZeroGerms t K S χ) (xiGerms t W K S (χ ^ a)) := by
  obtain ⟨T', U, r, k, -, sp, nr, z, -⟩ := H.class_number W ad h
  have ch := h.toIsCh
  have gx := isGerms_xiGerms W H.odd H.good
  have TU := k.trans sp.subset
  have aU := fun i => at_of h.toAt ((ch.pow i).mono sp.level TU) TU
  have a2 := init_of_lead z (mul_ne_zero ((map_ne_zero _).2 (ne_of_norm nr)) (prod_ne_zero_iff.2 fun i hi => (sp.prime _ ⟨i, hi, rfl⟩).ne_zero))
  rw [map_prod] at a2
  obtain ⟨a, ha, as⟩ := (match_primes rfl (fun i hi u => by
    obtain ⟨w, hw, tr⟩ := sp.line
    have l := lead_init (gm t (thetaZeroGerms t K U (χ ^ i)))
    rw [(homog H.germs (aU i) l).eq (m := 0) (d := 1) (by simp [Homog]) (associated_one_iff_isUnit.2 u) one_ne_zero] at l
    refine (u.map (PolyFn.ev 1)).ne_zero ((((rep_gm H.germs (aU i)).lead l 1).unique (.zero _)).trans ?_)
    have sub : T ⊆ U \ w.prime K := fun v hv => ⟨TU hv, fun e => hw.2 (k (prime_subset ch.level.stable hv (mem_prime_comm e)))⟩
    have a' := at_of h.toAt ((ch.pow i).mono (T := U \ w.prime K) ⟨⟨fun g hg v hv => ⟨sp.level.stable g hg v hv.1, fun e =>
      hv.2 (by simpa using (w.isPrimeSet_prime K).stable _ (inv_mem hg) _ e)⟩, sp.level.finite.subset (Set.image_mono Set.diff_subset)⟩,
      ch.level.pPlaces_subset.trans sub⟩ sub) sub
    obtain ⟨φ, hφ⟩ := w.exists_isFrob K
    obtain ⟨_, -, nm⟩ := H.germs.norm a' w (fun e => e.2 (w.mem_prime_self _)) ⟨φ, hφ.mem⟩ hφ
    obtain ⟨q, -, e⟩ := nm 1 (one_mem _)
    change constantCoeff (thetaZeroGerms t K U (χ ^ i) 1) = 0
    rw [← Set.diff_union_of_subset (prime_subset sp.level.stable hw.1)]
    exact (congrArg _ e).trans (by simp only [tr _ ⟨i, hi, rfl⟩ ⟨φ, hφ.mem⟩ hφ.mem_D]; simp))
    (fun j hj => sp.prime _ ⟨j, hj, rfl⟩) (assoc_iff.2 ⟨r, ne_of_norm nr, a2⟩).dvd).2 1 (ad.one_mem ch)
  have pa := (mem_filter.1 ha).2
  have l1 := lead_init (gm t (thetaZeroGerms t K U (χ ^ 1)))
  have l2 := lead_init (gm t (xiGerms t W K U (χ ^ a)))
  rw [sp.order _ ⟨a, ha, rfl⟩, nT_eq_of_ker_eq (ch.pow_iff pa)] at l2
  obtain ⟨r, r0, e⟩ := assoc_iff.1 as
  rw [(homog H.germs (aU 1) l1).eq (homog gx (aU a) l2) as (sp.prime _ ⟨a, ha, rfl⟩).ne_zero, e] at l1
  have R := ((rep_gm H.germs (aU 1)).rel (rep_gm gx (aU a))).2 ⟨_, l1, l2⟩
  rw [pow_one χ] at R
  exact ⟨a, ha, fun S kS hS => steps_rel (n := 0) (sp.steps S (kS.trans k) hS.level hS.dir) H.germs gx hS.toAt
    (at_of hS.toAt (hS.toIsCh.pow a) le_rfl) (ch.pow_iff pa) r0 R⟩

variable (W) in
theorem Input.C8_1 (H : Input t) (ad : Adm t χ) (h : Lev t T χ) : ∃ a, IsExp t W χ a := by
  unfold IsExp
  by_contra! n
  choose! Y lY nY using n
  obtain ⟨a, ha, s⟩ := H.C8_1_level W ad ⟨at_of h.toAt (h.toIsCh.mono (isLevel_biUnion h.level (gens χ)
    fun i hi => (lY i (mem_filter.1 hi).2).level) Set.subset_union_left) Set.subset_union_left, by
      rintro w ⟨a | a, b⟩
      · exact h.deep w ⟨a, b⟩
      · obtain ⟨i, hi, a⟩ := Set.mem_iUnion₂.1 a; exact (lY i (mem_filter.1 hi).2).deep w ⟨a, b⟩, dir_mono le_rfl Set.subset_union_left h.dir⟩
  obtain ⟨r, r0, R⟩ := s _ (fun w hw => .inr (Set.mem_iUnion₂.2 ⟨a, ha, hw⟩)) (lY a (mem_filter.1 ha).2)
  exact nY a (mem_filter.1 ha).2 r r0 R

variable (t) in
structure Apart (T : Set (Place p)) (χ ψ : K.toSubgroup →* (𝕌 p)ˣ) : Prop extends Reg t T χ ψ where
  ne : χ ≠ 1
  gen : ∀ D ∈ special t, ∃ g : K.toSubgroup, ↑g ∈ D ∧ ψ g = 1 ∧ orderOf (χ g) = orderOf χ

theorem Reg.twist (h : Reg t T χ ψ) (k : IsCh T ψ) : Reg t T (χ * ψ) ψ := h.of (h.toIsCh.mul k) fun g a => by simp [a]

theorem Input.exp_mul (H : Input t) (h : Apart t T χ ψ) (k : IsCh T ψ) (ha : IsExp t W χ a) (hb : IsExp t W (χ * ψ) b) :
    a ≡ b [MOD orderOf χ] := by
  obtain ⟨L, hL, e⟩ := k.exists_field
  obtain ⟨g, g1, g2, g3⟩ := h.gen _ (.inl rfl)
  have g4 : χ g ≠ 1 := fun e => h.ne (orderOf_eq_one_iff.1 (by rw [← g3, e, orderOf_one]))
  obtain ⟨c, hc⟩ := H.C8_1 W (K := L) (χ := χ.comp (Subgroup.inclusion hL)) ⟨fun n => g4 (DFunLike.congr_fun n ⟨g, (e g).2 g2⟩), fun D hD => by
    obtain ⟨g, a, b, c⟩ := h.gen D hD
    exact ⟨⟨g, (e g).2 b⟩, a, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (apply_pow_orderOf _ _))
      ((orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun _ => apply_pow_orderOf χ _)).trans c.symm.dvd)⟩⟩
    (h.lev_res hL e)
  rw [← g3, ← pow_eq_pow_iff_modEq, H.C8_2 hL e k h.toReg g1 g2 g4 ha hc]
  simpa [g2] using (H.C8_2 (b := c) hL e k (h.twist k) g1 g2 (by simpa [g2]) hb
    (by convert hc using 1; ext g; simp [(e (Subgroup.inclusion hL g)).1 g.2])).symm

theorem Input.exp_of_apart (H : Input t) (h : Apart t T χ ψ) (k : Apart t T ψ χ) (d : orderOf χ ∣ orderOf ψ)
    (hb : IsExp t W ψ b) : IsExp t W χ b := by
  obtain ⟨a, ha⟩ := H.C8_1 W ⟨h.ne, fun D hD => (h.gen D hD).imp fun g e => ⟨e.1, e.2.2⟩⟩
    h.lev
  have gen : ∀ g, χ g = 1 → orderOf (ψ g) = orderOf ψ → orderOf ψ = orderOf (χ * ψ) := fun g a b =>
    Nat.dvd_antisymm (b ▸ orderOf_dvd_of_pow_eq_one (by simpa [a] using apply_pow_orderOf (χ * ψ) g))
      ((Commute.all χ ψ).orderOf_mul_dvd_lcm.trans (Nat.lcm_dvd d dvd_rfl))
  obtain ⟨c, hc⟩ := H.C8_1 W (χ := χ * ψ) ⟨fun e => by
      obtain ⟨g, -, a, b⟩ := k.gen _ (.inl rfl)
      exact k.ne (orderOf_eq_one_iff.1 ((gen g a b).trans (orderOf_eq_one_iff.2 e))),
    fun D hD => (k.gen D hD).imp fun g ⟨e, a, b⟩ => ⟨e, by rw [← gen g a b, ← b]; simp [a]⟩⟩
    (h.twist k.toIsCh).lev
  have : χ ^ a = χ ^ b := pow_eq_pow_iff_modEq.2 ((H.exp_mul h k.toIsCh ha hc).trans ((H.exp_mul k h.toIsCh hb (mul_comm χ ψ ▸ hc)).of_dvd d).symm)
  exact ⟨hb.1, this ▸ ha.2⟩

end ArtinSoluble.C.Mix.Wt0
