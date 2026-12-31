import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
namespace ArtinAllFields.EF.LocalRingUniversalProperty
open IsLocalRing
variable {R A : Type} [CommRing R] [CommRing A] {J J' K 𝔭 𝔮 : Ideal R} {w r : R} {φ : R →+* A}

theorem sat_iff (h : 𝔭.IsPrime) : r ∈ sat J 𝔭 ↔ ∃ u ∉ 𝔭, u * r ∈ J := by
  have k (r) := IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.primeCompl (Localization.AtPrime 𝔭) J r
  exact ⟨fun m => (k r).1 ((Ideal.span_le (I := Ideal.comap (algebraMap R (Localization.AtPrime 𝔭)) (J.map (algebraMap R (Localization.AtPrime 𝔭))))).2 (fun r => (k r).2) m), fun m => Ideal.subset_span m⟩
theorem sat_cancel (h : 𝔭.IsPrime) {u} (hu : u ∉ 𝔭) (m : u * r ∈ sat J 𝔭) : r ∈ sat J 𝔭 := by
  obtain ⟨v, hv, e⟩ := (sat_iff h).1 m
  exact (sat_iff h).2 ⟨_, h.mul_notMem hv hu, by rwa [mul_assoc]⟩
theorem sat_sat (h : 𝔭.IsPrime) (l : J ≤ sat K 𝔭) : sat J 𝔭 ≤ sat K 𝔭 := Ideal.span_le.2 fun _ ⟨_, hu, m⟩ => sat_cancel h hu (l m)
theorem mem_sup : r ∈ J ⊔ .span {w} ↔ ∃ s, r - w * s ∈ J := by
  rw [sup_comm, Ideal.mem_span_singleton_sup]
  simp [← eq_sub_iff_add_eq', mul_comm]
theorem sat_sup (h : 𝔭.IsPrime) : r ∈ sat (J ⊔ .span {w}) 𝔭 ↔ ∃ u ∉ 𝔭, ∃ s, u * r - w * s ∈ J := by simp only [sat_iff h, mem_sup]
theorem of_eq (h : r ∈ J) (e : w = r := by ring) : w ∈ J := e ▸ h

theorem uniform [IsNoetherianRing (R ⧸ K)] (h : 𝔭.IsPrime) (l : J ≤ sat (K ⊔ J') 𝔭) : ∃ u ∉ 𝔭, ∀ r ∈ J, u * r ∈ K ⊔ J' := by
  let π := Ideal.Quotient.mk K
  have k (r) : π r ∈ J'.map π ↔ r ∈ K ⊔ J' := by rw [sup_comm]; exact Ideal.mem_quotient_iff_mem_sup
  suffices ∀ M : Ideal (R ⧸ K), Submodule.FG M → M ≤ J.map π → ∃ u ∉ 𝔭, ∀ x ∈ M, π u * x ∈ J'.map π from
    (this _ (IsNoetherian.noetherian _) le_rfl).imp fun u h => ⟨h.1, fun r m => (k _).1 (h.2 _ (Ideal.mem_map_of_mem π m))⟩
  intro M fg le
  induction M, fg using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨r, m, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).1 (le (Ideal.mem_span_singleton_self x))
    exact ((sat_iff h).1 (l m)).imp fun u h => ⟨h.1, fun y m => Ideal.mem_of_dvd _ (mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 m)) ((k _).2 h.2)⟩
  | sup M N _ _ a b =>
    obtain ⟨u, hu, a⟩ := a (le_sup_left.trans le)
    obtain ⟨v, hv, b⟩ := b (le_sup_right.trans le)
    refine ⟨_, h.mul_notMem hu hv, fun z m => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_mul]
    exact of_eq (add_mem (Ideal.mul_mem_left _ (π v) (a x hx)) (Ideal.mul_mem_left _ (π u) (b y hy)))

structure IsGerm (J 𝔭 : Ideal R) (φ : R →+* A) : Prop where
  prime : 𝔭.IsPrime
  unit {r : R} : IsUnit (φ r) ↔ r ∉ 𝔭
  surj (x : A) : ∃ r, ∃ u ∉ 𝔭, φ u * x = φ r
  ker {r : R} : φ r = 0 ↔ r ∈ sat J 𝔭

theorem germ_bot (h : 𝔭.IsPrime) : IsGerm ⊥ 𝔭 (algebraMap R (Localization.AtPrime 𝔭)) :=
  ⟨h, IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔭 _, fun x => (IsLocalization.surj 𝔭.primeCompl x).elim fun y e => ⟨y.1, y.2, y.2.2, mul_comm x _ ▸ e⟩,
    by simp [sat_iff h, IsLocalization.map_eq_zero_iff 𝔭.primeCompl]⟩

namespace IsGerm
variable (g : IsGerm J 𝔭 φ)
include g
theorem zero (m : r ∈ J) : φ r = 0 := g.ker.2 ((sat_iff g.1).2 ⟨1, g.1.one_notMem, by simpa⟩)
theorem mem_map (l : J ≤ K) : φ r ∈ K.map φ ↔ r ∈ sat K 𝔭 := by
  refine ⟨fun m => ?_, fun m => ((sat_iff g.1).1 m).elim fun u h => (Ideal.unit_mul_mem_iff_mem _ (g.unit.2 h.1)).1 (map_mul φ u r ▸ Ideal.mem_map_of_mem φ h.2)⟩
  obtain ⟨k, hk, u, hu, e⟩ : ∃ k ∈ K, ∃ u ∉ 𝔭, φ u * φ r = φ k := by
    generalize φ r = x at m
    induction m using Submodule.span_induction with
    | mem x h => obtain ⟨k, h, rfl⟩ := h; exact ⟨k, h, 1, g.1.one_notMem, by simp⟩
    | zero => exact ⟨0, zero_mem _, 1, g.1.one_notMem, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨⟨k, hk, u, hu, a⟩, k', hk', v, hv, b⟩ := And.intro a b
      exact ⟨_, add_mem (K.mul_mem_left v hk) (K.mul_mem_left u hk'), _, g.1.mul_notMem hu hv, by simp only [map_add, map_mul, ← a, ← b]; ring⟩
    | smul c x _ a =>
      obtain ⟨⟨k, hk, u, hu, a⟩, k', v, hv, b⟩ := And.intro a (g.surj c)
      exact ⟨_, K.mul_mem_left k' hk, _, g.1.mul_notMem hu hv, by simp only [smul_eq_mul, map_mul, ← a, ← b]; ring⟩
  obtain ⟨v, hv, e⟩ := (sat_iff g.1).1 ((g.ker (r := u * r - k)).1 (by simp [e]))
  exact (sat_iff g.1).2 ⟨_, g.1.mul_notMem hv hu, of_eq (add_mem (l e) (K.mul_mem_left v hk))⟩
theorem mem_prime (q : 𝔮.IsPrime) (l : J ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : φ r ∈ 𝔮.map φ ↔ r ∈ 𝔮 :=
  ⟨fun m => ((sat_iff g.1).1 ((g.mem_map l).1 m)).elim fun _ h => (q.mem_or_mem h.2).resolve_left fun m => h.1 (l' m), Ideal.mem_map_of_mem φ⟩
theorem assoc (x : A) : ∃ r u, IsUnit u ∧ x = u * φ r := by
  obtain ⟨r, u, hu, e⟩ := g.surj x
  obtain ⟨v, hv⟩ := g.unit.2 hu
  exact ⟨r, _, v⁻¹.isUnit, by simp [← e, ← hv]⟩
theorem isPrime (q : 𝔮.IsPrime) (l : J ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : (𝔮.map φ).IsPrime := by
  refine ⟨fun e => q.one_notMem ((g.mem_prime q l l').1 (by simp [e])), fun {x y} => ?_⟩
  obtain ⟨⟨a, u, hu, rfl⟩, b, v, hv, rfl⟩ := And.intro (g.assoc x) (g.assoc y)
  rw [mul_mul_mul_comm, ← map_mul]
  simpa only [Ideal.unit_mul_mem_iff_mem, hu, hv, hu.mul hv, g.mem_prime q l l'] using q.mem_or_mem
theorem max [IsLocalRing A] : 𝔭.map φ = maximalIdeal A := le_antisymm (Ideal.map_le_iff_le_comap.2 fun _ m u => g.unit.1 u m) fun x m => by
  obtain ⟨a, u, hu, rfl⟩ := g.assoc x
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ (by_contra fun n => m (hu.mul (g.unit.2 n))))
theorem quot [IsLocalRing A] (l : J ≤ K) [Nontrivial (A ⧸ K.map φ)] : IsGerm K 𝔭 ((Ideal.Quotient.mk (K.map φ)).comp φ) :=
  have := (Ideal.Quotient.mk_surjective (I := K.map φ)).isLocalHom
  ⟨g.1, (isUnit_map_iff (Ideal.Quotient.mk _) _).trans g.unit, Ideal.Quotient.mk_surjective.forall.2 fun x =>
    have ⟨r, u, hu, e⟩ := g.surj x; ⟨r, u, hu, congrArg (Ideal.Quotient.mk _) e⟩, Ideal.Quotient.eq_zero_iff_mem.trans (g.mem_map l)⟩
theorem regAt : RegAt J 𝔭 ↔ IsRegularLocalRing A := by
  have p := g.1
  let ψ : Localization.AtPrime 𝔭 →+* A := IsLocalization.lift (M := 𝔭.primeCompl) (g := φ) fun y => g.unit.2 y.2
  have k : J.map (algebraMap R _) = RingHom.ker ψ := Ideal.ext fun x => by
    obtain ⟨a, u, hu, rfl⟩ := (germ_bot p).assoc x
    rw [Ideal.unit_mul_mem_iff_mem _ hu, Ideal.unit_mul_mem_iff_mem _ hu, (germ_bot p).mem_map bot_le, RingHom.mem_ker, IsLocalization.lift_eq, g.ker]
  have e := (Ideal.quotEquivOfEq k).trans (ψ.quotientKerEquivOfSurjective fun x =>
    have ⟨r, u, hu, e⟩ := g.surj x; ⟨IsLocalization.mk' (M := 𝔭.primeCompl) _ r ⟨u, hu⟩, (IsLocalization.lift_mk'_spec ..).2 e.symm⟩)
  exact ⟨fun ⟨_, _⟩ => .of_ringEquiv e, fun _ => ⟨p, .of_ringEquiv e.symm⟩⟩
theorem le : J ≤ 𝔭 := fun r m => by_contra fun n => (g.unit (r := 0)).1 (by simpa only [g.zero m, map_zero] using g.unit.2 n) (zero_mem _)
end IsGerm

theorem exists_germ (h : RegAt J 𝔭) : ∃ (A : Type) (_ : CommRing A) (_ : IsRegularLocalRing A) (_ : IsDomain A) (φ : R →+* A), IsGerm J 𝔭 φ :=
  have ⟨p, h⟩ := h; ⟨_, _, h, RegularLocalRings.isDomain _, _, (germ_bot p).quot bot_le⟩

theorem inf_sq [IsRegularLocalRing A] (Q : Ideal A) [IsRegularLocalRing (A ⧸ Q)] {y} (m : y ∈ Q) (s : y ∈ maximalIdeal A ^ 2) : y ∈ maximalIdeal A * Q := by
  obtain ⟨n, x, h, rfl⟩ := RegularLocalRings.exists_indep Q
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  exact sum_mem fun i _ => Ideal.mul_mem_mul (h.2 c s i) (Ideal.subset_span ⟨i, rfl⟩)

theorem exists_params (hJ : RegAt J 𝔭) (hJ' : RegAt J' 𝔭) (q : J.IsPrime) (l : J' ≤ J) (hw : w ∈ J) (lK : K ≤ J) (gen : J ≤ sat (K ⊔ .span {w}) 𝔭)
    (lK' : J' ≤ K) (n : w ∉ sat (J' ⊔ 𝔭 * J) 𝔭) : ∃ S ⊆ (K : Set R), J ≤ sat ((J' ⊔ .span S) ⊔ .span {w}) 𝔭 ∧
      ∀ b ∉ 𝔭, ∀ t : R → R, ∃ P : Ideal R, P.IsPrime ∧ J' ≤ P ∧ P ≤ J ∧ w ∉ P ∧ ∀ x ∈ S, b * x - w * t x ∈ P := by
  classical
  have lp : J ≤ 𝔭 := have ⟨_, _, _, _, _, g⟩ := exists_germ hJ; g.le
  obtain ⟨A, _, _, _, φ, g⟩ := exists_germ hJ'
  have := g.isPrime q l lp
  have := (g.quot l).regAt.1 hJ
  have ex : ∃ S : Finset R, ↑S ⊆ (K : Set R) ∧ J.map φ ≤ (Ideal.span S ⊔ .span {w}).map φ := by
    obtain ⟨T, hT, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (φ '' K)).1 (IsNoetherian.noetherian (K.map φ))
    obtain ⟨S, hS, rfl⟩ := Finset.subset_set_image_iff.1 hT
    refine ⟨S, hS, (Ideal.map_le_iff_le_comap.2 fun r m => Ideal.mem_comap.2 <| (g.mem_map (le_sup_of_le_left lK')).2 (gen m)).trans ?_⟩
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_span φ (S : Set R), ← Finset.coe_image]
    exact sup_le_sup_right e.le _
  obtain ⟨S, ⟨hS, sp⟩, min⟩ := exists_minimal_of_wellFoundedLT _ ex
  refine ⟨S, hS, fun r m => (g.mem_map (le_sup_of_le_left le_sup_left)).1 (Ideal.map_mono (sup_le_sup_right le_sup_right _) (sp (Ideal.mem_map_of_mem φ m))),
    fun b hb t => ?_⟩
  let y (i : S) := φ (b * i - w * t i)
  have my (i) : y i ∈ J.map φ := Ideal.mem_map_of_mem φ (sub_mem (J.mul_mem_left _ (lK (hS i.2))) (J.mul_mem_right _ hw))
  have key (c : S → A) (d) (h : ∑ i, c i * y i - d * φ w ∈ maximalIdeal A * J.map φ) (i) : c i ∈ maximalIdeal A := fun u => by
    refine S.notMem_erase i.1 (min ⟨fun x h => hS (S.erase_subset i.1 h), ?_⟩ (S.erase_subset _) i.2)
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥) (sp.trans ?_)
    set N := (Ideal.span (S.erase i.1) ⊔ .span {w}).map φ ⊔ maximalIdeal A • J.map φ
    have mw : w ∈ N.comap φ := Ideal.mem_sup_left (Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self w)))
    have mx {x} (m : x ∈ S) (ne : x ≠ i) : x ∈ N.comap φ := Ideal.mem_sup_left (Ideal.mem_map_of_mem φ (Ideal.mem_sup_left (Ideal.subset_span (Finset.mem_erase.2 ⟨ne, m⟩))))
    refine Ideal.map_le_iff_le_comap.2 (sup_le (Ideal.span_le.2 fun x m => (ne_or_eq x i).elim (mx m) ?_) ((Ideal.span_singleton_le_iff_mem _).2 mw))
    rintro rfl
    have k := (Submodule.sub_mem_iff_left N (N.mul_mem_left d mw)).1 (Ideal.mem_sup_right h)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), N.add_mem_iff_left, N.unit_mul_mem_iff_mem u] at k
    · have k := (Submodule.sub_mem_iff_left (N.comap φ) (Ideal.mul_mem_right _ _ mw)).1 k
      rwa [Ideal.mem_comap, map_mul, N.unit_mul_mem_iff_mem (g.unit.2 hb)] at k
    exact sum_mem fun j h => N.mul_mem_left _ ((N.comap φ).sub_mem (Ideal.mul_mem_left _ _ (mx j.2 (Subtype.coe_ne_coe.2 (Finset.ne_of_mem_erase h)))) (Ideal.mul_mem_right _ _ mw))
  have := RegularLocalRings.Indep.quotient (x := y) ⟨fun i => g.max.le (Ideal.map_mono lp (my i)), fun c h => key c 0 (by
    rw [zero_mul, sub_zero]; exact inf_sq _ (sum_mem fun i _ => Ideal.mul_mem_left _ _ (my i)) h)⟩
  have := (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain (A ⧸ Ideal.span (.range y)))
  refine ⟨(Ideal.span (.range y)).comap φ, inferInstance, fun r m => by simp [g.zero m],
    fun r m => (g.mem_prime q l lp).1 (Ideal.span_le.2 (Set.range_subset_iff.2 my) m), fun m => n ?_, fun x m => Ideal.mem_comap.2 (Ideal.subset_span ⟨⟨x, m⟩, rfl⟩)⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.mem_comap.1 m)
  rw [← g.mem_map le_sup_left, Ideal.map_sup, Ideal.map_mul, g.max, ← e]
  exact Ideal.mem_sup_right (sum_mem fun i _ => Ideal.mul_mem_mul (key c 1 (by rw [e]; simp) i) (my i))

theorem ribbon_of_prime {P : Ideal R} (p : 𝔭.IsPrime) (q : J.IsPrime) (hP : P.IsPrime) (l : P ≤ J) (lp : J ≤ 𝔭) (hw : w ∈ J) (n : w ∉ P)
    (gen : J ≤ sat (P ⊔ .span {w}) 𝔭) : IsRibbon w (fun m => sat (P ⊔ .span {w ^ m}) J) J ∧ FlatAt w (fun m => sat (P ⊔ .span {w ^ m}) J) 𝔭 := by
  have one : sat (P ⊔ .span {w ^ 1}) J = J := Ideal.ext fun r => by
    rw [pow_one, sat_sup q]
    exact ⟨fun ⟨u, hu, s, e⟩ => (q.mem_or_mem (of_eq (add_mem (l e) (J.mul_mem_left s hw)))).resolve_left hu,
      fun m => ((sat_sup p).1 (gen m)).imp fun u h => ⟨mt (@lp u) h.1, h.2⟩⟩
  have fl : FlatAt w (fun m => sat (P ⊔ .span {w ^ m}) J) 𝔭 := fun k r m =>
    have ⟨u, hu, s, e⟩ := (sat_sup p).1 (gen (one.le m)); ⟨u, hu, s, (sat_sup q).2 ⟨1, q.one_notMem, 0, of_eq e⟩⟩
  refine ⟨⟨q, eq_top_iff.2 fun r _ => (sat_sup q).2 ⟨1, q.one_notMem, r, by simp⟩, one, antitone_nat_of_succ_le fun k r m => ?_, fun m r => ?_,
    fun _ _ _ => sat_cancel q, fun k r m => (fl k r m).imp fun u h => ⟨mt (@lp u) h.1, h.2⟩⟩, fl⟩
  · obtain ⟨u, hu, s, e⟩ := (sat_sup q).1 m
    exact (sat_sup q).2 ⟨u, hu, w * s, of_eq e⟩
  · have (u s : R) : u * (w * r) - w ^ (m + 1) * s = w * (u * r - w ^ m * s) := by ring
    simp only [sat_sup q, this, hP.mul_mem_iff_mem_or_mem, n, false_or]

end ArtinAllFields.EF.LocalRingUniversalProperty
