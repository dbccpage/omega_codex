import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Points

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function Filter RingTheory.Sequence

section
variable {k : Type} [Field k] {X : Variety k} [IsNoetherianRing X.A]

theorem eventually_points [IsDomain X.A] {θ : X.Form} {α : Type*} {F : Filter α} {S : X.Point → Prop} {Q : α → X.Point → Prop}
    (h : ∀ x, S x → ∃ f ∉ Sat.ideal θ x, ∀ᶠ a in F, ∀ x, f ∉ Sat.ideal θ x → Q a x) : ∀ᶠ a in F, ∀ x, S x → Q a x := by
  refine (TopologicalSpace.NoetherianSpace.isCompact {x | S x}).induction_on (p := fun s => ∀ᶠ a in F, ∀ x ∈ s, Q a x) (by simp)
    (fun _ _ l h => h.mono fun _ h x m => h x (l m)) (fun _ _ p q => (p.and q).mono fun _ h x m => m.elim (h.1 x) (h.2 x)) fun x hx => ?_
  obtain ⟨f, n, H⟩ := h x hx
  obtain ⟨s, a, e, m⟩ : ∃ s a, Sat.of θ s * f = Sat.of θ a ∧ θ.val * a ∉ x.ideal := by by_contra! c; exact n c
  exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isClosed_zeros (.span {θ.val * a})).compl_mem_nhds (by simpa)), H.mono fun _ H y p => H y fun q => p (by simpa using q s a e)⟩

omit [IsNoetherianRing X.A] in
theorem length_le_of_regular {x : X.Point} (φ : X.Point → ℕ∞) (mono : ∀ y z, y < z → z ≤ x → φ y + 1 ≤ φ z) (l : List X.Form)
    (r : IsWeaklyRegular x.Ring (l.map Form.val)) : ∀ (Q : Ideal x.Ring) [Q.IsPrime] (y : X.Point), (∀ s : X.Form, s.val ∈ y.ideal ↔ algebraMap _ _ s.val ∈ Q) →
      (∀ s ∈ l, s.val ∈ y.ideal) → l.length ≤ φ y := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l s ih =>
    intro Q i y e m
    rw [List.map_append, isWeaklyRegular_append_iff, List.map_singleton, isWeaklyRegular_singleton_iff] at r
    obtain ⟨P, min, le⟩ := Ideal.exists_minimalPrimes_le (I := (Ideal.ofList (l.map Form.val)).map (algebraMap _ x.Ring)) (J := Q)
      (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (List.forall_mem_map.2 fun t h => (e t).1 (m t (by simp [h])))))
    have := min.isPrime
    have lt : X.core (P.comap (algebraMap _ x.Ring)) ≤ y.ideal := le_of_forms fun t h => (e t).2 (le (core_le h))
    let z : X.Point := .of (P.comap (algebraMap _ x.Ring)) fun h => y.relevant ((le_core.2 h).trans lt)
    refine le_trans ?_ (mono z y (lt_of_le_not_ge lt fun h => ?_) (le_of_forms fun t h => by_contra fun n => Q.notMem_of_isUnit (x.isUnit_ring_iff.2 n) ((e t).1 h)))
    · simpa using add_le_add_left (ih r.1 P z (fun t => mem_core t.mem) fun t h =>
        (mem_core t.mem).2 (min.le (Ideal.mem_map_of_mem _ (Ideal.subset_span (List.mem_map_of_mem h))))) 1
    · obtain ⟨a, n, p⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes min (core_le (h (m s (by simp))))
      have r := r.2
      rw [isSMulRegular_quotient_iff_mem_of_smul_mem, Ideal.smul_top_eq_map] at r
      exact n (r a (by rwa [Algebra.smul_def]))
end

namespace Carrier
variable {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {X : Variety k} [X.Projective] [IsDomain X.A] [X.Integral] {Γ : Type} [Group Γ]
  {C : X.Covering Γ} [C.Smooth] {T : Bool → Cone k} {𝒦 : Carrier C T}
set_option linter.unusedSectionVars false
variable {c : 𝒦.Sites}

theorem exists_split {s : X.A} (h : s ∈ X.deg (𝒦.L c.1)) :
    ∃ j : ℕ, ∃ f ∈ sec X (j • 𝒦.L c.1), ∃ r ∈ sec X (((𝒦.bump c).b + j) • 𝒦.L c.1), r ∈ (𝒦.chart c.2).fil 1 ∧ toSec X s ^ ((𝒦.bump c).b + j) = (𝒦.bump c).val * f + r := by
  obtain ⟨j, H⟩ := (𝒦.eventually_lead c.2 0 0).exists
  have hs := SetLike.pow_mem_graded (A := sec X) ((𝒦.bump c).b + j) (Sat.of_mem h)
  obtain ⟨f, hf, z, e⟩ := H _ (by simpa [𝒦.near] using (𝒦.chart c.2).coeff_mem hs 0)
  rw [zero_add] at hf
  have hr := sub_mem hs (mul_mem_deg_of_add_eq (𝒦.bump c).mem hf (add_smul ..).symm)
  exact ⟨j, f, hf, _, hr, Chart.fil_succ (n := 0) (by simpa [𝒦.near] using (𝒦.chart c.2).fil_low hr)
    (by simpa [sub_eq_zero, e] using (coeff_bump 1 z).2.symm), by ring⟩

theorem exists_small {x : X.Point} (n : x ∉ (𝒦.chart c.2).core) : ∃ j : ℕ, ∃ f ∈ sec X (j • 𝒦.L c.1), f ∈ (𝒦.chart c.2).fil 1 ∧ f ∉ van x := by
  by_cases h : x ∈ X.zeros (𝒦.base c.1).J
  · obtain ⟨s, hs, m⟩ := 𝒦.generated c.1 x
    obtain ⟨j, f, -, r, hr, z, e⟩ := exists_split hs
    exact ⟨_, r, hr, z, fun p => m (Sat.of_mem_one.1 (Ideal.IsPrime.mem_of_pow_mem inferInstance _
      (Set.mem_of_eq_of_mem e (add_mem (Ideal.mul_mem_right _ _ ((𝒦.bump c).van x h n)) p))))⟩
  · obtain ⟨a, ha, m⟩ := Set.not_subset.1 fun l => h ((𝒦.base c.1).span.trans_le (Ideal.span_le.2 l))
    exact ⟨_, _, Sat.of_mem ((𝒦.base c.1).mem a ha), Chart.fil_mono ((𝒦.base c.1).fil c.2 ha) (by exact_mod_cast Nat.mul_pos (T c.1).unit_pos (𝒦.base c.1).n_pos),
      mt Sat.of_mem_one.1 m⟩

namespace Model
section
variable {R : 𝒦.Model} [R.Full] {y z : (T c.1).Pt}

theorem divisorPoint_le_divisorPoint_iff : R.inn c y ≤ R.inn c z ↔ y ≤ z := by
  refine ⟨fun l => le_of_forms (I := y.up.ideal) (J := z.up.ideal) fun s m => by_contra fun n => ?_,
    fun l => le_of_forms fun s m => (mem_divisorPoint_ideal_iff_lead s.mem).2 (Cone.Pt.ideal_mono l ((mem_divisorPoint_ideal_iff_lead s.mem).1 m))⟩
  obtain ⟨d, b, hb, nb, p⟩ := R.exists_dvd (z := z) (Cone.toSec_mem s.mem) (mt z.toSec_mem.1 n)
  exact nb ((mem_divisorPoint_ideal_iff_lead hb).1 (l ((mem_divisorPoint_ideal_iff_lead hb).2 (y.ideal.mem_of_dvd p (y.toSec_mem.2 m)))))

theorem divisorPoint_ideal_le_near (J : Ideal R.M.A) (t : R.t c ∈ J) (S : Set (T c.1).B.A)
    (gen : ∀ s : (T c.1).stack.Form, s.val ∈ z.up.ideal → s.val ∈ z.up.near (Ideal.span S))
    (lift : ∀ s ∈ S, ∃ δ, s ∈ (T c.1).part δ ∧ ∃ d, ∃ a ∈ R.part d, a ∈ J ∧ ∃ u ∈ (T c.1).sec (𝒦.cone c d - δ), u ∉ z.ideal ∧ R.lead c a = u * (T c.1).toSec s) :
    (R.inn c z).ideal ≤ (R.inn c z).near J := by
  have N := Full.near (R := R) c z
  have cancel {e : 𝒦.Deg} {b a : R.M.A} (h : b ∈ R.part e) (n : R.lead c b ∉ z.ideal) (m : b * a ∈ (R.inn c z).near J) : a ∈ (R.inn c z).near J :=
    Point.near_of_smul (X := R.M) (s := ⟨e, b, h⟩) (mt (mem_divisorPoint_ideal_iff_lead h).1 n) m
  let Q (δ) (u : (T c.1).Sec) := u ∈ (T c.1).sec δ ∧ ∀ d, ∀ a ∈ R.part d, ∀ v ∈ (T c.1).sec (𝒦.cone c d - δ), R.lead c a = v * u → a ∈ (R.inn c z).near J
  have zero {d a} (h : a ∈ R.part d) (e : R.lead c a = 0) : a ∈ (R.inn c z).near J :=
    let ⟨_, _, hb, n, p⟩ := N.inj h e; cancel hb n (Point.le_near (J.mem_of_dvd p t))
  have add {δ u u'} (p : Q δ u) (q : Q δ u') : Q δ (u + u') := ⟨add_mem p.1 q.1, fun d a ha v hv e => by
    obtain ⟨l, b, hb, n, r, hr, f⟩ := N.surj (mul_mem_deg_of_add_eq hv p.1 (sub_add_cancel ..))
    have m : R.lead c b * v ∈ (T c.1).sec (𝒦.cone c (l + d) - δ) := mul_mem_deg_of_add_eq (lead_mem hb c) hv (by rw [map_add, add_sub_assoc])
    exact cancel hb n (sub_add_cancel (b * a) r ▸ add_mem (q.2 _ _ (sub_mem (mul_mem_deg_of_add_eq hb ha rfl) hr) _ m (by simp [e, f]; ring)) (p.2 _ r hr _ m (by rw [f, mul_assoc])))⟩
  have mul {δ γ u w} (h : w ∈ (T c.1).sec (γ - δ)) (p : Q δ u) : Q γ (w * u) :=
    ⟨mul_mem_deg_of_add_eq h p.1 (sub_add_cancel ..), fun d a ha v hv e => p.2 d a ha _ (mul_mem_deg_of_add_eq hv h (sub_add_sub_cancel ..)) (by rw [e, mul_assoc])⟩
  have div {δ γ u w} (h : w ∈ (T c.1).sec (γ - δ)) (n : w ∉ z.ideal) (hu : u ∈ (T c.1).sec δ) (p : Q γ (w * u)) : Q δ u := ⟨hu, fun d a ha v hv e => by
    obtain ⟨l, b, hb, nb, r, f⟩ := R.exists_dvd h n
    have hr : r ∈ (T c.1).sec (𝒦.cone c l - (γ - δ)) := Cone.sec_of_mul h (ne_zero_of_notMem n) (by rw [← f, add_sub_cancel]; exact lead_mem hb c)
    exact cancel hb nb (p.2 _ _ (mul_mem_deg_of_add_eq hb ha rfl) _ (mul_mem_deg_of_add_eq hr hv (by rw [map_add]; abel)) (by rw [map_mul, e, f]; ring))⟩
  have base (s) (h : s ∈ S) : ∃ δ, s ∈ (T c.1).part δ ∧ Q δ ((T c.1).toSec s) := by
    obtain ⟨δ, hs, l, r, hr, m, u, hu, n, f⟩ := lift s h
    refine ⟨δ, hs, div hu n (Cone.toSec_mem hs) (f ▸ ⟨lead_mem hr c, fun d a ha v hv e => ?_⟩)⟩
    obtain ⟨_, b, hb, n, w, hw, q⟩ := N.surj (map_sub (𝒦.cone c) d l ▸ hv)
    exact cancel hb n (sub_add_cancel (b * a) (w * r) ▸ add_mem (zero (sub_mem (mul_mem_deg_of_add_eq hb ha rfl) (mul_mem_deg_of_add_eq hw hr)) (by simp [e, q, mul_assoc])) (Point.le_near (J.mul_mem_left w m)))
  refine le_of_forms fun ⟨(d : 𝒦.Deg), a, (ha : a ∈ R.part d)⟩ m => ?_
  obtain ⟨e, s, hs, ns, b, hb, q⟩ := z.exists_den (lead_mem ha c)
  obtain ⟨e', r, hr, nr, p⟩ : ∃ e, ∃ r ∈ (T c.1).part e, r ∉ z.base.ideal ∧ r * b ∈ Ideal.span S :=
    let ⟨r, h⟩ := gen ⟨_, b, hb⟩ ((Cone.Pt.mem_iff ns q).1 ((mem_divisorPoint_ideal_iff_lead ha).1 m)); ⟨_, _, r.mem, h⟩
  refine (div (γ := e' + (e + 𝒦.cone c d)) (Cone.toSec_mem (mul_mem_deg_of_add_eq hr hs)) (mt z.toSec_mem.1 (z.base.isPrime.mul_notMem nr ns)) (lead_mem ha c) ?_).2 d a ha 1
    (by rw [sub_self]; exact SetLike.one_mem_graded _) (one_mul _).symm
  obtain ⟨_, v, w, p⟩ := Submodule.mem_span_set'.1 p
  rw [map_mul, mul_assoc, q, ← map_mul, ← show GradedAlgebra.proj (T c.1).part _ _ = _ from DirectSum.decompose_of_mem_same _ (mul_mem_deg_of_add_eq hr hb rfl), ← p, map_sum, map_sum]
  generalize e' + (e + 𝒦.cone c d) = γ
  refine Finset.sum_induction _ (Q γ) (fun _ _ => add) ⟨zero_mem _, fun _ _ h _ _ e => zero h (by simp [e])⟩ fun j _ => ?_
  obtain ⟨δ, hw, p⟩ := base _ (w j).2
  rw [show GradedAlgebra.proj (T c.1).part γ (v j • (w j).1) = GradedAlgebra.proj (T c.1).part (γ - δ + δ) (v j * (w j).1) by rw [sub_add_cancel]; rfl,
    GradedAlgebra.proj_apply, DirectSum.coe_decompose_mul_add_of_right_mem _ hw, map_mul]
  exact mul (Cone.toSec_mem (SetLike.coe_mem _)) p

theorem isSmoothAt_divisorPoint : Algebra.IsSmoothAt k (R.inn c z).ideal := by
  classical
  obtain ⟨l, E, -⟩ := z.up.exists_equations ((T c.1).smooth.regular z.base (by simp))
  have (s : (T c.1).stack.Form) : ∃ δ, s.val ∈ (T c.1).part δ ∧ ∃ d, ∃ a ∈ R.part d, ∃ u ∈ (T c.1).sec (𝒦.cone c d - δ), u ∉ z.ideal ∧ R.lead c a = u * (T c.1).toSec s.val := by
    obtain ⟨δ, b, hb, e⟩ : ∃ δ, ∃ b ∈ (T c.1).part δ, s.val = b := ⟨_, _, s.mem, rfl⟩
    obtain ⟨g, j, v, hv, nv⟩ := 𝒦.exists_unit c.2 z δ.1
    obtain ⟨_, r, hr, n, a, ha, q⟩ := (Full.near (R := R) c z).surj (d := (g, fun _ => j + δ.2)) (mul_mem_deg_of_add_eq hv (Cone.toSec_mem hb) (by ext <;> simp))
    exact ⟨δ, e ▸ hb, _, a, ha, _, mul_mem_deg_of_add_eq (lead_mem hr c) hv (by ext <;> simp <;> abel), z.isPrime.mul_notMem n nv, by rw [q, mul_assoc, e]⟩
  choose δ hδ d a ha u hu nu q using this
  let t := insert (R.t c) (l.map a).toFinset
  have near := divisorPoint_ideal_le_near (z := z) (.span (t : Set R.M.A)) (Ideal.subset_span (by simp [t])) {s | s ∈ l.map Form.val} (fun s m =>
    have : (T c.1).stack.Homog (.ofList (l.map Form.val)) := homog_span _ (List.forall_mem_map.2 fun s _ => ⟨_, s.mem⟩)
    Cut.near_of_mem (J := .ofList (l.map Form.val)) s.mem ((IsLocalization.algebraMap_mem_map_algebraMap_iff z.up.ideal.primeCompl _ _ _).2 (E.span _ m)))
    (List.forall_mem_map.2 fun s h => ⟨_, hδ s, _, _, ha s, Ideal.subset_span (Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map_of_mem h))), _, hu s, nu s, q s⟩)
  have len := length_le_of_regular (x := z.up) (fun x => ⨅ o, (R.inn c ⟨x, o⟩).ideal.height - 1) (fun x y lt le => by
    have o := mt (@le _) z.off
    have o' : (T c.1).θ.val ∉ x.ideal := fun h => o (Point.le_def.1 lt.le h)
    rw [iInf_pos o, iInf_pos o', tsub_add_cancel_of_le ((le_add_self).trans (Ideal.height_add_one_le_of_lt_of_isPrime (I := ⊥)
      (bot_lt_iff_ne_bot.2 fun e => R.t_ne c (e.le (t_mem_divisorPoint_ideal_iff.2 rfl)))))]
    exact ENat.le_sub_of_add_le_right ENat.one_ne_top (Ideal.height_add_one_le_of_lt_of_isPrime
      (lt_of_le_not_ge (divisorPoint_le_divisorPoint_iff.2 lt.le) fun h => lt.not_ge (divisorPoint_le_divisorPoint_iff (y := ⟨y, o⟩) (z := ⟨x, o'⟩) |>.1 h))))
    l E.regular (IsLocalRing.maximalIdeal _) z.up (fun _ => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ z.up.ideal _).symm) E.mem
  replace len : (t.card : ℕ∞) ≤ (R.inn c z).ideal.height := by
    rw [← tsub_add_cancel_of_le ((le_add_self).trans (Ideal.height_add_one_le_of_lt_of_isPrime (I := ⊥) (J := (R.inn c z).ideal)
      (bot_lt_iff_ne_bot.2 fun e => R.t_ne c (e.le (t_mem_divisorPoint_ideal_iff.2 rfl)))))]
    exact le_trans (by exact_mod_cast (Finset.card_insert_le ..).trans (by simpa using (l.map a).toFinset_card_le)) (add_le_add_left (len.trans (iInf_le _ z.off)) 1)
  have mem : Ideal.span (t : Set R.M.A) ≤ (R.inn c z).ideal := Ideal.span_le.2 <| (Finset.forall_mem_insert ..).2 ⟨t_mem_divisorPoint_ideal_iff.2 rfl, fun _ h => by
    obtain ⟨s, m, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact (mem_divisorPoint_ideal_iff_lead (ha s)).2 (q s ▸ z.ideal.mul_mem_left _ (z.toSec_mem.2 (E.mem s m)))⟩
  clear_value t
  generalize R.inn c z = y at near len mem
  have : IsRegularLocalRing y.Ring := .of_spanFinrank_maximalIdeal_le _ <| by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height y.ideal]
    refine WithBot.coe_le_coe.2 (le_trans (Nat.cast_le (α := ℕ∞) |>.2 ((RegularLocal.embeddingDim_le_card (s := t.image (algebraMap _ y.Ring)) ?_).trans Finset.card_image_le)) len)
    rw [Finset.coe_image, ← Ideal.map_span, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact le_antisymm (Ideal.map_mono mem) (Ideal.map_le_iff_le_comap.2 fun a h =>
      (IsLocalization.algebraMap_mem_map_algebraMap_iff y.ideal.primeCompl _ _ _).2 ((near h).elim fun _ h => ⟨_, h⟩))
  exact RegularLocal.formallySmooth k
end

theorem eventually_good : ∀ᶠ R in 𝒦.large, R.rees.Good := by
  have (c : 𝒦.Sites) : ∀ᶠ R in 𝒦.large, ∀ x ∉ (𝒦.chart c.2).core, ∃ d, ∃ a ∈ R.part d, ∃ b ∈ R.part d, R.lead c a = 1 ∧ R.lead c b = 0 ∧ R.val b ∉ van x := by
    refine eventually_points (θ := 1) fun x n => ?_
    obtain ⟨j, f, hf, z, n⟩ := exists_small n
    refine ⟨f, n, (eventually_has (mem_least hf)).mono fun R h x n => ?_⟩
    obtain ⟨b, hb, rfl⟩ := R.mem_has.1 h
    exact ⟨_, _, SetLike.pow_mem_graded j (R.σ_mem c), _, mem_deg_of_eq (SetLike.pow_mem_graded (𝒦.bump c).b hb) (by rw [map_nsmul, map_nsmul, smul_comm]), by simp,
      by rw [map_pow, lead_eq hb, Chart.mem_fil.1 z _ (by simp), zero_pow (𝒦.bump c).pos.ne'], map_pow R.val b _ ▸ mt (Ideal.IsPrime.mem_of_pow_mem inferInstance _) n⟩
  filter_upwards [eventually_full, eventually_all.2 this] with R _ H
  refine ⟨fun p q => (near_of_mem q).t _ p, fun h => ?_, fun y h => (exists_out h).imp fun _ => over_iff.2, fun x => ⟨_, over_out⟩,
    fun {y x c} h rel => by_contra fun n => ?_, fun {y y' x c} o l h => ?_, fun c => Chart.isUpperSet_core _⟩ <;> obtain ⟨z, rfl⟩ := exists_divisorPoint_eq h
  · exact isSmoothAt_divisorPoint
  · obtain ⟨d, a, ha, b, hb, p, q, n⟩ := H c x n
    obtain ⟨⟨s, hs, u, e⟩, t, ht, v, f⟩ := And.intro (Sat.exists_den (R.val a) x.ideal.one_notMem) (Sat.exists_den (R.val b) x.ideal.one_notMem)
    have hu := X.mul_mem t.mem (Sat.num_mem s.mem (val_sec ha) e) (add_left_comm ..)
    have hv := X.mul_mem s.mem (Sat.num_mem t.mem (val_sec hb) f) rfl
    exact (rel ⟨_, _, hu⟩ ⟨_, _, hv⟩ ⟨d, a, ha⟩ ⟨d, b, hb⟩ rfl rfl (val_inj (mul_mem_deg_of_add_eq ha (R.ring_mem hv) rfl) (mul_mem_deg_of_add_eq hb (R.ring_mem hu) rfl) (by simp [← e, ← f]; ring))
      ((mem_divisorPoint_ideal_iff_lead ha).not.2 (p ▸ z.ideal.one_notMem)) (x.isPrime.mul_notMem hs (mt (Sat.mem_ideal x.ideal.one_notMem ht f).2 n))).2 ((mem_divisorPoint_ideal_iff_lead hb).2 (q ▸ zero_mem _))
  · obtain ⟨x', le, centre⟩ := exists_centre (P := (R.inn c z).ideal) fun _ _ h m => l (over_iff.1 o ▸ (mem_out h).2 m)
    refine ⟨x', by_contra fun n => ?_, le⟩
    obtain ⟨d, a, ha, b, hb, p, q, n⟩ := H c x' n
    exact centre d a ha b hb ((mem_divisorPoint_ideal_iff_lead ha).not.2 (p ▸ z.ideal.one_notMem)) n ((mem_divisorPoint_ideal_iff_lead hb).2 (q ▸ zero_mem _))

end Model
end Carrier
end ArthurParameters.Cut
