import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.FiniteType

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function Filter

namespace Sat
variable {k : Type} [Field k] {X : Variety k} [IsDomain X.A] {θ : X.Form} {x : X.Point} {f f' : Sat θ} {g g' : X.G}

theorem centre {Γ G : Type} [LinearOrderedCommGroupWithZero Γ] [AddCommGroup G] (h : θ.val ∉ x.ideal) (v : Valuation (Sat θ) Γ) (δ : X.G →+ G)
    (H : ∀ a b : X.Form, δ a.deg = δ b.deg → b.val ∉ x.ideal → v (of θ a.val) ≤ v (of θ b.val) ∧ (a.val ∈ x.ideal → v (of θ a.val) < v (of θ b.val)))
    (p : f ∈ deg θ g) (q : f' ∈ deg θ g') (d : δ g = δ g') (n : f' ∉ ideal θ x) : v f ≤ v f' ∧ (f ∈ ideal θ x → v f < v f') := by
  obtain ⟨⟨s, hs, a, e⟩, t, ht, b, e'⟩ := And.intro (exists_den f h) (exists_den f' h)
  have pos (s : X.Form) (h : s.val ∉ x.ideal) : 0 < v (of θ s.val) := by simpa using (H ⟨s.deg, 0, zero_mem _⟩ s rfl h).2
  have := H (t * ⟨_, a, num_mem s.mem p e⟩) (s * ⟨_, b, num_mem t.mem q e'⟩) (by simp [d, add_left_comm]) (x.isPrime.mul_notMem hs (mt (mem_ideal h ht e').2 n))
  simp only [Form.val_mul, map_mul (of θ), ← e, ← e'] at this
  rw [mul_left_comm] at this
  simp only [map_mul, mul_le_mul_iff_right₀ (pos s hs), mul_le_mul_iff_right₀ (pos t ht), mul_lt_mul_iff_right₀ (pos s hs), mul_lt_mul_iff_right₀ (pos t ht)] at this
  exact ⟨this.1, fun m => this.2 (x.ideal.mul_mem_left _ ((mem_ideal h hs e).1 m))⟩

theorem exists_dvd_pow [IsNoetherianRing X.A] (b : X.Form) (n : b.val ≠ 0) (h : ∀ x : X.Point, θ.val ∉ x.ideal → b.val ∈ x.ideal → f ∈ ideal θ x) :
    ∃ j : ℕ, of θ b.val ∣ f ^ j := by
  obtain ⟨j, l⟩ := (Ideal.span {b.val}).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  refine ⟨j, dvd_of_local b.mem n fun x hx => ?_⟩
  obtain ⟨⟨s, hs, a, e⟩, t, irr, ht⟩ := And.intro (exists_den f hx) x.exists_form
  have := (zeros_subset_iff (I := .span {b.val}) (J := .span {θ.val * a})).1 (fun z m => (Ideal.span_singleton_le_iff_mem _).2 <|
    (em _).elim (z.ideal.mul_mem_right _) (h z · (by simpa using m) _ _ e)) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) irr)
  refine ⟨(θ * s * t) ^ j, mt (x.isPrime.mem_of_pow_mem j) (x.isPrime.mul_notMem (x.isPrime.mul_notMem hx hs) ht),
    (map_dvd (of θ) (Ideal.mem_span_singleton.1 (l (Ideal.pow_mem_pow this j)))).trans (dvd_of_eq ?_)⟩
  simp [← e]; ring

end Sat

namespace Carrier
variable {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {X : Variety k} [X.Projective] [IsDomain X.A] [X.Integral] {Γ : Type} [Group Γ]
  {C : X.Covering Γ} [C.Smooth] {T : Bool → Cone k} {𝒦 : Carrier C T}
set_option linter.unusedSectionVars false
variable {c : 𝒦.Sites} {d e : 𝒦.Deg}

namespace Model
variable {R : 𝒦.Model} {P : Ideal R.M.A} {a b : R.M.A} {x : X.Point} {y : R.M.Point} {z : (T c.1).Pt}

theorem point_ext {y' : R.M.Point} (h : ∀ d, ∀ a ∈ R.part d, a ∈ y.ideal ↔ a ∈ y'.ideal) : y = y' := Point.ext_forms fun s => h s.deg _ s.mem

variable (R) in
def out (x : X.Point) : R.M.Point := .of ((van x).comap R.val) <| (R.relevant' _).2
  ⟨let ⟨h, hh, gen⟩ := X.exists_polarises_generated; let ⟨_, m, n⟩ := gen x; ⟨𝒦.least h, hh.ample, _, R.ring_mem m, by simpa⟩, by simp [(van x).one_notMem]⟩

theorem mem_out (h : a ∈ R.part d) : a ∈ (R.out x).ideal ↔ R.val a ∈ van x := mem_core h

theorem over_out : R.rees.Over (R.out x) x where
  off c := (mem_out (R.t_mem c)).not.2 (by simp [(van x).one_notMem])
  mem a := ⟨fun h => by simpa using (core_le h : R.ring a ∈ (van x).comap R.val),
    fun h => le_of_forms (J := (R.out x).ideal.comap R.ring) (fun s m => (mem_out (R.ring_mem s.mem)).2 (by simpa)) h⟩

theorem exists_out (h : ∀ c, R.t c ∉ y.ideal) : ∃ x, R.out x = y := by
  have same {d a b} (p : a ∈ R.part d) (q : b ∈ X.deg d.1) (v : R.val a = toSec X b) : a ∈ y.ideal ↔ R.ring b ∈ y.ideal := by
    obtain ⟨r, m, e⟩ := R.mem_has.1 (has_mono (d := (d.1, d.2 ⊓ 𝒦.low d.1)) ⟨a, p, v⟩ rfl inf_le_left)
    simpa [h] using (mem_iff m p (e.trans v.symm) rfl inf_le_left y.ideal).symm.trans (mem_iff m (R.ring_mem q) (by simpa) rfl inf_le_right y.ideal)
  refine ⟨.of (y.ideal.comap R.ring) fun l => ?_, point_ext fun d a ha => ?_⟩
  · obtain ⟨d, hd, a, ha, n⟩ := ((R.relevant' y.ideal).1 y.relevant).1
    obtain ⟨q, G, pos⟩ := (((Power.polarises hd).eventually_good X.O 0).and (eventually_gt_atTop 0)).exists
    have hq := SetLike.pow_mem_graded (A := R.part) q ha
    obtain ⟨b, hb, e⟩ := exists_toSec (g := q • d.1) (by simpa using G) (val_sec hq)
    exact n (y.isPrime.mem_of_pow_mem q ((same hq hb e.symm).2 ((y.isPrime.comap R.ring).radical_le_iff.2 l ((Power.polarises hd).irrelevant pos hb))))
  · generalize hx : Point.of (y.ideal.comap R.ring) _ = x
    have mem {g b} (h : b ∈ X.deg g) : b ∈ x.ideal ↔ R.ring b ∈ y.ideal := hx ▸ mem_core h
    obtain ⟨s, n, b, e⟩ := Sat.exists_den (R.val a) x.ideal.one_notMem
    have hb := Sat.num_mem s.mem (val_sec ha) e
    rw [mem_out ha, Sat.mem_ideal x.ideal.one_notMem n e, mem hb, ← same (mul_mem_deg_of_add_eq (R.ring_mem s.mem) ha rfl) hb (by simpa)]
    exact y.isPrime.mul_mem_left_iff (mt (mem s.mem).2 n)

theorem over_iff : R.rees.Over y x ↔ R.out x = y := by
  refine ⟨fun h => ?_, fun e => e ▸ over_out⟩
  obtain ⟨z, rfl⟩ := exists_out h.off
  exact congrArg _ (Point.ext_forms fun _ => (h.mem _).symm.trans (over_out.mem _))

theorem exists_centre [P.IsPrime] (h : ∀ d, ∀ a ∈ R.part d, R.val a ∈ van x → a ∈ P) :
    ∃ x', x ≤ x' ∧ ∀ d, ∀ a ∈ R.part d, ∀ b ∈ R.part d, a ∉ P → R.val b ∉ van x' → b ∉ P := by
  obtain ⟨V, c⟩ := Dim.exists_valuation R.part ((algebraMap _ (van x).ResidueField).comp R.val.toRingHom) P fun d a m e =>
    h d a m (Ideal.algebraMap_residueField_eq_zero.1 e)
  obtain ⟨Λ, _, v, c, zero⟩ : ∃ (Λ : Type) (_ : LinearOrderedCommGroupWithZero Λ) (v : Valuation (Sec X) Λ),
      (∀ ⦃d a b⦄, a ∈ R.part d → b ∈ R.part d → b ∉ P → v (R.val a) ≤ v (R.val b) ∧ (a ∈ P → v (R.val a) < v (R.val b))) ∧ ∀ f, v f = 0 ↔ f ∈ van x :=
    ⟨_, _, V.valuation.comap (algebraMap _ _), c, by simp⟩
  obtain ⟨x', c'⟩ := Variety.exists_centre (v.comap (toSec X).toRingHom)
    (fun r => by simpa using (c (SetLike.algebraMap_mem_graded R.part r) (SetLike.one_mem_graded _) P.one_notMem).1)
    fun l => x.relevant fun a m => Sat.of_mem_one.1 ((zero _).1 (l m))
  exact ⟨x', c'.le fun a m => (zero _).2 (Sat.of_mem_one.2 m), fun d a ha b hb n n' m => ((c hb ha n).2 m).not_ge
    (Sat.centre (θ := 1) x'.ideal.one_notMem v (.id _) (fun a b e => c' (mem_deg_of_eq a.mem e) b.mem) (val_sec ha) (val_sec hb) rfl n').1⟩

theorem Near.relevant (N : R.Near c P) : ¬ R.M.irr ≤ P := have := N.isPrime; (R.relevant' P).2 ⟨N.ample, fun e h => N.t e h ▸ ⟨N.σ, N.t⟩⟩

theorem near_of_mem (h : R.t c ∈ y.ideal) : R.Near c y.ideal :=
  let ⟨a, b⟩ := (R.relevant' y.ideal).1 y.relevant; ⟨y.isPrime, (b c h).1, (b c h).2, a⟩

variable [R.Full]

theorem Near.exists_valuation (N : R.Near c P) (h : ∀ d, ∀ a ∈ R.part d, R.lead c a ∈ z.ideal → a ∈ P) :
    ∃ (Λ : Type) (_ : LinearOrderedCommGroupWithZero Λ) (v : Valuation (T c.1).Sec Λ), (∀ u, v u = 0 ↔ u ∈ z.ideal) ∧
      ∀ {d e a b n u}, a ∈ R.part d → b ∈ R.part e → b ∉ P → u ∈ (T c.1).sec ((𝒦.chart c.2).deg (e - d).1, n) →
        v (R.lead c a * u) ≤ v (R.lead c b) ∧ (a ∈ P → v (R.lead c a * u) < v (R.lead c b)) := by
  have := N.isPrime
  let ε : 𝒦.Deg := (0, Pi.single c 1)
  let S (d : 𝒦.Deg) := ⨆ j : ℤ, R.part (d + j • ε)
  have mem {d a} (h : a ∈ R.part d) : a ∈ S d := Submodule.mem_iSup_of_mem 0 (by simpa)
  have : SetLike.GradedMonoid S := by
    refine { one_mem := mem (SetLike.one_mem_graded _), mul_mem := fun d e a b p q => ?_ }
    refine (?_ : S d * S e ≤ _) (Submodule.mul_mem_mul p q)
    simp only [S, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff, Submodule.mul_le]
    exact fun i j a p b q => Submodule.mem_iSup_of_mem (i + j) (mul_mem_deg_of_add_eq p q (by module))
  obtain ⟨V, c'⟩ := Dim.exists_valuation S ((algebraMap _ z.ideal.ResidueField).comp (R.lead c).toRingHom) P fun d a m e => by
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 m
    exact sum_mem fun j hj => h _ _ (hf j) (z.mem_of_sum_mem (e := fun j : ℤ => 𝒦.cone c (d + j • ε)) (fun _ _ e => by simpa [ε] using congrArg Prod.snd e) (fun j _ => lead_mem (hf j) c)
      (map_sum (R.lead c) f f.support ▸ Ideal.algebraMap_residueField_eq_zero.1 e) hj)
  obtain ⟨Λ, _, v, c', zero⟩ : ∃ (Λ : Type) (_ : LinearOrderedCommGroupWithZero Λ) (v : Valuation (T c.1).Sec Λ),
      (∀ ⦃d a b⦄, a ∈ S d → b ∈ S d → b ∉ P → v (R.lead c a) ≤ v (R.lead c b) ∧ (a ∈ P → v (R.lead c a) < v (R.lead c b))) ∧ ∀ f, v f = 0 ↔ f ∈ z.ideal :=
    ⟨_, _, V.valuation.comap (algebraMap _ _), c', by simp⟩
  refine ⟨Λ, _, v, zero, fun {d e a b n u} ha hb nb hu => ?_⟩
  obtain ⟨l, s, hs, ns, r, hr, q⟩ := N.surj (d := e - d + (n - (e - d).2 c) • ε) (mem_deg_of_eq hu (by simp [ε]))
  have pos : 0 < v (R.lead c s) := by simpa using (c' (zero_mem _) (mem hs) ns).2
  have := c' (Submodule.mem_iSup_of_mem (n - (e - d).2 c) (mul_mem_deg_of_add_eq ha hr (by abel))) (mem (mul_mem_deg_of_add_eq hs hb rfl)) (N.isPrime.mul_notMem ns nb)
  rw [map_mul (R.lead c), map_mul (R.lead c), q, mul_left_comm, v.map_mul (R.lead c s), v.map_mul (R.lead c s), mul_le_mul_iff_right₀ pos, mul_lt_mul_iff_right₀ pos] at this
  exact ⟨this.1, fun m => this.2 (P.mul_mem_right _ m)⟩

theorem Near.exists_ge (N : R.Near c P) (h : ∀ d, ∀ a ∈ R.part d, R.lead c a ∈ z.ideal → a ∈ P) :
    ∃ y, z ≤ y ∧ ∀ d, ∀ a ∈ R.part d, R.lead c a ∈ y.ideal ↔ a ∈ P := by
  have := N.isPrime
  obtain ⟨Λ, _, v, zero, key⟩ := N.exists_valuation h
  have one := SetLike.one_mem_graded R.part
  have int {n u} (h : u ∈ (T c.1).sec (0, n)) : v u ≤ 1 := by simpa using (key (n := n) one one P.one_notMem (by simpa using h)).1
  obtain ⟨x, cx⟩ := Variety.exists_centre (v.comap (T c.1).toSec.toRingHom) (fun r => by simpa using int (n := 0) (SetLike.algebraMap_mem_graded _ r))
    fun l => z.base.relevant fun a m => z.toSec_mem.1 ((zero _).1 (l m))
  have off : (T c.1).unitForm.val ∉ x.ideal := fun m => by
    obtain ⟨l, n⟩ := (T c.1).proper x m
    refine ((cx (T c.1).unitForm.mem ((T c.1).part_le _ ((T c.1).π_part l) :) n).2 m).not_ge ?_
    simpa [← Cone.mul_coord] using mul_le_of_le_one_right' (int (Cone.coord_mem l))
  have centre {γ m n u u'} (p : u ∈ (T c.1).sec (γ, m)) (q : u' ∈ (T c.1).sec (γ, n)) (h : u' ∉ (Cone.Pt.of x off).ideal) :
      v u ≤ v u' ∧ (u ∈ (Cone.Pt.of x off).ideal → v u < v u') :=
    Sat.centre (Cone.Pt.of x off).off v (.fst (T c.1).B.G ℤ) (fun a b e n => (cx (mem_deg_of_eq ((T c.1).part_le _ a.mem) e) ((T c.1).part_le _ b.mem)
      (mt (Cone.Pt.mem_of (h := off) b.mem).2 n)).imp_right fun h m => h ((Cone.Pt.mem_of (h := off) a.mem).1 m)) p q rfl h
  refine ⟨.of x off, Cone.Pt.le_of (cx.le fun a m => (zero _).2 (z.toSec_mem.2 m)), fun d a ha => ?_⟩
  generalize Cone.Pt.of x off = y at centre
  obtain ⟨e, he, b, hb, nb⟩ := N.ample
  obtain ⟨j, p, q⟩ := ((he.eventually_generated d.1).and (he.eventually_generated (-d.1))).exists
  replace hb := SetLike.pow_mem_graded j hb
  replace nb := mt (N.isPrime.mem_of_pow_mem j) nb
  refine ⟨fun m => by_contra fun n => ?_, fun m => by_contra fun n => ?_⟩
  · obtain ⟨s, hs, i, ns⟩ := exists_coeff p y
    have hu := (𝒦.chart c.2).coeff_mem (Sat.of_mem hs) i
    exact ((centre (lead_mem (mul_mem_deg_of_add_eq ha hb rfl) c) hu ns).2 (map_mul (R.lead c) .. ▸ y.ideal.mul_mem_right _ m)).not_ge
      (by simpa using (key one (mul_mem_deg_of_add_eq ha hb rfl) (N.isPrime.mul_notMem n nb) (by rw [sub_zero]; exact hu)).1)
  · obtain ⟨s, hs, i, ns⟩ := exists_coeff (neg_add_eq_sub d.1 _ ▸ q) y
    have hu := (𝒦.chart c.2).coeff_mem (Sat.of_mem hs) i
    exact ((key ha hb nb hu).2 m).not_ge (centre (n := d.2 c + i) (lead_mem hb c) (mul_mem_deg_of_add_eq (lead_mem ha c) hu (by simp)) (y.isPrime.mul_notMem n ns)).1

variable (R) in
def inn (c : 𝒦.Sites) (z : (T c.1).Pt) : R.M.Point := .of (z.ideal.comap (R.lead c)) (Full.near c z).relevant

theorem mem_divisorPoint_ideal_iff_lead (h : a ∈ R.part d) : a ∈ (R.inn c z).ideal ↔ R.lead c a ∈ z.ideal := mem_core h

theorem t_mem_divisorPoint_ideal_iff {e : 𝒦.Sites} : R.t e ∈ (R.inn c z).ideal ↔ e = c := by
  rw [mem_divisorPoint_ideal_iff_lead (R.t_mem e), lead_t]; split_ifs <;> simp [*, z.ideal.one_notMem]

theorem exists_divisorPoint_eq (h : R.t c ∈ y.ideal) : ∃ z, R.inn c z = y := by
  obtain ⟨z, -, e⟩ := (near_of_mem h).exists_ge (z := .generic _) fun d a ha m => by
    obtain ⟨_, b, -, n, p⟩ := (near_of_mem h).inj ha ((Cone.Pt.mem_generic (lead_mem ha c)).1 m)
    exact (y.isPrime.mem_or_mem (y.ideal.mem_of_dvd p h)).resolve_left n
  exact ⟨z, point_ext fun d a h => (mem_divisorPoint_ideal_iff_lead h).trans (e d a h)⟩

variable (R) in
include R in
theorem exists_dvd_core (core : z.Core) (v : (T c.1).stack.Form) (nv : v.val ∉ z.up.ideal) :
    ∃ d, ∃ u ∈ (T c.1).sec (𝒦.cone c d), u ∉ z.ideal ∧ (T c.1).toSec v.val ∣ u := by
  have sep (x : (T c.1).stack.Point) : ∃ d, ∃ a ∈ R.part d, R.lead c a ∉ z.ideal ∧ ∀ o, v.val ∈ x.ideal → R.lead c a ∈ Cone.Pt.ideal ⟨x, o⟩ := by
    by_contra! H
    obtain ⟨o, m, -⟩ := H 0 1 (SetLike.one_mem_graded _) (by simp [z.ideal.one_notMem])
    obtain ⟨y, l, e⟩ := (Full.near (R := R) c z).exists_ge (z := ⟨x, o⟩) fun d a h m => by_contra fun n => (H d a h n).elim fun _ h => h.2 m
    have iff {g n u} (h : u ∈ (T c.1).sec ((𝒦.chart c.2).deg g, n)) : u ∈ y.ideal ↔ u ∈ z.ideal := by
      obtain ⟨_, b, hb, nb, a, ha, q⟩ := (Full.near (R := R) c z).surj (d := (g, fun _ => n)) h
      have := e _ a ha
      rwa [Ideal.mem_comap, q, y.isPrime.mul_mem_left_iff (mt (e _ b hb).1 nb), z.isPrime.mul_mem_left_iff nb] at this
    have hy : y.Core := Cone.Pt.core_iff.2 fun l => (iff (g := 0) (map_zero (𝒦.chart c.2).deg ▸ Cone.coord_mem l)).2 (Cone.Pt.core_iff.1 core l)
    obtain rfl : y = z := Cone.Pt.base_injective <| (𝒦.chart c.2).pt_injOn hy core <| Point.ext_forms fun s => by
      rw [← Sat.of_mem_one, ← Sat.of_mem_one, Chart.mem_van_iff _ hy (Sat.of_mem s.mem), Chart.mem_van_iff _ core (Sat.of_mem s.mem)]
      exact forall_congr' fun n => iff (Chart.coeff_mem _ (Sat.of_mem s.mem) n)
    exact nv (l m)
  choose d a ha n m using sep
  obtain ⟨t, ht⟩ := exists_finset_generic (isClosed_zeros (X := (T c.1).stack) (.span {v.val}))
  obtain ⟨j, p⟩ := Sat.exists_dvd_pow (θ := (T c.1).θ) (f := (∏ x ∈ t, R.lead c (a x) : (T c.1).Sec)) v (ne_zero_of_notMem nv) fun y o h => by
    obtain ⟨x, hx, l⟩ := (ht y).1 (by simpa)
    exact Ideal.prod_mem (Cone.Pt.ideal ⟨y, o⟩) hx (Sat.ideal_mono l (m x (mt (@l _) o) (by simpa using (ht x).2 ⟨x, hx, le_rfl⟩)))
  exact ⟨j • ∑ x ∈ t, d x, _, mem_deg_of_eq (SetLike.pow_mem_graded j (SetLike.prod_mem_graded _ _ _ fun x (_ : x ∈ t) => lead_mem (ha x) c)) (by rw [map_nsmul, map_sum]),
    mt (z.isPrime.mem_of_pow_mem j) (by simp [z.isPrime.prod_mem_iff, n]), p⟩

end Model

variable (𝒦) in
theorem exists_unit {i : Bool} (c : 𝒦.Site i) (y : (T i).Pt) (γ : (T i).B.G) : ∃ g n, ∃ u ∈ (T i).sec ((𝒦.chart c).deg g - γ, n), u ∉ y.ideal := by
  obtain ⟨R, _⟩ := (Model.eventually_full (𝒦 := 𝒦)).exists
  obtain ⟨z, l, core, -⟩ := y.exists_core
  obtain ⟨δ, p, q⟩ := z.base.exists_add_mem_cone γ
  obtain ⟨⟨m, a, ha, na⟩, n, b, hb, nb⟩ := And.intro (Cone.exists_weight p) (Cone.exists_weight q)
  obtain ⟨g, j, _, hu, nu, u, rfl⟩ : ∃ g j, ∃ u ∈ (T i).sec ((𝒦.chart c).deg g, j), u ∉ z.ideal ∧ (T i).toSec b ∣ u :=
    let ⟨_, h⟩ := R.exists_dvd_core (c := ⟨i, c⟩) core ⟨_, b, hb⟩ nb; ⟨_, _, h⟩
  refine ⟨g, j + m - n, u * (T i).toSec a, Cone.sec_of_mul (Cone.toSec_mem hb) (Cone.toSec_ne (ne_zero_of_notMem nb)) ?_,
    fun h => z.isPrime.mul_notMem (mt (z.ideal.mul_mem_left _) nu) (mt z.toSec_mem.1 na) (Cone.Pt.ideal_mono l h)⟩
  rw [← mul_assoc]
  exact mul_mem_deg_of_add_eq hu (Cone.toSec_mem ha) (by ext <;> dsimp <;> abel)

theorem Model.exists_dvd (R : 𝒦.Model) [R.Full] {z : (T c.1).Pt} {γ u} (h : u ∈ (T c.1).sec γ) (n : u ∉ z.ideal) :
    ∃ d, ∃ b ∈ R.part d, R.lead c b ∉ z.ideal ∧ u ∣ R.lead c b := by
  obtain ⟨g, j, v, hv, nv⟩ := 𝒦.exists_unit c.2 z γ.1
  obtain ⟨_, b, -, nb, a, ha, q⟩ := (Model.Full.near (R := R) c z).surj (d := (g, fun _ => γ.2 + j)) (mul_mem_deg_of_add_eq h hv (by ext <;> simp))
  exact ⟨_, a, ha, q ▸ ⟨z.isPrime.mul_notMem nb (z.isPrime.mul_notMem n nv), (dvd_mul_right ..).mul_left _⟩⟩

end Carrier
end ArthurParameters.Cut
