import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.Basic
import Gln.ArtinConjecture.AllFields.Chains.Basic
noncomputable section
open scoped Classical
open Function
open ArtinSoluble.Z.K hiding ExactAt
namespace ArtinAllFields.Ch.Fn
variable {R G I B M : Type} [CommRing R] [Group G] [AddCommGroup B] [Module R B] [AddCommGroup M] {𝔉 : Fib G I} {s t : List I}
  {ρ : Representation R G B} {S : Submodule R B} {z z' : List I → B} {n : ℕ} {b : B}

def Cell (𝔉 : Fib G I) (t : List I) : Prop := t ≠ [] ∧ 𝔉.ok t ∧ ¬ 𝔉.bd t

theorem cell_mv (v : 𝔉.Valid) {γ} : Cell 𝔉 (t.map (𝔉.act γ)) ↔ Cell 𝔉 t := by simp [Cell, ok_map_act_iff v, bd_mv v]

theorem mem_sub : b ∈ (𝔉.sys (fun γ => ρ γ) S).sub s ↔ b ∈ S ∧ (b ≠ 0 → 𝔉.ok s) := by
  by_cases h : 𝔉.ok s <;> simp +contextual [h]

theorem mem_null : b ∈ (𝔉.sys (fun γ => ρ γ) S).null s ↔ (b ≠ 0 → 𝔉.bd s) := by
  by_cases h : 𝔉.bd s <;> simp [h]

theorem valid_sys (v : 𝔉.Valid) (st : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) : (𝔉.sys (fun γ => ρ γ) S).Valid :=
  ⟨v.act_one, v.act_mul, v.free, fun γ => (ρ γ).isLinear, by simp, by simp,
    fun _ _ _ l _ h => mem_sub.2 ⟨(mem_sub.1 h).1, fun e => v.admissibleAnti₂ l ((mem_sub.1 h).2 e)⟩,
    fun _ _ _ l _ h => mem_null.2 fun e => v.bd_anti l (mem_null.1 h e),
    fun _ _ _ h => mem_sub.2 ⟨st _ _ (mem_sub.1 h).1, fun e => v.admissibleAct _ _ ((mem_sub.1 h).2 fun k => e (by simp [k]))⟩,
    fun _ _ _ h => mem_null.2 fun e => v.bd_act _ _ (mem_null.1 h fun k => e (by simp [k]))⟩

variable (𝔉 ρ S)

def gen (s : List I) (b : B) (t : List I) : B := if Cell 𝔉 t then ∑ᶠ γ, (if s.map (𝔉.act γ) = t then (1 : ℤ) else 0) • ρ γ b else 0

def co : (𝔉.sys (fun γ => ρ γ) S).Ch →ₗ[R] List I → B := Sys.desc _ (gen 𝔉 ρ)

def ch (z : List I → B) : (𝔉.sys (fun γ => ρ γ) S).Ch := 𝔉.sum fun t => Sys.of _ t (z t)

structure Mixed (z : List I → B) : Prop where
  cell : ∀ t, ¬ Cell 𝔉 t → z t = 0
  mem : ∀ t, z t ∈ S
  eqv : ∀ γ t, z (t.map (𝔉.act γ)) = ρ γ (z t)
  fin : ∃ T : Finset (List I), ∀ t, z t ≠ 0 → ∃ γ, t.map (𝔉.act γ) ∈ T

structure IsCh (n : ℕ) (z : List I → B) : Prop where
  sup : Sup 𝔉 ⊤ n z
  mem : ∀ t, z t ∈ S
  eqv : ∀ γ t, z (t.map (𝔉.act γ)) = ρ γ (z t)

abbrev Orb : Type := Quot fun s t : List I => ∃ γ, s.map (𝔉.act γ) = t

variable {𝔉 ρ S}

theorem IsCh.zero : IsCh 𝔉 ρ S n fun _ => 0 := ⟨.zero, by simp, by simp⟩

@[simp] theorem chainOfFun_zero : ch 𝔉 ρ S (fun _ => 0) = 0 := by simp [ch, Fib.sum]

theorem IsCh.mixed (h : IsCh 𝔉 ρ S (n + 1) z) : Mixed 𝔉 ρ S z :=
  ⟨fun t k => by_contra fun e => k ⟨List.ne_nil_of_length_eq_add_one (h.sup.supp t e).1, (h.sup.supp t e).2⟩, h.mem, h.eqv, by simpa using h.sup.fin⟩

theorem Mixed.ne (h : Mixed 𝔉 ρ S z) (e : z t ≠ 0) : Cell 𝔉 t := by_contra fun k => e (h.cell t k)

theorem gen_off (h : ¬ ∃ γ, s.map (𝔉.act γ) = t) : gen 𝔉 ρ s b t = 0 := by
  simp [gen, not_exists.1 h]

theorem chainOfFun_mem_grading {n : ℤ} (h : ∀ t, z t ≠ 0 → (t.length : ℤ) = n + 1) : ch 𝔉 ρ S z ∈ DifferentialGrading.X n := by
  refine finsum_induction (· ∈ DifferentialGrading.X n) (zero_mem _) (fun _ _ => add_mem) fun o => ?_
  by_cases e : z o.out = 0
  · simp [e]
  · exact Sys.of_mem (h _ e)

theorem IsCh.deg (h : IsCh 𝔉 ρ S (n + 1) z) : ch 𝔉 ρ S z ∈ DifferentialGrading.X n := chainOfFun_mem_grading fun t e => by simp [(h.sup.supp t e).1]

variable (v : 𝔉.Valid)
include v

theorem orb_eq : (Quot.mk _ s : Orb 𝔉) = Quot.mk _ t ↔ ∃ γ, s.map (𝔉.act γ) = t := by
  refine Quot.eq.trans (Equivalence.eqvGen_iff ⟨fun _ => ⟨1, mv_one v _⟩, ?_, ?_⟩)
  · rintro _ _ ⟨γ, rfl⟩; exact ⟨_, inv_mv v _ _⟩
  · rintro _ _ _ ⟨γ, rfl⟩ ⟨δ, rfl⟩; exact ⟨_, (mv_mv v _ _ _).symm⟩

theorem sum_single (f : List I → M) (s : List I) (m : M) (a : ∀ γ, f (s.map (𝔉.act γ)) = m) (b : ∀ t, (¬ ∃ γ, s.map (𝔉.act γ) = t) → f t = 0) :
    𝔉.sum f = m := by
  rw [Fib.sum, finsum_eq_single _ (Quot.mk _ s) fun o e => b _ fun k => e (((orb_eq v).2 k).trans o.out_eq).symm]
  obtain ⟨γ, e⟩ := (orb_eq v).1 (Quot.out_eq (Quot.mk _ s)).symm
  rw [← e, a]

theorem gen_mv (γ) : gen 𝔉 ρ s b (s.map (𝔉.act γ)) = if Cell 𝔉 s then ρ γ b else 0 := by
  simp only [gen, cell_mv v]; split_ifs with h
  · rw [finsum_eq_single _ γ fun δ e => by rw [if_neg fun k => e (mv_free v h.1 k), zero_smul]]; simp
  · rfl

theorem gen_inv (γ) : gen 𝔉 ρ (s.map (𝔉.act γ)) (ρ γ b) = gen 𝔉 ρ s b := by
  ext t; unfold gen; congr 1
  exact finsum_eq_of_bijective (· * γ) (Group.mulRight_bijective γ) fun δ => by rw [mv_mv v, map_mul]; rfl

theorem gen_isCo : (𝔉.sys (fun γ => ρ γ) S).IsCo (gen 𝔉 ρ) := by
  have k s t : (∀ b, gen 𝔉 ρ s b t = 0) ∨ Cell 𝔉 s ∧ ∃ γ, ∀ b, gen 𝔉 ρ s b t = ρ γ b := by
    by_cases h : ∃ γ, List.map (𝔉.act γ) s = t
    · obtain ⟨γ, rfl⟩ := h
      by_cases c : Cell 𝔉 s
      · exact .inr ⟨c, γ, by simp [gen_mv v, c]⟩
      · simp [gen_mv v, c]
    · exact .inl fun _ => gen_off h
  refine ⟨fun b => funext fun t => (k _ t).elim (· b) fun h => (h.1.1 rfl).elim, fun s => ⟨fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩, fun s b _ h => ?_,
    fun γ _ _ _ _ => gen_inv v γ⟩ <;> ext t <;> obtain e | ⟨c, γ, e⟩ := k s t <;> simp [e]
  rw [not_not.1 (mt (mem_null.1 h) c.2.2), map_zero]

theorem co_of (h : b ∈ (𝔉.sys (fun γ => ρ γ) S).sub s) : co 𝔉 ρ S (Sys.of _ s b) = gen 𝔉 ρ s b := (gen_isCo v).desc_of h

theorem Mixed.finite (h : Mixed 𝔉 ρ S z) : (support fun o : Orb 𝔉 => (𝔉.sys (fun γ => ρ γ) S).of o.out (z o.out)).Finite := by
  obtain ⟨T, a⟩ := h.fin
  refine (T.finite_toSet.image (Quot.mk _)).subset fun o e => ?_
  obtain ⟨γ, k⟩ := a o.out fun k => e (by simp [k])
  exact ⟨_, k, ((orb_eq v).2 ⟨γ, rfl⟩).symm.trans o.out_eq⟩

omit v in
theorem Mixed.sub (h : Mixed 𝔉 ρ S z) (t) : z t ∈ (𝔉.sys (fun γ => ρ γ) S).sub t := mem_sub.2 ⟨h.mem t, fun e => (h.ne e).2.1⟩

theorem Mixed.map_chainOfFun (h : Mixed 𝔉 ρ S z) (f : (𝔉.sys (fun γ => ρ γ) S).Ch →+ M) : f (ch 𝔉 ρ S z) = 𝔉.sum fun t => f (Sys.of _ t (z t)) :=
  f.map_finsum (h.finite v)

theorem Mixed.desc_chainOfFun [Module R M] (h : Mixed 𝔉 ρ S z) {η : _ → _ → M} (k : (𝔉.sys (fun γ => ρ γ) S).IsCo η) :
    Sys.desc _ η (ch 𝔉 ρ S z) = 𝔉.sum fun t => η t (z t) :=
  (h.map_chainOfFun v (Sys.desc _ η).toAddMonoidHom).trans (congrArg _ (funext fun t => k.desc_of (h.sub t)))

theorem Mixed.funOfChain_chainOfFun (h : Mixed 𝔉 ρ S z) : co 𝔉 ρ S (ch 𝔉 ρ S z) = z := by
  ext t
  refine (h.map_chainOfFun v ((Pi.evalAddMonoidHom _ t).comp (co 𝔉 ρ S).toAddMonoidHom)).trans (sum_single v _ t _ (fun γ => ?_) fun s e => ?_) <;>
    refine (congrFun (co_of v (h.sub _)) t).trans ?_
  · have := gen_mv (ρ := ρ) (s := t) (b := z t) v 1
    rw [mv_one v] at this
    rw [h.eqv, gen_inv v, this]; simp +contextual [h.cell]
  · exact gen_off fun k => e ((orb_eq v).1 ((orb_eq v).2 k).symm)

theorem Mixed.del_eq (h : Mixed 𝔉 ρ S z) (t) : Fn.del 𝔉 z t = if Cell 𝔉 t then bdry z t else 0 := by
  by_cases o : 𝔉.ok t
  · simp [Fn.del, Cell, o]
  · simp [Fn.del, bdry_eq_zero (z := z) (t := t) fun u l _ => h.cell u fun c => o (v.admissibleAnti₂ l c.2.1)]

theorem co_deg {n : ℤ} {x} (h : x ∈ DifferentialGrading.X n) (t) (e : co 𝔉 ρ S x t ≠ 0) : (t.length : ℤ) = n + 1 := by
  by_contra k
  refine e (Sys.mem_of_deg (S := ⊥) ((Pi.evalAddMonoidHom _ t).comp (co 𝔉 ρ S).toAddMonoidHom) (fun s a ha l => ?_) h)
  refine (congrFun (co_of v ha) t).trans (gen_off ?_)
  rintro ⟨γ, rfl⟩; simp [l] at k

variable (st : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S)
include st

theorem mixed_co (x) : Mixed 𝔉 ρ S (co 𝔉 ρ S x) := by
  induction x using Sys.Ch.ind with
  | of s b hb =>
    rw [co_of v hb]
    refine ⟨fun t h => if_neg h, fun t => ?_, fun δ t => ?_, {s}, fun t e => ?_⟩ <;> obtain ⟨γ, rfl⟩ | h := em (∃ γ, s.map (𝔉.act γ) = t)
    · rw [gen_mv v]; split_ifs; exacts [st _ _ (mem_sub.1 hb).1, zero_mem _]
    · simp [gen_off h]
    · rw [mv_mv v, gen_mv v, gen_mv v]; split_ifs <;> simp
    · rw [gen_off h, map_zero, gen_off fun ⟨γ, e⟩ => h ⟨δ⁻¹ * γ, by rw [← mv_mv v, e, inv_mv v]⟩]
    · exact ⟨γ⁻¹, Finset.mem_singleton.2 (inv_mv v _ _)⟩
    · exact (e (gen_off h)).elim
  | add x y a b =>
    obtain ⟨T, p⟩ := a.fin; obtain ⟨T', q⟩ := b.fin
    rw [map_add]
    refine ⟨fun t h => by simp [a.cell t h, b.cell t h], fun t => add_mem (a.mem t) (b.mem t), by simp [a.eqv, b.eqv], T ∪ T', fun t e => ?_⟩
    by_cases k : co 𝔉 ρ S x t = 0
    · exact (q t (by simpa [k] using e)).imp fun _ => Finset.mem_union_right _
    · exact (p t k).imp fun _ => Finset.mem_union_left _

theorem chainOfFun_funOfChain (x) : ch 𝔉 ρ S (co 𝔉 ρ S x) = x := by
  have o := (𝔉.sys (fun γ => ρ γ) S).isCo_of
  induction x using Sys.Ch.ind with
  | of s b hb =>
    rw [co_of v hb]
    refine sum_single v _ s _ (fun γ => ?_) fun t h => by simp [gen_off h]
    rw [gen_mv v]; split_ifs with c
    · exact o.inv γ s b hb ((valid_sys v st).sub_act γ s b hb)
    · rw [Sys.of_zero, Sys.of_eq_zero]
      rw [mem_sub, mem_null]; unfold Cell at c; tauto
  | add x y a b =>
    have p := mixed_co v st x; have q := mixed_co v st y
    refine .trans ?_ (congrArg₂ (· + ·) a b)
    rw [map_add]
    exact (finsum_congr fun _ => (o.lin _).add _ (p.sub _) _ (q.sub _)).trans (finsum_add_distrib (p.finite v) (q.finite v))

theorem co_inj : Injective (co 𝔉 ρ S) := LeftInverse.injective (chainOfFun_funOfChain v st)

theorem co_d (x t) : co 𝔉 ρ S (d x) t = del 𝔉 (co 𝔉 ρ S x) t := by
  induction x using Sys.Ch.ind with
  | add x y a b =>
    simp only [map_add, Pi.add_apply, a, b]
    exact ((lf_of_finite_support_mod_act v (mixed_co v st x).fin).del_add (lf_of_finite_support_mod_act v (mixed_co v st y).fin) t).symm
  | of s b hb =>
    by_cases cs : Cell 𝔉 s; swap
    · rw [Sys.of_eq_zero (by rw [mem_sub, mem_null]; unfold Cell at cs; tauto)]; simp only [map_zero]; exact del_zero.symm
    rw [(mixed_co v st _).del_eq v]; split_ifs with c; swap
    · exact (mixed_co v st _).cell t c
    obtain ⟨C, hC⟩ : ∃ C : Finset G, ∀ γ, t ⊆ s.map (𝔉.act γ) → γ ∈ C :=
      ⟨(finite_mv v c.1 s).toFinset.image (·⁻¹), fun γ l => Finset.mem_image.2
        ⟨γ⁻¹, (Set.Finite.mem_toFinset _).2 (by simpa only [inv_mv v, Set.mem_setOf_eq] using List.map_subset (𝔉.act γ⁻¹) l), inv_inv _⟩⟩
    rw [co_of v hb, co, (gen_isCo v).desc_d (valid_sys v st) hb, cob_apply, bdry_eq_sum (C.image fun γ => s.map (𝔉.act γ)),
      Finset.sum_image (mv_free v cs.1).injOn]
    · trans cob (fun r => ∑ γ ∈ C, (if r.map (𝔉.act γ) = t then (1 : ℤ) else 0) • ρ γ b) s
      · refine cob_congr fun r l _ => (if_pos c).trans (finsum_eq_sum_of_support_subset _ fun γ e => hC γ ?_)
        rw [← (ite_ne_right_iff.1 (left_ne_zero_of_smul e)).1]; exact List.map_subset _ l
      rw [cob_sum]; refine Finset.sum_congr rfl fun γ _ => ?_
      rw [gen_mv v, if_pos cs, inc, cob_map]; exact (map_cob (zmultiplesHom B (ρ γ b)) _ _).symm
    · intro u l e
      obtain ⟨γ, rfl⟩ := not_not.1 (mt gen_off e)
      exact Finset.mem_image_of_mem _ (hC γ l)

theorem exists_isEquivariantChain_chainOfFun_eq {x} (h : x ∈ DifferentialGrading.X n) : ∃ z, IsCh 𝔉 ρ S (n + 1) z ∧ ch 𝔉 ρ S z = x :=
  have m := mixed_co v st x
  ⟨_, ⟨⟨fun t e => ⟨by exact_mod_cast co_deg v h t e, (m.ne e).2⟩, by simpa using m.fin⟩, m.mem, m.eqv⟩, chainOfFun_funOfChain v st x⟩

theorem IsCh.closed (h : IsCh 𝔉 ρ S (n + 1) z) : d (ch 𝔉 ρ S z) = 0 ↔ ∀ t, del 𝔉 z t = 0 := by
  rw [← (co_inj v st).eq_iff, funext_iff]; simp [co_d v st, h.mixed.funOfChain_chainOfFun v]

theorem IsCh.homol (h : IsCh 𝔉 ρ S (n + 1) z) (h' : IsCh 𝔉 ρ S (n + 1) z') :
    (∃ y, ch 𝔉 ρ S z = ch 𝔉 ρ S z' + d y) ↔ ∃ w, IsCh 𝔉 ρ S (n + 2) w ∧ ∀ t, z t = z' t + del 𝔉 w t := by
  have k y : ch 𝔉 ρ S z = ch 𝔉 ρ S z' + d y ↔ ∀ t, z t = z' t + del 𝔉 (co 𝔉 ρ S y) t := by
    rw [← (co_inj v st).eq_iff, funext_iff]; simp [co_d v st, h.mixed.funOfChain_chainOfFun v, h'.mixed.funOfChain_chainOfFun v]
  simp only [k]
  refine ⟨fun ⟨y, e⟩ => ?_, fun ⟨w, a, e⟩ => ⟨ch 𝔉 ρ S w, by rwa [a.mixed.funOfChain_chainOfFun v]⟩⟩
  have m := mixed_co v st y
  refine ⟨fun t => if t.length = n + 2 then co 𝔉 ρ S y t else 0, ⟨⟨fun t e => (ite_ne_right_iff.1 e).imp_right fun e => (m.ne e).2,
    m.fin.imp fun T a t e => by simpa using a t (ite_ne_right_iff.1 e).2⟩, fun t => ?_, fun γ t => ?_⟩, fun t => ?_⟩
  · split_ifs; exacts [m.mem t, zero_mem _]
  · simp [m.eqv, apply_ite (ρ γ)]
  by_cases l : t.length = n + 1
  · rw [e]; unfold del; congr 2; exact bdry_congr fun u _ _ => (if_pos (by omega)).symm
  · rw [h.sup.eq_zero l, h'.sup.eq_zero l, del, bdry_eq_zero fun u _ _ => if_neg (by omega)]; simp

theorem exactAt_iff : ExactAt (𝔉.sys (fun γ => ρ γ) S).Ch n ↔
    ∀ z, IsCh 𝔉 ρ S (n + 1) z → (∀ t, del 𝔉 z t = 0) → ∃ w, IsCh 𝔉 ρ S (n + 2) w ∧ ∀ t, z t = del 𝔉 w t := by
  refine ⟨fun e z h c => ?_, fun e x m c => ?_⟩
  · obtain ⟨y, e⟩ := e _ h.deg ((h.closed v st).2 c)
    simpa using (h.homol v st .zero).1 ⟨y, by simp [e]⟩
  · obtain ⟨z, h, rfl⟩ := exists_isEquivariantChain_chainOfFun_eq v st m
    obtain ⟨y, e⟩ := (h.homol v st .zero).2 (by simpa using e z h ((h.closed v st).1 c))
    exact ⟨y, by simp [e]⟩

omit st in
theorem _root_.ArtinAllFields.Ch.Fib.Valid.exists_coeff (ρ : Representation R G B) (S : Submodule R B) (st : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) :
    (𝔉.sys (fun γ => ρ γ) S).Valid ∧ ∃ E : (𝔉.sys (fun γ => ρ γ) S).Ch →ₗ[R] List I → B,
      (∀ x, (𝔉.sum fun t => Sys.of _ t (E x t)) = x) ∧ (∀ x t, t ≠ [] → E (d x) t = 𝔉.keep (bdry (E x)) t) ∧
      (∀ n x, x ∈ DifferentialGrading.X n ↔ ∀ t, E x t ≠ 0 → (t.length : ℤ) = n + 1) ∧
      ∀ z, z ∈ Set.range E ↔ z [] = 0 ∧ 𝔉.keep z = z ∧ (∀ t, z t ∈ S) ∧ (∀ γ t, z (t.map (𝔉.act γ)) = ρ γ (z t)) ∧
        ∃ T : Finset (List I), ∀ t, z t ≠ 0 → ∃ γ, t.map (𝔉.act γ) ∈ T := by
  have m := mixed_co v st
  refine ⟨valid_sys v st, co 𝔉 ρ S, chainOfFun_funOfChain v st, fun x t e => by simp [co_d v st, (m x).del_eq v, Cell, e, Fib.keep],
    fun n x => ⟨co_deg v, fun h => chainOfFun_funOfChain v st x ▸ chainOfFun_mem_grading h⟩, fun z => ⟨?_, fun ⟨a, b, c, e, f⟩ => ⟨_, Mixed.funOfChain_chainOfFun v ⟨fun t h => ?_, c, e, f⟩⟩⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(m x).cell _ (·.1 rfl), funext fun t => ite_eq_left_iff.2 fun h => ((m x).cell t (h ·.2)).symm, (m x).mem, (m x).eqv, (m x).fin⟩
  · by_cases e : t = []
    · rwa [e]
    · rw [← b]; exact if_neg fun k => h ⟨e, k⟩

end ArtinAllFields.Ch.Fn
