import Gln.ArtinConjecture.AllFields.Chains.Cuts.PairChains
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.EquivariantFunctions
noncomputable section
open scoped Classical
open Function
open ArtinSoluble.Z.K hiding ExactAt
namespace ArtinAllFields.Ch.Cut
open Fn (Cell del inc LF valid_res)
variable {G G' I J M 𝒜 : Type} [Group G] [Group G'] [AddCommGroup M] {𝔉 : Fib G I} {𝔊 : Fib G' J} {Δ : Subgroup G} {Δ' : Subgroup G'}
  {n D : ℕ} {c c' : List I → ℤ} {s t : List I} {π : I → J} {q : G ≃* G'}

theorem finsum_eq {f : I → ℤ} {b} (h : HasSum f b) : ∑ᶠ i, f i = b := by
  rw [← tsum_eq_finsum (L := .unconditional I) h.summable.hasFiniteSupport_of_discreteTopology, h.tsum_eq]

theorem hasSum_cob {g : List 𝒜 → I → ℤ} {b : List 𝒜 → ℤ} {a : List 𝒜} (h : ∀ a' ⊆ a, HasSum (g a') (b a')) :
    HasSum (fun i => cob (g · i) a) (cob b a) := by
  induction a generalizing g b with
  | nil => exact hasSum_zero
  | cons x a ih => exact (h a (by simp)).sub (ih fun a' l => h _ (List.cons_subset_cons _ l))

theorem hasSum_bdry (h : LF c) (n : t ≠ []) : HasSum (fun u => inc t u * c u) (bdry c t) := by
  obtain ⟨T, k⟩ := h t n
  rw [Fn.bdry_eq_sum T k]
  exact hasSum_sum_of_ne_finset_zero fun u m => by_contra fun e => m (k u (Fn.inc_ne (left_ne_zero_of_mul e)).1 (right_ne_zero_of_mul e))

theorem bdry_eq {b} (h : HasSum (fun u => inc t u * c u) b) : bdry c t = b := finsum_eq h

def cf : C 𝔉 triv →+ List I → ℤ := (Fn.co 𝔉 triv ⊤).toAddMonoidHom

def push (π : I → J) (c : List I → ℤ) (u : List J) : ℤ := ∑ᶠ t, (if t.map π = u then 1 else 0) * c t

theorem push_congr {u} (h : ∀ t, List.map π t = u → c t = c' t) : push π c u = push π c' u :=
  finsum_congr fun t => by split_ifs with e; rw [h t e]; simp

theorem push_eq_zero {u} (h : ∀ t, List.map π t = u → c t = 0) : push π c u = 0 := (push_congr h).trans (by simp [push])

section
variable (v : 𝔉.Valid)
include v

theorem coeffFun_injective : Injective (cf (𝔉 := 𝔉)) := Fn.co_inj v fun _ _ _ => trivial
theorem cf_d_eq_del_cf (z : C 𝔉 triv) : cf (d z) = del 𝔉 (cf z) := funext (Fn.co_d (ρ := triv) (S := ⊤) v (fun _ _ _ => trivial) z)
theorem mixed_top_cf (z : C 𝔉 triv) : Fn.Mixed 𝔉 triv ⊤ (cf z) := Fn.mixed_co (ρ := triv) (S := ⊤) v (fun _ _ _ => trivial) z

theorem coeffFun_generator (o : 𝔉.ok s) (k t) : cf (gen 𝔉 triv s k) t = if Cell 𝔉 s ∧ ∃ γ, s.map (𝔉.act γ) = t then k else 0 := by
  refine (congrFun (Fn.co_of v (mem_sub.2 (.inl o))) t).trans ?_
  by_cases h : ∃ γ, s.map (𝔉.act γ) = t
  · simp only [h, and_true]; obtain ⟨γ, rfl⟩ := h; rw [Fn.gen_mv v]; simp
  · simp [Fn.gen_off h, h]

theorem hasSum_gen (h : Cell 𝔉 s) {k b} {g : List I → ℤ} (e : HasSum (fun γ => g (s.map (𝔉.act γ)) * k) b) :
    HasSum (fun t => g t * cf (gen 𝔉 triv s k) t) b := by
  simp only [coeffFun_generator v h.2.1]
  refine ((Fn.mv_free v h.1).hasSum_iff fun t m => by rw [if_neg (m ·.2), mul_zero]).1 (e.congr_fun fun γ => ?_)
  exact congrArg _ (if_pos ⟨h, γ, rfl⟩)

theorem hasSum_orb (h : Cell 𝔉 s) (k t) : HasSum (fun γ => (if s.map (𝔉.act γ) = t then 1 else 0) * k) (cf (gen 𝔉 triv s k) t) := by
  rw [coeffFun_generator v h.2.1]
  by_cases e : ∃ γ, s.map (𝔉.act γ) = t
  · rw [if_pos ⟨h, e⟩]; obtain ⟨γ, rfl⟩ := e
    simpa only [(Fn.mv_free v h.1).eq_iff, ite_mul, one_mul, zero_mul] using hasSum_ite_eq γ k
  · simp [not_exists.1 e]

theorem cf_mp_id_eq_keep_cf {𝔊 : Fib G I} (w : 𝔊.Valid) (m : Mor 𝔉 𝔊 id id) (z) : cf (mp 𝔉 𝔊 triv triv id (.id ℤ) z) = 𝔊.keep (cf z) := by
  have e : 𝔉.act = 𝔊.act := funext₂ m.act
  ext t
  induction z using C.ind with
  | zero => simp [Fib.keep]
  | add x y a b => simp [a, b, Fib.keep, ite_add_ite]
  | gen s k n o b =>
    have o' : 𝔊.ok s := by simpa using m.ok s n o
    rw [m.gen (.triv _) o, List.map_id, coeffFun_generator w o', Fib.keep, coeffFun_generator v o, e]
    by_cases h : ∃ γ, s.map (𝔊.act γ) = t
    · simp only [h, and_true]; obtain ⟨γ, rfl⟩ := h; simp [Cell, admissible_map_act_iff w, bd_act w, *]
    · simp [h]

theorem hasSum_mp (w : 𝔊.Valid) (m : Mor 𝔉 𝔊 q π) (z) {u} (hu : ¬ 𝔊.bd u) :
    HasSum (fun t => (if List.map π t = u then 1 else 0) * cf z t) (cf (mp 𝔉 𝔊 triv triv π (.id ℤ) z) u) := by
  induction z using C.ind with
  | zero => simp
  | add x y a b => simpa only [map_add, Pi.add_apply, mul_add] using a.add b
  | gen s k n o b =>
    refine hasSum_gen v ⟨n, o, b⟩ ?_
    have e (γ) : (s.map (𝔉.act γ)).map π = (s.map π).map (𝔊.act (q γ)) := by simp [m.act]
    simp only [e, m.gen (.triv _) o]
    by_cases b' : 𝔊.bd (s.map π)
    · rw [gen_bd b', map_zero]
      exact hasSum_zero.congr_fun fun γ => by rw [if_neg (by rintro rfl; exact hu (w.bd_act _ _ b')), zero_mul]
    · exact q.toEquiv.hasSum_iff.2 (hasSum_orb w ⟨by simpa using n, m.ok s n o, b'⟩ k u)

theorem cf_mp_eq_keep_push_cf (w : 𝔊.Valid) (m : Mor 𝔉 𝔊 q π) (z) : cf (mp 𝔉 𝔊 triv triv π (.id ℤ) z) = 𝔊.keep (push π (cf z)) := by
  ext u; unfold Fib.keep; split_ifs with h
  exacts [(finsum_eq (hasSum_mp v w m z h.2)).symm, (mixed_top_cf w _).cell u (h ·.2)]

theorem isPeriodic_coeffFun {z : C (𝔉.res Δ.subtype) triv} (h : z ∈ DifferentialGrading.X n) : 𝔉.IsPer Δ (n + 1) (cf z) := by
  obtain ⟨c, k, rfl⟩ := Fn.exists_isEquivariantChain_chainOfFun_eq (valid_res v Δ) (ρ := triv) (S := ⊤) (fun _ _ _ => trivial) h
  rw [show cf (𝔉 := 𝔉.res Δ.subtype) _ = c from k.mixed.funOfChain_chainOfFun (valid_res v Δ)]
  exact (Fn.sup_res.1 k.sup).per fun γ m => k.eqv ⟨γ, m⟩

theorem exists_coeffFun_eq_of_isPeriodic (h : 𝔉.IsPer Δ (n + 1) c) : ∃ z : C (𝔉.res Δ.subtype) triv, z ∈ DifferentialGrading.X n ∧ cf z = c :=
  have k : Fn.IsCh (𝔉.res Δ.subtype) triv ⊤ (n + 1) c := ⟨Fn.sup_res.2 h.toSup, fun _ => trivial, fun γ => h.inv γ γ.2⟩
  ⟨_, k.deg, k.mixed.funOfChain_chainOfFun (valid_res v Δ)⟩

theorem boundary_coeffFun (z : C (𝔉.res Δ.subtype) triv) : del 𝔉 (cf z) = cf (d z) := (cf_d_eq_del_cf (valid_res v Δ) z).symm

theorem closed_iff {z : C (𝔉.res Δ.subtype) triv} : d z = 0 ↔ ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry (cf z) t = 0 := by
  rw [← (coeffFun_injective (valid_res v Δ)).eq_iff, ← boundary_coeffFun v, map_zero, funext_iff]; exact Fn.del_eq_zero

theorem cyc_eq {ρ : Representation ℤ Δ M} {a} (h : Fix ρ a) (z) : 𝔉.cyc Δ ρ (cf z) a = tens (𝔉.res Δ.subtype) ρ a z := by
  have w := valid_res v Δ
  refine .trans ?_ (congrArg (tens _ ρ a) (Fn.chainOfFun_funOfChain (ρ := triv) (S := ⊤) w (fun _ _ _ => trivial) z))
  exact (((mixed_top_cf w z).map_chainOfFun w (tens _ ρ a)).trans (congrArg _ (funext fun t => h.eqv.gen))).symm

theorem Dual.isDual {z} (h : Dual (𝔉.res Δ.subtype) D z) : 𝔉.IsDual Δ D (cf z) := by
  refine ⟨isPeriodic_coeffFun v h.deg, (closed_iff v).1 h.cl, fun M _ => h.exact, fun M _ ρ x m cl => ?_⟩
  obtain ⟨a, ha, y, e⟩ := h.surj (ρ := ρ) x m cl
  refine ⟨a, ⟨ha, y, by rw [cyc_eq v ha]; exact e⟩, ?_⟩
  rintro b ⟨hb, e'⟩
  rw [cyc_eq v hb] at e'
  obtain ⟨y', e⟩ : ∃ y', tens _ ρ a z + d y = tens _ ρ b z + d y' := e'.imp fun _ => e.symm.trans
  refine sub_eq_zero.1 (h.inj (Fix.sub hb ha) (y - y') ?_)
  rw [Fix.tens_sub hb ha, map_sub, sub_eq_sub_iff_add_eq_add, ← e, add_comm]

theorem exists_dual (h : 𝔉.IsDual Δ D c) : ∃ z, Dual (𝔉.res Δ.subtype) D z ∧ cf z = c := by
  obtain ⟨z, m, rfl⟩ := exists_coeffFun_eq_of_isPeriodic v h.toIsPer
  refine ⟨z, ⟨valid_res v Δ, m, (closed_iff v).2 h.closed, h.exact _, fun {M _ ρ} x m cl => ?_, fun {M _ ρ a} ha y e => ?_⟩, rfl⟩
  · obtain ⟨a, ha, e⟩ := (h.top M ρ x m cl).exists
    rw [cyc_eq v ha] at e; exact ⟨a, ha, e⟩
  · have k {a} (ha : Fix ρ a) (y) (e : d y = tens _ ρ a z) : (∀ γ, ρ γ a = a) ∧ ∃ y, 0 = 𝔉.cyc Δ ρ (cf z) a + d y := by
      rw [cyc_eq v ha]; exact ⟨ha, _, (by rw [map_neg, e, add_neg_cancel] : 0 = tens _ ρ a z + d (-y))⟩
    exact (h.top M ρ 0 (zero_mem _) (map_zero _)).unique (k ha y e) (k .zero 0 (by rw [tens_zero, map_zero]))

theorem per_del (h : 𝔉.IsPer Δ (n + 2) c) : 𝔉.IsPer Δ (n + 1) (del 𝔉 c) := by
  obtain ⟨z, m, rfl⟩ := exists_coeffFun_eq_of_isPeriodic v h
  rw [boundary_coeffFun v]; exact isPeriodic_coeffFun v (by simpa using d_mem (valid_res v Δ) m)

theorem bdry_del (h : 𝔉.IsPer Δ (n + 1) c) : ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry (del 𝔉 c) t = 0 := by
  obtain ⟨z, m, rfl⟩ := exists_coeffFun_eq_of_isPeriodic v h
  rw [boundary_coeffFun v]; exact (closed_iff v).1 (dd (valid_res v Δ) z)

theorem boundary_eq_zero_of_not_admissible (h : ∀ t, c t ≠ 0 → 𝔉.ok t) (o : ¬ 𝔉.ok t) : bdry c t = 0 :=
  Fn.bdry_eq_zero fun u l _ => by_contra fun e => o (v.admissibleAnti₂ l (h u e))

theorem keep_act (γ) (c : List I → ℤ) : 𝔉.keep c (t.map (𝔉.act γ)) = 𝔉.keep (fun t => c (t.map (𝔉.act γ))) t := by
  simp only [Fib.keep, admissible_map_act_iff v, bd_act v]

theorem per_keep {𝔊 : Fib G I} (e : 𝔊.act = 𝔉.act) (h : 𝔊.IsPer Δ n c) : 𝔉.IsPer Δ n (𝔉.keep c) :=
  ⟨fun t k => ⟨(h.supp t (ite_ne_right_iff.1 k).2).1, (ite_ne_right_iff.1 k).1⟩, fun γ m t => by rw [keep_act v]; simp only [← e, h.inv γ m],
    h.fin.imp fun T f t k => e ▸ f t (ite_ne_right_iff.1 k).2⟩

theorem isDual_of_dvd (h₀ : 𝔉.IsDual Δ D c) (p : 𝔉.IsPer Δ (D + 1) c') (cl : ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry c' t = 0) (k : ℤ) {w}
    (hw : 𝔉.IsPer Δ (D + 2) w) (e : ∀ t, Cell 𝔉 t → c t = k * c' t + bdry w t) : 𝔉.IsDual Δ D c' := by
  obtain ⟨z, h, rfl⟩ := exists_dual v h₀
  obtain ⟨z', m, rfl⟩ := exists_coeffFun_eq_of_isPeriodic v p
  obtain ⟨w, -, rfl⟩ := exists_coeffFun_eq_of_isPeriodic v hw
  refine (h.of_dvd m ((closed_iff v).2 cl) k w (coeffFun_injective h.valid (funext fun t => ?_))).isDual v
  by_cases ct : Cell 𝔉 t
  · rw [map_add, map_zsmul, ← boundary_coeffFun v, e t ct, ← Fn.del_eq ct.1 ct.2.2]; rfl
  · rw [(mixed_top_cf h.valid _).cell t ct, (mixed_top_cf h.valid _).cell t ct]

theorem exists_mul (h₀ : 𝔉.IsDual Δ D c) (p : 𝔉.IsPer Δ (D + 1) c') (cl : ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry c' t = 0) :
    ∃ (k : ℤ) (w : _), 𝔉.IsPer Δ (D + 2) w ∧ ∀ t, c' t = k * c t + del 𝔉 w t := by
  obtain ⟨z, h, rfl⟩ := exists_dual v h₀
  obtain ⟨z', m, rfl⟩ := exists_coeffFun_eq_of_isPeriodic v p
  obtain ⟨k, hk, y, rfl⟩ := h.surj z' m ((closed_iff v).2 cl)
  obtain ⟨w, mw, e⟩ := exists_deg h.valid ((add_mem_cancel_left (hk.tens_mem h.deg)).1 m)
  have a (z) : tens (𝔉.res Δ.subtype) triv k z = k • z := by
    induction z using C.ind with
    | zero => rw [map_zero, smul_zero]
    | gen s a => rw [hk.eqv.gen, ← map_zsmul]; exact congrArg _ (mul_comm a k)
    | add x y a b => rw [map_add, a, b, smul_add]
  exact ⟨k, _, isPeriodic_coeffFun v (n := D + 1) mw, fun t => by rw [boundary_coeffFun v, e, a, map_add, map_zsmul]; rfl⟩

end

def resEquiv (h : ∀ γ, γ ∈ Δ ↔ q γ ∈ Δ') : Δ ≃* Δ' := { q.toEquiv.subtypeEquiv h with map_mul' := fun a b => Subtype.ext (q.map_mul a b) }

theorem Near.res {f g} (h : Near 𝔉 f g) (Δ : Subgroup G) : Near (𝔉.res Δ.subtype) f g := ⟨(h.left ·), (h.right ·), h.ok, h.bd⟩

theorem Mor.res (m : Mor 𝔉 𝔊 q π) (h : ∀ γ, γ ∈ Δ ↔ q γ ∈ Δ') : Mor (𝔉.res Δ.subtype) (𝔊.res Δ'.subtype) (resEquiv h) π := ⟨(m.act ·), m.ok, m.bd⟩

theorem Mor.per (m : Mor 𝔉 𝔊 q π) (v : 𝔉.Valid) (w : 𝔊.Valid) (e : ∀ γ, γ ∈ Δ ↔ q γ ∈ Δ') (h : 𝔉.IsPer Δ (n + 1) c) :
    𝔊.IsPer Δ' (n + 1) (𝔊.keep (push π c)) ∧ del 𝔊 (𝔊.keep (push π c)) = 𝔊.keep (push π (del 𝔉 c)) ∧
      ∀ u, ¬ 𝔊.bd u → HasSum (fun t => (if List.map π t = u then 1 else 0) * c t) (𝔊.keep (push π c) u) := by
  obtain ⟨z, mz, rfl⟩ := exists_coeffFun_eq_of_isPeriodic v h
  have v' := valid_res v Δ; have w' := valid_res w Δ'
  have k (z : C (𝔉.res Δ.subtype) triv) : 𝔊.keep (push π (cf z)) = _ := (cf_mp_eq_keep_push_cf v' w' (m.res e) z).symm
  rw [boundary_coeffFun v, k, k, boundary_coeffFun w, (m.res e).comm (.triv _) v' w']
  exact ⟨isPeriodic_coeffFun w ((m.res e).mem (.triv _) mz), rfl, fun _ => hasSum_mp v' w' (m.res e) z⟩

variable (𝔉 𝔊 q π) in
structure IsPairHomotopyEquiv : Prop where
  src : 𝔉.Valid
  tgt : 𝔊.Valid
  mor : Mor 𝔉 𝔊 q π
  inv : ∃ π', Mor 𝔊 𝔉 q.symm π' ∧ Near 𝔉 id (π' ∘ π) ∧ Near 𝔊 id (π ∘ π')

theorem IsPairHomotopyEquiv.isDual (E : IsPairHomotopyEquiv 𝔉 𝔊 π q) (e : ∀ γ, γ ∈ Δ ↔ q γ ∈ Δ') (h₀ : 𝔉.IsDual Δ D c) : 𝔊.IsDual Δ' D (𝔊.keep (push π c)) := by
  obtain ⟨v, w, m, π', m', l, r⟩ := E
  obtain ⟨z, h, rfl⟩ := exists_dual v h₀
  have := (h.map (valid_res w Δ') _ (m.res e) ⟨(m'.act ·), m'.ok, m'.bd⟩ (l.res _) (r.res _)).isDual w
  rwa [cf_mp_eq_keep_push_cf h.valid (valid_res w Δ') (m.res e)] at this

theorem IsPairHomotopyEquiv.isFund (E : IsPairHomotopyEquiv 𝔉 𝔊 π q) {α : G' →* Equiv.Perm 𝒜} {good f} (h : 𝔉.IsFund D (α.comp q.toMonoidHom) good f) :
    𝔊.IsFund D α good fun a => 𝔊.keep (push π (f a)) := by
  have nil : 𝔊.keep (push π (f [])) = 0 := by ext; simp [Fib.keep, push, h.nil]
  have k (x a) (g : ∀ y ∈ x :: a, y ∈ good) := E.mor.per (Δ' := stab α (x :: a)) (n := D + a.length) E.src E.tgt (by exact fun _ => .rfl) (h.per _ g)
  refine ⟨⟨E.tgt, q.surjective.forall.2 h.good_act, fun a ha b hb => ?_, nil, ?_, q.surjective.forall.2 fun γ a u => ?_, ?_⟩,
    fun a ha => E.isDual (by exact fun _ => .rfl) (h.dual a ha)⟩
  · have : ((stab α [a]).comap q.toMonoidHom).Commensurable ((stab α [b]).comap q.toMonoidHom) := h.comm a ha b hb
    exact (Subgroup.Commensurable.comap_surjective_iff (f := q.toMonoidHom) q.surjective).1 this
  · rintro (_ | ⟨x, a⟩) g
    · rw [nil]; exact Fn.Sup.zero.per (by simp)
    · exact (k x a g).1
  · rw [keep_act E.tgt]; congr 1; ext u
    refine (finsum_eq_of_bijective (List.map (𝔉.act γ)) (bijective_iff_has_inverse.2 ⟨_, Fn.inv_mv E.src γ, Fn.mv_inv E.src γ⟩) fun t => ?_).symm
    have e : (t.map (𝔉.act γ)).map π = (t.map π).map (𝔊.act (q γ)) := by simp [E.mor.act]
    simp only [e, (List.map_injective_iff.2 (Fn.act_inj E.tgt _)).eq_iff]
    exact congrArg _ (h.eqv γ a t).symm
  · rintro (_ | ⟨x, a⟩) g u n b
    · rw [nil]; exact Fn.bdry_eq_zero (by simp)
    rw [← Fn.del_eq n b, (k x a g).2.1]
    by_cases o : 𝔊.ok u; swap; simp [Fib.keep, o]
    refine (if_pos ⟨o, b⟩).trans ((push_congr (c' := fun t => cob (f · t) (x :: a)) ?_).trans (finsum_eq ?_))
    · rintro t rfl
      have n : t ≠ [] := by simpa using n
      by_cases b : 𝔉.bd t
      · exact (if_neg (·.2 b)).trans ((cob_congr fun a' l _ => (h.per a' fun y m => g y (l m)).toSup.bd b).trans cob_zero).symm
      · rw [Fn.del_eq n b, h.closed _ g t n b]
    · simp only [← cob_mul]
      refine hasSum_cob ?_
      rintro (_ | ⟨x, a⟩) l
      · rw [nil]; simp [h.nil]
      · exact (k x a fun y m => g y (l m)).2.2 u b

theorem Triple.isDual {𝔚 𝔄 ℭ : Fib G I} (T : Triple 𝔚 𝔄 ℭ) (vw : 𝔚.Valid) (va : 𝔄.Valid) (vc : ℭ.Valid) (h : ℭ.IsDual Δ (D + 1) c) :
    𝔚.IsDual Δ D (𝔚.keep (del 𝔄 c)) := by
  have T' : Triple (𝔚.res Δ.subtype) (𝔄.res Δ.subtype) (ℭ.res Δ.subtype) := ⟨⟨(T.sub.act ·), T.sub.ok, T.sub.bd⟩, ⟨(T.quo.act ·), T.quo.ok, T.quo.bd⟩,
    T.inj, T.surj, T.zero, T.ker, T.acyclic.imp fun f k => ⟨by obtain ⟨k, -⟩ := k; induction k with | refl => rfl | tail _ n ih => exact ih.tail (n.res Δ), k.2⟩⟩
  have e : 𝔄.act = ℭ.act := funext₂ T.quo.act
  have p : 𝔄.IsPer Δ (D + 2) c := ⟨fun t k => by
    obtain ⟨l, o, b⟩ := h.supp t k
    exact ⟨l, T.surj t o, fun k => b (by simpa using T.quo.bd t (List.ne_nil_of_length_eq_add_one l) (T.surj t o) k)⟩, e ▸ h.inv, e ▸ h.fin⟩
  obtain ⟨w, mw, ew⟩ := exists_coeffFun_eq_of_isPeriodic vw (per_keep vw (funext₂ T.sub.act).symm (per_del va p))
  obtain ⟨z', hz, ez⟩ := exists_dual vc h
  obtain ⟨z, -, rfl⟩ := exists_coeffFun_eq_of_isPeriodic va p
  have va' := valid_res va Δ
  obtain rfl : mp _ _ triv triv id (.id ℤ) z = z' := coeffFun_injective hz.valid (by
    rw [cf_mp_id_eq_keep_cf va' hz.valid T'.quo, ez]; exact funext fun t => ite_eq_left_iff.2 fun k => by_contra fun e => k (h.supp t (Ne.symm e)).2)
  rw [← ew]
  refine (T'.dual (valid_res vw Δ) va' hz mw (coeffFun_injective va' ?_)).isDual vw
  rw [cf_mp_id_eq_keep_cf (valid_res vw Δ) va' T'.sub, ew, ← boundary_coeffFun va]; ext t
  by_cases k : del 𝔄 (cf z) t = 0
  · simp only [Fib.keep, k, ite_self]
  obtain ⟨l, o, b⟩ := (per_del va p).supp t k
  have n := List.ne_nil_of_length_eq_add_one l
  have o' := (T.ker t o (by_contra fun b' => k ((Fn.del_eq n b).trans (h.closed t n b')))).resolve_left b
  exact ((if_pos ⟨o, b⟩).trans (if_pos ⟨o', fun k => b (by simpa using T.sub.bd t n o' k)⟩)).symm

end ArtinAllFields.Ch.Cut
