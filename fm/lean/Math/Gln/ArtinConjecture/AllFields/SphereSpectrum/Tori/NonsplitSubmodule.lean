import Gln.ArtinConjecture.AllFields.SphereSpectrum.Tori.DeepPrimes
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.CyclicStep
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Congruence
noncomputable section
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.DeepPrimeTori
open ArtinSoluble Fld Function Multiplicative StageFunctoriality BaseChange₃
variable {p k n N : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' F'' : Fld E} (S : F.Lev) (ψ : F.G → ℤ_[p]) {ψ' : F'.G → ℤ_[p]} {ψ'' : F''.G → ℤ_[p]}
  {w w₀ : Place p} {v : F.Prime}

def inert : Finset F.Prime := {v ∈ S.primes | v.place.IsDeep F.G ∧ ¬ Van ψ v.place}
def off : Set (Place p) := {w | F.prime w ∉ inert S ψ}
def orb (v : F.Prime) : Set (Place p) := {w | F.prime w = v}

theorem stable_off (h : F' ≤ F) : IsStable F'.G (off S ψ) := fun g k w m => by rwa [off, Set.mem_setOf, F.prime_smul (h k)]
theorem stable_orb (h : F' ≤ F) : IsStable F'.G (orb v) := fun _ k _ m => (F.prime_smul (h k)).trans m

structure Ctx where
  θ : S.H →ₜ* Multiplicative ℤ_[p]
  add : ∀ a b, ψ (a * b) = ψ a + ψ b
  val : ∀ w ∈ S, ∀ g : F.G, ↑g ∈ w.D → θ (S.loc w g) = ofAdd (ψ g)
  onto : ∀ w ∈ S, ¬ Van ψ w → ∀ a, ∃ g : F.G, ↑g ∈ w.D ∧ ψ g = a
  deep : ∀ w ∈ S, ¬ Van ψ w → w.IsMoving → w.IsDeep F.G

variable {S ψ}

theorem nonempty_ctx_of_mem_homs (hom : ψ ∈ S.homs ℤ_[p]) (loc : ∀ w ∈ S, Van ψ w ∨ ¬ Van (bar ψ) w ∧ (w ∈ pPlaces p ∨ w.IsDeep F.G)) : Nonempty (Ctx S ψ) := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 hom
  refine ⟨⟨f.comp S.art.toMonoidHom, IsFiniteZpModule.continuous _⟩, hom.1, fun w m g d => (congrArg f (S.artin_loc m g d)).trans (e g).symm, fun w m v => ?_,
    fun w m v h => ((loc w m).resolve_left v).2.resolve_left h.not_mem_pPlaces⟩
  obtain ⟨g, d, u⟩ := not_forall₂.1 ((loc w m).resolve_left v).1
  exact exists_val (N := w.D.subgroupOf F.G) (w.isClosed_D.preimage continuous_subtype_val).isCompact ⟨.mk' ψ hom.1, (S.mem_homs_padic.1 hom).2.1⟩ d
    (by_contra fun n => u (PadicInt.ker_toZMod.ge n))

theorem zero_iff (l : IsLayer ψ k ψ') {g} : ψ (Fld.res l.le g) = 0 ↔ ψ' g = 0 := by simp [← l.eq, hp.out.ne_zero]

namespace Ctx
variable (C : Ctx S ψ)
include C

theorem mem_inert : F.prime w ∈ inert S ψ ↔ w ∈ S ∧ w.IsDeep F.G ∧ ¬ Van ψ w := by
  have k {u w : Place p} (e : F.prime u = F.prime w) (h : w.IsDeep F.G ∧ ¬ Van ψ w) : u.IsDeep F.G ∧ ¬ Van ψ u := by
    obtain ⟨g, m, rfl⟩ := F.prime_eq_iff.1 e
    lift g to F.G using m
    refine ⟨h.1.smul g.2, fun v => h.2 fun a d => ?_⟩
    have := C.add (g * a * g⁻¹) g
    rwa [v (g * a * g⁻¹) (Place.conj_mem_D_smul.2 d), inv_mul_cancel_right, C.add, zero_add, add_eq_left] at this
  exact Finset.mem_filter.trans (and_congr S.prime_mem_primes ⟨k (F.prime_place _).symm, k (F.prime_place _)⟩)

def co (h : F' ≤ F) (v : F.Prime) : (S.above h).H →ₜ* Multiplicative ℤ_[p] := C.θ.comp (((S.above h).mapH S h).comp (prt _ (orb v)))

theorem co_apply (h : F' ≤ F) (x) : C.co h v x = C.θ ((S.above h).mapH S h (prt _ (orb v) x)) := rfl

theorem co_loc (h : F' ≤ F) (m : w ∈ S) {g : F'.G} (d : ↑g ∈ w.D) : C.co h v ((S.above h).loc w g) = if F.prime w = v then ofAdd (ψ (Fld.res h g)) else 1 := by
  rw [co_apply, prt_loc_eq_ite _ (stable_orb h), apply_ite ((S.above h).mapH S h), apply_ite C.θ, (S.above h).levelNormHom_loc S h m g.2]
  exact if_congr .rfl (C.val w m (Fld.res h g) d) (by simp)

theorem single (l : IsLayer ψ k ψ') (m : F.prime w ∈ inert S ψ) (x) :
    ∃ g : F'.G, prt _ (orb (F.prime w)) x = (S.above l.le).loc w g ∧ C.co l.le (F.prime w) x = ofAdd (ψ (Fld.res l.le g)) := by
  rw [C.mem_inert] at m
  suffices prt _ (orb (F.prime w)) x ∈ ((S.above l.le).locHom w).toMonoidHom.range by
    obtain ⟨⟨g, d, k⟩, (e : (S.above l.le).loc w g = _)⟩ := this
    exact ⟨⟨g, k⟩, e.symm, by rw [co_apply, ← e, (S.above l.le).levelNormHom_loc S l.le m.1 k]; exact C.val w m.1 ⟨g, l.le k⟩ d⟩
  refine loc_ind _ (by rw [map_one]; exact one_mem _) (fun _ _ => by rw [map_mul]; exact mul_mem) (fun u _ a d k => ?_) x
  rw [prt_loc_eq_ite _ (stable_orb l.le)]; split_ifs with e; swap
  · exact one_mem _
  obtain ⟨g, h, rfl⟩ : ∃ g ∈ F'.G, g • w = u := by
    obtain ⟨g, h, rfl⟩ := F.prime_eq_iff.1 e
    obtain ⟨b, d, e⟩ := C.onto w m.1 m.2.2 (-ψ ⟨g, h⟩)
    exact ⟨g * b, (l.mem_iff (⟨g, h⟩ * b)).2 (by simp [C.add, e]), by rw [mul_smul, show b.1 • w = w from d]⟩
  obtain ⟨a, rfl⟩ := (MulAut.conj g).surjective a
  exact ⟨⟨a, Place.conj_mem_D_smul.1 d, (Place.Aux.conj_iff h a).1 k⟩, ((S.above l.le).loc_smul h).symm⟩

def Lam (h : F' ≤ F) (w₀ : Place p) (N : ℕ) : Subgroup ((S.above h).Tor (N + 1)) where
  carrier := {t | ∀ i, prt _ (off S ψ) (t i) = 1 ∧ ∀ v ∈ inert S ψ, ¬ (i = 0 ∧ F.prime w₀ = v) → C.co h v (t i) = 1}
  one_mem' := by simp
  mul_mem' a b i := ⟨by simp [(a i).1, (b i).1], fun v m n => by simp [(a i).2 v m n, (b i).2 v m n]⟩
  inv_mem' := by simp

theorem mem_Lam {h : F' ≤ F} {t} : t ∈ C.Lam h w₀ N ↔ ∀ i, prt _ (off S ψ) (t i) = 1 ∧ ∀ v ∈ inert S ψ, ¬ (i = 0 ∧ F.prime w₀ = v) → C.co h v (t i) = 1 := .rfl

theorem closed (h : F' ≤ F) : IsClosed (C.Lam h w₀ N : Set ((S.above h).Tor (N + 1))) := by
  show IsClosed {t | t ∈ C.Lam h w₀ N}
  simp only [mem_Lam, Set.setOf_forall, Set.setOf_and]
  exact isClosed_iInter fun i => (isClosed_eq ((map_continuous _).comp (continuous_apply i)) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ((map_continuous _).comp (continuous_apply i)) continuous_const)

theorem single_mem {h : F' ≤ F} {i x} (a : prt _ (off S ψ) x = 1) (b : ∀ v ∈ inert S ψ, ¬ (i = 0 ∧ F.prime w₀ = v) → C.co h v x = 1) :
    Pi.mulSingle i x ∈ C.Lam h w₀ N := fun j => by
  obtain rfl | n := eq_or_ne j i
  · rw [Pi.mulSingle_eq_same]; exact ⟨a, b⟩
  · simp [n]

theorem closure_lam (l : IsLayer ψ k ψ') : (Subgroup.closure (lam (S.above l.le) ψ' w₀ N)).topologicalClosure = C.Lam l.le w₀ N := by
  refine (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (C.closed _)).antisymm fun t h => Subgroup.le_topologicalClosure _ ?_
  · rintro _ ⟨i, w, g, rfl, deep, v, c⟩
    by_cases m : w ∈ S; swap
    · rw [(S.above l.le).loc_of_not_mem m, map_one]; exact one_mem _
    by_cases d : ↑g ∈ w.D; swap
    · rw [(S.above l.le).loc_of_not_mem_D fun h => d h.1, map_one]; exact one_mem _
    have v : ¬ Van ψ w := fun h => v fun g d => (zero_iff l).1 (h _ d)
    refine C.single_mem ((prt_loc_eq_ite _ (stable_off S ψ l.le) ..).trans (if_neg (not_not.2 (C.mem_inert.2 ⟨m, C.deep w m v deep.1, v⟩)))) fun u _ n => ?_
    rw [C.co_loc _ m d, ite_eq_right_iff]
    exact fun e => (zero_iff l).2 (c.resolve_right fun c => n ⟨c.1, c.2 ▸ e⟩)
  refine Subgroup.pi_mem_of_mulSingle_mem t fun i => show (S.above l.le).emb i (t i) ∈ _ from ?_
  have : ∏ v ∈ inert S ψ, prt _ (orb v) (t i) = t i := (S.above l.le).ext_proj fun u => by
    simpa [proj_prt_eq_ite, orb, off, eq_comm (a := (1 : u.1.H))] using congrArg ((S.above l.le).proj u) (h i).1
  rw [← this, map_prod]
  refine prod_mem fun v m => Subgroup.subset_closure ?_
  obtain ⟨w, rfl, z⟩ : ∃ w, F.prime w = v ∧ (F.prime w₀ = v → w = w₀) :=
    (em (F.prime w₀ = v)).elim (⟨w₀, ·, fun _ => rfl⟩) fun n => ⟨v.place, F.prime_place v, n.elim⟩
  obtain ⟨g, a, b⟩ := C.single l m (t i)
  have ⟨s, d, v⟩ := C.mem_inert.1 m
  refine ⟨i, w, g, by rw [a], d.mono l.le, fun n => ?_, or_iff_not_imp_right.2 fun n => (zero_iff l).1 (b.symm.trans ((h i).2 _ m (mt (.imp_right z) n)))⟩
  obtain ⟨g, d, e⟩ := C.onto w s v (p ^ k)
  simpa [hp.out.ne_zero] using e.symm.trans ((zero_iff l).2 (n ⟨g, (l.mem_iff g).2 e.symm.dvd⟩ d))

theorem ok (h : F' ≤ F) (l : IsLayer ψ n ψ'') : ∀ w ∈ S.above h, w ∈ off S ψ → w.IsFixed ∨ w.D ⊓ F'.G ≤ F''.G := fun w m o =>
  or_iff_not_imp_left.2 fun f g d => (l.mem_iff ⟨g, h d.2⟩).2 <| by
    have v : Van ψ w := by_contra fun v => o (C.mem_inert.2 ⟨m, C.deep w m v f, v⟩)
    rw [v _ d.1]; exact dvd_zero _

theorem stable {γ d} (c : IsCyc F.G F'.G γ d) (h : F' ≤ F) {t} (m : t ∈ C.Lam h w₀ N) : (fun i => c.act _ (t i)) ∈ C.Lam h w₀ N := fun i =>
  ⟨by rw [← c.act_prt_comm (stable_off S ψ le_rfl), (m i).1, map_one], fun v a b => by
    rw [co_apply, ← c.act_prt_comm (stable_orb le_rfl), c.norm_act (S := S) (S' := S.above h) rfl]; exact (m i).2 v a b⟩

theorem exists_exponent_torsion_trivial_at_p (h : F' ≤ F) : ∃ c : ℕ, ∀ t y : (S.above h).Tor (N + 1), t ^ p = 1 → y ^ p ^ c / t ∈ C.Lam h w₀ N → ∀ i, prt _ (pPlaces p) (t i) = 1 := by
  refine (IsFiniteZpModule.exists_pow_mem (G := CommGroup.torsion (S.above h).H) ⟨⊥, isOpen_discrete _⟩).imp fun c k t y a m i => ?_
  have e := congrArg (prt _ (pPlaces p)) (m i).1
  rw [part_part_eq_part_inter, Set.inter_eq_left.2 (show _ ⊆ off S ψ from fun w a b => (C.mem_inert.1 b).2.1.1.not_mem_pPlaces a), map_one, Pi.div_apply, map_div, div_eq_one, Pi.pow_apply, map_pow] at e
  exact e.symm.trans (congrArg Subtype.val (Subgroup.mem_bot.1 (k ⟨prt _ (pPlaces p) (y i), isOfFinOrder_iff_pow_eq_one.2
    ⟨p ^ c * p, NeZero.pos _, by rw [pow_mul, e, ← map_pow, show t i ^ p = 1 from congrFun a i, map_one]⟩⟩)))

section
variable {γ : 𝔾 p} (l' : IsLayer ψ k ψ') (l : IsLayer ψ n ψ'') (c : IsCyc F'.G F''.G γ (p ^ (n - k)))
include c

theorem co_inc (x) : C.co l.le v (inc _ _ x) = C.co l'.le v x ^ p ^ (n - k) := by
  have e : (S.above l.le).set = (S.above l'.le).set := rfl
  rw [co_apply, ← limH_prt_comm c.le e (stable_orb l'.le), ← StageFunctoriality.norm_norm l'.le c.le e, c.norm_inc e, map_pow, map_pow, co_apply]

theorem inc_mem {t : (S.above l'.le).Tor (N + 1)} : (fun i => inc _ _ (t i)) ∈ C.Lam l.le w₀ N ↔ t ∈ C.Lam l'.le w₀ N :=
  have e : (S.above l.le).set = (S.above l'.le).set := rfl
  forall_congr' fun i => and_congr ⟨c.inj e (stable_off S ψ l'.le) (C.ok _ l), fun h => by rw [← limH_prt_comm c.le e (stable_off S ψ l'.le), h, map_one]⟩
    (forall₃_congr fun v _ _ => by rw [C.co_inc l' l c, pow_eq_one_iff_left (NeZero.ne _)])

theorem range (le : k ≤ n) {t : (S.above l.le).Tor (N + 1)} (m : (fun i => c.act _ (t i)) / t ∈ C.Lam l.le w₀ N) :
    ∃ y : (S.above l'.le).Tor (N + 1), (fun i => inc _ (S.above l.le) (y i)) / t ∈ C.Lam l.le w₀ N := by
  have e : (S.above l.le).set = (S.above l'.le).set := rfl
  have st := stable_off S ψ l'.le
  suffices ∀ i, ∃ y, prt _ (off S ψ) (inc (S.above l'.le) _ y) = prt _ (off S ψ) (t i) ∧ ∀ v ∈ inert S ψ, C.co l.le v (inc _ _ y) = C.co l.le v (t i) by
    choose y a b using this
    exact ⟨y, fun i => ⟨by simp [a], fun v m _ => by simp [b i v m]⟩⟩
  intro i
  obtain ⟨y, a⟩ := c.inv e st (C.ok _ l) (x := t i) (by simpa [div_eq_one] using (m i).1)
  have (v) (m : v ∈ inert S ψ) : ∃ z, prt (S.above l.le) (off S ψ) (inc (S.above l'.le) _ z) = 1 ∧ ∀ u, C.co l.le u (inc _ _ z) = if v = u then C.co l.le v (t i) else 1 := by
    obtain ⟨w, rfl⟩ : ∃ w, F.prime w = v := ⟨_, F.prime_place v⟩
    obtain ⟨g, -, b⟩ := C.single l m (t i)
    have ⟨s, _, v⟩ := C.mem_inert.1 m
    obtain ⟨z, d, q⟩ : ∃ z : F'.G, ↑z ∈ w.D ∧ ψ (Fld.res l'.le z) = p ^ k * ψ'' g :=
      let ⟨z, d, q⟩ := C.onto w s v (p ^ k * ψ'' g); ⟨⟨z, (l'.mem_iff z).2 ⟨_, q⟩⟩, d, q⟩
    refine ⟨(S.above l'.le).loc w z, by rw [← limH_prt_comm c.le e st, prt_loc_eq_ite _ st, if_neg (show w ∉ off S ψ from not_not.2 m), map_one], fun u => ?_⟩
    rw [C.co_inc l' l c, C.co_loc _ s d, ite_pow, one_pow, q, b, ← l.eq, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, pow_sub_mul_pow _ le]
  choose! z b d using this
  refine ⟨y * ∏ v ∈ inert S ψ, z v, by simp +contextual [a, b, part_part_eq_part_inter], fun v m => ?_⟩
  have : prt _ (orb v) (prt _ (off S ψ) (t i)) = 1 := (S.above l.le).ext_proj fun u => by simp +contextual [proj_prt_eq_ite, orb, off, m]
  rw [map_mul, map_mul, a, co_apply, this]; simp +contextual [d, m]
end

theorem basis_one : ∃ (b : inert S ψ × Bool → S.H) (χ : inert S ψ × Bool → S.H →ₜ* Multiplicative ℤ_[p]), (∀ (v : inert S ψ) (x : S.H), C.co le_rfl v x = χ (v, true) x) ∧
    (∀ i j, χ i (b j) = if j = i then ofAdd 1 else 1) ∧ (∀ j, prt S (off S ψ) (b j) = 1) ∧ ∀ x, prt S (off S ψ) x = 1 → (∀ i, χ i x = 1) → x = 1 := by
  have sub (v : inert S ψ) : v.1 ∈ S.primes := (Finset.mem_filter.1 v.2).1
  let pr (v : inert S ψ) : S.H →ₜ* v.1.H := S.proj ⟨v, sub v⟩
  have p₁ (v : inert S ψ) (x) : pr v (S.incl v x) = x := S.proj_incl ⟨v, sub v⟩ x
  have p₂ {u v : inert S ψ} (n : u ≠ v) (x) : pr v (S.incl u x) = 1 := S.proj_incl_of_ne (u := ⟨v, sub v⟩) (v := u.1) (fun e => n (Subtype.ext e.symm)) x
  have co (v : inert S ψ) (x : S.H) : C.co le_rfl v x = C.θ.comp (S.incl v) (pr v x) := congrArg C.θ <|
    show S.mapH S le_rfl (prt S (orb v.1) x) = S.incl v (pr v x) from S.ext_proj fun ⟨u, h⟩ => by
      rw [S.levelNormHom_self]; refine (proj_prt_eq_ite S _ x).trans ?_
      obtain rfl | n := eq_or_ne u v
      exacts [(if_pos (F.prime_place _)).trans (p₁ v _).symm, (if_neg ((F.prime_place u).trans_ne n)).trans (S.proj_incl_of_ne (u := ⟨u, h⟩) n _).symm]
  choose b χ top dual inj using fun v : inert S ψ => deep_basis (Finset.mem_filter.1 v.2).2.1 (C.θ.comp (S.incl v)) <|
    have ⟨s, _, n⟩ := Finset.mem_filter.1 v.2
    let ⟨g, d, e⟩ := C.onto _ (S.mem_primes.1 s) n 1; ⟨_, (congrArg C.θ (S.loc_place (a := g.1) v.1)).symm.trans ((C.val _ (S.mem_primes.1 s) g d).trans e)⟩
  simp only [← top] at co
  refine ⟨fun j => S.incl j.1 (b j.1 j.2), fun j => (χ j.1 j.2).comp (pr j.1), co, ?_, fun j => S.ext_proj fun v => ?_, fun x h z => S.ext_proj fun v => ?_⟩
  · rintro ⟨v, x⟩ ⟨w, y⟩
    obtain rfl | n := eq_or_ne w v
    exacts [by simp [p₁, dual], by simp [p₂ n, n]]
  · rw [proj_prt_eq_ite, map_one, ite_eq_right_iff]
    exact fun o => S.proj_incl_of_ne (fun e => o (by rw [F.prime_place, e]; exact j.1.2)) _
  rw [map_one]
  by_cases a : v.1 ∈ inert S ψ
  · exact inj ⟨v, a⟩ (pr ⟨v, a⟩ x) fun i => z (⟨v, a⟩, i)
  · simpa [proj_prt_eq_ite, off, a] using congrArg (S.proj v) h

theorem basis (m : F.prime w₀ ∈ inert S ψ) : ∃ (u : Option (Fin (N + 1) × inert S ψ) → S.Tor (N + 1)) (χ : _ → S.Tor (N + 1) →ₜ* Multiplicative ℤ_[p]),
    (∀ i, χ i (u i) = ofAdd 1 ∧ ∀ j ≠ i, χ i (u j) = 1) ∧ (Subgroup.closure (Set.range u)).topologicalClosure = C.Lam le_rfl w₀ N := by
  obtain ⟨b, χ, co, dual, supp, inj⟩ := C.basis_one
  let e : Option (Fin (N + 1) × inert S ψ) → Fin (N + 1) × inert S ψ × Bool := fun j => j.elim (0, ⟨_, m⟩, true) fun j => (j.1, j.2, false)
  have ie : Injective e := by rintro (_ | _) (_ | _) <;> simp [e, Prod.ext_iff]
  let u (j : Fin (N + 1) × inert S ψ × Bool) : S.Tor (N + 1) := Pi.mulSingle j.1 (b j.2)
  obtain ⟨X, hX⟩ : ∃ X : Fin (N + 1) × inert S ψ × Bool → S.Tor (N + 1) →ₜ* Multiplicative ℤ_[p], ∀ j t, X j t = χ j.2 (t j.1) :=
    ⟨fun j => (χ j.2).comp ⟨Pi.evalMonoidHom (fun _ => S.H) j.1, continuous_apply j.1⟩, fun _ _ => rfl⟩
  have d (i j) : X i (u j) = if j = i then ofAdd 1 else 1 := by
    by_cases n : j.1 = i.1 <;> simp [hX, u, n, dual, Prod.ext_iff]
  have d (i) : X (e i) (u (e i)) = ofAdd 1 ∧ ∀ j ≠ i, X (e i) (u (e j)) = 1 := ⟨(d ..).trans (if_pos rfl), fun j n => (d ..).trans (if_neg (ie.ne n))⟩
  refine ⟨fun j => u (e j), fun j => X (e j), d, closure_dual (G := (S.above le_rfl).Tor (N + 1)) (M := C.Lam le_rfl w₀ N) (u := fun j => u (e j)) (C.closed le_rfl) (fun j => X (e j)) d
    (fun j => C.single_mem (h := le_rfl) (i := (e j).1) (x := b (e j).2) (supp _) fun v a n => ?_) fun t h z => funext fun i => inj (t i) (h i).1 ?_⟩
  · refine (co ⟨v, a⟩ _).trans ((dual ..).trans (if_neg (mt ?_ n)))
    cases j <;> simp [e]
  have z (j) := (hX (e j) t).symm.trans (z j)
  rintro ⟨v, _ | _⟩
  · exact z (some (i, v))
  refine (co v (t i)).symm.trans ((em _).elim ?_ ((h i).2 _ v.2))
  rintro ⟨rfl, q⟩; rw [← q]; exact (co ⟨_, m⟩ _).trans (z none)

end ArtinAllFields.SphereSpectrum.DeepPrimeTori.Ctx
