import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.EquivariantFunctions
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch
variable {R G I M : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] {𝔉 : Fib G I} {Δ Δ' : Subgroup G} {D n : ℕ} {c c' c'' : List I → ℤ}
namespace Fn

def Per (𝔉 : Fib G I) (ρ : Representation R Δ M) (n : ℕ) (z : List I → M) : Prop :=
  Sup 𝔉 Δ n z ∧ ∀ (γ : Δ) t, z (t.map (𝔉.act γ)) = ρ γ (z t)

theorem isCh_res_top_iff_per {ρ : Representation R Δ M} {z} : IsCh (𝔉.res Δ.subtype) ρ ⊤ n z ↔ Per 𝔉 ρ n z :=
  ⟨fun h => ⟨sup_res.1 h.sup, h.eqv⟩, fun h => ⟨sup_res.2 h.1, fun _ => trivial, h.2⟩⟩

structure Dual (𝔉 : Fib G I) (D : ℕ) (c : List I → ℤ) (ρ : Representation ℤ Δ M) : Prop where
  lift : ∀ n, D ≤ n → ∀ z, Per 𝔉 ρ (n + 1) z → (∀ t, del 𝔉 z t = 0) →
    ∃ a w, (∀ γ, ρ γ a = a) ∧ (D < n → a = 0) ∧ Per 𝔉 ρ (n + 2) w ∧ ∀ t, z t = c t • a + del 𝔉 w t
  uniq : ∀ a w, (∀ γ, ρ γ a = a) → Per 𝔉 ρ (D + 2) w → (∀ t, c t • a = del 𝔉 w t) → a = 0

theorem per_smul (h : 𝔉.IsPer Δ n c) {ρ : Representation R Δ M} {a} (k : ∀ γ, ρ γ a = a) : Per 𝔉 ρ n fun t => c t • a :=
  ⟨h.toSup.smul a, fun γ t => by simp [h.inv γ γ.2, k]⟩

theorem per_mul (h : 𝔉.IsPer Δ n c) (u : ℤ) : 𝔉.IsPer Δ n fun t => u * c t :=
  (h.toSup.mono (by simp +contextual)).per fun γ k t => by rw [h.inv γ k]

theorem per_sub (h : 𝔉.IsPer Δ n c) (h' : 𝔉.IsPer Δ n c') : 𝔉.IsPer Δ n fun t => c t - c' t :=
  (h.toSup.sub h'.toSup).per fun γ k t => by rw [h.inv γ k, h'.inv γ k]

theorem per_zero : 𝔉.IsPer Δ n fun _ => 0 := Sup.zero.per (by simp)

variable (Δ M) in
def reg : Representation ℤ Δ (Δ → M) where
  toFun γ := LinearMap.funLeft ℤ M (· * γ)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

@[simp] theorem reg_apply (γ φ x) : reg M Δ γ φ x = φ (x * γ) := rfl

def Sim (𝔉 : Fib G I) (Δ : Subgroup G) (D : ℕ) (c c' : List I → ℤ) : Prop := ∃ w, Sup 𝔉 Δ (D + 2) w ∧ ∀ t, c t - c' t = del 𝔉 w t

theorem Sim.refl : Sim 𝔉 Δ D c c := ⟨_, .zero, by simp⟩

variable (v : 𝔉.Valid)
include v

theorem Sim.eucl : Sim 𝔉 Δ D c c'' → Sim 𝔉 Δ D c' c'' → Sim 𝔉 Δ D c c' := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ =>
  ⟨_, a.sub a', fun t => by rw [(a.lf v).del_sub (a'.lf v), ← b, ← b']; ring⟩

theorem Sim.trans (h : Sim 𝔉 Δ D c c') (h' : Sim 𝔉 Δ D c' c'') : Sim 𝔉 Δ D c c'' := h.eucl v (Sim.refl.eucl v h')

theorem Sim.index (h : Sim 𝔉 Δ D c c') (k : Δ'.relIndex Δ ≠ 0) : Sim 𝔉 Δ' D c c' := h.imp fun _ a => ⟨a.1.index v k, a.2⟩

theorem Sim.mul (h : Sim 𝔉 Δ D c c') (u : ℤ) : Sim 𝔉 Δ D (fun t => u * c t) fun t => u * c' t := let ⟨w, a, b⟩ := h
  ⟨fun t => u * w t, a.mono (by simp +contextual), fun t => by rw [(a.lf v).del_mul, ← b, mul_sub]⟩

theorem Per.homol (h : 𝔉.IsPer Δ (D + 1) c) {ρ : Representation ℤ Δ M} {a z} (k : ∀ γ, ρ γ a = a) (p : Per 𝔉 ρ (D + 1) z) :
    (∃ y, ch (𝔉.res Δ.subtype) ρ ⊤ z = 𝔉.cyc Δ ρ c a + d y) ↔ ∃ w, Per 𝔉 ρ (D + 2) w ∧ ∀ t, z t = c t • a + del 𝔉 w t :=
  ((isCh_res_top_iff_per.2 p).homol (valid_res v Δ) (by simp) (isCh_res_top_iff_per.2 (per_smul h k))).trans (exists_congr fun _ => and_congr isCh_res_top_iff_per .rfl)

theorem dual_of (h : 𝔉.IsDual Δ D c) (ρ : Representation ℤ Δ M) : Dual 𝔉 D c ρ := by
  have top z (p : Per 𝔉 ρ (D + 1) z) (cl : ∀ t, del 𝔉 z t = 0) :=
    h.top M ρ _ (isCh_res_top_iff_per.2 p).deg (((isCh_res_top_iff_per.2 p).closed (valid_res v Δ) (by simp)).2 cl)
  refine ⟨fun n l z p cl => ?_, fun a w k p e => ?_⟩
  · obtain rfl | l := l.eq_or_lt
    · obtain ⟨a, ⟨k, e⟩, -⟩ := top z p cl
      obtain ⟨w, e⟩ := (p.homol v h.1 k).1 e
      exact ⟨a, w, k, by simp, e⟩
    · obtain ⟨w, q, e⟩ := (exactAt_iff (valid_res v Δ) (by simp)).1 (h.exact M ρ n (by omega)) z (isCh_res_top_iff_per.2 p) cl
      exact ⟨0, w, by simp, by simp, isCh_res_top_iff_per.1 q, fun t => by rw [smul_zero, zero_add]; exact e t⟩
  · have q := per_smul h.1 k
    refine (top _ q fun t => by rw [(h.1.toSup.lf v).del_smul, del_eq_zero.2 h.closed, zero_smul]).unique
      ⟨k, (q.homol v h.1 k).2 ⟨_, isCh_res_top_iff_per.1 .zero, by simp⟩⟩ ⟨by simp, (q.homol v h.1 (by simp)).2 ⟨w, p, by simpa using e⟩⟩

theorem isDual_of (h : 𝔉.IsPer Δ (D + 1) c) (cl : ∀ t, del 𝔉 c t = 0)
    (k : ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ Δ M), Dual 𝔉 D c ρ) : 𝔉.IsDual Δ D c := by
  refine ⟨h, del_eq_zero.1 cl, fun M _ ρ n l => ?_, fun M _ ρ x m e => ?_⟩
  · lift n to ℕ using by omega
    refine (exactAt_iff (valid_res v Δ) (by simp)).2 fun z p e => ?_
    obtain ⟨a, w, -, o, q, e⟩ := (k M ρ).lift n (by omega) z (isCh_res_top_iff_per.1 p) e
    exact ⟨w, isCh_res_top_iff_per.2 q, fun t => by rw [e, o (by omega), smul_zero, zero_add]; rfl⟩
  · obtain ⟨z, p, rfl⟩ := exists_isEquivariantChain_chainOfFun_eq (valid_res v Δ) (by simp) m
    obtain ⟨a, w, i, -, q, e⟩ := (k M ρ).lift D le_rfl z (isCh_res_top_iff_per.1 p) ((p.closed (valid_res v Δ) (by simp)).1 e)
    refine ⟨a, ⟨i, ((isCh_res_top_iff_per.1 p).homol v h i).2 ⟨w, q, e⟩⟩, fun a' ⟨i', e'⟩ => ?_⟩
    obtain ⟨w', q', e'⟩ := ((isCh_res_top_iff_per.1 p).homol v h i').1 e'
    refine sub_eq_zero.1 ((k M ρ).uniq _ _ (by simp [i, i']) ⟨q.1.sub q'.1, by simp [q.2, q'.2]⟩ fun t => ?_)
    rw [(q.1.lf v).del_sub (q'.1.lf v), smul_sub, sub_eq_sub_iff_add_eq_add, ← e', e, add_comm]

theorem Sup.coind {z : List I → M} (h : Sup 𝔉 Δ n z) : Per 𝔉 (reg M Δ) n fun t x => z (t.map (𝔉.act x)) :=
  ⟨h.orb v fun _ => ne_iff.1, fun _ _ => funext fun _ => congrArg z (mv_mv v _ _ _)⟩

theorem dual_uniq (h : 𝔉.IsDual Δ D c) {a : M} {w} (p : Sup 𝔉 Δ (D + 2) w) (e : ∀ t, c t • a = del 𝔉 w t) : a = 0 := by
  refine congrFun ((dual_of v h (reg M Δ)).uniq (fun _ => a) _ (fun _ => rfl) (p.coind v) fun t => funext fun x => ?_) 1
  rw [((p.coind v).1.lf v).del_apply, del_mv v, ← e, h.inv _ x.2]; rfl

theorem dual_lift (h : 𝔉.IsDual Δ D c) (ρ : Representation R Δ M) (S : AddSubgroup M) (st : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) (l : D ≤ n) {z}
    (p : Per 𝔉 ρ (n + 1) z) (m : ∀ t, z t ∈ S) (cl : ∀ t, del 𝔉 z t = 0) :
    ∃ a w, a ∈ S ∧ (∀ t, w t ∈ S) ∧ (∀ γ, ρ γ a = a) ∧ (D < n → a = 0) ∧ Per 𝔉 ρ (n + 2) w ∧ ∀ t, z t = c t • a + del 𝔉 w t := by
  let σ : Representation ℤ Δ S := ⟨⟨fun γ => (AddMonoidHom.mk' (fun b : S => (⟨ρ γ b, st γ b b.2⟩ : S)) (by simp)).toIntLinearMap, by ext; simp⟩,
    fun _ _ => by ext; simp⟩
  have q : Per 𝔉 σ (n + 1) fun t => ⟨z t, m t⟩ := ⟨p.1.mono fun _ e => Subtype.ext e, fun γ t => Subtype.ext (p.2 γ t)⟩
  obtain ⟨a, w, i, o, r, e⟩ := (dual_of v h σ).lift n l _ q fun t => Subtype.ext (((q.1.lf v).del_map S.subtype t).symm.trans (cl t))
  refine ⟨a, fun t => S.subtype (w t), a.2, fun t => (w t).2, fun γ => congrArg Subtype.val (i γ), by simpa using o,
    ⟨r.1.mono (by simp), fun γ t => congrArg Subtype.val (r.2 γ t)⟩, fun t => ?_⟩
  rw [(r.1.lf v).del_map]; exact congrArg Subtype.val (e t)

theorem dual_int (h : 𝔉.IsDual Δ D c) (l : D ≤ n) (p : 𝔉.IsPer Δ (n + 1) c') (cl : ∀ t, del 𝔉 c' t = 0) :
    ∃ a w, (D < n → a = 0) ∧ 𝔉.IsPer Δ (n + 2) w ∧ ∀ t, c' t = c t * a + del 𝔉 w t := by
  obtain ⟨a, w, -, o, q, e⟩ := (dual_of v h (.trivial ℤ Δ ℤ)).lift n l c' ⟨p.toSup, fun γ => p.inv γ γ.2⟩ cl
  exact ⟨a, w, o, q.1.per fun γ k => q.2 ⟨γ, k⟩, e⟩

theorem dual_sim (h : 𝔉.IsDual Δ D c) (p : 𝔉.IsPer Δ (D + 1) c') (cl : ∀ t, del 𝔉 c' t = 0) (s : Sim 𝔉 Δ D c' c) : 𝔉.IsDual Δ D c' := by
  obtain ⟨u, y, -, q, k⟩ := dual_int v h le_rfl p cl
  obtain ⟨y', q', k'⟩ := s
  obtain rfl : u = 1 := sub_eq_zero.1 (dual_uniq v h (q'.sub q.toSup) fun t => by
    rw [(q'.lf v).del_sub (q.toSup.lf v), ← k', k, smul_eq_mul]; ring)
  refine isDual_of v p cl fun M _ ρ => ⟨fun n l z r e => ?_, fun a w _ r e => dual_uniq v h (r.1.sub (q.toSup.smul a)) fun t => ?_⟩
  · obtain ⟨a, w, i, o, r, e⟩ := (dual_of v h ρ).lift n l z r e
    obtain rfl | l := l.eq_or_lt
    · refine ⟨a, _, i, o, ⟨r.1.sub (q.toSup.smul a), fun γ t => by simp [r.2, q.inv γ γ.2, i]⟩, fun t => ?_⟩
      rw [(r.1.lf v).del_sub ((q.toSup.smul a).lf v), (q.toSup.lf v).del_smul, e, k]; module
    · exact ⟨a, w, i, o, r, by simpa [o l] using e⟩
  · rw [(r.1.lf v).del_sub ((q.toSup.smul a).lf v), (q.toSup.lf v).del_smul, ← e, k]; module

theorem dual_mul (h : 𝔉.IsDual Δ D c) (u : ℤˣ) : 𝔉.IsDual Δ D fun t => u * c t := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · simpa using h
  refine isDual_of v (per_mul h.1 _) (fun t => by rw [(h.1.toSup.lf v).del_mul, del_eq_zero.2 h.closed, mul_zero]) fun M _ ρ =>
    ⟨fun n l z r e => ?_, fun a w _ r e => neg_eq_zero.1 (dual_uniq v h r.1 (by simpa using e))⟩
  obtain ⟨a, w, e⟩ := (dual_of v h ρ).lift n l z r e
  exact ⟨-a, w, by simpa using e⟩

theorem per_mono (h : 𝔉.IsPer Δ n c) (le : Δ' ≤ Δ) (fin : Δ'.relIndex Δ ≠ 0) : 𝔉.IsPer Δ' n c := (h.toSup.index v fin).per fun γ k => h.inv γ (le k)

end Fn
open Fn

theorem Fib.IsDual.mono (v : 𝔉.Valid) (h : 𝔉.IsDual Δ D c) (le : Δ' ≤ Δ) (fin : Δ'.relIndex Δ ≠ 0) : 𝔉.IsDual Δ' D c := by
  refine isDual_of v (per_mono v h.1 le fin) (del_eq_zero.2 h.closed) fun M _ ρ => ⟨fun n l z p cl => ?_, fun a w _ p => dual_uniq v h (p.1.le le)⟩
  let S : AddSubgroup (Δ → M) := ⟨⟨⟨{φ | ∀ (γ : Δ') x, φ (⟨γ, le γ.2⟩ * x) = ρ γ (φ x)}, fun a b γ x => by simp [a γ x, b γ x]⟩, fun _ _ => by simp⟩,
    fun a γ x => by simp [a γ x]⟩
  have ev {φ} (m : φ ∈ S) (γ : Δ') : ρ γ (φ 1) = reg M Δ ⟨γ, le γ.2⟩ φ 1 := by simp [← m γ 1]
  obtain ⟨a, w, ma, mw, i, o, q, e⟩ := dual_lift v h (reg M Δ) S (fun δ φ m γ x => by simpa [mul_assoc] using m γ (x * δ)) l ((p.1.le le).coind v)
    (fun t γ x => (congrArg z (mv_mv v _ _ _)).symm.trans (p.2 γ _))
    fun t => funext fun x => by rw [(((p.1.le le).coind v).1.lf v).del_apply, del_mv v, cl]; rfl
  refine ⟨a 1, (w · 1), fun γ => by rw [ev ma, i], fun l => congrFun (o l) 1, ⟨(q.1.index v fin).mono fun _ e => congrFun e 1, fun γ t => ?_⟩, fun t => ?_⟩
  · rw [ev (mw t), ← q.2]
  · simpa [mv_one v, (q.1.lf v).del_apply] using congrFun (e t) 1

theorem Fib.IsDual.of_primitive (v : 𝔉.Valid) (h : 𝔉.IsDual Δ D c) (per : 𝔉.IsPer Δ (D + 1) c') (cl : ∀ t, t ≠ [] → ¬ 𝔉.bd t → bdry c' t = 0)
    (prim : ∀ (n : ℤ) w, 𝔉.IsPer Δ (D + 2) w → (∀ t, ¬ 𝔉.bd t → n ∣ c' t - bdry w t) → IsUnit n) : 𝔉.IsDual Δ D c' := by
  obtain ⟨u, w, -, q, e⟩ := dual_int v h le_rfl per (del_eq_zero.2 cl)
  obtain ⟨u, rfl⟩ := prim u w q fun t b => by simp [e, q.toSup.del_eq b]
  exact dual_sim v (dual_mul v h u) per (del_eq_zero.2 cl) ⟨w, q.toSup, fun t => by rw [e]; ring⟩

theorem Fn.dual_sign (v : 𝔉.Valid) (h : 𝔉.IsDual Δ D c) (h' : 𝔉.IsDual Δ' D c') (k : Δ.Commensurable Δ') :
    ∃ u : ℤˣ, Sim 𝔉 Δ D (fun t => u * c t) c' := by
  have a := h.mono (Δ' := Δ ⊓ Δ') v inf_le_left (by rw [Subgroup.inf_relIndex_left]; exact k.2.relIndex_ne_zero)
  have b := h'.mono (Δ' := Δ ⊓ Δ') v inf_le_right (by rw [Subgroup.inf_relIndex_right]; exact k.1.relIndex_ne_zero)
  obtain ⟨u, w, -, q, e⟩ := dual_int v a le_rfl b.1 (del_eq_zero.2 b.closed)
  have z : (u : ZMod u.natAbs) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simp)
  have := dual_uniq (a := 1) v b (q.toSup.smul (1 : ZMod u.natAbs)) fun t => by rw [(q.toSup.lf v).del_smul, e]; simp [z]
  obtain ⟨u, rfl⟩ := Int.isUnit_iff_natAbs_eq.2 (ZMod.one_eq_zero_iff.1 this)
  exact ⟨u, Sim.refl.eucl v ⟨w, q.toSup.le inf_le_left, fun t => by rw [e]; ring⟩⟩

end ArtinAllFields.Ch
