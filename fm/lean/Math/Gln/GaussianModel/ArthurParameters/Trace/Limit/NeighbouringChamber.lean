import Gln.GaussianModel.ArthurParameters.Trace.Limit.Perturbation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Cartan Chevalley Word Function IsLocalRing RamanujanBound Variety
open scoped MatrixGroups LaurentSeries
variable {ι n k K R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CommRing R]
  [Algebra k R] [CommRing S] [Algebra k S] {C : Cartan ι} {G : Chevalley C n} {u v w w' : List C.Node} {ξ : (ι → ℤ) × ℤ →+ ℤ} {V : ValuationSubring K}

theorem exists_append (a b : Gal R) {t} (h : Same G (G.last u a) t) : ∃ m : Gal R, (∀ j < u.length, m j = a j) ∧
    ∀ j ≤ v.length, Same G (G.last u a * G.chamber v (fun i => m (u.length + i)) j) (t * G.chamber v b j) := by
  obtain ⟨m, p⟩ := G.exists_gallery (w := v) (fun j => (G.last u a)⁻¹ * t * G.chamber v b j) (by simpa [Same] using h)
    fun j l => ⟨(b j).map PowerSeries.C, 1, one_mem _, by simp [G.chamber_succ _ _ l, loopSL, mul_assoc]⟩
  exact ⟨fun j => if j < u.length then a j else m (j - u.length), by simp +contextual, fun j l => by simpa [Same, mul_assoc] using p j l⟩

theorem chamber_left {a m : Gal R} (h : ∀ j < u.length, m j = a j) {j} (l : j ≤ u.length) : G.chamber (u ++ v) m j = G.chamber u a j :=
  (G.chamber_append_left _ _ _ l).trans (G.chamber_congr fun i p => ⟨rfl, h i (by omega)⟩)

theorem exists_extend (v) (a b : Gal R) {t} (h : Same G (G.last u a) t) : ∃ m : Gal R, (∀ j ≤ u.length, G.chamber (u ++ v) m j = G.chamber u a j) ∧
    ∀ j ≤ v.length, Same G (G.chamber (u ++ v) m (u.length + j)) (t * G.chamber v b j) :=
  (exists_append (v := v) a b h).imp fun m ⟨p, q⟩ => ⟨fun _ => chamber_left p, fun j l => by
    rw [chamber_append, show G.last u m = G.last u a from G.chamber_congr fun i l => ⟨rfl, p i l⟩]; exact q j l⟩

theorem exists_flows [Algebra k V] [IsScalarTower k V K] {B : Variety k} [B.Projective] (A : Word.Action ℤ B) (v : B.Coords K) {τ : K} (ne : τ ≠ 0) :
    ∃ (y : B.A →ₐ[k] V) (c : _), B.irr.map y = ⊤ ∧ Flows A τ c v.eval (y ·) := by
  let χ : AddChar (B.G × ℤ) K := ⟨fun d => (τ ^ d.2)⁻¹, by simp, fun _ _ => by simp [zpow_add₀ ne, mul_comm]⟩
  let e : B.A →ₐ[k] K := Variety.scale (X := A.stack) v.eval χ
  have h {d u} (m : u ∈ A.part d) : v.eval u = τ ^ d.2 * e u :=
    ((eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ ne)).1 (Variety.scale_apply (X := A.stack) v.eval χ m)).symm
  obtain ⟨y, c, top, eq⟩ := exists_model ⟨e, fun le => v.relevant <|
    A.stack.le_of_forms (I := A.stack.irr) fun s m => (h s.mem).trans (mul_eq_zero_of_right _ (le m))⟩ V
  exact ⟨y, c⁻¹, top, fun g n u m => by simp [h m, eq ⟨g, u, A.part_le _ m⟩, c.map_neg_eq_inv, (c.val_isUnit g).ne_zero]⟩

theorem Flows.same {τ : Kˣ} {c} {m y : Gal K} (h : Flows ((G.model w k).action ξ) τ.1 c ((G.model w k).coords m).eval ((G.model w k).coords y).eval) {j}
    (l : j ≤ w.length) : Same G (turn G ξ τ (G.chamber w y j)) (G.chamber w m j) := by
  refine (same_flow G ξ w τ y j).trans (same_of_scale (k := k) c (fun g f mem => ?_) j l)
  refine mem_of_mem_weightFiltration (LinearMap.eqLocus ((G.model w k).coords m).eval.toLinearMap (c g • ((G.model w k).coords (flow ξ w τ y)).eval.toLinearMap))
    (exists_weight_bound₂ (T := (G.model w k).action ξ) mem).choose_spec fun i _ f p => (h g i f p).trans ?_
  let χ : AddChar ((Fin w.length → ℤ) × ℤ) K := ⟨fun d => (τ ^ d.2).1, by simp, by simp [zpow_add]⟩
  rw [mul_left_comm, ← Units.val_zpow_eq_zpow_val]; refine congrArg _ ((p K χ y).symm.trans (congrArg (value · f.1) (funext fun j => ?_)))
  exact (congrFun (scale_comp _ _ χ y) j).symm

theorem le_of_lang (c : G.Contracts ξ) {σ : V →+* V} (sq : ∀ x, x ^ 2 ∣ σ x) {h p : GL n V⸨X⸩} (e : along σ h * p = h) (mh : h ∈ G.NegativeUnipotentIwahori V) (mp : p ∈ G.NegativeUnipotentIwahori V)
    (one : along (residue V) h = 1) {f : ℕ → V} (mul : ∀ i > 0, ∀ j > 0, f (i + j) ∣ f i * f j)
    (d : ∀ a b j, f (ξ (G.wt a - G.wt b, j)).toNat ∣ ((p.1 - 1) a b).coeff j) (a b j) : f (ξ (G.wt a - G.wt b, j)).toNat ∣ ((h.1 - 1) a b).coeff j := by
  have pos {g : GL n V⸨X⸩} (m : g ∈ G.NegativeUnipotentIwahori V) {a b j} (ne : ((g.1 - 1) a b).coeff j ≠ 0) : 0 < ξ (G.wt a - G.wt b, j) := not_le.1 fun l => ne (m.2 a b j (c.entry.2 l))
  have frob (a b j) : (((along σ h).1 - 1) a b).coeff j = σ (((h.1 - 1) a b).coeff j) := by simp [coeff_one]
  induction i : (ξ (G.wt a - G.wt b, j)).toNat using Nat.strong_induction_on generalizing a b j with | _ N ih
  subst i
  obtain ⟨r, hr⟩ := sq (((h.1 - 1) a b).coeff j)
  have unit : IsUnit (1 - ((h.1 - 1) a b).coeff j * r) := (residue_ne_zero_iff_isUnit _).1 (by
    simp [show residue V _ = _ from congr(($one a b).coeff j), coeff_one])
  have eq : h.1 - 1 = (along σ h).1 - 1 + (p.1 - 1) + ((along σ h).1 - 1) * (p.1 - 1) := by nth_rw 1 [← e]; rw [Units.val_mul]; noncomm_ring
  have eq := congr(($eq a b).coeff j)
  rw [Matrix.add_apply, Matrix.add_apply, HahnSeries.coeff_add, HahnSeries.coeff_add, frob, hr, Matrix.mul_apply, HahnSeries.coeff_sum] at eq
  refine unit.dvd_mul_right.1 (((d a b j).add (Finset.dvd_sum (s := .univ) (f := fun x => (((along σ h).1 - 1) a x * (p.1 - 1) x b).coeff j) fun x _ => ?_)).trans
    (dvd_of_eq (by linear_combination -eq)))
  rw [HahnSeries.coeff_mul]
  refine Finset.dvd_sum fun ⟨i, l⟩ m => ?_
  obtain ⟨s, t, rfl⟩ : (((along σ h).1 - 1) a x).coeff i ≠ 0 ∧ ((p.1 - 1) x b).coeff l ≠ 0 ∧ i + l = j := by simpa using m
  have s := pos mh (ne_zero_of_map (frob a x i ▸ s)); have t := pos mp t
  have add : ξ (G.wt a - G.wt b, i + l) = ξ (G.wt a - G.wt x, i) + ξ (G.wt x - G.wt b, l) := by simp [← map_add]
  rw [frob, add, Int.toNat_add s.le t.le]
  exact (mul _ (by omega) _ (by omega)).trans (mul_dvd_mul ((ih _ (by omega) a x i rfl).trans ((dvd_pow_self _ two_ne_zero).trans (sq _))) (d x b l))

theorem exists_minus {g : GL n K⸨X⸩} (m : g ∈ G.NegativeUnipotentIwahori K) (h : ∀ a b j, (g a b).coeff j ∈ V) : ∃ p ∈ G.NegativeUnipotentIwahori V, along V.subtype p = g := by
  let A : Matrix n n V⸨X⸩ := .of fun a b => ⟨fun j => ⟨_, h a b j⟩, (g a b).isPWO_support.mono fun _ ne z => ne (Subtype.ext z)⟩
  have det : A.det = 1 := by
    ext j; exact congr(($(((Loop.map V.subtype).map_det A).trans ((G.det_eq_one m.1).trans (map_one (Loop.map V.subtype)).symm))).coeff j)
  have : along V.subtype (A.nonsingInvUnit (det ▸ isUnit_one)) = g := Units.ext rfl
  exact ⟨_, minus_of_along V.subtype_injective (this ▸ m), this⟩

variable (G k w w') in
structure Pair where
  (D E : List C.Node)
  rev : E = D.reverse
  word : w = D ++ E
  word' : w' = E ++ D
  F : G.ConeData w k
  F' : G.ConeData w' k
  len : F.len = D.length
  len' : F'.len = D.length
  lt : 1 < F.q * F'.q
  g : GL n k⸨X⸩
  fixed : along F.frob g = g
  fixed' : along F'.frob g = g
  r : Gal k
  reach : Same G (G.last D r) g

theorem along_frob (F : Twist k) (f : R →+* S) (g : GL n R⸨X⸩) : along f (along F.frob g) = along F.frob (along f g) := by ext; simp

theorem chamber_gal (F : Twist k) (m : Gal R) {j} (l : j ≤ F.len) : G.chamber w (F.gal m) j = along F.frob (G.chamber w m j) := by
  rw [along_chamber]; exact G.chamber_congr fun i p => ⟨rfl, ite_eq_left (by omega)⟩

namespace Pair
variable (P : Pair k G w w') {s a m : Gal R} {h : GL n R⸨X⸩}

abbrev ℓ := P.D.length

@[simp] theorem length : P.E.length = P.ℓ := by simp [P.rev]

variable (R) in
def base : GL n R⸨X⸩ := along (algebraMap k R) P.g

def σ : R →+* R := P.F.frob.comp P.F'.frob

theorem σ_apply (x : R) : P.σ x = x ^ (P.F.q * P.F'.q) := (pow_mul' ..).symm
@[simp] theorem along_base (f : R →ₐ[k] S) : along (f : R →+* S) (P.base R) = P.base S := by ext; simp [base]
@[simp] theorem frob_base : along P.F.frob (P.base R) = P.base R := by rw [base, ← along_frob, P.fixed]
@[simp] theorem frob_base' : along P.F'.frob (P.base R) = P.base R := by rw [base, ← along_frob, P.fixed']

def out (s : Gal R) (j : ℕ) : GL n R⸨X⸩ := P.base R * G.chamber w' s j
def back (s : Gal R) (j : ℕ) : GL n R⸨X⸩ := P.base R * G.chamber w' (P.F'.gal s) (P.ℓ + j)

theorem along_out (f : R →ₐ[k] S) (s j) : along (f : R →+* S) (P.out s j) = P.out (s.map f) j := by simp [out]
theorem along_back (f : R →ₐ[k] S) (s j) : along (f : R →+* S) (P.back s j) = P.back (s.map f) j := by simp [back, Twist.map_gal]

theorem out_eq (s : Gal R) {j} (l : j ≤ P.ℓ) : P.out s j = P.base R * G.chamber P.E s j := by
  rw [out, congrArg (G.chamber · s j) P.word', G.chamber_append_left _ _ _ (by simpa)]

theorem back_eq (s : Gal R) (j) : P.back s j = along P.F'.frob (P.out s P.ℓ) * G.chamber P.D (fun i => P.F'.gal s (P.ℓ + i)) j := by
  rw [P.out_eq _ le_rfl, map_mul, ← chamber_gal _ _ P.len'.ge, back, congrArg (G.chamber · _ _) P.word', ← P.length, chamber_append]; simp [mul_assoc, last]

structure Placed (s m : Gal R) (h : GL n R⸨X⸩) : Prop where
  core : G.last w' (P.F'.gal s) ∈ G.I (loop R)
  frame : G.Birkhoff (P.out s P.ℓ) h
  back : ∀ j ≤ P.ℓ, Same G (along P.F'.frob h * G.chamber w m j) (P.back s j)
  out : ∀ j ≤ P.ℓ, Same G (along P.σ h * G.chamber w (P.F.gal m) (P.ℓ + j)) (P.out s j)

theorem back_last (core : G.last w' (P.F'.gal s) ∈ G.I (loop R)) : Same G (along P.F.frob (P.back s P.ℓ)) (P.base R) := by
  have : w'.length = P.ℓ + P.ℓ := by simp [congrArg List.length P.word']
  exact P.frob_base (R := R) ▸ (Same.symm (by simpa [Same, back, last, this] using core)).map _

set_option maxHeartbeats 800000 in
theorem exists_placed (core : G.last w' (P.F'.gal s) ∈ G.I (loop R)) (b : G.Birkhoff (P.out s P.ℓ) h) : ∃ m, P.Placed s m h := by
  obtain ⟨a, p⟩ : ∃ a : Gal R, ∀ j ≤ P.ℓ, Same G (along P.F'.frob h * G.chamber P.D a j) (P.back s j) := by
    obtain ⟨a, -, p⟩ := exists_extend (u := []) P.D s (fun i => P.F'.gal s (P.ℓ + i)) (G := G) (t := (along P.F'.frob h)⁻¹ * along P.F'.frob (P.out s P.ℓ))
      (by simpa only [inv_mul_cancel, last, List.length_nil, chamber_zero] using (Same.map (G := G) b.2 P.F'.frob).mul (along P.F'.frob h)⁻¹)
    exact ⟨a, fun j l => by simpa only [back_eq, mul_assoc, mul_inv_cancel_left, List.nil_append, List.length_nil, zero_add] using (p j l).mul (along P.F'.frob h)⟩
  obtain ⟨c, -, q⟩ := exists_append (G := G) (u := P.D) (v := P.E) (a.map P.F.frob) s (t := (along P.σ h)⁻¹ * P.base R)
    (by simpa [σ, along_along] using (((p _ le_rfl).map P.F.frob).trans (P.back_last core)).mul (along P.σ h)⁻¹)
  refine ⟨fun j => if j < P.ℓ then a j else c j, core, b, fun j l => ?_, fun j l => ?_⟩ <;> rw [congrArg (G.chamber · _ _) P.word]
  · rw [chamber_left (a := a) (by simp +contextual) l]; exact p j l
  rw [chamber_append, P.out_eq _ l, last, G.chamber_congr (w' := P.D) (m' := a.map P.F.frob) (j := P.ℓ) (by simp +contextual [Twist.gal, P.len, Gal.map])]
  simpa [mul_assoc, Twist.gal, P.len] using (q j (by simpa)).mul (along P.σ h)

variable {P} in
theorem Placed.birkhoff (p : P.Placed s m h) : G.Birkhoff (G.last w (P.F.gal m)) ((along P.σ h)⁻¹ * h) :=
  ⟨mul_mem (inv_mem (G.map_mem_negativeUnipotentIwahori _ p.frame.1)) p.frame.1, by
    simpa [Same, mul_assoc, last, congrArg List.length P.word] using Same.trans p.frame.2 (p.out _ le_rfl).symm⟩

structure Spliced (s a : Gal R) : Prop where
  back : ∀ j ≤ P.ℓ, Same G (G.chamber (w ++ w) a (w.length + j)) (along P.F.frob (P.back s j))
  out : ∀ j ≤ P.ℓ, Same G (G.chamber (w ++ w) a (w.length + (P.ℓ + j))) (P.out s j)

theorem exists_spliced (core : G.last w' (P.F'.gal s) ∈ G.I (loop R)) : ∃ a, P.Spliced s a := by
  obtain ⟨a, -, p⟩ := exists_extend (G := G) (u := P.D) P.E (P.r.map (algebraMap k R)) (s.map P.σ) (t := P.base R) (by simpa [base] using P.reach.map (algebraMap k R))
  obtain ⟨b, -, q⟩ := exists_extend (G := G) (u := P.D ++ P.E) P.D a (Gal.map P.F.frob fun i => P.F'.gal s (P.ℓ + i)) (t := along P.σ (P.out s P.ℓ))
    (by rw [P.out_eq _ le_rfl, map_mul, along_chamber]; simpa [last, σ, ← along_along] using p _ le_rfl)
  replace q (j) (l : j ≤ P.ℓ) : Same G (G.chamber (w ++ P.D) b (w.length + j)) (along P.F.frob (P.back s j)) := by
    simpa only [back_eq, map_mul, along_along, along_chamber, σ, ← P.word] using q j l
  obtain ⟨c, e, r⟩ := exists_extend (G := G) (u := w ++ P.D) P.E b s (t := P.base R) (by simpa [last] using (q _ le_rfl).trans (P.back_last core))
  rw [List.append_assoc, ← P.word] at e r
  exact ⟨c, fun j l => e (w.length + j) (by simpa) ▸ q j l, fun j l => by simpa [P.out_eq _ l, add_assoc] using r j (by simpa)⟩

variable {P}

theorem Spliced.map (p : P.Spliced s a) (f : R →ₐ[k] S) : P.Spliced (s.map (f : R →+* S)) (a.map f) :=
  ⟨fun j l => by simpa [along_frob, along_back] using (p.1 j l).map (f : R →+* S), fun j l => by simpa [along_out] using (p.2 j l).map (f : R →+* S)⟩

theorem Spliced.last (p : P.Spliced s a) : Same G (G.last (w ++ w) a) (P.out s P.ℓ) := by
  convert p.out _ le_rfl using 2; simp [congrArg List.length P.word]

theorem Spliced.over (p : P.Spliced s a) : Same G (along P.σ (G.last (w ++ w) a)) (G.chamber (w ++ w) a w.length) :=
  (p.last.map _).trans (by simpa [back_eq, along_along, σ] using (p.back 0 (Nat.zero_le _)).symm)

theorem Spliced.placed {f : R →ₐ[k] S} {a} (p : P.Spliced (s.map (f : R →+* S)) a) (q : P.Placed s m h) {j} (l : j ≤ w.length) :
    Same G (along (f : R →+* S) (along P.σ h * G.chamber w (P.F.gal m) j)) (G.chamber (w ++ w) a (w.length + j)) := by
  obtain le | le := le_total j P.ℓ
  · refine .trans ?_ (p.back j le).symm
    rw [← along_back, ← along_frob, chamber_gal _ _ (P.len ▸ le), σ, ← along_along, ← map_mul]; exact ((q.back j le).map _).map _
  obtain ⟨j, rfl⟩ := Nat.le.dest le
  have le : j ≤ P.ℓ := by simpa [congrArg List.length P.word] using l
  exact .trans (P.along_out f s j ▸ (q.out j le).map _) (p.out j le).symm

end Pair
end ArthurParameters.Limit
