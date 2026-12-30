import Gln.GaussianModel.AllRanks.Families.Defs
import Gln.GaussianModel.AllRanks.Families.FourierMotzkin
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex

noncomputable section

namespace Grand

open Finset Filter ParametrisedFamilies

variable {E : Type} [AddCommGroup E] {Δ Δ' P Q : Val E → ℝ}

namespace ExactFrom

section

variable {α : Type*} [Lattice α] {N N' : (Val E → ℝ) → α} (h : ExactFrom N Δ)
include h

theorem add (r : IsPolytope Δ') : ExactFrom N (Δ + Δ') where
  polytope := h.polytope.add r
  mono := h.mono
  sup p q m := by simpa only [add_assoc, add_sup] using h.sup (r.add p) (r.add q) (add_inf _ _ Δ' ▸ r.add m)
  inf p q m := by simpa only [add_assoc, add_inf] using h.inf (r.add p) (r.add q) (add_inf _ _ Δ' ▸ r.add m)

theorem of_sub (r : IsPolytope (Δ' - Δ)) : ExactFrom N Δ' := by simpa using h.add r

theorem le (p : IsPolytope P) (q : IsPolytope Q) (l : P ≤ Q) : N (Δ + P) ≤ N (Δ + Q) :=
  h.mono (h.polytope.add p) (h.polytope.add q) (by gcongr)

theorem sup_eq (p : IsPolytope P) (q : IsPolytope Q) (m : IsPolytope (P ⊓ Q)) : N (Δ + P ⊔ Q) = N (Δ + P) ⊔ N (Δ + Q) :=
  le_antisymm (h.sup p q m) (sup_le (h.le p (p.sup q) le_sup_left) (h.le q (p.sup q) le_sup_right))

theorem inf_eq (p : IsPolytope P) (q : IsPolytope Q) (m : IsPolytope (P ⊓ Q)) : N (Δ + P ⊓ Q) = N (Δ + P) ⊓ N (Δ + Q) :=
  le_antisymm (le_inf (h.le m p inf_le_left) (h.le m q inf_le_right)) (h.inf p q m)

theorem congr (e : ∀ P, IsPolytope P → N' P = N P) : ExactFrom N' Δ :=
  have f {P} (p : IsPolytope P) := e _ (h.polytope.add p)
  ⟨h.polytope, fun p q l => by rw [e _ p, e _ q]; exact h.mono p q l, fun p q m => by rw [f p, f q, f (p.sup q)]; exact h.sup p q m,
    fun p q m => by rw [f p, f q, f m]; exact h.inf p q m⟩

theorem segment (p : IsPolytope P) (φ : E) : N (Δ + (P + unitPoleBound {φ})) ⊓ N (Δ + (P + unitPoleBound {-φ})) ≤ N (Δ + P) ∧
    N (Δ + (P + (unitPoleBound {φ} + unitPoleBound {-φ}))) ≤ N (Δ + (P + unitPoleBound {φ})) ⊔ N (Δ + (P + unitPoleBound {-φ})) := by
  have a : unitPoleBound {φ} ⊓ unitPoleBound {-φ} = 0 := funext fun G => by simp only [Pi.inf_apply, unitPoleBound, sum_singleton, map_neg, Pi.zero_apply]; grind
  have b : unitPoleBound {φ} ⊔ unitPoleBound {-φ} = unitPoleBound {φ} + unitPoleBound {-φ} := by rw [← inf_add_sup, a, zero_add]
  have m : IsPolytope (unitPoleBound {φ} ⊓ unitPoleBound {-φ}) := a ▸ .zero
  exact ⟨by simpa only [a, add_zero, add_assoc] using (h.add p).inf (isPolytope_coneDefect _) (isPolytope_coneDefect _) m,
    by simpa only [b, add_assoc] using (h.add p).sup (isPolytope_coneDefect _) (isPolytope_coneDefect _) m⟩

end

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {N : (Val E → ℝ) → Submodule R M} {x : M} {s : Finset E}

def Near (N : (Val E → ℝ) → Submodule R M) (Δ P : Val E → ℝ) (s : Finset E) (x : M) : Prop :=
  ∃ Q, IsPolytope Q ∧ (∀ G ∈ cone s, Q G ≤ P G) ∧ x ∈ N (Δ + Q)

theorem coneDefect_singleton_nsmul (n : ℕ) (φ : E) : unitPoleBound {n • φ} = n • unitPoleBound {φ} := by ext; simp [unitPoleBound, mul_max_of_nonneg]

structure Glues (N : (Val E → ℝ) → Submodule R M) (Δ : Val E → ℝ) : Prop where
  le {P Q : Val E → ℝ} : IsPolytope P → IsPolytope Q → P ≤ Q → N (Δ + P) ≤ N (Δ + Q)
  glue {P : Val E → ℝ} : IsPolytope P → ∀ φ, N (Δ + (P + unitPoleBound {φ})) ⊓ N (Δ + (P + unitPoleBound {-φ})) ≤ N (Δ + P)

namespace Glues

variable (h : Glues N Δ)
include h

theorem eventually_mem (p : IsPolytope P) (m : Near N Δ P s x) {B : Val E → ℝ} (b : IsPolytope B) (pos : 0 ≤ B) (z : ∀ G, B G = 0 → G ∈ cone s) :
    ∀ᶠ n : ℕ in atTop, x ∈ N (Δ + (P + n • B)) := by
  obtain ⟨Q, q, l, m⟩ := m
  obtain ⟨k, H⟩ := (q.toric.sub p.toric).hoffman_lemma_toric b.toric pos fun G e => by simpa using l G (z G e)
  refine (eventually_ge_atTop k).mono fun n l => h.le q (p.add (b.nsmul n)) (fun G => ?_) m
  simpa [add_comm] using (H G).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (pos G))

theorem half [DecidableEq E] (p : IsPolytope P) {φ : E} (m : Near N Δ P (insert φ s) x) :
    ∀ᶠ n : ℕ in atTop, x ∈ N (Δ + (P + n • unitPoleBound s + unitPoleBound {n • φ})) := by
  simpa only [coneDefect_singleton_nsmul, add_assoc, smul_add] using h.eventually_mem p m (B := unitPoleBound s + unitPoleBound {φ}) (by fun_prop)
    (add_nonneg (boundaryTerm_nonneg _) (boundaryTerm_nonneg _)) fun G => by simp +contextual [add_eq_zero_iff_of_nonneg, boundaryTerm_nonneg, coneDefect_eq_zero_iff, cone]

theorem mem_of_near_empty (p : IsPolytope P) (m : Near N Δ P ∅ x) : x ∈ N (Δ + P) :=
  m.elim fun _ ⟨q, l, m⟩ => h.le q p (fun G => l G (by simp [cone])) m

theorem mem_of_near (p : IsPolytope P) (m : ∀ᶠ s in fine E, Near N Δ P s x) : x ∈ N (Δ + P) := by
  classical
  refine h.mem_of_near_empty p (fine_induction m (fun s φ a b _ => ?_) ∅)
  obtain ⟨n, m⟩ := ((h.half p a).and (h.half p b)).exists
  have q := p.add ((isPolytope_coneDefect s).nsmul n)
  exact ⟨_, q, fun G g => by simp [coneDefect_eq_zero_iff.2 g], h.glue q (n • φ) (smul_neg n φ ▸ m)⟩

theorem mem_of_forall {ι : Type*} [Finite ι] {Q : ι → Val E → ℝ} (p : IsPolytope P) (q : ∀ i, IsPolytope (Q i))
    (c : ∀ G, ∃ i, Q i G ≤ P G) (m : ∀ i, x ∈ N (Δ + Q i)) : x ∈ N (Δ + P) :=
  h.mem_of_near p <| (eventually_nonpos (fun i => (q i).toric.sub p.toric) (by simpa using c)).mono fun _ ⟨i, l⟩ => ⟨_, q i, by simpa using l, m i⟩

end Glues

theorem of_segments (d : IsPolytope Δ) (mono : ∀ {P Q}, IsPolytope P → IsPolytope Q → P ≤ Q → N P ≤ N Q)
    (H : ∀ D, IsPolytope (D - Δ) → ∀ φ, N (fun G => D G + max (G φ) 0) ⊓ N (fun G => D G + max (-G φ) 0) = N D ∧
      N (fun G => D G + max (G φ) 0) ⊔ N (fun G => D G + max (-G φ) 0) = N fun G => D G + |G φ|) : ExactFrom N Δ := by
  have seg {P} (p : IsPolytope P) (φ : E) : N (Δ + (P + unitPoleBound {φ})) ⊓ N (Δ + (P + unitPoleBound {-φ})) = N (Δ + P) ∧
      N (Δ + (P + unitPoleBound {φ})) ⊔ N (Δ + (P + unitPoleBound {-φ})) = N (Δ + (P + (unitPoleBound {φ} + unitPoleBound {-φ}))) := by
    simpa [Pi.add_def, unitPoleBound, add_assoc] using H (Δ + P) (by simpa) φ
  have h : Glues N Δ := ⟨fun p q l => mono (d.add p) (d.add q) (by gcongr), fun p φ => (seg p φ).1.le⟩
  have inf {P Q S} (p : IsPolytope P) (q : IsPolytope Q) (s : IsPolytope S) (l : ∀ G, P G ≤ S G ∨ Q G ≤ S G) : N (Δ + P) ⊓ N (Δ + Q) ≤ N (Δ + S) :=
    fun x m => h.mem_of_forall (Q := ![P, Q]) s (by simp [p, q]) (by simpa using l) (by simpa using m)
  refine ⟨d, mono, fun {P Q} p q m x hx => ?_, fun p q m => inf p q m (by simp [le_total])⟩
  have k : Glues (fun S => N (Δ + (P + S)) ⊔ N (Δ + (Q + S))) 0 := by
    refine ⟨fun a b l => ?_, fun {S} s φ x hx => ?_⟩ <;> simp only [zero_add] at *
    · exact sup_le_sup (h.le (p.add a) (p.add b) (by gcongr)) (h.le (q.add a) (q.add b) (by gcongr))
    simp only [← add_assoc _ S, Submodule.mem_inf, Submodule.mem_sup] at hx
    obtain ⟨⟨a, ha, b, hb, rfl⟩, a', ha', b', hb', e⟩ := hx
    have up {P} (p : IsPolytope P) {a a'} (u : a ∈ N (Δ + (P + S + unitPoleBound {φ}))) (v : a' ∈ N (Δ + (P + S + unitPoleBound {-φ}))) :
        a - a' ∈ N (Δ + (P + S + (unitPoleBound {φ} + unitPoleBound {-φ}))) :=
      sub_mem (h.le (by fun_prop) (by fun_prop) (fun G => by simp [boundaryTerm_nonneg]) u) (h.le (by fun_prop) (by fun_prop) (fun G => by simp [boundaryTerm_nonneg]) v)
    obtain ⟨u, hu, v, hv, f⟩ := Submodule.mem_sup.1 <| (seg (m.add s) φ).2.ge <|
      inf (by fun_prop) (by fun_prop) ((m.add s).add (by fun_prop)) (by simp [le_total])
        ⟨up p ha ha', (show -(b - b') = a - a' by clear * - e; grind) ▸ neg_mem (up q hb hb')⟩
    have low {T} (t : IsPolytope T) (l : P ⊓ Q ≤ T) (ψ : E) :=
      h.le ((m.add s).add (isPolytope_coneDefect {ψ})) ((t.add s).add (isPolytope_coneDefect {ψ})) (by gcongr)
    refine Submodule.mem_sup.2 ⟨a - u, h.glue (p.add s) φ ⟨sub_mem ha (low p inf_le_left _ hu), ?_⟩,
      b + u, h.glue (q.add s) φ ⟨add_mem hb (low q inf_le_right _ hu), ?_⟩, by abel⟩
    · exact (show a' + v = a - u by clear * - f; grind) ▸ add_mem ha' (low p inf_le_left _ hv)
    · exact (show b' - v = b + u by clear * - e f; grind) ▸ sub_mem hb' (low q inf_le_right _ hv)
  have := k.mem_of_near (x := x) .zero <| (eventually_sign (p.toric.sub q.toric)).mono fun s c => by
    have key {P Q} (p : IsPolytope P) (q : IsPolytope Q) (l : ∀ G ∈ cone s, Q G ≤ P G) (m : x ∈ N (Δ + Q)) :=
      (h.eventually_mem p ⟨Q, q, l, m⟩ (isPolytope_coneDefect s) (boundaryTerm_nonneg s) fun _ => coneDefect_eq_zero_iff.1).exists
    rcases c with c | c
    · obtain ⟨n, m⟩ := key q (p.sup q) (by simpa using c) hx
      exact ⟨n • unitPoleBound s, by fun_prop, fun G g => by simp [coneDefect_eq_zero_iff.2 g], Submodule.mem_sup_right (by rwa [zero_add])⟩
    · obtain ⟨n, m⟩ := key p (p.sup q) (by simpa using c) hx
      exact ⟨n • unitPoleBound s, by fun_prop, fun G g => by simp [coneDefect_eq_zero_iff.2 g], Submodule.mem_sup_left (by rwa [zero_add])⟩
  simpa using this

variable (h : ExactFrom N Δ)
include h

theorem glues : Glues N Δ := ⟨h.le, fun p φ => (h.segment p φ).1⟩

theorem mem_of_forall {ι : Type*} [Finite ι] {Q : ι → Val E → ℝ} (p : IsPolytope P) (q : ∀ i, IsPolytope (Q i))
    (c : ∀ G, ∃ i, Q i G ≤ P G) (m : ∀ i, x ∈ N (Δ + Q i)) : x ∈ N (Δ + P) := h.glues.mem_of_forall p q c m

theorem exists_boundary (d : M →+ M) (dd : ∀ x, d (d x) = 0) (mem : ∀ P, IsPolytope P → ∀ x ∈ N (Δ + P), d x ∈ N (Δ + P))
    {ι : Type*} [Finite ι] {D : ι → Val E → ℝ} (poly : ∀ i, IsPolytope (D i)) (c : ∀ G, ∃ i, D i G ≤ 0)
    (loc : ∀ i P, IsPolytope P → ∀ x ∈ N (Δ + P), d x = 0 → ∃ b ∈ N (Δ + (P + D i)), d b = x)
    (p : IsPolytope P) (m : x ∈ N (Δ + P)) (z : d x = 0) : ∃ b ∈ N (Δ + P), d b = x := by
  classical
  refine (fine_induction (p := fun s => ∀ x, Near N Δ P s x → d x = 0 → ∃ b, Near N Δ P s b ∧ d b = x) ?_ ?_ ∅ x ⟨P, p, by simp, m⟩ z).imp
    fun b => .imp_left (h.glues.mem_of_near_empty p)
  · filter_upwards [eventually_nonpos (fun i => (poly i).toric) c] with s ⟨i, l⟩ x ⟨Q, q, k, m⟩ z
    exact (loc i Q q x m z).imp fun b => .imp_left fun m => ⟨_, q.add (poly i), fun G g => add_le_of_le_of_nonpos (k G g) (l G g), m⟩
  rintro s φ A B C x ⟨Q, q, l, m⟩ z
  obtain ⟨a, na, ea⟩ := A x ⟨Q, q, fun G g => l G (cone_anti (subset_insert ..) g), m⟩ z
  obtain ⟨b, nb, eb⟩ := B x ⟨Q, q, fun G g => l G (cone_anti (subset_insert ..) g), m⟩ z
  obtain ⟨y, ny, ey⟩ := C (a - b) (by
    obtain ⟨Q, q, l, m⟩ := na
    obtain ⟨Q', q', l', m'⟩ := nb
    exact ⟨_, q.sup q', fun G g => sup_le (l G (cone_anti (insert_subset_insert _ (subset_insert ..)) g)) (l' G (cone_anti (subset_insert ..) g)),
      sub_mem (h.le q (q.sup q') le_sup_left m) (h.le q' (q.sup q') le_sup_right m')⟩) (by simp [ea, eb])
  obtain ⟨n, ⟨ma, mb⟩, my⟩ := (((h.glues.half p na).and (h.glues.half p nb)).and <|
    h.glues.eventually_mem p ny (B := unitPoleBound s + (unitPoleBound {φ} + unitPoleBound {-φ})) (by fun_prop)
    (add_nonneg (boundaryTerm_nonneg _) (add_nonneg (boundaryTerm_nonneg _) (boundaryTerm_nonneg _))) fun G => by
      simp +contextual [add_eq_zero_iff_of_nonneg, add_nonneg, boundaryTerm_nonneg, coneDefect_eq_zero_iff, cone]).exists
  have r := p.add ((isPolytope_coneDefect s).nsmul n)
  rw [smul_neg] at mb
  rw [smul_add, smul_add, ← coneDefect_singleton_nsmul, ← coneDefect_singleton_nsmul, smul_neg, ← add_assoc P] at my
  obtain ⟨u, mu, v, mv, rfl⟩ := Submodule.mem_sup.1 ((h.segment r _).2 my)
  refine ⟨a - d u, ⟨_, r, fun G g => by simp [coneDefect_eq_zero_iff.2 g], (h.segment r (n • φ)).1 ⟨sub_mem ma (mem _ (by fun_prop) u mu), ?_⟩⟩, by simp [ea, dd]⟩
  rw [show a - d u = b + d v by rw [map_add] at ey; grind]
  exact add_mem mb (mem _ (by fun_prop) v mv)

theorem pi {ι : Type*} {Λ : ι → Val E → ℝ} (l : ∀ i, IsPolytope (Λ i)) : ExactFrom (fun P => Submodule.pi .univ fun i => N (P + Λ i)) Δ where
  polytope := h.polytope
  mono p q k := Submodule.pi_mono fun i _ => h.mono (p.add (l i)) (q.add (l i)) (by gcongr)
  sup p q m x hx := by
    simp only [add_right_comm Δ _ (Λ _)] at hx ⊢
    choose u a v b e using fun i => Submodule.mem_sup.1 ((h.add (l i)).sup p q m (hx i trivial))
    exact Submodule.mem_sup.2 ⟨u, fun i _ => a i, v, fun i _ => b i, funext e⟩
  inf p q m x hx := by
    simp only [add_right_comm Δ _ (Λ _)] at hx ⊢
    exact fun i t => (h.add (l i)).inf p q m ⟨hx.1 i t, hx.2 i t⟩

theorem koszul {S σ : Type*} [CommRing S] [Module S M] [LinearOrder σ] [Finite σ] (u : AddChar E S)
    (act : ∀ φ P, IsPolytope P → ∀ x ∈ N P, u φ • x ∈ N fun G => P G + G φ) {φ : σ → E} {Λ : σ → Val E → ℝ} (l : ∀ i, IsPolytope (Λ i))
    (le : ∀ i (G : Val E), G (φ i) ≤ Λ i G) (cover : ∀ G : Val E, ∃ i, Λ i G ≤ G (φ i)) (p : IsPolytope P) {c : Finset σ → M}
    (m : ∀ T, c T ∈ N (Δ + P + ∑ i ∈ T, Λ i)) (z : RamanujanBound.Koszul.d (fun i => u (φ i)) c = 0) :
    ∃ b : Finset σ → M, (∀ T, b T ∈ N (Δ + P + ∑ i ∈ T, Λ i)) ∧ RamanujanBound.Koszul.d (fun i => u (φ i)) b = c := by
  have sum (T : Finset σ) : IsPolytope (∑ i ∈ T, Λ i) := .sum fun i _ => l i
  have big {P} (p : IsPolytope P) (T) := (h.polytope.add p).add (sum T)
  refine ((h.pi sum).exists_boundary (RamanujanBound.Koszul.d fun i => u (φ i)).toAddMonoidHom (by simp) (fun P p c m T _ => ?_)
    (fun i => (l i).sub_unit (φ i)) (by simpa using cover) (fun i P p c m z => ?_) p (fun T _ => m T) z).imp fun b => .imp_left fun m T => m T trivial
  · refine Submodule.sum_mem _ fun i t => zsmul_mem (h.mono ((big p _).fun_add (isPolytope_unit _)) (big p T) (fun G => ?_)
      (act (φ i) _ (big p _) _ (m (T.erase i) trivial))) _
    simpa [← sum_erase_add T _ t, -sum_erase_eq_sub, add_assoc] using le i G
  · refine ⟨u (-φ i) • RamanujanBound.Koszul.contract i c, fun T _ => ?_, funext fun T => ?_⟩
    · by_cases t : i ∈ T
      · simp [RamanujanBound.Koszul.contract, t]
      refine h.mono ((big p (insert i T)).fun_add (isPolytope_unit (-φ i))) (big (p.add ((l i).sub_unit _)) T)
        (fun G => le_of_eq (by simp [t]; ring)) ?_
      simpa only [Pi.smul_apply, RamanujanBound.Koszul.contract, t, ite_false] using
        act (-φ i) _ (big p _) _ (zsmul_mem (m (insert i T) trivial) (RamanujanBound.Koszul.sign i T))
    · have := RamanujanBound.Koszul.d_contract (fun i => u (φ i)) i c T
      simp only [LinearMap.toAddMonoidHom_coe] at z ⊢
      rw [z, show RamanujanBound.Koszul.contract i (0 : Finset σ → M) T = 0 by simp [RamanujanBound.Koszul.contract], add_zero] at this
      rw [map_smul, Pi.smul_apply, this, smul_smul, ← u.map_add_eq_mul]; simp

end ExactFrom

end Grand
