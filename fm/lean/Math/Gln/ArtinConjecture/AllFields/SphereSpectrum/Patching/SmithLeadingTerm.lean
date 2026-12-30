import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.BorelHomotopyOrbits
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.BrauerQuotients
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
namespace Tate
open Function Finset CyclicComplex
variable {p : ℕ} {M₀ N₀ : Type} [AddCommGroup M₀] [DifferentialGrading M₀] [AddCommGroup N₀] [DifferentialGrading N₀] (X : CyclicComplex p) {Y : CyclicComplex p} (r : X →+ M₀) (r' : Y →+ N₀)

structure Br : Prop where
  quotientIsDifferentialGraded : IsDifferentialGraded ℤ M₀
  mem : ∀ {n x}, x ∈ DifferentialGrading.X n → r x ∈ DifferentialGrading.X n
  kill : ∀ a x, r (X.dl a x) = 0
  surj : ∀ n, ∀ y ∈ DifferentialGrading.X n, ∃ x ∈ DifferentialGrading.X n, (∀ a, X.dl a x = 0) ∧ r x = y
  exact : ∀ a x, X.dl a x = 0 → r x = 0 → ∃ y, X.dl (a + 1) y = x
  comm : ∀ x, X.g x = x → r (d x) = d (r x)

structure IsBrauerMap (f : X → Y) (f₀ : M₀ → N₀) : Prop where
  src : Br X r
  tgt : Br Y r'
  cm : IsAdditiveChainMap f₀
  ind : ∀ x, X.g x = x → r' (f x) = f₀ (r x)

def Short (b : ℕ) : Prop := ∃ t : EquivariantHomotopy X X, ∀ n > (b : ℤ), ∀ x ∈ DifferentialGrading.X n, d (t.h x) + t.h (d x) = x

def Lead {n : ℤ} (a : ℕ) (v : X.H n) (x₀ : M₀) : Prop := ∃ x : X.Z n, X.cls x = v ∧ x.1 ∈ X.V (a + 1) ∧ cl (r (x.1 (a + 1))) = cl x₀

theorem Br.of {R : Type} [CommRing R] [Module R X] [Module R M₀] {σ : Module.End R X} {r : X →ₗ[R] M₀} (e : X.g = σ) (h : SmithTheory.IsPerm p σ r) :
    Br X r.toAddMonoidHom := by
  have dl (a x) : X.dl a x = SmithTheory.per p σ a x := by rw [periodicDifferential_apply, e, SmithTheory.per]; split_ifs <;> simp [SmithTheory.nm, Module.End.pow_apply]
  obtain ⟨j, _, dj, -, hj, -⟩ := h.exists_graded
  refine ⟨toZ h.isDifferentialGraded0, fun m => mem_cast (h.deg m), fun a x => ?_, fun n y m => ⟨j y, mem_cast (dj m), fun a => ?_, (hj y).2⟩, ?_, e ▸ h.comm⟩
  · rw [dl, SmithTheory.per]; split_ifs
    exacts [by simp [h.isBrauerQuotient.inv], SmithTheory.Calc.map_norm_eq_zero_of_invariant h.char h.isBrauerQuotient.inv x]
  · simp [periodicDifferential_apply, e, (hj y).1, iterate_fixed (hj y).1, ← Nat.cast_smul_eq_nsmul R, h.char]
  · simp only [dl]; exact h.isBrauerQuotient.exact

theorem Br.triv (e : ∀ x, X.g x = x) (c : ∀ x : X, p • x = 0) : Br X (.id X) :=
  have z (a x) : X.dl a x = 0 := by simp [periodicDifferential_apply, e, iterate_fixed (e x), c]
  ⟨X.cyclicIsDifferentialGraded, id, z, fun _ y m => ⟨y, m, (z · y), rfl⟩, fun _ _ _ h => ⟨0, (map_zero _).trans h.symm⟩, fun _ _ => rfl⟩

theorem Short.of {R : Type} [CommRing R] [Module R X] {σ : Module.End R X} {b} (e : X.g = σ) : SmithTheory.Bdd σ b → Short X b :=
  fun ⟨h, deg, c, k⟩ => ⟨⟨h.toAddMonoidHom, deg, fun x => e ▸ (LinearMap.congr_fun c.eq x).symm⟩, k⟩

variable {X r r'} {n : ℤ} {a b : ℕ} {f : X → Y} {f₀ : M₀ → N₀}

theorem down_ind {Q : ℕ → Prop} (n : ℤ) (top : ∀ a : ℕ, n < a → Q a) (step : ∀ a, Q (a + 1) → Q a) (a) : Q a :=
  Nat.decreasingInduction (motive := fun a _ => Q a) (fun a _ => step a) (top (a + n.toNat + 1) (by omega)) (by omega)

theorem V_le {x} (m : x ∈ X.V (a + 1)) : x ∈ X.V a := fun i l => m i (by omega)

theorem V_succ {x} (m : x ∈ X.V a) (e : x a = 0) : x ∈ X.V (a + 1) := Nat.forall_lt_succ_right.2 ⟨m, e⟩

theorem eq_zero {x} (m : x ∈ X.C n) (v : x ∈ X.V a) (l : n < a) : x = 0 := funext fun i => (lt_or_ge i a).elim (v i) fun _ => CyclicComplex.vanish m (by omega)

theorem dl_leading_term_eq_zero {x} (v : x ∈ X.V (a + 1)) (c : X.D x ∈ X.V (a + 1)) : X.dl a (x (a + 1)) = 0 := by
  simpa [D_apply, v a a.lt_succ_self] using c a a.lt_succ_self

theorem cyc_V (x : X.Z n) : X.D x ∈ X.V a := Z.cyc x ▸ zero_mem _

namespace Br
variable (h : Br X r)
include h

theorem ind (h' : Br Y r') (f : X →+ Y) (eqv : ∀ x, f (X.g x) = Y.g (f x)) (k : ∀ x, X.g x = x → r' (f x) = f₀ (r x)) {x} (m : x ∈ DifferentialGrading.X n)
    (c : X.dl a x = 0) : r' (f x) = f₀ (r x) := by
  obtain ⟨u, -, z, e⟩ := h.surj n _ (h.mem m)
  obtain ⟨y, ey⟩ := h.exact a (x - u) (by simp [c, z]) (by simp [e])
  rw [← e, ← k u (by simpa [periodicDifferential_apply, sub_eq_zero] using z 0), ← sub_eq_zero, ← map_sub, ← map_sub, ← ey, X.map_dl_of_equivariant f eqv, h'.kill]

variable {x : ℕ → X} (m : x ∈ X.C n) (v : x ∈ X.V (a + 1)) (c : X.D x ∈ X.V (a + 1))
include m v c

theorem top : (-1 : ℤ) ^ (a + 1) • d (r (x (a + 1))) = r (X.D x (a + 1)) := by
  rw [D_apply, map_add, h.kill, add_zero, map_zsmul, h.ind h d X.cm.comm h.comm (m _) (dl_leading_term_eq_zero v c)]

theorem step {ξ} (mξ : ξ ∈ DifferentialGrading.X (n - (a + 1 : ℕ) + 1)) (e : (-1 : ℤ) ^ (a + 1) • d ξ = r (x (a + 1))) :
    ∃ x' ∈ X.C (n + 1) ⊓ X.V (a + 1), r (x' (a + 1)) = ξ ∧ x - X.D x' ∈ X.V (a + 1 + 1) := by
  obtain ⟨u, mu, z, rfl⟩ := h.surj _ _ mξ
  obtain ⟨y, ey⟩ := h.exact a (x (a + 1) - (-1 : ℤ) ^ (a + 1) • d u) (by simp [dl_leading_term_eq_zero v c, map_zsmul, ← (X.chainMap_periodicDifferential a).comm, z])
    (by rw [map_sub, map_zsmul, h.comm u (by simpa [periodicDifferential_apply, sub_eq_zero] using z 0), e, sub_self])
  obtain ⟨y, my, ey⟩ : ∃ y ∈ DifferentialGrading.X (n - (a + 1 : ℕ)), X.dl (a + 1) y = x (a + 1) - (-1 : ℤ) ^ (a + 1) • d u := ⟨_, X.cyclicIsDifferentialGraded.part_mem _ y, by
    rw [(X.chainMap_periodicDifferential _).part _ X.cyclicIsDifferentialGraded, ey, X.cyclicIsDifferentialGraded.part_self (sub_mem (m (a + 1)) (zsmul_mem (mem_cast (X.cyclicIsDifferentialGraded.d_mem mu)) _))]⟩
  refine ⟨Pi.single (a + 1) u + Pi.single (a + 1 + 1) y, ⟨add_mem (single_mem (mem_cast mu)) (single_mem (mem_cast my)), fun i l => ?_⟩, by simp,
    V_succ (fun i l => ?_) (by simp [-map_add, D_apply, ey])⟩
  · simp [l.ne, show i ≠ a + 1 + 1 by omega]
  · simp [D_apply, v i l, l.ne, show i ≠ a + 1 + 1 by omega, Pi.single_apply, apply_ite (X.dl i), z]

end Br

namespace Lead
variable {v w : X.H n} {x₀ y₀ : M₀}

theorem congr (l : Lead X r a v x₀) (e : cl x₀ = cl y₀) : Lead X r a v y₀ := by rwa [Lead, ← e]

theorem sub : Lead X r a v x₀ → Lead X r a w y₀ → Lead X r a (v - w) (x₀ - y₀) := by
  rintro ⟨x, rfl, m, e⟩ ⟨y, rfl, m', e'⟩
  exact ⟨x - y, map_sub _ _ _, sub_mem m m', by simp [e, e']⟩

theorem cyc (h : Br X r) : Lead X r a v x₀ → d x₀ = 0 := by
  rintro ⟨x, rfl, m, e⟩
  obtain ⟨w, rfl⟩ := cl_eq.1 e.symm
  rw [map_add, h.quotientIsDifferentialGraded.dd, add_zero, ← ((isUnit_neg_one (α := ℤ)).pow (a + 1)).smul_eq_zero, h.top (Z.mem x) m (cyc_V x), Z.cyc, Pi.zero_apply, map_zero]

theorem homog (h : Br X r) : Lead X r a v x₀ → ∃ y ∈ DifferentialGrading.X (n - (a + 1 : ℕ)), Lead X r a v y := fun ⟨x, e, m, _⟩ => ⟨_, h.mem (Z.mem x _), x, e, m, rfl⟩

theorem next (h : Br X r) (z : cl x₀ = 0) : Lead X r a v x₀ → ∃ y, Lead X r (a + 1) v y := by
  rintro ⟨x, rfl, m, e⟩
  obtain ⟨ξ, mξ, e⟩ := h.quotientIsDifferentialGraded.exists_homog (h.mem (Z.mem x _)) (cl_zero.1 (e.trans z))
  obtain ⟨u, mu, -, v⟩ := h.step (Z.mem x) m (cyc_V x) (zsmul_mem mξ ((-1) ^ (a + 1))) (by simp [map_zsmul, smul_smul, ← mul_pow, e])
  exact ⟨_, x - ⟨_, D_mem mu.1, X.DD u⟩, by rw [map_sub, sub_eq_self]; exact cls_zero.2 ⟨u, mu.1, rfl⟩, v, rfl⟩

theorem last (l : n < a) : Lead X r a v x₀ → v = 0 := by
  rintro ⟨x, rfl, m, -⟩
  rw [show x = 0 from Subtype.ext (eq_zero (Z.mem x) m (by omega)), map_zero]

theorem map (h : IsEquivariantChainMap X Y f) (k : IsBrauerMap X r r' f f₀) : Lead X r a v x₀ → Lead Y r' a (h.map n v) (f₀ x₀) := by
  rintro ⟨x, rfl, m, e⟩
  exact ⟨h.onZ x, rfl, h.seq_V m, (congrArg cl (k.src.ind k.tgt h.hom h.eqv k.ind (Z.mem x _) (dl_leading_term_eq_zero m (cyc_V x)))).trans (k.cm.congr e)⟩

end Lead

theorem Short.cut (s : Short X b) {x} (m : x ∈ X.C n) (l : b < n) (c : X.D x ∈ X.V 1) : ∃ w ∈ X.C (n + 1), x - X.D w ∈ X.V 1 := by
  obtain ⟨t, e⟩ := s
  exact ⟨_, t.seq_mem m, V_succ (mem_V₀ _) (by simp [t.D_seq, e _ (by omega) _ (m 0), t.seq_apply, c 0 one_pos])⟩

namespace IsBrauerMap
variable (k : IsBrauerMap X r r' f f₀) (h : IsEquivariantChainMap X Y f) (q : IsQuasiIsomorphism f₀)
include k q

theorem fill : ∀ a x y, h.Pair n x y → x ∈ X.V (a + 1) → y ∈ Y.V (a + 1) → h.Fill n (a + 1) x y := by
  refine down_ind n (fun a l x y P vx vy => ?_) fun a ih x y P vx vy => ?_
  · exact ⟨0, zero_mem _, 0, zero_mem _, by simp [eq_zero P.1 vx (by omega), eq_zero P.2 vy (by omega)]⟩
  have ind {n x} (m : x ∈ X.C n) (v : x ∈ X.V (a + 1)) (c : X.D x ∈ X.V (a + 1)) : r' (h.seq x (a + 1)) = f₀ (r (x (a + 1))) :=
    k.src.ind k.tgt h.hom h.eqv k.ind (m _) (dl_leading_term_eq_zero v c)
  have cx : X.D x ∈ X.V (a + 1) := P.cyc ▸ zero_mem _
  have cy : Y.D y ∈ Y.V (a + 1) := P.eq ▸ h.seq_V vx
  obtain ⟨ξ, mξ, η, mη, e, e'⟩ := k.cm.cone k.src.quotientIsDifferentialGraded k.tgt.quotientIsDifferentialGraded q (a + 1) (k.src.mem (P.1 (a + 1))) (mem_cast (k.tgt.mem (P.2 (a + 1))))
    (by rw [k.src.top P.1 vx cx, P.cyc, Pi.zero_apply, map_zero]) (by rw [k.tgt.top P.2 vy cy, P.eq, ind P.1 vx cx])
  obtain ⟨u, mu, rfl, vu⟩ := k.src.step P.1 vx cx mξ e
  have cu : X.D u ∈ X.V (a + 1) := by simpa using sub_mem vx (V_le vu)
  obtain ⟨w, mw, -, vw⟩ := k.tgt.step (sub_mem (h.seq_mem mu.1) P.2) (sub_mem (h.seq_V mu.2) vy) (by rw [map_sub, h.D_seq]; exact sub_mem (h.seq_V cu) cy)
    (mem_cast mη) (by rw [Pi.sub_apply, map_sub, ind mu.1 mu.2 cu, e', add_sub_cancel_left])
  refine P.step mu mw fun P => ?_
  obtain ⟨s, ms, t, mt, e⟩ := ih _ _ P vu (by convert neg_mem vw using 1; abel)
  exact ⟨s, ⟨ms.1, V_le ms.2⟩, t, ⟨mt.1, V_le mt.2⟩, e⟩

theorem bijective {b'} (s : Short X b) (s' : Short Y b') (l : b + b' + 2 ≤ n) : Bijective (h.map n) := h.bijective_of_fill fun m l x y P => by
  obtain ⟨u, mu, vu⟩ := s.cut P.1 (by omega) (P.cyc ▸ zero_mem _)
  obtain ⟨w, mw, vw⟩ := s'.cut (sub_mem P.2 (h.seq_mem mu)) (by omega) (by rw [map_sub, P.eq, h.D_seq, ← map_sub]; exact h.seq_V vu)
  refine P.step ⟨mu, mem_V₀ _⟩ ⟨(Y.C _).neg_mem mw, mem_V₀ _⟩ fun P => ?_
  obtain ⟨s, ms, t, mt, e⟩ := k.fill h q 0 _ _ P vu (by rwa [map_neg, ← sub_eq_add_neg])
  exact ⟨s, ⟨ms.1, mem_V₀ _⟩, t, ⟨mt.1, mem_V₀ _⟩, e⟩

theorem lead (i : Injective (h.map n)) {v y₀} (l : Lead Y r' a (h.map n v) y₀) : ∃ x₀, Lead X r a v x₀ ∧ cl (f₀ x₀) = cl y₀ := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨y, ey, vy, e₀⟩ := l
  obtain ⟨u, mu, w, mw, c, e⟩ := k.fill h q a _ _ (h.pair_zero y) (zero_mem _) vy
  refine ⟨r (u (a + 1)), ⟨⟨u, mu.1, c⟩, i (.trans (cls_eq.2 ⟨w, mw.1, e⟩) ey), mu.2, rfl⟩, ?_⟩
  have : r' (h.seq u (a + 1)) = _ := k.src.ind k.tgt h.hom h.eqv k.ind (mu.1 _) (dl_leading_term_eq_zero mu.2 (c ▸ zero_mem _))
  rw [← this, e, Pi.add_apply, map_add, ← k.tgt.top mw.1 mw.2 (by simpa [e] using sub_mem (h.seq_V mu.2) vy)]
  simp [map_zsmul, e₀]

end IsBrauerMap

namespace Br
variable (h : Br X (.id X))
include h

theorem D_triv (x a) : X.D x a = (-1 : ℤ) ^ a • d (x a) := by rw [D_apply, show X.dl _ _ = 0 from h.kill _ _, add_zero]

theorem exists_class {t : X} (m : t ∈ DifferentialGrading.X (n - (a + 1 : ℕ))) (c : d t = 0) : ∃ v : X.H n, Lead X (.id X) a v t :=
  ⟨_, ⟨_, single_mem m, funext fun i => by simp [h.D_triv, Pi.single_apply, apply_ite d, c]⟩, rfl, fun i l => by simp [l.ne], by simp⟩

theorem lead_zero {t} : Lead X (.id X) a (0 : X.H n) t → cl t = 0 := by
  rintro ⟨x, z, -, e⟩
  obtain ⟨w, -, z⟩ := cls_zero.1 z
  simp [← e, ← z, h.D_triv, map_zsmul]

theorem exists_lead (ex : ExactAt X n) (v : X.H n) : ∃ t, Lead X (.id X) 0 v t := by
  obtain ⟨x, rfl⟩ := X.cls_surj v
  obtain ⟨u, mu, e⟩ := X.cyclicIsDifferentialGraded.exists_homog (Z.mem x 0) (ex _ (mem_cast (Z.mem x 0)) (by simpa [h.D_triv] using congrFun (Z.cyc x) 0))
  have m : Pi.single 0 u ∈ X.C (n + 1) := single_mem (mem_cast mu)
  exact ⟨_, x - ⟨_, D_mem m, X.DD _⟩, by rw [map_sub, sub_eq_self]; exact cls_zero.2 ⟨_, m, rfl⟩, V_succ (mem_V₀ _) (by simp [h.D_triv, e]), rfl⟩

theorem triangular (h' : Br Y (.id Y)) (ex : ExactAt X n) (ex' : ExactAt Y n) (hf : IsEquivariantChainMap X Y f) {z : Y → Y} (s : Sect z f) {A B : Type} [AddCommGroup A]
    [AddCommGroup B] (e : A ≃+ Y.H n) {ζ : A →+ A} {π : ℕ → A →+ B} (tel : IsTelescopeColimit ζ π)
    (diag : ∀ a v x, Lead Y (.id Y) a (e v) x → Lead Y (.id Y) a (e (ζ v)) (z x)) : Bijective fun t => π 0 (e.symm (hf.map n t)) := by
  have it {a v x} (k) (l : Lead Y (.id Y) a (e v) x) : Lead Y (.id Y) a (e (ζ^[k] v)) (z^[k] x) := by
    induction k with
    | zero => exact l
    | succ k ih => simp only [iterate_succ_apply']; exact diag _ _ _ ih
  let θ := e.symm.toAddMonoidHom.comp (hf.map n)
  have im {a v t} (l : Lead X (.id X) a v t) : Lead Y (.id Y) a (e (θ v)) (f t) := by simpa [θ] using l.map hf ⟨h, h', hf.1, fun _ _ => rfl⟩
  refine ⟨(injective_iff_map_eq_zero ((π 0).comp θ)).2 fun v z => ?_, fun y => ?_⟩
  · obtain ⟨k, z⟩ := tel.ker 0 (θ v) z
    refine down_ind (Q := fun a => (∃ t, Lead X (.id X) a v t) → v = 0) n (fun a k ⟨_, l⟩ => l.last k) (fun a ih ⟨t, l⟩ => ih ?_) 0 (h.exists_lead ex v)
    have := it k (im l)
    rw [z, map_zero] at this
    exact l.next h (s.inj k t (l.cyc h) (h'.lead_zero this))
  obtain ⟨k, v, rfl⟩ := tel.surj y
  refine down_ind (Q := fun a => ∀ k v, (∃ x, Lead Y (.id Y) a (e v) x) → ∃ t, π 0 (θ t) = π k v) n
    (fun a c k v ⟨_, l⟩ => ⟨0, by simp [e.map_eq_zero_iff.1 (l.last c)]⟩) (fun a ih k v ⟨_, l⟩ => ?_) 0 k v (h'.exists_lead ex' _)
  obtain ⟨x, mx, l⟩ := l.homog h'
  obtain ⟨m, t, mt, ct, c⟩ := s.surj k _ x mx (l.cyc h')
  obtain ⟨w, lw⟩ := h.exists_class mt ct
  have := ((it m l).sub (it m (it k (im lw)))).next h' (by rw [map_sub, c, sub_self])
  rw [← map_sub] at this
  obtain ⟨u, c⟩ := ih (k + m) _ this
  exact ⟨u + w, by rw [map_add, map_add, c, map_sub, tel.steps, tel.steps, tel.steps₀, sub_add_cancel]⟩

end Br
end Tate

end ArtinAllFields.SphereSpectrum.Pat
