import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.WordRelations
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.FormalNeighbourhood.PoleGrowth

noncomputable section

namespace ArthurParameters.Nef

open RamanujanBound Variety Covering LeafTransversalData Filter Function TensorProduct CategoryTheory

variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {F N : X.Mod} {V : Type} [AddCommGroup V] [Module X.A V]

theorem exists_divide {x : X.Point} {s : X.Form} (h : s.val ∉ x.ideal) {J} (w : x.Germ J ⊗[X.A] V) : ∃ z, s.val • z = w :=
  let ⟨u, e⟩ := (Point.isUnit_germ (J := J) h).exists_right_inv
  ⟨u • w, by rw [← smul_assoc, Algebra.smul_def, e, one_smul]⟩

theorem exists_bind {q : F ⟶ N} (onto : X.SurjOn .univ q.hom) (τ : F →ₗ[X.A] C.Germs V) (h : ∀ v, q v = 0 → τ v = 0) :
    ∃ α : N →ₗ[X.A] C.Germs V, ∀ v, α (q v) = τ v := by
  choose s o v e using fun x => (Mod.surjOn_iff q).1 onto x trivial
  choose α d using fun m x n γ => exists_divide (o x m) (τ (v x m) x n γ)
  have key {m w} {a : X.A} (r : q w = a • m) (x n γ) : a • α m x n γ = τ w x n γ := by
    rw [← Point.germ_cancel (o x m), smul_comm, d]
    have := h (a • v x m - (s x m).val • w) (by rw [map_sub, map_smul, map_smul, e, r, smul_comm, sub_self])
    rw [map_sub, sub_eq_zero, map_smul, map_smul] at this
    exact congrFun₃ this x n γ
  refine ⟨⟨⟨α, fun a b => funext₃ fun x n γ => ?_⟩, fun a m => funext₃ fun x n γ => ?_⟩, fun w => funext₃ fun x n γ => (one_smul ..).symm.trans (key (one_smul ..).symm ..)⟩
  · refine (Point.germ_cancel (s := s x a * s x b) (x.isPrime.mul_notMem (o x a) (o x b))).1 ?_
    have ha : q ((s x b).val • v x a) = (s x a * s x b).val • a := by rw [map_smul, e, smul_comm]; exact (mul_smul ..).symm
    have hb : q ((s x a).val • v x b) = (s x a * s x b).val • b := by rw [map_smul, e]; exact (mul_smul ..).symm
    change _ = _ • (α a x n γ + α b x n γ)
    rw [smul_add, key ha, key hb, key (w := (s x b).val • v x a + (s x a).val • v x b) (by rw [map_add, ha, hb, smul_add]), map_add]; rfl
  · refine (Point.germ_cancel (o x m)).1 ((key (m := a • m) (w := a • v x m) (by rw [map_smul, e, smul_comm]) ..).trans ?_)
    rw [map_smul]; exact (congrArg (a • ·) (d ..).symm).trans (smul_comm ..)

structure Image (E : Letters N) where
  M : X.Mod
  flat : X.FlatOn .univ M
  regular : M.IsRegular
  u : (X.const E.U).twist E.deg ⟶ M
  onto : Surjective u.hom
  zero {v} : E.q v = 0 → u v = 0
  desc {V : Type} [AddCommGroup V] [Module X.A V] (β : X.A ⊗[k] E.U →ₗ[X.A] V) : NoTorsion X V → (∀ v, E.q v = 0 → β v = 0) → ∃ σ : M →ₗ[X.A] V, ∀ v, σ (u v) = β v

variable {E : Letters N}

instance [X.Projective] : Nonempty (Image E) := by
  obtain ⟨P⟩ := E.product (M := X.O) flatOn_of_flat (eventually_large.2 fun _ h => h.eventually_good _)
  exact ⟨P.P, P.flat, P.regular, (Mod.tensorRid _).inv ≫ P.u, P.onto.comp (Mod.equiv (Mod.tensorRid _).symm).surjective, P.zero 1, fun β free z =>
    (P.desc ((LinearMap.lsmul X.A _).flip ∘ₗ β) free fun v a h => (congrArg (a • ·) (z v h)).trans (smul_zero _)).imp fun _ h v => (h v 1).trans (one_smul ..)⟩

variable (I : Image E) (p : ℕ) [hp : Fact p.Prime] [CharP k p] (c : X.Form) {x : X.Point} {γ : Γ} {J J' : Ideal X.A} {s s' : X.Form}

def Image.Near (φ : C.Germs I.M) (x : X.Point) (γ : Γ) (J : Ideal X.A) (s : X.A) (v : ℕ → X.A ⊗[k] E.U) : Prop :=
  ∀ᶠ e in atTop, ∀ m, s ^ p ^ e • φ x m γ - 1 ⊗ₜ I.u (v e) ∈ (J.map (X.frobenius p e).ring • ⊤ : Submodule X.A _)

variable {I p} in
theorem Image.Near.mono {φ : C.Germs I.M} {v} (h : I.Near p φ x γ J s.val v) (l : J ≤ J') : I.Near p φ x γ J' s.val v :=
  Eventually.mono h fun _ h m => Submodule.smul_mono_left (Ideal.map_mono l) (h m)

variable [X.Integral]

variable (E) in
structure Letters.Frac (a : X.G) (v : ℕ → X.A ⊗[k] E.U) (z : (words E.U (c.deg - E.deg) p).B) : Prop where
  mem (e) : v e ∈ X.constDeg E.U (p ^ e • a + E.deg)
  frac : (words E.U (c.deg - E.deg) p).IsFrac z a c fun e => letter X E.U (v e)

variable {p c} (O : Ops E (c.deg - E.deg) p)

def Image.IsRoot (φ : C.Germs I.M) (ψ : C.Germs O.B) : Prop := ∀ x γ J [X.Homog J] (s : X.Form) v z, E.Frac p c s.deg v z → I.Near p φ x γ J s.val v →
  ∀ n, s.val • ψ x n γ - 1 ⊗ₜ O.q z ∈ (J • ⊤ : Submodule X.A _)

variable (hc : c.val ∉ X.torsion X.A)

include hc in
theorem Image.exists_frac {a} {P : ℕ → I.M → Prop} {l} (h : ∀ᶠ e in l, ∃ m ∈ I.M.deg (p ^ e • a), P e m) :
    ∃ v z, E.Frac p c a v z ∧ ∀ᶠ e in l, P e (I.u (v e)) := by
  obtain ⟨v, h⟩ := (Filter.skolem (P := fun e (v : X.constDeg E.U (p ^ e • a + E.deg)) => P e (I.u v.1))).1 <| h.mono fun e ⟨m, d, h⟩ =>
    let ⟨v, d, q⟩ := Mod.exists_preimage I.u d (I.onto m); ⟨⟨v, d⟩, (congrArg (P e) q).mpr h⟩
  exact ⟨(v ·), ((words E.U _ p).exists_letters hc (add_sub_cancel ..) fun e => (v e).2).imp fun _ f => ⟨⟨fun e => (v e).2, f⟩, h⟩⟩

variable [X.Projective] [PerfectField k] (sm : X.SmoothAlong C.I) {φ : C.Germs I.M}

include sm

theorem Image.agree [X.Homog J] (hx : x ∈ C.Z) {n : ℕ} (l : C.I ^ n ≤ J) {v v' z z'} (h : I.Near p φ x γ J s.val v) (h' : I.Near p φ x γ J s'.val v')
    (f : E.Frac p c s.deg v z) (f' : E.Frac p c s'.deg v' z') :
    ∃ t : X.Form, t.val ∉ x.ideal ∧ t.val • (s.val • O.q z' - s'.val • O.q z) ∈ (J • ⊤ : Submodule X.A O.B) := by
  obtain ⟨t, ht, H⟩ := ArthurParameters.Near.exists_witness p sm I.flat I.regular hx J (s.deg + s'.deg) 0
  obtain ⟨σ, eq⟩ := I.desc ((Ideal.Quotient.mkₐ X.A E.rel).toLinearMap ∘ₗ letter X E.U) E.noTorsion fun v z =>
    Ideal.Quotient.eq_zero_iff_mem.2 (mul_one (letter X E.U v) ▸ Letters.letter_mem_rel z 1)
  refine ⟨t, ht, ?_⟩
  simp only [← map_smul O.q, ← map_sub O.q]
  refine O.mem_smul (((f'.frac.smul s.mem rfl).sub (f.frac.smul s'.mem (add_comm ..))).smul t.mem rfl) ?_
  filter_upwards [H, h, h'] with e H h h'
  obtain ⟨m, k⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (l.trans (X.le_radical_map_frobenius p e J)) (IsNoetherian.noetherian _)
  have := sub_mem (Submodule.smul_mem _ (s'.val ^ p ^ e) (h (n * m))) (Submodule.smul_mem _ (s.val ^ p ^ e) (h' (n * m)))
  rw [smul_sub, smul_sub, smul_comm (s'.val ^ p ^ e) (s.val ^ p ^ e), sub_sub_sub_cancel_left, ← tmul_smul, ← tmul_smul, ← tmul_sub,
    Point.one_tmul_mem, pow_mul, sup_of_le_right k] at this
  obtain ⟨u, hu, k⟩ := this
  have := Submodule.smul_top_le_comap_smul_top _ σ (H _ (sub_mem (I.M.smul_mem' (X.pow_mem s.mem _) (I.u.map_mem (f'.mem e)) (by module))
    (I.M.smul_mem' (X.pow_mem s'.mem _) (I.u.map_mem (f.mem e)) (by module))) u hu k)
  simpa only [Submodule.mem_comap, map_smul, map_sub, eq, Pi.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using this

include hc

theorem Image.exists_near (hφ : φ ∈ C.formal I.M 0) (y : X.Point) (n : ℕ) (γ : Γ) : ∃ (s : X.Form) (v z : _), s.val ∉ y.ideal ∧ E.Frac p c s.deg v z ∧
    ∀ x ∈ C.Z, x ≤ y → ∀ ε, ε * C.move x y = γ → I.Near p φ x ε (C.I ^ n) s.val v := by
  obtain ⟨s, hs, H⟩ := ArthurParameters.Near.exists_near p sm I.flat I.regular (J := C.I ^ n) (fun x h => x.isPrime.le_of_pow_le h) y 0 0
  simp only [smul_zero, add_zero] at H
  obtain ⟨v, z, f, h⟩ := I.exists_frac hc (H.mono fun _ h => h γ φ hφ)
  exact ⟨s, v, z, hs, f, fun x hx l ε q => h.mono fun _ h => mem_vanishNear.1 h x hx l ε q⟩

theorem Image.exists_isRoot (hφ : φ ∈ C.formal I.M 0) : ∃ ψ ∈ C.formal O.mod 0, I.IsRoot O φ ψ ∧ ∀ χ, I.IsRoot O φ χ → χ = ψ := by
  choose s v z hs f h using I.exists_near (p := p) hc sm hφ
  choose ψ e using fun x n γ => exists_divide (J := C.I ^ n) (hs x n γ) (1 ⊗ₜ O.q (z x n γ))
  have self {x} (hx : x ∈ C.Z) (n γ) := h x n γ x hx le_rfl γ (by rw [C.move_self hx, mul_one])
  have root : I.IsRoot O φ ψ := fun x γ J _ s' v' z' f' h' n => by
    by_cases hx : x ∈ C.Z
    swap; · exact germ_subsingleton hx 0 (s'.val • ψ x n γ - _) ▸ zero_mem _
    rw [← Point.germ_cancel_mem (hs x n γ), smul_sub, smul_comm, e, ← tmul_smul, ← tmul_smul, ← tmul_sub, Point.one_tmul_mem]
    exact I.agree O sm hx le_sup_left (h'.mono le_sup_right) ((self hx n γ).mono le_sup_left) f' (f ..)
  have eq {x : X.Point} {m n} (l : m ≤ n) {a b : x.Germ (C.I ^ m) ⊗[X.A] O.B} (h : a - b ∈ (C.I ^ n • ⊤ : Submodule X.A _)) : a = b :=
    sub_eq_zero.1 (Submodule.smul_le (P := ⊥).2 (fun _ h z _ => (Submodule.mem_bot _).2 (Point.smul_germ (Ideal.pow_le_pow_right l h) z)) h)
  exact ⟨ψ, fun y n γ => ⟨s y n γ, hs y n γ, _, (zero_add (s y n γ).deg).symm ▸ O.q_mem (f y n γ).frac.mem,
    fun x hx l m k ε q => eq k (root _ _ _ _ _ _ (f ..) (h y n γ x hx l ε q) m)⟩, root, fun χ r => germs_ext fun x hx n γ =>
      (Point.germ_cancel (hs x n γ)).1 ((eq le_rfl (r _ _ _ _ _ _ (f ..) (self hx n γ) n)).trans (e ..).symm)⟩

omit hc [X.Integral] in
variable (p) in
theorem Image.exists_piece (hφ : φ ∈ C.formal I.M 0) {T : C.Piece} [X.Homog J] (base : X.zeros J ⊆ T.base) (y : X.Point) : ∃ s : X.Form, s.val ∉ y.ideal ∧
    ∀ e, ∃ m ∈ I.M.deg (p ^ e • s.deg), s.val ^ p ^ e • φ - C.toGerms m ∈ C.vanish _ T (J.map (X.frobenius p e).ring) := by
  let P (e : ℕ) (s : X.Form) := ∃ m ∈ I.M.deg s.deg, s.val • φ - C.toGerms m ∈ C.vanish _ T (J.map (X.frobenius p e).ring)
  have mono {e s t} : s ∣ t → P e s → P e t := fun ⟨u, q⟩ ⟨m, d, h⟩ => ⟨u.val • m, I.M.smul_mem' u.mem d (by rw [q, mul_comm]; rfl), by
    rw [q, mul_comm, Form.val_mul, mul_smul, map_smul, ← smul_sub u.val (s.val • φ)]; exact Submodule.smul_mem _ _ h⟩
  obtain ⟨s, hs, H⟩ := ArthurParameters.Near.exists_piece p sm I.flat I.regular (base.trans T.base_subset) y 0 0
  simp only [smul_zero, add_zero] at H
  obtain ⟨n, (h : ∀ e ≥ n, P e (s ^ p ^ e))⟩ := eventually_atTop.1 (H.mono fun _ h => h T base φ hφ)
  clear H
  induction n generalizing s with
  | zero => exact ⟨s, hs, fun e => h e e.zero_le⟩
  | succ n ih =>
    obtain ⟨t, ht, H⟩ := exists_numerator_at (T := T) (J := J.map (X.frobenius p n).ring) (I.flat.mono (Set.subset_univ _)) (by simpa) hφ y
    rw [zero_add] at H
    refine ih (t * s) (y.isPrime.mul_notMem ht hs) fun e l => ?_
    obtain rfl | l := l.eq_or_lt
    · exact mono (dvd_pow (dvd_mul_right t s) (pow_ne_zero _ hp.out.ne_zero)) H
    · exact mono (pow_dvd_pow_of_dvd (dvd_mul_left s t) _) (h e l)

omit I in
theorem Ops.exists_root : ∃ r : C.Germs N → C.Germs O.B, ∀ φ ∈ C.formal N 0, r φ ∈ C.formal O.mod 0 ∧ (∀ γ, C.shift γ (r φ) = r (C.shift γ φ)) ∧
    ∀ (T : C.Piece) J [X.Homog J], X.zeros J ⊆ T.base → ∀ y : X.Point, ∃ (s : X.Form) (v z : _), s.val ∉ y.ideal ∧ E.Frac p c s.deg v z ∧
      (∀ e, s.val ^ p ^ e • φ - C.toGerms (E.q (v e)) ∈ C.vanish _ T (J.map (X.frobenius p e).ring)) ∧ s.val • r φ - C.toGerms (O.q z) ∈ C.vanish _ T J := by
  obtain ⟨I⟩ : Nonempty (Image E) := inferInstance
  obtain ⟨α, (ha : ∀ v, _ = C.toGerms (I.u v))⟩ := exists_bind E.onto (C.toGerms ∘ₗ I.u.hom) fun v z => show C.toGerms (I.u v) = 0 by rw [I.zero z, map_zero]
  obtain ⟨β, (hb : ∀ v, _ = C.toGerms (E.q v))⟩ := I.desc (C.toGerms ∘ₗ E.q.hom) (noTorsion_germs C N) fun v z => show C.toGerms (E.q v) = 0 by rw [z, map_zero]
  have mem {φ} (h : φ ∈ C.formal N 0) : C.bind α φ ∈ C.formal I.M 0 := add_zero (0 : X.G) ▸ bind_mem (fun l m d y n γ => by
    obtain ⟨s, o, e⟩ := (Mod.surjOn_iff E.q).1 E.onto y trivial m
    obtain ⟨v, d, e⟩ := Mod.exists_preimage E.q (N.smul_mem s.mem d) e
    exact ⟨s, o, _, I.M.mem_of_eq (I.u.map_mem d) (by abel), by rw [← map_smul, ← e, ha]; exact fun _ _ _ _ _ _ _ => rfl⟩) h
  have back (φ) : C.bind β (C.bind α φ) = φ := by
    refine (bind_bind ..).trans (.trans (congrArg (C.bind · φ) ?_) ((mapGerms_eq_bind .id φ).symm.trans (mapGerms_id φ)))
    refine LinearMap.ext fun m => sub_eq_zero.1 (noTorsion_germs C N _ fun x => ((Mod.surjOn_iff E.q).1 E.onto x trivial m).imp fun s ⟨o, v, e⟩ => ⟨o, ?_⟩)
    rw [smul_sub (A := C.Germs _), ← map_smul, ← map_smul, ← e, LinearMap.comp_apply, ha, bind_toGerms, hb]; exact sub_self _
  choose! r f root unique using fun φ h => I.exists_isRoot O hc sm (@mem φ h)
  refine ⟨r, fun φ h => ⟨f φ h, fun γ => unique _ (shift_mem γ h) _ fun x ε J _ s v z fr near => root φ h x (γ * ε) J s v z fr ?_, fun T J _ base y => ?_⟩⟩
  · have : C.shift γ ∘ₗ α = α := LinearMap.ext fun m => sub_eq_zero.1 <| noTorsion_germs C _ _ fun x =>
      ((Mod.surjOn_iff E.q).1 E.onto x trivial m).imp fun s ⟨o, v, e⟩ => ⟨o, by
        rw [smul_sub (A := C.Germs _), ← map_smul, ← map_smul, ← e, LinearMap.comp_apply, ha]; exact sub_self _⟩
    rwa [← this, ← shift_bind] at near
  obtain ⟨s, hs, H⟩ := I.exists_piece p sm (mem h) base y
  obtain ⟨v, z, fr, H⟩ := I.exists_frac hc (eventually_top.2 H)
  refine ⟨s, v, z, hs, fr, fun e => ?_, mem_vanish.2 fun x γ m => root φ h x γ J s v z fr (.of_forall fun e => mem_vanish.1 (H e) x γ m)⟩
  have := bind_mem_vanish β (eventually_top.1 H e)
  rwa [map_sub, map_smul, back, bind_toGerms, hb] at this

end ArthurParameters.Nef
