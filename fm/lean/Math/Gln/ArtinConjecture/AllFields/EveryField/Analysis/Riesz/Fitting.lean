import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
noncomputable section
namespace ArtinAllFields.EF.An.RieszTheory
open Module Function
variable {Q H H' H'' ι : Type} [CommRing Q] [AddCommGroup H] [Module Q H] [AddCommGroup H'] [Module Q H'] [AddCommGroup H''] [Module Q H'']
  {t : End Q H} {t' : End Q H'} {t'' : End Q H''} {f : H →ₗ[Q] H'} {g : H' →ₗ[Q] H''} {v : H}

def nil (t : End Q H) : Submodule Q H := t.maxGenEigenspace 0

theorem mem_nil : v ∈ nil t ↔ ∃ n : ℕ, (t ^ n) v = 0 := by simp [nil, End.mem_maxGenEigenspace]

theorem sc_pow (h : Semiconj f t t') (n : ℕ) (v) : f ((t ^ n) v) = (t' ^ n) (f v) := by
  rw [End.coe_pow, End.coe_pow]; exact h.iterate_right n v

theorem map_nil (h : Semiconj f t t') (m : v ∈ nil t) : f v ∈ nil t' := mem_nil.2 ((mem_nil.1 m).imp fun n e => by rw [← sc_pow h, e, map_zero])

theorem nil_of_pow (n : ℕ) (m : (t ^ n) v ∈ nil t) : v ∈ nil t := (mem_nil.1 m).elim fun k e => mem_nil.2 ⟨k + n, by rwa [pow_add]⟩

structure Fit (t : End Q H) : Prop where
  fg : (nil t).FG
  div : ∀ v, ∃ w, v - t w ∈ nil t

theorem Fit.pow (h : Fit t) (n : ℕ) (v) : ∃ w, v - (t ^ n) w ∈ nil t := by
  induction n generalizing v with
  | zero => exact ⟨v, by simp⟩
  | succ n ih =>
    obtain ⟨a, m⟩ := h.div v
    obtain ⟨w, k⟩ := ih a
    exact ⟨w, by simpa [pow_succ'] using add_mem m (map_nil (f := t) (t' := t) (fun _ => rfl) k)⟩

variable [IsArtinianRing Q]

theorem unif {N : Submodule Q H} (h : N.FG) (t : End Q H) : ∃ n : ℕ, ∀ v ∈ N, v ∈ nil t → (t ^ n) v = 0 := by
  obtain ⟨s, e⟩ : (N ⊓ nil t).FG := h.of_le inf_le_left
  choose! n z using fun v (m : v ∈ s) => mem_nil.1 (e.le (Submodule.subset_span m)).2
  have : N ⊓ nil t ≤ LinearMap.ker (t ^ s.sup n) := e ▸ Submodule.span_le.2 fun v m => End.pow_map_zero_of_le (s.le_sup m) (z v m)
  exact ⟨_, fun v a b => this ⟨a, b⟩⟩

theorem Fit.of_finite [Module.Finite Q H] (t : End Q H) : Fit t := by
  refine ⟨IsNoetherian.noetherian _, fun v => ?_⟩
  obtain ⟨n, h⟩ := IsArtinian.monotone_stabilizes t.iterateRange
  have e : LinearMap.range (t ^ n) = LinearMap.range (t ^ (n + 1)) := h _ n.le_succ
  obtain ⟨w, e⟩ := e.le ⟨v, rfl⟩
  exact ⟨w, mem_nil.2 ⟨n, by rw [map_sub, ← e]; exact sub_self _⟩⟩

theorem Fit.of_pow {m : ℕ} {a b : End Q H} (l : t ^ (m + 1) * a = t ^ m) (r : b * t ^ (m + 1) = t ^ m) (fg : (LinearMap.ker t).FG) : Fit t := by
  have k (n : ℕ) : (LinearMap.ker (t ^ n)).FG := by
    induction n with
    | zero => exact Submodule.fg_bot
    | succ n ih => exact Submodule.fg_of_fg_map_of_fg_inf_ker t (ih.of_le (Submodule.map_le_iff_le_comap.2 le_rfl)) (fg.of_le inf_le_right)
  refine ⟨(k m).of_le fun v h => ?_, fun v => ⟨a v, mem_nil.2 ⟨m, by rw [map_sub, sub_eq_zero]; exact congr($l v).symm⟩⟩⟩
  have e (n : ℕ) : b ^ n * t ^ m * t ^ n = t ^ m := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' t, ← mul_assoc, mul_assoc _ _ t, ← pow_succ, pow_succ b, mul_assoc _ b, r, ih]
  obtain ⟨n, z⟩ := mem_nil.1 h
  rw [LinearMap.mem_ker, ← e n, End.mul_apply, z, map_zero]

section
variable (ex : Exact f g) (a : Semiconj f t t') (b : Semiconj g t' t'')
include ex a b

theorem Fit.ker (inj : Injective f) (h : Fit t') (k : Fit t'') : Fit t := by
  refine ⟨Submodule.fg_of_fg_map_injective f inj (h.fg.of_le (Submodule.map_le_iff_le_comap.2 fun _ => map_nil a)), fun v => ?_⟩
  obtain ⟨n, z⟩ := unif k.fg t''
  obtain ⟨w, m⟩ := h.pow (n + 1) (f v)
  have : g w ∈ nil t'' := nil_of_pow (n + 1) (by simpa [ex.apply_apply_eq_zero, sc_pow b] using map_nil b m)
  obtain ⟨u, e⟩ := (ex _).1 ((sc_pow b n w).trans (z _ this this))
  refine ⟨u, mem_nil.2 ((mem_nil.1 m).imp fun j z => inj ?_)⟩
  rw [pow_succ'] at z
  rwa [sc_pow a, f.map_sub, a u, e, map_zero]

theorem Fit.coker (su : Surjective g) (h : Fit t) (k : Fit t') : Fit t'' := by
  refine ⟨(k.fg.map g).of_le (su.forall.2 fun v m => ?_), su.forall.2 fun v => (k.div v).elim fun w m => ⟨g w, by simpa [b w] using map_nil b m⟩⟩
  obtain ⟨n, z⟩ := mem_nil.1 m
  obtain ⟨u, e⟩ := (ex _).1 ((sc_pow b n v).trans z)
  obtain ⟨w, m⟩ := h.pow n u
  exact ⟨v - f w, nil_of_pow n (by simpa [e, sc_pow a] using map_nil a m), by simp [ex.apply_apply_eq_zero]⟩
end

theorem Fit.lift (h : Fit t) (a : Semiconj f t t') (fg : (LinearMap.range f ⊓ nil t').FG) (m : f v ∈ nil t') : ∃ u ∈ nil t, f u = f v := by
  obtain ⟨n, z⟩ := unif fg t'
  obtain ⟨w, k⟩ := h.pow n v
  have : f w ∈ nil t' := nil_of_pow n (by simpa [sc_pow a] using sub_mem m (map_nil a k))
  exact ⟨_, k, by rw [map_sub, sc_pow a, z _ ⟨⟨w, rfl⟩, this⟩ this, sub_zero]⟩

variable {T : ι → End Q H} {T' : ι → End Q H'} {T'' : ι → End Q H''} {w : FreeAlgebra Q ι} {ε : End Q H} {ε' : End Q H'} {ε'' : End Q H''}

omit [IsArtinianRing Q] in
theorem sc_lift (h : ∀ a, Semiconj f (T a) (T' a)) (w) : Semiconj f (FreeAlgebra.lift Q T w) (FreeAlgebra.lift Q T' w) := by
  induction w with
  | grade0 r => exact fun v => by simp
  | grade1 a => simpa using h a
  | mul a b x y => exact fun v => by simp [x _, y _]
  | add a b x y => exact fun v => by simp [x _, y _]

variable (w T) in
structure Fits : Prop where
  comm : ∀ a b, Semiconj (T a) (T b) (T b)
  fittingLift : Fit (FreeAlgebra.lift Q T w)

variable (w T) in
def core (s : Finset ι) : Submodule Q H := nil (FreeAlgebra.lift Q T w) ⊓ s.inf fun a => nil (T a)

omit [IsArtinianRing Q] in
theorem map_core (h : ∀ a, Semiconj f (T a) (T' a)) {s} (m : v ∈ core T w s) : f v ∈ core T' w s :=
  ⟨map_nil (sc_lift h w) m.1, Submodule.mem_finsetInf.2 fun a k => map_nil (h a) (Submodule.mem_finsetInf.1 m.2 a k)⟩

theorem Fits.lift (h : Fits T w) (k : Fits T' w) (c : ∀ a, Semiconj f (T a) (T' a)) {s} (m : f v ∈ core T' w s) : ∃ u ∈ core T w s, f u = f v := by
  induction s using Finset.cons_induction with
  | empty => exact (h.fittingLift.lift (sc_lift c w) (k.fittingLift.fg.of_le inf_le_right) m.1).imp fun _ e => ⟨⟨e.1, trivial⟩, e.2⟩
  | cons a s _ ih =>
    rw [core, Finset.inf_cons] at m ⊢
    obtain ⟨u, n, e⟩ := ih ⟨m.1, m.2.2⟩
    have : Module.Finite Q (core T w s) := .of_fg (h.fittingLift.fg.of_le inf_le_left)
    obtain ⟨x, z, e'⟩ := (Fit.of_finite (H := core T w s) ((T a).restrict fun _ => map_core (h.comm a))).lift (f := f ∘ₗ (core T w s).subtype) (t' := T' a) (v := ⟨u, n⟩)
      (fun v => c a v.1) ((Submodule.fg_range _).of_le inf_le_left) (show f u ∈ _ from e ▸ m.2.1)
    exact ⟨x, ⟨x.2.1, map_nil (f := (core T w s).subtype) (t' := T a) (fun _ => by rfl) z, x.2.2⟩, e'.trans e⟩

variable [Fintype ι]

variable (w T ε) in
def CoreLeNilpotentPart : Prop := core T w .univ ≤ nil ε

theorem Fits.dead (h : Fits T w) (e : ∀ a, Semiconj ε (T a) (T a)) {k} (ex : Exact (T k) f) (c : ∀ a, Semiconj f (T a) (T' a)) (c' : Semiconj f ε ε') (d : CoreLeNilpotentPart T' w ε') :
    CoreLeNilpotentPart T w ε := fun v m => by
  have key (n : ℕ) : ∃ j : ℕ, ∃ u ∈ core T w .univ, (ε ^ j) v = (T k ^ n) u := by
    induction n with
    | zero => exact ⟨0, v, m, rfl⟩
    | succ n ih =>
      obtain ⟨j, u, m, q⟩ := ih
      obtain ⟨i, z⟩ := mem_nil.1 (d (map_core c m))
      obtain ⟨x, r⟩ := (ex _).1 ((sc_pow c' i u).trans z)
      have s (a) : Semiconj (ε ^ i) (T a) (T a) := fun v => (sc_pow (f := T a) (fun v => (e a v).symm) i v).symm
      obtain ⟨y, m, r'⟩ := h.lift h (h.comm k) (v := x) (r ▸ map_core s m)
      exact ⟨i + j, y, m, by rw [pow_add, End.mul_apply, q, sc_pow (s k), ← r, ← r']; rfl⟩
  obtain ⟨n, z⟩ := unif h.fittingLift.fg (T k)
  obtain ⟨j, u, m, q⟩ := key n
  exact mem_nil.2 ⟨j, q.trans (z u m.1 (Submodule.mem_finsetInf.1 m.2 k (Finset.mem_univ k)))⟩

theorem Fits.onto (h : Fits T w) (k : Fits T' w) (ex : Exact f g) (a : ∀ a, Semiconj f (T a) (T' a)) (b : ∀ a, Semiconj g (T' a) (T'' a)) (c : Semiconj g ε' ε'')
    (e : ∀ a, Semiconj ε' (T' a) (T' a)) (d : CoreLeNilpotentPart T'' w ε'') {v} (m : v ∈ core T' w .univ) : ∃ j : ℕ, ∃ u ∈ core T w .univ, f u = (ε' ^ j) v := by
  obtain ⟨j, z⟩ := mem_nil.1 (d (map_core b m))
  obtain ⟨x, r⟩ := (ex _).1 ((sc_pow c j v).trans z)
  exact ⟨j, r ▸ h.lift k a (v := x) (r ▸ map_core (fun a v => (sc_pow (f := T' a) (fun v => (e a v).symm) j v).symm) m)⟩

end ArtinAllFields.EF.An.RieszTheory
