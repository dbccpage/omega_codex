import Gln.GaussianModel.ArthurParameters.Satake.Composition
import Gln.GaussianModel.ArthurParameters.BottSamelson.PluckerEmbedding
import Gln.GaussianModel.ArthurParameters.Trace.AtiyahBott

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective] {u w : List C.Node} {R : Type} [CommRing R]

variable (w) in
abbrev sc (χ : AddChar (Fin w.length → ℤ) R) : Gal R → Gal R := Word.scale (fun j a => plain _ _ (degrees (Chevalley.slope w) j a)) χ

variable (G w) in
abbrev co (m : Gal k) : (G.B w k).Coords k := (G.model w k).coords m

theorem co_eq_iff {m m' : Gal k} : co G w m = co G w m' ↔ (G.tower w k).Same w.length m m' :=
  ⟨fun e => (G.model w k).same fun f => congr(($e).eval f), fun h => Coords.ext (AlgHom.ext fun f => (G.model w k).le f.2 k _ _ h)⟩

theorem co_sc {m : Gal k} {χ} {v : (G.B w k).Coords k} : co G w (sc w χ m) = v ↔ ∀ g, ∀ b ∈ (G.B w k).deg g, v.eval b = χ g * (co G w m).eval b :=
  by
  have e (g) (b : (G.B w k).A) (h : b ∈ (G.B w k).deg g) : (co G w (sc w χ m)).eval b = χ g * (co G w m).eval b := h k χ m
  refine ⟨by rintro rfl; exact e, fun h => Coords.ext (AlgHom.ext fun b => ?_)⟩
  induction b using DirectSum.Decomposition.inductionOn (G.B w k).deg with
  | zero => rw [map_zero, map_zero]
  | homogeneous b => rw [e _ _ b.2, h _ _ b.2]
  | add _ _ a b => rw [map_add, map_add, a, b]

theorem co_map [Algebra k R] {m : Gal R} {l : (G.B w k).A →ₐ[k] R} (h : ∀ f : (G.model w k).A, Word.value m f.1 = l f) {φ : R →ₐ[k] k} {v : (G.B w k).Coords k}
    (e : v.eval = φ.comp l) : co G w (m.map φ) = v := Coords.ext (e ▸ AlgHom.ext fun f => (map_value φ m f.1).symm.trans (congrArg φ (h f)))

variable (G u w) in
theorem exists_mor (F : Gal k → Gal k) (e : (Fin w.length → ℤ) →+ Fin u.length → ℤ)
    (same : ∀ m m', (G.tower u k).Same u.length m m' → (G.tower w k).Same w.length (F m) (F m'))
    (scale : ∀ χ m, (G.tower w k).Same w.length (sc w (χ.compAddMonoidHom e) (F m)) (F (sc u χ m)))
    (reg : ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra k R] (m : Gal R), ∃ m' : Gal R, ∀ φ : R →ₐ[k] k, (G.tower w k).Same w.length (F (m.map φ)) (m'.map φ)) :
    ∃ f : Mor (G.B u k) (G.B w k), f.deg = e ∧ ∀ m, f.cone (co G u m) = co G w (F m) := by
  choose s hs using (G.model u k).coords_surjective (K := k)
  obtain ⟨Φ, h⟩ : ∃ Φ : _ → _, ∀ m, Φ (co G u m) = co G w (F m) := ⟨fun v => co G w (F (s v)), fun m => co_eq_iff.2 (same _ _ (co_eq_iff.1 (hs _)))⟩
  refine (exists_isLift (e := e) (Φ := Φ) isUpperSet_univ fun t => ⟨fun {v _} χ _ a => ?_, fun R _ _ _ _ l top _ => ?_⟩).elim fun f l => ⟨⟨f, e, Φ, l⟩, rfl, h⟩
  · obtain ⟨m, rfl⟩ := (G.model u k).coords_surjective v
    rw [← co_sc.2 a, h, h]
    exact co_sc.1 (co_eq_iff.2 (scale χ m)) _ _ t.mem
  obtain ⟨m, a⟩ := (G.model u k).lift l top
  obtain ⟨m', b⟩ := reg R m
  exact ⟨Word.value m' t.val.1, fun φ v q => by rw [← co_map a q, h, co_eq_iff.2 (b φ), map_value]; rfl⟩

theorem Mor.apply_pt {f : Mor (G.B u k) (G.B w k)} {m m'} (h : f.cone (co G u m) = co G w m') : f (pt G u m) = pt G w m' := (f.pt_cone _).symm.trans congr(($h).pt)

@[simps] def reindex {d d' : ℕ} (f : ℕ → ℕ) : (Fin d → ℤ) →+ Fin d' → ℤ where
  toFun g i := if h : f i < d then g ⟨_, h⟩ else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext i; by_cases h : f i < d <;> simp [h]

theorem reindex_unit {d d' j} (l : j < d) : reindex (d := d) (d' := d') id (unit j) = unit j := by ext; simp [unit]; grind

theorem degrees_apply (w : List C.Node) (d j a i) : plain _ d (degrees (Chevalley.slope w) j a) i =
    (if i.1 = j then 1 else 0) + if a = 1 ∧ i < j then w[j]?.elim 0 fun s => s.aff.root.wt ⬝ᵥ w[i.1]?.elim 0 (·.aff.root.co) else 0 := by
  fin_cases a <;> simp [plain, degrees, Chevalley.slope, Pi.single_apply]
  cases w[j]? <;> split_ifs <;> simp [Chevalley.rootDeg, Chevalley.charDeg, *]

variable (G k) in
theorem exists_pre (h : u <+: w) : ∃ f : Mor (G.B w k) (G.B u k), f.deg = reindex id ∧ ∀ m, f.cone (co G w m) = co G u m := by
  obtain ⟨w, rfl⟩ := h
  refine exists_mor G _ u id _ (fun m m' h => (G.same_iff le_rfl).2 fun j l => ?_) (fun χ m => .of_eq fun j l => ?_) fun _ _ _ _ m => ⟨m, fun _ => .of_eq fun _ _ => rfl⟩
  · simpa only [G.chamber_append_left _ _ _ l] using! (G.same_iff le_rfl).1 h j (by simp; omega)
  have (a : Fin 2) : reindex id (plain _ u.length (degrees (Chevalley.slope u) j a)) = plain _ (u ++ w).length (degrees (Chevalley.slope (u ++ w)) j a) := by
    ext i
    simp only [reindex_apply, degrees_apply, id, List.getElem?_append_left l]
    by_cases h : i.1 < u.length
    · simp only [h, ↓reduceDIte, List.getElem?_append_left h]
    · simp [h, show i.1 ≠ j by omega, show ¬i.1 < j by omega]
  simp only [sc, Word.scale, AddChar.compAddMonoidHom_apply, map_neg, this, id]

def pre (h : u <+: w) : Mor (G.B w k) (G.B u k) := (exists_pre k G h).choose

abbrev start (u w : List C.Node) : Mor (G.B (u ++ w) k) (G.B u k) := pre (u.prefix_append w)

theorem pre_cone (h : u <+: w) (m : Gal k) : (pre h).cone (co G w m) = co G u m := (exists_pre k G h).choose_spec.2 m
@[simp] theorem pre_pt (h : u <+: w) (m : Gal k) : (pre h).toFun (pt G w m) = pt G u m := Mor.apply_pt (pre_cone h m)

theorem pre_deg (h : u <+: w) {j} (l : j < u.length) : (pre (G := G) (k := k) h).deg (unit j) = unit j :=
  congr($((exists_pre k G h).choose_spec.1) _).trans (reindex_unit l)

theorem chamber_prefix_map (h : u <+: w) {j} (l : j ≤ u.length) {x : (G.B w k).Point} (c : IsMax x) : ch j ((pre h).toFun x) = ch j x := by
  obtain ⟨⟨m, rfl⟩, w, rfl⟩ := And.intro (exists_pt c) h
  rw [pre_pt, chamber_point l, chamber_point (l.trans h.length_le), G.chamber_append_left _ _ _ l]

def cons (c : SL(2, R)) (m : Gal R) : Gal R | 0 => c | j + 1 => m j

theorem chamber_cons (s c) (m : Gal R) (j) : G.chamber (s :: w) (cons c m) (j + 1) = G.loopSL s.aff c * G.chamber w m j := by
  induction j with
  | zero => simp [Chevalley.chamber, Chevalley.step, cons]
  | succ j h => rw [Chevalley.chamber, h, mul_assoc]; rfl

theorem sc_cons (s c χ) (m : Gal R) : ∀ j < w.length + 1, sc (s :: w) (χ.compAddMonoidHom (reindex (· + 1))) (cons c m) j = cons c (sc w χ m) j
  | 0, _ => by
    have (a : Fin 2) : reindex (d' := w.length) (· + 1) (plain _ (s :: w).length (degrees (Chevalley.slope (s :: w)) 0 a)) = 0 := by ext; simp [degrees_apply]
    apply SL2.ext <;> simp only [sc, Word.scale, AddChar.compAddMonoidHom_apply, map_neg, this, cons] <;> simp
  | j + 1, _ => by
    have (a : Fin 2) : reindex (· + 1) (plain _ (s :: w).length (degrees (Chevalley.slope (s :: w)) (j + 1) a)) = plain _ w.length (degrees (Chevalley.slope w) j a) := by
      ext; simp [degrees_apply]
    simp only [sc, Word.scale, AddChar.compAddMonoidHom_apply, map_neg, this, cons]

variable (G w) in
theorem exists_prepend (s) (c : SL(2, k)) : ∃ f : Mor (G.B w k) (G.B (s :: w) k), f.deg = reindex (· + 1) ∧ ∀ m, f.cone (co G w m) = co G _ (cons c m) := by
  refine exists_mor G _ _ _ _ (fun m m' h => (G.same_iff le_rfl).2 ?_) (fun χ m => .of_eq (sc_cons s c χ m)) fun R _ _ _ m => ⟨cons (c.map (algebraMap k R)) m, fun φ => ?_⟩
  · rintro (_ | j) l
    exacts [by simp, by simpa [chamber_cons, mul_assoc] using (G.same_iff le_rfl).1 h j (by simpa using l)]
  · exact co_eq_iff.1 (congrArg _ (by ext (_ | j) <;> simp [cons]))

def prepend (s : C.Node) (w : List C.Node) (c : SL(2, k)) : Mor (G.B w k) (G.B (s :: w) k) := (exists_prepend G w s c).choose

theorem prepend_cone (s c) (m : Gal k) : (prepend s w c).cone (co G w m) = co G _ (cons c m) := (exists_prepend G w s c).choose_spec.2 m
@[simp] theorem prepend_pt (s c) (m : Gal k) : (prepend s w c).toFun (pt G w m) = pt G _ (cons c m) := Mor.apply_pt (prepend_cone s c m)
theorem prepend_deg (s c) : (prepend (G := G) (k := k) s w c).deg = reindex (· + 1) := (exists_prepend G w s c).choose_spec.1

theorem chamber_succ_prepend (s c) {j} (l : j ≤ w.length) {x : (G.B w k).Point} (h : IsMax x) : ch (j + 1) ((prepend s w c).toFun x) = G.loopSL s.aff c • ch j x := by
  obtain ⟨m, rfl⟩ := exists_pt h
  rw [prepend_pt, chamber_point l, chamber_point (by simpa), chamber_cons]; rfl

variable (k) in
structure Frob where
  (p e : ℕ)
  [prime : Fact p.Prime]
  [char : CharP k p]
  pos : 0 < e

namespace Frob
variable (F : Frob k)

def q : ℕ := F.p ^ F.e
def σ : k →+* k := haveI := F.prime; haveI := F.char; iterateFrobenius k F.p F.e

theorem σ_apply (a) : F.σ a = a ^ F.q := rfl
theorem one_lt : 1 < F.q := Nat.one_lt_pow F.pos.ne' F.prime.1.one_lt

variable (G w) in
theorem exists_mor : ∃ f : Mor (G.B w k) (G.B w k), f.deg = nsmulAddMonoidHom F.q ∧ ∀ m, f.cone (co G w m) = co G w (m.map F.σ) := by
  refine Trace.exists_mor G w w _ _ (fun m m' h j l => ?_) (fun χ m => .of_eq fun j _ => ?_) fun R _ _ _ m => ?_
  · exact ⟨congr(F.σ $((h j l).1)), by simpa [Chevalley.tower, G.map_coef] using congr(F.σ $((h j l).2))⟩
  · apply SL2.ext <;> simp [Word.scale, σ_apply, AddChar.map_nsmul_eq_pow, AddChar.map_neg_eq_inv, mul_pow, -nsmul_eq_mul, -smul_neg]
  have := F.prime; have := F.char
  have := charP_of_injective_algebraMap (algebraMap k R).injective F.p
  exact ⟨m.map (iterateFrobenius R F.p F.e), fun φ => .of_eq fun _ _ => by ext; simp [σ, iterateFrobenius_def]⟩

def mor (w : List C.Node) : Mor (G.B w k) (G.B w k) := (F.exists_mor G w).choose

theorem mor_cone (m : Gal k) : (F.mor w).cone (co G w m) = co G w (m.map F.σ) := (F.exists_mor G w).choose_spec.2 m
@[simp] theorem mor_pt (m : Gal k) : (F.mor w).toFun (pt G w m) = pt G w (m.map F.σ) := Mor.apply_pt (F.mor_cone m)
@[simp] theorem mor_deg (g) : (F.mor (G := G) w).deg g = F.q • g := congr($((F.exists_mor G w).choose_spec.1) g)

def act : GL n k⸨X⸩ ⧸ G.I (Chevalley.loop k) → GL n k⸨X⸩ ⧸ G.I (Chevalley.loop k) :=
  Quotient.map' (Matrix.GeneralLinearGroup.map (Chevalley.Loop.map F.σ)) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]; exact (Chevalley.Loop.maps F.σ).mem_group G h

theorem act_chamber (m j) : F.act (G := G) (G.chamber w m j) = G.chamber w (m.map F.σ) j := congrArg _ (G.map_chamber ..)

theorem chamber_mor_eq_act {j} (l : j ≤ w.length) {x : (G.B w k).Point} (c : IsMax x) : ch j ((F.mor w).toFun x) = F.act (ch j x) := by
  obtain ⟨m, rfl⟩ := exists_pt c
  rw [mor_pt, chamber_point l, chamber_point l, act_chamber]

end Frob
end ArthurParameters.Trace
