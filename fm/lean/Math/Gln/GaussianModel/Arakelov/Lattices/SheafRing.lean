import Gln.GaussianModel.Arakelov.Lattices.RanksAndHeights
import Gln.GaussianModel.Foundations.Sheaves.Basic

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Sheaf Function
open scoped ENNReal
variable [Ground]

structure AdditiveSheafSize where
  of {ι : Type} [Finite ι] : L.Sheaf ι → L.Sheaf ι → ℝ≥0∞
  self {ι : Type} [Finite ι] (F : L.Sheaf ι) : of F F = 0
  self_inf {ι : Type} [Finite ι] (F G : L.Sheaf ι) : of F (F ⊓ G) = of F G
  add_of_le {ι : Type} [Finite ι] {F G H : L.Sheaf ι} : G ≤ F → H ≤ G → of F G + of G H = of F H
  map_left {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) (G) : of (F.map f) G = of F (G.comap f)

variable {ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] {Y : L.Sheaf κ} {Z : L.Sheaf ν} {X F F' G G' : L.Sheaf ι} {m m' : Mat κ ι} {n : Mat ν κ}

namespace AdditiveSheafSize
variable (μ : AdditiveSheafSize)

theorem eq_zero (h : F ≤ G) : μ.of F G = 0 := by rw [← μ.self_inf, inf_eq_left.2 h, μ.self]

theorem anti (h : G' ≤ G) : μ.of F G ≤ μ.of F G' := by
  rw [← μ.self_inf, ← μ.self_inf F G', ← μ.add_of_le inf_le_left (inf_le_inf_left F h)]; exact le_self_add

theorem sup_self (F G : L.Sheaf ι) : μ.of (F ⊔ G) G = μ.of F G := by
  have a : (F.prod G).map (.fst + .snd) = F ⊔ G := by
    ext x; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup, Lin.Sub.mem_prod]
    exact ⟨fun ⟨_, h, e⟩ => ⟨_, h.1, _, h.2, by simpa using e⟩, fun ⟨u, p, v, q, e⟩ => ⟨Sum.elim u v, ⟨p, q⟩, by simpa⟩⟩
  have b : (F.prod G).map .fst = F := by simp
  conv_rhs => rw [← b, μ.map_left, ← μ.self_inf]
  rw [← a, μ.map_left, ← μ.self_inf]
  congr 1; ext; simp +contextual [add_mem_cancel_right, -Pi.add_apply]

theorem sup_left (F F' G : L.Sheaf ι) : μ.of (F ⊔ F') G = μ.of F G + μ.of F' (F ⊔ G) := by
  rw [← μ.sup_self F, ← μ.sup_self F', add_comm, μ.add_of_le le_sup_right le_sup_right, ← sup_assoc, μ.sup_self, sup_comm]

theorem mono (h : F ≤ F') : μ.of F G ≤ μ.of F' G := by rw [← sup_eq_right.2 h, μ.sup_left]; exact le_self_add

theorem triangle (F G H : L.Sheaf ι) : μ.of F H ≤ μ.of F G + μ.of G H := by
  grw [μ.mono (le_sup_right (a := G)), μ.sup_left, μ.anti (le_sup_left (a := G) (b := H)), add_comm]

theorem map_le (f : Mat ι κ) (F G : L.Sheaf ι) : μ.of (F.map f) (G.map f) ≤ μ.of F G := (μ.map_left ..).trans_le (μ.anti (Lin.Sub.map_le_iff.1 le_rfl))
end AdditiveSheafSize

def Index : Type := (Σ n, L.Sheaf (Fin n)) × ℕ

abbrev Big := Index →₀ Tame

def code (X : L.Sheaf ι) : ι ↪ Index :=
  ⟨fun i => (⟨_, X.reindex (Finite.equivFin ι)⟩, Finite.equivFin ι i), fun _ _ h => (Finite.equivFin ι).injective (Fin.ext congr($h.2))⟩

@[irreducible] def inc (X : L.Sheaf ι) : (ι → Tame) →ₗ[Tame] Big := letI := Fintype.ofFinite ι; emb (code X)

@[irreducible] def proj (X : L.Sheaf ι) : Big →ₗ[Tame] ι → Tame := (GaussianCohomology.exists_retraction_of_fg (fg_vectors (isBundle_sat X))).choose ∘ₗ coords (code X)

theorem proj_mem (X : L.Sheaf ι) (p) : proj X p ∈ vectors (sat X) := by
  unfold proj; exact (GaussianCohomology.exists_retraction_of_fg (fg_vectors (isBundle_sat X))).choose_spec.1 _

theorem proj_eq {p} (h : coords (code X) p ∈ vectors (sat X)) : proj X p = coords (code X) p := by
  unfold proj; exact (GaussianCohomology.exists_retraction_of_fg (fg_vectors (isBundle_sat X))).choose_spec.2 _ h

theorem inc_apply (u) : ⇑(inc X u) = extend (code X) u 0 := funext fun j => by
  let _ := Fintype.ofFinite ι
  unfold inc
  by_cases! h : ∃ i, code X i = j
  · obtain ⟨i, rfl⟩ := h; simp [(code X).injective.extend_apply]
  · simp [emb_of_ne _ h, h]

theorem proj_inc {u} (h : u ∈ vectors (sat X)) : proj X (inc X u) = u :=
  have e : coords (code X) (inc X u) = u := by simp [inc_apply, (code X).injective.extend_apply]
  (proj_eq (by rwa [e])).trans e

structure Into (Y : L.Sheaf κ) (X : L.Sheaf ι) (m : Mat κ ι) : Prop where
  mem : ∀ y ∈ Y, m.app y ∈ X

theorem Into.le (h : Into Y X m) : Y.map m ≤ X := Lin.Sub.map_le_iff.2 h.1
theorem Into.comp (h : Into Y X m) (k : Into Z Y n) : Into Z X (m.comp n) := ⟨fun z i => by simpa using h.1 _ (k.1 z i)⟩
theorem Into.one (X : L.Sheaf ι) : Into X X 1 := ⟨by simp⟩
theorem Into.top (Y) (m : Mat κ ι) : Into Y ⊤ m := ⟨by simp⟩

theorem Into.vectors (h : Into Y X m) {u} (k : u ∈ vectors (sat Y)) : m.app u ∈ vectors (sat X) := by
  simpa [vectors_comap] using vectors_mono (sat.mono (Lin.Sub.map_le_iff.1 h.le)) k

theorem eqOn_vectors : (∀ u ∈ vectors (sat Y), m.app u = m'.app u) ↔ ∀ y ∈ Y, m.app y = m'.app y := by
  have := (vectors_le_iff (isBundle_sat Y)).trans (le_sheaf_iff (Bdl.comap (f := m - m') Bdl.bot)).symm
  rw [vectors_comap, sheaf_comap _ Bdl.bot] at this
  simpa [SetLike.le_def, sub_eq_zero, -Pi.sub_apply] using this

theorem exists_overlap (Y : L.Sheaf κ) (X : L.Sheaf ι) : ∃ m, Into Y X m ∧ ∀ u ∈ vectors (sat Y), proj X (inc Y u) = m.app u := by
  let m : Mat κ ι := .comp (.pull (code X)) (.extend (code Y))
  have e (u) : coords (code X) (inc Y u) = m.app u := by simp [m, inc_apply]
  suffices h : Into Y X m from ⟨m, h, fun u k => (proj_eq (e u ▸ h.vectors k)).trans (e u)⟩
  refine ⟨fun y h => ?_⟩
  have all (A : Σ n, L.Sheaf (Fin n)) : (fun i : Fin A.1 => extend (code Y) y 0 (A, i.1)) ∈ A.2 := by
    by_cases k : ⟨_, Y.reindex (Finite.equivFin κ)⟩ = A
    · subst k; exact Lin.Sub.mem_reindex.2 ((extend_comp (code Y).injective y 0).symm ▸ h :)
    · convert zero_mem A.2; exact extend_apply' _ _ _ fun ⟨_, e⟩ => k congr($e.1)
  simpa [m] using! Lin.Sub.mem_reindex.1 (all ⟨_, X.reindex (Finite.equivFin ι)⟩)

def arrows : Subring (Module.End Tame Big)ᵐᵒᵖ :=
  .closure {a | ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (X : L.Sheaf ι) (Y : L.Sheaf κ) (m : _), Into Y X m ∧ a = .op (inc X ∘ₗ ofIntMatrix m ∘ₗ proj Y)}

def Arrows : Type := arrows deriving Ring

def Arrows.val (a : Arrows) : Module.End Tame Big := a.1.unop

open Classical in
def gen (Y : L.Sheaf κ) (X : L.Sheaf ι) (m : Mat κ ι) : Arrows :=
  ⟨.op (if Into Y X m then inc X ∘ₗ ofIntMatrix m ∘ₗ proj Y else 0), by
    split_ifs with h; exacts [Subring.subset_closure ⟨ι, κ, ‹_›, ‹_›, X, Y, m, h, rfl⟩, zero_mem arrows]⟩

theorem gen_apply (h : Into Y X m) (p) : (gen Y X m).val p = inc X (m.app (proj Y p)) := by simp [gen, Arrows.val, h]

theorem Arrows.ext {a b : Arrows} (h : ∀ p, a.val p = b.val p) : a = b := Subtype.ext (MulOpposite.unop_injective (LinearMap.ext h))

@[elab_as_elim] theorem Arrows.induction {p : Arrows → Prop}
    (arrow : ∀ {ι κ : Type} [Finite ι] [Finite κ] (X : L.Sheaf ι) (Y : L.Sheaf κ) m, Into Y X m → p (gen Y X m))
    (one : p 1) (neg : ∀ a, p a → p (-a)) (add : ∀ a b, p a → p b → p (a + b)) (mul : ∀ a b, p a → p b → p (a * b)) (a) : p a := by
  refine Subring.closure_induction (p := fun a h => p ⟨a, h⟩) ?_ (add_neg_cancel (1 : Arrows) ▸ add _ _ one (neg _ one) : p 0) one
    (fun _ _ _ _ => add _ _) (fun _ _ => neg _) (fun _ _ _ _ => mul _ _) a.2
  rintro _ ⟨_, _, _, _, X, Y, m, i, rfl⟩
  exact (congrArg p (ext (gen_apply i))).mp (arrow X Y m i)

theorem gen_congr (h : Into Y X m) (e : ∀ y ∈ Y, m.app y = m'.app y) : gen Y X m = gen Y X m' := Arrows.ext fun p => by
  rw [gen_apply h, gen_apply ⟨fun y k => e y k ▸ h.1 y k⟩, eqOn_vectors.2 e _ (proj_mem Y p)]

theorem gen_mul (h : Into Y X m) (k : Into Z Y n) : gen Z Y n * gen Y X m = gen Z X (m.comp n) := Arrows.ext fun p => by
  change (gen Y X m).val ((gen Z Y n).val p) = _
  rw [gen_apply h, gen_apply k, gen_apply (h.comp k), proj_inc (k.vectors (proj_mem Z p))]; simp

theorem gen_add (h : Into Y X m) (k : Into Y X m') : Into Y X (m + m') ∧ gen Y X (m + m') = gen Y X m + gen Y X m' :=
  have i : Into Y X (m + m') := ⟨fun y p => by simpa using add_mem (h.1 y p) (k.1 y p)⟩
  ⟨i, Arrows.ext fun p => show _ = (gen Y X m).val p + (gen Y X m').val p by simp [gen_apply, h, k, i]⟩

theorem gen_zero (h : Into Y X m) (e : m = 0) : gen Y X m = 0 := Arrows.ext fun p => show _ = 0 by rw [gen_apply h]; simp [e]

variable {M : Type} [AddCommGroup M] [Module Arrows M] {N N' P : Submodule Arrows M} {x x' : M}

def Colon (N : Submodule Arrows M) (X : L.Sheaf ι) (x : M) (G : L.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (Y : L.Sheaf κ) (m : _), Into Y X m ∧ gen Y X m • x ∈ N ∧ G ≤ Y.map m

namespace Colon

theorem of_mem (h : Into Y X m) (k : gen Y X m • x ∈ N) : Colon N X x (Y.map m) := ⟨κ, ‹_›, Y, m, h, k, le_rfl⟩
theorem self (X : L.Sheaf ι) (h : x ∈ N) : Colon N X x X := by simpa using of_mem (.one X) (N.smul_mem _ h)
theorem anti (l : G' ≤ G) : Colon N X x G → Colon N X x G' | ⟨κ, i, Y, m, h, k, e⟩ => ⟨κ, i, Y, m, h, k, l.trans e⟩
theorem mono (l : N ≤ N') : Colon N X x G → Colon N' X x G | ⟨κ, i, Y, m, h, k, e⟩ => ⟨κ, i, Y, m, h, l k, e⟩
theorem le : Colon N X x G → G ≤ X | ⟨_, _, _, _, h, _, e⟩ => e.trans h.le

theorem sup : Colon N X x G → Colon N X x G' → Colon N X x (G ⊔ G')
  | ⟨_, _, Y, m, h, k, e⟩, ⟨_, _, Y', m', h', k', e'⟩ => by
    have p : Into (Y.prod Y') Y .fst := ⟨by simp +contextual⟩
    have q : Into (Y.prod Y') Y' .snd := ⟨by simp⟩
    obtain ⟨i, s⟩ := gen_add (h.comp p) (h'.comp q)
    refine (of_mem i ?_).anti ((sup_le_sup e e').trans fun z t => ?_)
    · rw [s, ← gen_mul h p, ← gen_mul h' q, add_smul, mul_smul, mul_smul]; exact add_mem (N.smul_mem _ k) (N.smul_mem _ k')
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := by simpa only [Lin.Sub.mem_sup, Lin.Sub.mem_map] using t
      exact Lin.Sub.mem_map.2 ⟨Sum.elim u v, by simp [hu, hv], by simp⟩

theorem gen_iff (h : Into Y X m) {G} : Colon N Y (gen Y X m • x) G ↔ G ≤ Y ∧ Colon N X x (G.map m) := by
  refine ⟨fun c => ⟨c.le, ?_⟩, fun ⟨l, _, _, Z, n, i, k, e⟩ => ?_⟩
  · obtain ⟨_, _, Z, n, i, k, e⟩ := c
    exact (of_mem (h.comp i) (by rwa [← gen_mul h i, mul_smul])).anti ((Lin.Sub.map_mono m e).trans_eq (Lin.Sub.map_map ..))
  have p : Into (Y.prod Z ⊓ .ker (m.comp .fst - n.comp .snd)) Y .fst := ⟨by simp +contextual⟩
  have q : Into (Y.prod Z ⊓ .ker (m.comp .fst - n.comp .snd)) Z .snd := ⟨by simp +contextual⟩
  refine (of_mem p ?_).anti fun u t => ?_
  · rw [smul_smul, gen_mul h p, gen_congr (m' := n.comp .snd) (h.comp p) (by simp +contextual [sub_eq_zero, -Pi.sub_apply]), ← gen_mul i q, mul_smul]
    exact N.smul_mem _ k
  · obtain ⟨v, r, s⟩ := Lin.Sub.mem_map.1 (e (Lin.Sub.mem_map.2 ⟨u, t, rfl⟩))
    exact Lin.Sub.mem_map.2 ⟨Sum.elim u v, by simp [l t, r, s], by simp⟩

theorem add : Colon N X x G → Colon N X x' G → Colon N X (x + x') G
  | ⟨_, _, Y, m, h, k, e⟩, c => by
    have e : (Y ⊓ G.comap m).map m = G := by rw [Lin.Sub.map_inf_comap, inf_eq_right.2 e]
    obtain ⟨_, _, Z, n, i, k', l⟩ := (gen_iff h).2 ⟨inf_le_left, e.symm ▸ c⟩
    exact e ▸ ((gen_iff h).1 ((of_mem i (by simpa using add_mem (N.smul_mem _ k) k')).anti l)).2

end Colon

namespace AdditiveSheafSize
variable (μ : AdditiveSheafSize) {r : ℝ≥0∞}

def size (N P : Submodule Arrows M) : ℝ≥0∞ := ⨆ (ι : Type) (_ : Finite ι) (X : L.Sheaf ι) (x ∈ N), ⨅ (G) (_ : Colon P X x G), μ.of X G

theorem le_size (X : L.Sheaf ι) (h : x ∈ N) : ⨅ (G) (_ : Colon P X x G), μ.of X G ≤ μ.size N P :=
  le_iSup₂_of_le ι ‹_› (le_iSup₂_of_le X x (le_iSup_of_le h le_rfl))

theorem size_le (h : ∀ (ι : Type) [Finite ι] (X : L.Sheaf ι), ∀ x ∈ N, ⨅ (G) (_ : Colon P X x G), μ.of X G ≤ r) : μ.size N P ≤ r := by
  simpa only [size, iSup_le_iff] using h

theorem size_add_le {s} (h : ∀ (ι : Type) [Finite ι] (X : L.Sheaf ι), ∀ x ∈ N, (⨅ (G) (_ : Colon P X x G), μ.of X G) + s ≤ r) : μ.size N P + s ≤ r := by
  have l := le_add_self.trans (h Unit ⊤ 0 (zero_mem _))
  rcases eq_or_ne s ∞ with rfl | n
  · simpa using l
  exact add_le_of_le_tsub_right_of_le l (μ.size_le fun ι _ X x m => ENNReal.le_sub_of_add_le_right n (h ι X x m))

theorem size_sup (N N' P : Submodule Arrows M) : μ.size (N ⊔ N') P = μ.size N P + μ.size N' (N ⊔ P) := by
  refine le_antisymm (μ.size_le fun ι _ X _ h => ?_) (μ.size_add_le fun ι _ X x h => (add_comm ..).trans_le (μ.size_add_le fun κ _ Y y k => ?_))
  · obtain ⟨x, p, x', q, rfl⟩ := Submodule.mem_sup.1 h
    refine tsub_le_iff_left.1 (le_trans (le_iInf₂ fun G g => tsub_le_iff_tsub_le.1 ?_) (μ.le_size X q))
    obtain ⟨_, _, Y, m, i, k, e⟩ := Colon.add (((Colon.self X p).mono le_sup_left).anti g.le) g
    obtain ⟨y, s, z, t, k⟩ := Submodule.mem_sup.1 k
    refine le_trans (le_iInf₂ fun H c => tsub_le_iff_left.2 ?_) (μ.le_size Y s)
    refine iInf₂_le_of_le _ ((Colon.gen_iff i).1 (k ▸ c.add ((Colon.self Y t).anti c.le))).2 ?_
    exact (μ.triangle ..).trans (add_le_add (μ.anti e) (μ.map_le ..))
  have p : Into (X.prod Y) X .fst := ⟨by simp +contextual⟩
  have q : Into (X.prod Y) Y .snd := ⟨by simp⟩
  have i : Into X (X.prod Y) .inl := ⟨by simp [← Pi.zero_def]⟩
  have j : Into Y (X.prod Y) .inr := ⟨by simp [← Pi.zero_def]⟩
  obtain ⟨z, m, s, t⟩ : ∃ z ∈ N ⊔ N', gen X (X.prod Y) .inl • z = gen X X 1 • x ∧ gen Y (X.prod Y) .inr • z = gen Y Y 1 • y := by
    refine ⟨_, Submodule.add_mem_sup (N.smul_mem (gen (X.prod Y) X .fst) h) (N'.smul_mem (gen (X.prod Y) Y .snd) k), ?_, ?_⟩
    · rw [smul_add, smul_smul, smul_smul, gen_mul p i, gen_mul q i, gen_zero (q.comp i) (by ext; simp), gen_congr (m' := 1) (p.comp i) (by simp)]; simp
    · rw [smul_add, smul_smul, smul_smul, gen_mul p j, gen_mul q j, gen_zero (p.comp j) (by ext; simp), gen_congr (m' := 1) (q.comp j) (by simp)]; simp
  refine le_trans (le_iInf₂ fun G g => ?_) (μ.le_size (X.prod Y) m)
  have one {ν : Type} [Finite ν] {Z : L.Sheaf ν} {n x P G} (i : Into Z (X.prod Y) n) (s : gen Z (X.prod Y) n • z = gen Z Z 1 • x) (g : Colon P (X.prod Y) z G) :
      ⨅ (H) (_ : Colon P Z x H), μ.of Z H ≤ μ.of (Z.map n) G := by
    have := (Colon.gen_iff i (G := Z ⊓ G.comap n)).2 ⟨inf_le_left, g.anti (Lin.Sub.map_le_iff.2 inf_le_right)⟩
    exact iInf₂_le_of_le _ ((Colon.gen_iff (.one Z)).1 (s ▸ this)).2 (by rw [Lin.Sub.map_one, μ.self_inf, μ.map_left])
  grw [← μ.mono (sup_le i.le j.le), μ.sup_left, add_comm, one i s g, one j t (.sup (.of_mem i (s ▸ Submodule.mem_sup_left (N.smul_mem _ h))) (g.mono le_sup_right))]

def gauge : QuaternionForms.Gauge Arrows where
  of := μ.size
  map_left f N P := by
    have e {ι : Type} [Finite ι] (X : L.Sheaf ι) (x) : Colon P X (f x) = Colon (P.comap f) X x := by ext; simp [Colon]
    exact le_antisymm (μ.size_le fun ι _ X _ ⟨x, h, k⟩ => k ▸ e X x ▸ μ.le_size X h) (μ.size_le fun ι _ X x h => e X x ▸ μ.le_size X ⟨x, h, rfl⟩)
  sup_left := μ.size_sup
  eq_zero h := le_zero_iff.1 (μ.size_le fun ι _ X x k => iInf₂_le_of_le _ (.self X (h k)) (μ.self _).le)
  le_of_fg h := μ.size_le fun ι _ X x k => (μ.le_size X (Submodule.mem_span_singleton_self x)).trans (h _ (by simpa) (Submodule.fg_span_singleton x))

end AdditiveSheafSize
end Arakelov.Lattice
