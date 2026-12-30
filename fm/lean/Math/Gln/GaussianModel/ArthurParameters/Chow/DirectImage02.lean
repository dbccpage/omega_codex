import Gln.GaussianModel.ArthurParameters.Chow.ClosedGraph
import Gln.GaussianModel.ArthurParameters.Chow.Degree

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open Divisor
variable {k : Type} [Field k] [IsAlgClosed k] {X X' Y W : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [W.Projective]
  {S S' : Set Y.Point} {T : Set X.Point} {U : Set W.Point} {f f₂ : Y.Point → X.Point} {f' : Y.Point → X'.Point} {h : W.Point → Y.Point}
  {z z' : Cycle Y} {y y' : Y.Point}

def lift (f : Y.Point → X.Point) : Cycle Y →ₗ[ℂ] Cycle (Y.prod X) := Finsupp.linearCombination ℂ fun y =>
  Classical.epsilon fun a => ∃ (u : _) (c : ℂ), OnGraph f u ∧ (Y.fst X).pt u = y ∧ a = c • .single u 1 ∧ direct (Y.fst X) a = .single y 1

@[irreducible] def push (f : Y.Point → X.Point) : Cycle Y →ₗ[ℂ] Cycle X := direct (Y.snd X) ∘ₗ lift f

@[irreducible] def gysin (D : Divisor X) (f : Y.Point → X.Point) : Module.End ℂ (Cycle Y) := direct (Y.fst X) ∘ₗ (D.comap (Y.snd X)).meet ∘ₗ lift f

abbrev chern (g : Y.G) : Module.End ℂ (Cycle Y) := gysin (.zero g) id

theorem lift_direct {a} (o : a ∈ on {u | OnGraph f u}) : lift f (direct (Y.fst X) a) = a := on_eq (lift f ∘ₗ direct _) .id o fun u (g : OnGraph f u) => by
  obtain ⟨n, ne, e⟩ := direct_single (Y.fst X) u
  have ne : (n : ℂ) ≠ 0 := mod_cast ne.2 g.dim
  obtain ⟨v, c, g', p, q, r⟩ := Classical.epsilon_spec (p := fun a => ∃ (v : _) (c : ℂ), OnGraph f v ∧ (Y.fst X).pt v = (Y.fst X).pt u ∧ a = c • .single v 1 ∧
    direct (Y.fst X) a = .single ((Y.fst X).pt u) 1) ⟨_, u, (n : ℂ)⁻¹, g, rfl, rfl, by rw [map_smul, e, inv_smul_smul₀ ne]⟩
  obtain rfl := g'.unique g p
  rw [q, map_smul, e, smul_smul, Finsupp.smul_single_one] at r
  rw [LinearMap.comp_apply, e, map_smul, lift, Finsupp.linearCombination_single, q, one_smul, smul_smul, mul_comm, Finsupp.single_injective _ r, one_smul]; rfl

theorem direct_direct {p : Map Y X} {q : Map W Y} {r : Map W X} [p.Linear] [q.Linear] [r.Linear] (e : p.comp q = r) (a) : direct p (direct q a) = direct r a := by
  subst e; exact (direct_comp ..).symm

theorem Divisor.comap_comap {p : Map Y X} {q : Map W Y} {r : Map W X} [p.Linear] [q.Linear] [r.Linear] (e : p.comp q = r) (D : Divisor X) :
    (D.comap p).comap q = D.comap r := by
  subst e; unfold comap; congr 1; ext; simp

structure Roof (U : Set W.Point) (p : Map W Y) (S : Set Y.Point) (f : Y.Point → X.Point) (q : Map W X) : Prop where
  isMap : IsMap S f
  upper : IsUpperSet U
  maps : MapsTo p.pt U S
  eq : ∀ w ∈ U, q.pt w = f (p.pt w)

theorem IsMap.isRoofPresentation_graph (m : IsMap S f) : Roof (Chow.graph S f) (Y.fst X) S f (Y.snd X) := ⟨m, m.isUpperSet_graph, fun _ => And.left, fun _ => m.snd_eq⟩
theorem isRoofPresentation_id (q : Map Y X) [q.Linear] (u : IsUpperSet S) : Roof S (.id Y) S q.pt q := ⟨isMap q u, u, by simp [MapsTo], by simp⟩

namespace Roof
variable {p : Map W Y} {q : Map W X} [p.Linear] [q.Linear] {a : Cycle W} {D : Divisor X}

theorem mapsTo (r : Roof U p S f q) (t : MapsTo f S T) : MapsTo q.pt U T := fun w m => mem_of_eq_of_mem (r.eq w m) (t (r.maps m))

theorem mapsTo_inter (r : Roof U p S f q) (T) : MapsTo p.pt (U ∩ q.pt ⁻¹' T) (S ∩ f ⁻¹' T) := fun w m => ⟨r.maps m.1, mem_of_eq_of_mem (s := T) (r.eq w m.1).symm m.2⟩

theorem onGraph (r : Roof U p S f q) : MapsTo (p.pair q).pt U {u | OnGraph f u} := fun _ m => onGraph_pair p q fun _ l _ => r.eq _ (r.upper l m)

theorem lift (r : Roof U p S f q) (o : a ∈ on U) : lift f (direct p a) = direct (p.pair q) a := by
  rw [← direct_direct (Map.fst_pair p q), lift_direct (direct_on _ r.onGraph o)]

theorem push (r : Roof U p S f q) (o : a ∈ on U) : push f (direct p a) = direct q a := by
  rw [Chow.push, LinearMap.comp_apply, r.lift o, direct_direct (Map.snd_pair p q)]

theorem meet_on (r : Roof U p S f q) (t : MapsTo f S D.dom) (o : a ∈ on U) : (D.comap q).meet a ∈ on (U ∩ q.pt ⁻¹' D.zeros) :=
  zeros_comap (D := D) q ▸ Divisor.meet_on (D := D.comap q) r.upper (r.mapsTo t) o

theorem gysin (r : Roof U p S f q) (t : MapsTo f S D.dom) (o : a ∈ on U) :
    gysin D f (direct p a) ≡ direct p ((D.comap q).meet a) [SMOD rat (S ∩ f ⁻¹' D.zeros)] := by
  rw [Chow.gysin, LinearMap.comp_apply, LinearMap.comp_apply, r.lift o, ← direct_direct (Map.fst_pair p q), ← comap_comap (Map.snd_pair p q)]
  exact direct_rat _ (mapsTo_preimage ..) (direct_meet _ (fun w m => by simpa using r.mapsTo t m)
    (fun w m z => by simpa using r.mapsTo_inter D.zeros ⟨m, by simpa using z⟩) o).symm

end Roof

theorem push_pt (q : Map Y X) [q.Linear] (z) : push q.pt z = direct q z := by simpa only [direct_id] using (isRoofPresentation_id q isUpperSet_univ).push (on_univ z)

theorem push_id (z : Cycle Y) : push id z = z := by rw [← show (Map.id Y).pt = id from funext Map.pt_id, push_pt, direct_id]

theorem gysin_pt (q : Map Y X) [q.Linear] {D : Divisor X} (u : IsUpperSet S) (t : MapsTo q.pt S D.dom) (o : z ∈ on S) :
    gysin D q.pt z ≡ (D.comap q).meet z [SMOD rat (S ∩ q.pt ⁻¹' D.zeros)] := by simpa only [direct_id] using (isRoofPresentation_id q u).gysin t o

theorem gysin_id {D : Divisor Y} (u : IsUpperSet S) (t : S ⊆ D.dom) (o : z ∈ on S) : gysin D id z ≡ D.meet z [SMOD rat (S ∩ D.zeros)] := by
  have e : (Map.id Y).pt = id := funext Map.pt_id
  have : D.comap (.id Y) = D := by cases D; unfold comap; congr 1; rw [e]; rfl
  simpa only [e, this, preimage_id] using gysin_pt (.id Y) (D := D) u (e ▸ t) o

namespace IsMap
variable {D D₂ : Divisor X} {D' : Divisor X'}

theorem smod {B : Type} [AddCommGroup B] [Module ℂ B] {N : Submodule ℂ B} (m : IsMap S f) (n : IsMap S f') (φ ψ : Cycle Y →ₗ[ℂ] B) (o : z ∈ on S)
    (h : ∀ (W : Variety k) [W.Projective] (p : Map W Y) [p.Linear] (q : Map W X) [q.Linear] (q' : Map W X') [q'.Linear] (U),
      Roof U p S f q → Roof U p S f' q' → ∀ a ∈ on U, φ (direct p a) ≡ ψ (direct p a) [SMOD N]) : φ z ≡ ψ z [SMOD N] := on_smod φ ψ o fun y a => by
  obtain ⟨z, g, rfl⟩ := m.exists_graph a
  obtain ⟨V, _, r, _, q, _, v, rfl, dim, H⟩ := n.exists_cover (Y.fst X) a
  have mem {u} (l : v ≤ u) := m.isUpperSet_graph (r.pt_mono l) ⟨a, g⟩
  have t : MapsTo ((Y.fst X).comp r).pt (Ici v) S := fun u l => by simpa using (mem l).1
  obtain ⟨c, ne, e⟩ := direct_single ((Y.fst X).comp r) v
  have := h V _ ((Y.snd X).comp r) q _ ⟨m, isUpperSet_Ici v, t, fun u l => by simpa using m.snd_eq (mem l)⟩ ⟨n, isUpperSet_Ici v, t, by simpa using H⟩
    _ (Submodule.smul_mem _ (c : ℂ)⁻¹ (single_on self_mem_Ici 1))
  rwa [map_smul (direct _), e, inv_smul_smul₀ (mod_cast ne.2 (by simpa using g.dim.trans dim)), Map.pt_comp] at this

theorem lift_on (m : IsMap S f) (o : z ∈ on S) : lift f z ∈ on (Chow.graph S f) := SModEq.zero.1 <| m.smod m _ 0 o fun _ _ _ _ _ _ _ _ _ r _ _ o =>
  SModEq.zero.2 (r.lift o ▸ direct_on _ (fun _ a => ⟨by simpa using r.maps a, r.onGraph a⟩) o)

theorem lift_rat (m : IsMap S f) (r : z ≡ z' [SMOD rat S]) : lift f z ≡ lift f z' [SMOD rat (Chow.graph S f)] := map_rat _ r fun y a s t p q deg => by
  obtain ⟨u, g, rfl⟩ := m.exists_graph a
  obtain ⟨n, ne, e⟩ := direct_single (Y.fst X) u
  have {s : Y.Form} (p : s.val ∉ ((Y.fst X).pt u).ideal) : lift f (div ((Y.fst X).pt u) s) = (n : ℂ)⁻¹ • div u ((Y.fst X).form s) := by
    rw [← lift_direct (on_mono (div_on_Ici (s := (Y.fst X).form s) (mt (Map.mem_pt _ s.mem).2 p)) fun _ => g.mono), direct_div _ p, e, map_smul, map_smul,
      inv_smul_smul₀ (mod_cast ne.2 g.dim), meet_ofForm p]
  rw [this p, this q]
  exact (div_rat (S := Chow.graph S f) (s := (Y.fst X).form s) (t := (Y.fst X).form t) ⟨a, g⟩ (mt (Map.mem_pt _ s.mem).2 p) (mt (Map.mem_pt _ t.mem).2 q) (congrArg (Y.fst X).deg deg)).smul _

theorem push_single (m : IsMap S f) (a : y ∈ S) : ∃ n : ℚ≥0, (n ≠ 0 ↔ (f y).dim = y.dim) ∧ ∀ c, push f (.single y c) = .single (f y) (n * c) := by
  obtain ⟨u, g, rfl⟩ := m.exists_graph a
  obtain ⟨⟨i, ne, p⟩, j, dim, q⟩ := And.intro (direct_single (Y.fst X) u) (direct_single (Y.snd X) u)
  have ne := ne.2 g.dim
  have := m.isRoofPresentation_graph.push (single_on (S := Chow.graph S f) (x := u) ⟨a, g⟩ 1)
  rw [p, q, map_smul, m.snd_eq ⟨a, g⟩, ← eq_inv_smul_iff₀ (mod_cast ne)] at this
  refine ⟨j / i, by simpa [ne, m.snd_eq ⟨a, g⟩, g.dim] using dim, fun c => ?_⟩
  rw [← Finsupp.smul_single_one, map_smul, this, smul_smul, smul_smul, Finsupp.smul_single_one]
  congr 1; push_cast; ring

theorem push_on (m : IsMap S f) (t : MapsTo f S T) (o : z ∈ on S) : push f z ∈ on T := by rw [push]; exact direct_on _ (m.isRoofPresentation_graph.mapsTo t) (m.lift_on o)

theorem push_rat (m : IsMap S f) (t : MapsTo f S T) (r : z ≡ z' [SMOD rat S]) : push f z ≡ push f z' [SMOD rat T] := by
  rw [push]; exact direct_rat _ (m.isRoofPresentation_graph.mapsTo t) (m.lift_rat r)

theorem push_comp (m : IsMap S f) (n : IsMap U h) (t : MapsTo h U S) {z} (o : z ∈ on U) : push (f ∘ h) z = push f (push h z) :=
  SModEq.bot.1 <| n.smod (m.comp n t) _ (push f ∘ₗ push h) o fun _ _ p _ q _ q' _ V r s a o => by
    rw [LinearMap.comp_apply, r.push o, s.push o, Roof.push (q := q') ⟨m, r.upper, r.mapsTo t, fun w a => r.eq w a ▸ s.eq w a⟩ o]

theorem lift_congr (m : IsMap S f) (n : IsMap S f₂) (e : ∀ y ∈ S, IsMax y → f y = f₂ y) (o : z ∈ on S) : lift f z = lift f₂ z :=
  SModEq.bot.1 <| m.smod m _ _ o fun _ _ p _ q _ _ _ V r _ a o => by
    rw [r.lift o, Roof.lift (q := q) ⟨n, r.upper, r.maps, fun w a => (r.eq w a).trans (m.eqOn n e (r.maps a))⟩ o]

theorem push_congr (m : IsMap S f) (n : IsMap S f₂) (e : ∀ y ∈ S, IsMax y → f y = f₂ y) (o : z ∈ on S) : push f z = push f₂ z := by
  simp [push, m.lift_congr n e o]

theorem gysin_congr (m : IsMap S f) (n : IsMap S f₂) (e : ∀ y ∈ S, IsMax y → f y = f₂ y) (o : z ∈ on S) : gysin D f z = gysin D f₂ z := by
  simp [gysin, m.lift_congr n e o]

theorem gysin_on (m : IsMap S f) (t : MapsTo f S D.dom) (o : z ∈ on S) : gysin D f z ∈ on (S ∩ f ⁻¹' D.zeros) := by
  rw [gysin]; exact direct_on _ (m.isRoofPresentation_graph.mapsTo_inter _) (m.isRoofPresentation_graph.meet_on t (m.lift_on o))

theorem gysin_rat (m : IsMap S f) (t : MapsTo f S D.dom) (r : z ≡ z' [SMOD rat S]) : gysin D f z ≡ gysin D f z' [SMOD rat (S ∩ f ⁻¹' D.zeros)] := by
  rw [gysin]
  exact direct_rat _ (by simpa using m.isRoofPresentation_graph.mapsTo_inter D.zeros) (meet_rat (D := D.comap (Y.snd X)) m.isUpperSet_graph (m.isRoofPresentation_graph.mapsTo t) (m.lift_rat r))

theorem push_gysin (m : IsMap S f) (t : MapsTo f S D.dom) (n : IsMap U h) (s : MapsTo h U S) {g} (l : IsMap U g)
    (e : ∀ w ∈ U, IsMax w → g w = f (h w)) {z} (o : z ∈ on U) : push h (gysin D g z) ≡ gysin D f (push h z) [SMOD rat (S ∩ f ⁻¹' D.zeros)] :=
  n.smod l (push h ∘ₗ gysin D g) (gysin D f ∘ₗ push h) o fun _ _ p _ q _ q' _ V r r' a o => by
    have e := l.eqOn (m.comp n s) e
    have dom := (t.comp s).congr e.symm
    refine ((n.mono (l.isUpperSet D.isUpperSet_zeros) inter_subset_left).push_rat (T := S ∩ f ⁻¹' D.zeros)
      (fun w a => ⟨s a.1, mem_of_eq_of_mem (s := D.zeros) (e a.1).symm a.2⟩) (r'.gysin dom o)).trans ?_
    rw [LinearMap.comp_apply, r.push o, r.push (on_mono (r'.meet_on dom o) inter_subset_left)]
    exact (Roof.gysin ⟨m, r.upper, r.mapsTo s, fun w a => r.eq w a ▸ (r'.eq w a).trans (e (r.maps a))⟩ t o).symm

theorem gysin_comm (m : IsMap S f) (t : MapsTo f S D.dom) (n : IsMap S f') (s : MapsTo f' S D'.dom) (o : z ∈ on S) :
    gysin D' f' (gysin D f z) ≡ gysin D f (gysin D' f' z) [SMOD rat (S ∩ f ⁻¹' D.zeros ∩ f' ⁻¹' D'.zeros)] :=
  m.smod n (gysin D' f' ∘ₗ gysin D f) (gysin D f ∘ₗ gysin D' f') o fun W _ p _ q _ q' _ V r r' a o => by
    have key {X X' : Variety k} [X.Projective] [X'.Projective] {q : Map W X} [q.Linear] {q' : Map W X'} [q'.Linear] {f f'} {D : Divisor X} {D' : Divisor X'}
        (r : Roof V p S f q) (r' : Roof V p S f' q') (t : MapsTo f S D.dom) (s : MapsTo f' S D'.dom) : gysin D' f' (gysin D f (direct p a)) ≡
          direct p ((D'.comap q').meet ((D.comap q).meet a)) [SMOD rat (S ∩ f ⁻¹' D.zeros ∩ f' ⁻¹' D'.zeros)] :=
      have n := r'.isMap.mono (r.isMap.isUpperSet D.isUpperSet_zeros) inter_subset_left
      (n.gysin_rat (s.mono_left inter_subset_left) (r.gysin t o)).trans (Roof.gysin ⟨n, (isMap q r.upper).isUpperSet D.isUpperSet_zeros, r.mapsTo_inter _,
        fun w a => r'.eq w a.1⟩ (s.mono_left inter_subset_left) (r.meet_on t o))
    refine (key r r' t s).trans (.trans ?_ (inter_right_comm S _ _ ▸ key r' r s t).symm)
    refine direct_rat p (fun w a => ?_) (meet_comm (D := D.comap q) (E := D'.comap q') r.upper (r.mapsTo t) (r'.mapsTo s) o)
    simpa [r.maps a.1.1, a.1.1, r.eq w a.1.1, r'.eq w a.1.1] using a

theorem gysin_of_deg (m : IsMap S f) (t : MapsTo f S D.dom) (s : MapsTo f S D₂.dom) (e : D.deg = D₂.deg) (o : z ∈ on S) :
    gysin D f z ≡ gysin D₂ f z [SMOD rat S] := by
  unfold gysin
  exact direct_rat _ m.isRoofPresentation_graph.maps (meet_of_deg (D := D.comap (Y.snd X)) (E := D₂.comap (Y.snd X)) (m.isRoofPresentation_graph.mapsTo t) (m.isRoofPresentation_graph.mapsTo s) (by simp [e]) (m.lift_on o))

end IsMap
end ArthurParameters.Chow
