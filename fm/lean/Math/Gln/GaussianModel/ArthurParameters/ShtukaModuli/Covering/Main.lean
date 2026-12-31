import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.Proper
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalTriviality

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety

theorem exists_covering {k J Γ : Type} [Field k] [Group Γ] {X : Variety k} (I : Ideal X.A) [X.Homog I] (W : J → Set X.Point) (s : J → X.Point → Γ)
    (closed : ∀ j, IsClosed (W j)) (sub : ∀ j, W j ⊆ X.zeros I) (star : ∀ y ∈ X.zeros I, ∃ j, ∀ x ∈ X.zeros I, x ≤ y → x ∈ W j)
    (const : ∀ i j, ∀ x ∈ W i ∩ W j, ∀ y ∈ W i ∩ W j, IsMax x → IsMax y → (s i x)⁻¹ * s i y = (s j x)⁻¹ * s j y) :
    ∃ C : X.Covering Γ, C.I = I ∧ C.Small ∧ ∀ j, ∃ T : C.Piece, ∀ x γ, IsMax x → ((x, γ) ∈ T.pts ↔ x ∈ W j ∧ γ = s j x) := by
  choose c le max using Point.exists_isMax (X := X)
  have up {j x y} := Point.mem_of_isClosed (x := x) (y := y) (closed j)
  choose! move e using fun (x y : X.Point) (m : x ∈ X.zeros I) (l : x ≤ y) => show ∃ γ, ∀ j, x ∈ W j → γ = (s j (c x))⁻¹ * s j (c y) from
    (star x m).elim fun i h => have h := h x m le_rfl
      ⟨_, fun j m => const i j _ ⟨up h (le x), up m (le x)⟩ _ ⟨up h (l.trans (le y)), up m (l.trans (le y))⟩ (max x) (max y)⟩
  let C : X.Covering Γ := ⟨I, move, fun {x y z} m l l' => (star x m).elim fun j h => by
    have h := h x m le_rfl
    rw [e x y m l j h, e y z (sub j (up h l)) l' j (up h l), e x z m (l.trans l') j h]; group⟩
  let T (j) : C.Piece := ⟨{p | p.1 ∈ W j ∧ p.2 = s j (c p.1)}, fun m => sub j m.1, by simpa using closed j,
    fun {x y γ} ⟨m, (q : γ = _)⟩ l => ⟨up m l, by simp [C, q, e x y (sub j m) l j m]⟩, fun a b => a.2.trans b.2.symm⟩
  refine ⟨C, rfl, ⟨fun y γ => ?_⟩, fun j => ⟨T j, fun x γ m => by simp [T, ← m.eq_of_le (le x)]⟩⟩
  by_cases m : y ∈ X.zeros I
  case neg => exact ⟨⊥, fun x h l => (m (mem_zeros_of_le h l)).elim⟩
  obtain ⟨j, h⟩ := star y m
  exact ⟨(γ * (s j (c y))⁻¹) • T j, fun x m l δ q => ⟨h x m l, by simp [← q, C, e x y m l j (h x m l), mul_assoc]⟩⟩

variable (𝔊) in
abbrev base : Disc 𝔊.F.O 𝔊.F.K := .ofIrreducible _ (irreducible_unif 𝔊.F.O)

theorem hom_base : (base 𝔊).Hom (𝔊.disc R) (algebraMap _ _) (algebraMap _ _) := ⟨rfl, algebraMap_field⟩

instance : Finite (𝔊.F.O ⧸ Ideal.span {(base 𝔊).t}) := (irreducible_unif 𝔊.F.O).maximalIdeal_eq ▸ 𝔊.F.finite

theorem Setup.exists_finite (𝔖 : Setup G 𝔊 w) : ∃ T : Set (G.points 𝔊.F.K), T.Finite ∧ ∀ g ∈ G.points 𝔊.F.K, ∃ t ∈ T, ∃ δ ∈ 𝔖.Γ, t.1⁻¹ * (δ * g) ∈ G.I (base 𝔊) := by
  obtain ⟨S, fin, sub, h⟩ := 𝔖.lattice.cocompact
  have := fin.to_subtype
  let red (k : G.points 𝔊.F.O) := GeneralLinearGroup.map (base 𝔊).res k.1
  refine ⟨.range fun p : S × _ => ⟨_, sub p.1.2⟩ * ⟨_, (G.scheme_eq_points (R := 𝔊.F.K)).le (G.map_mem_scheme (algebraMap _ _) (G.points_le_scheme (Function.invFun red p.2).2))⟩,
    Set.finite_range _, fun g m => ?_⟩
  obtain ⟨δ, a, s, b, k, c, rfl⟩ := h g m
  refine ⟨_, ⟨(⟨s, b⟩, red ⟨k, c⟩), rfl⟩, δ⁻¹, inv_mem a, ?_⟩
  simpa [mul_assoc] using (G.map_mem_I (base 𝔊) (g := (Function.invFun red (red ⟨k, c⟩)).1⁻¹ * k)).2
    ⟨G.points_le_scheme (_⁻¹ * ⟨k, c⟩ : G.points _).2, by
      rw [map_mul, map_inv, show GeneralLinearGroup.map _ _ = _ from Function.invFun_eq (f := red) ⟨_, rfl⟩]; simp [red]⟩

variable {x y z : Path 𝔊.k 𝔖} {γ δ ε : GL n 𝔊.F.K} {a b : ℕ}

theorem Setup.eq_of_joined (m : γ ∈ G.points _) (d : δ ∈ 𝔖.Γ) (e : ε ∈ 𝔖.Γ) {g} (p : G.Joined (𝔊.disc 𝔊.k) a (𝔊.const _ γ) (𝔊.const _ δ * g))
    (q : G.Joined (𝔊.disc 𝔊.k) b (𝔊.const _ γ) (𝔊.const _ ε * g)) (l : a + b ≤ 100 * 𝔖.radius) : δ = ε :=
  mul_inv_eq_one.1 <| 𝔖.deep _ (MulMemClass.mul_mem d (inv_mem e)) γ m <| by
    simpa [mul_assoc] using (p.within.mul q.within.inv).mono (c' := 100 * (G.stride * 𝔖.radius)) (by nlinarith)

namespace Path

theorem Moves.symm (p : y.Moves δ z) : z.Moves δ⁻¹ y := fun j l => by simpa [mul_assoc] using inv_mem (p j l)
theorem Moves.trans (p : x.Moves δ y) (q : y.Moves ε z) : x.Moves (ε * δ) z := fun j l => by simpa [mul_assoc] using MulMemClass.mul_mem (p j l) (q j l)

theorem exists_moves (y : Path 𝔊.k 𝔖) (m : δ ∈ G.points _) : ∃ z, y.Moves δ z :=
  ⟨⟨{ y with
      frame := 𝔊.const _ δ * y.frame
      scheme := MulMemClass.mul_mem (const_mem m) y.scheme
      near := y.near.elim fun γ p => ⟨δ * γ, MulMemClass.mul_mem m p.1, by simpa [mul_assoc] using p.2⟩ },
    by simpa [Shtuka.ch, Shtuka.rel, mul_assoc] using y.frob⟩, fun _ _ => by simp [Shtuka.ch, Shtuka.rel, mul_assoc]⟩

def Around (a : ℕ) (γ : GL n 𝔊.F.K) (z : Path 𝔊.k 𝔖) : Prop := G.Joined (𝔊.disc 𝔊.k) a (𝔊.const _ γ) (z.ch 0)

theorem Around.moves (h : y.Around a γ) (p : y.Moves δ z) : z.Around a (δ * γ) := by
  simpa [Around] using (h.mul (𝔊.const _ δ)).trans (.of_mem (p 0 (by omega)))

theorem Around.back (h : z.Around a γ) (p : y.Moves δ z) : G.Joined (𝔊.disc 𝔊.k) a (𝔊.const _ γ) (𝔊.const _ δ * y.ch 0) :=
  h.trans (Joined.of_mem (p 0 (by omega))).symm

theorem exists_around (z : Path 𝔊.k 𝔖) : ∃ γ ∈ G.points _, z.Around (𝔖.small + w.length) γ := by
  refine (𝔖.joined _ z.scheme ?_).imp fun _ => .imp_right fun p => p.trans (.symm ⟨w, z.μ, le_rfl, by rw [← z.ch_eq, z.frob]; simp⟩)
  simpa [eq_inv_mul_of_mul_eq z.frob] using (z.within_rel w.length).inv

end Path

theorem Setup.exists_centres (𝔖 : Setup G 𝔊 w) : ∃ T : Set (G.points 𝔊.F.K), T.Finite ∧
    ∀ z : Path 𝔊.k 𝔖, ∃ t ∈ T, ∃ δ ∈ 𝔖.Γ, ∃ y, z.Moves δ y ∧ y.Around (𝔖.small + w.length) t := 𝔖.exists_finite.imp fun _ => .imp_right fun all z => by
  obtain ⟨γ, g, near⟩ := z.exists_around
  obtain ⟨t, m, δ, d, e⟩ := all γ g
  obtain ⟨y, p⟩ := z.exists_moves (𝔖.lattice.le d)
  have e : 𝔊.const 𝔊.k _ ∈ G.I (𝔊.disc 𝔊.k) := hom_base.maps.mem_group G e
  rw [map_mul, map_inv] at e
  exact ⟨t, m, δ, d, y, p, ((Joined.of_mem e).trans (near.moves p)).mono (by omega)⟩

theorem Embedding.proper (E : Embedding 𝔖) :
    ∃ 𝒮 : Finset (Set (Path 𝔊.k 𝔖)), (∀ S ∈ 𝒮, Germs.IsProper E.germ S) ∧ ∀ z, ∃ S ∈ 𝒮, ∃ y ∈ S, (E.germ y).pt = (E.germ z).pt := by
  obtain ⟨T, fin, all⟩ := 𝔖.exists_centres
  have := fin.to_subtype
  have := (List.finite_length_le C.Node (2 * 𝔖.radius)).to_subtype
  let b (p : T × {u : List C.Node | u.length ≤ 2 * 𝔖.radius}) : Ball 𝔖 := ⟨p.1.1, p.1.1.2, p.2, p.2.2⟩
  refine ⟨(Set.finite_range fun p => (b p).paths).toFinset, ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.forall_mem_range, Set.exists_range_iff]
  refine ⟨fun p => (b p).isProper E, fun z => ?_⟩
  obtain ⟨t, m, δ, d, y, p, u, μ, l, h⟩ := all z
  refine ⟨(⟨t, m⟩, ⟨u, l.trans (by have := 𝔖.roomy; omega)⟩), y, (Ball.exists_moves ..).2 ⟨μ, h⟩, Coords.pt_eq_iff.2 ((E.exists_scale d p).imp fun χ h g a m => ?_)⟩
  exact (E.constantCoeff_eval ..).trans ((h ⟨g, a, m⟩).trans (congrArg _ (E.constantCoeff_eval ..).symm))

namespace Germs.Model
variable {E : Embedding 𝔖} (M : Model E.germ)

theorem pt_eq_iff : (M.germ y).pt = (M.germ z).pt ↔ ∃ δ ∈ 𝔖.Γ, y.Moves δ z := by
  rw [eq_comm, Coords.pt_eq_iff]
  refine ⟨fun ⟨χ, h⟩ => E.embeds.separates y z fun s => ⟨χ (M.map.deg (Pi.single s 1 : E.τ → ℤ)), fun i => ?_⟩, fun ⟨δ, m, p⟩ => ?_⟩
  · have e (z) : (M.germ z).coords.eval (M.map.ring (E.form s i).val) = (E.sys s).val i z.family :=
      congr($(M.germ_map z _).constantCoeff).trans ((E.constantCoeff_eval ..).trans (E.eval_X ..))
    simpa only [e] using! h _ _ (M.map.map_mem (E.form s i).mem)
  obtain ⟨χ, h⟩ := E.exists_scale m p
  let e := AddEquiv.ofBijective _ M.bijective
  exact ⟨χ.compAddMonoidHom e.symm, fun g _ m => M.scale χ h ((e.apply_symm_apply g).symm ▸ m)⟩

theorem exists_closed (m : γ ∈ G.points _) (l : a ≤ 2 * 𝔖.radius) : ∃ W, IsClosed W ∧ ∀ x, IsMax x → (x ∈ W ↔ ∃ z : Path _ _, z.Around a γ ∧ (M.germ z).pt = x) := by
  have := (List.finite_length_le C.Node a).to_subtype
  choose W c h using fun u : {u : List C.Node | u.length ≤ a} => M.closed (Ball.isProper ⟨γ, m, u, u.2.out.trans l⟩ E)
  refine ⟨_, isClosed_iUnion_of_finite c, fun x max => ?_⟩
  simp only [Set.mem_iUnion, h _ x max, show ∀ (b : Ball 𝔖) z, z ∈ b.paths ↔ _ from Ball.exists_moves]
  exact ⟨fun ⟨u, z, ⟨μ, p⟩, e⟩ => ⟨z, ⟨u, μ, u.2, p⟩, e⟩, fun ⟨z, ⟨u, μ, l, p⟩, e⟩ => ⟨⟨u, l⟩, z, ⟨μ, p⟩, e⟩⟩

theorem mem_of_closed {W : Set M.X.Point} (c : IsClosed W) {x} (h : ∀ y ≥ x, IsMax y → y ∈ W) : x ∈ W :=
  by_contra fun no => have ⟨y, l, m, no⟩ := Point.exists_isMax_mem c.isOpen_compl no; no (h y l m)

include M in
theorem exists_sheet : ∃ s : _ → 𝔖.Γ, ∀ {δ : 𝔖.Γ} {y z : Path 𝔊.k 𝔖}, y.Moves δ z → s z = δ * s y := by
  have := 𝔖.roomy
  obtain ⟨f, e⟩ : ∃ f : _ → M.X.Point, ∀ {y z : Path 𝔊.k 𝔖}, f y = f z ↔ ∃ δ ∈ 𝔖.Γ, y.Moves δ z := ⟨fun z => (M.germ z).pt, M.pt_eq_iff⟩
  choose s m p using fun z => have : Nonempty (Path 𝔊.k 𝔖) := ⟨z⟩; e.1 (Function.invFun_eq (f := f) ⟨z, rfl⟩)
  refine ⟨fun z => ⟨_, m z⟩, fun {δ y z} h => Subtype.ext ?_⟩
  obtain ⟨γ, mem, a⟩ := z.exists_around
  have := (p y).trans h
  rw [e.2 ⟨δ, δ.2, h⟩] at this
  exact 𝔖.eq_of_joined mem (m z) (𝔖.Γ.mul_mem δ.2 (m y)) (a.back (p z)) (a.back this) (by omega)

theorem exists_star {y} (m : y ∈ M.X.zeros M.I) : ∃ γ ∈ G.points _, ∀ x ∈ M.X.zeros M.I, x ≤ y → ∀ x' ≥ x, IsMax x' →
    ∃ z : Path 𝔊.k 𝔖, z.Around (2 * 𝔖.radius) γ ∧ (M.germ z).pt = x' := by
  have := 𝔖.roomy
  obtain ⟨y', l, c⟩ := y.exists_isMax
  obtain ⟨z, rfl⟩ := M.exists_pt (mem_zeros_of_le m l) c
  obtain ⟨γ, g, near⟩ := z.exists_around
  obtain ⟨T, fin, all⟩ := 𝔖.exists_centres
  choose V cV mV using fun γ : G.points 𝔊.F.K => M.exists_closed (a := 𝔖.small + w.length) γ.2 (by omega)
  refine ⟨γ, g, fun x m le x' le' c' => ?_⟩
  obtain ⟨t, -, m⟩ := Set.mem_iUnion₂.1 <| M.mem_of_closed (x := x) (fin.isClosed_biUnion fun t _ => cV t) fun y l c => by
    obtain ⟨z, rfl⟩ := M.exists_pt (mem_zeros_of_le m l) c
    obtain ⟨t, m, δ, d, z', p, a⟩ := all z
    exact Set.mem_biUnion m ((mV t _ c).2 ⟨z', a, (M.pt_eq_iff.2 ⟨δ, d, p⟩).symm⟩)
  obtain ⟨z₁, a, e⟩ := (mV t _ c).1 (Point.mem_of_isClosed (cV t) m (le.trans l))
  obtain ⟨z₂, b, rfl⟩ := (mV t _ c').1 (Point.mem_of_isClosed (cV t) m le')
  obtain ⟨δ, d, p⟩ := M.pt_eq_iff.1 e
  obtain ⟨z₃, q⟩ := z₂.exists_moves (𝔖.lattice.le d)
  exact ⟨z₃, ((near.trans (a.moves p).symm).trans (b.moves q)).mono (by omega), (M.pt_eq_iff.2 ⟨δ, d, q⟩).symm⟩

variable {sheet : Path 𝔊.k 𝔖 → 𝔖.Γ} (eq : ∀ {δ : 𝔖.Γ} {y z : Path 𝔊.k 𝔖}, y.Moves δ z → sheet z = δ * sheet y)

include eq in
theorem exists_local (m : γ ∈ G.points _) : ∃ s : M.X.Point → 𝔖.Γ, ∀ z : Path 𝔊.k 𝔖, z.Around (2 * 𝔖.radius) γ → s (M.germ z).pt = sheet z := by
  refine ((Function.factorsThrough_iff (f := fun z : {z : Path 𝔊.k 𝔖 // z.Around (2 * 𝔖.radius) γ} => (M.germ z).pt) (sheet ·.1)).1 fun y z e => ?_).imp
    fun s e z h => (congrFun e ⟨z, h⟩).symm
  obtain ⟨δ, d, p⟩ := M.pt_eq_iff.1 e
  obtain rfl := 𝔖.eq_of_joined m d (one_mem _) (z.2.back p) (by rw [map_one, one_mul]; exact y.2) (b := 2 * 𝔖.radius) (by omega)
  simp [eq (δ := 1) p]

include eq in
theorem exists_cover : ∃ C : M.X.Covering 𝔖.Γ, C.I = M.I ∧ C.Small ∧ ∀ γ : G.points 𝔊.F.K, ∃ T : C.Piece,
    ∀ z : Path 𝔊.k 𝔖, z.Around (2 * 𝔖.radius) γ → ((M.germ z).pt, sheet z) ∈ T.pts := by
  have max (z : Path 𝔊.k 𝔖) : IsMax (M.germ z).pt := Coords.isMax_pt _
  choose W closed mem using fun γ : G.points 𝔊.F.K => M.exists_closed γ.2 le_rfl
  choose s hs using fun γ : G.points 𝔊.F.K => M.exists_local eq γ.2
  obtain ⟨C, e, small, h⟩ := exists_covering M.I W s closed
    (fun γ x m => M.mem_of_closed (isClosed_zeros _) fun y l c => by
      obtain ⟨z, -, rfl⟩ := (mem γ y c).1 (Point.mem_of_isClosed (closed γ) m l)
      exact le_of_forms fun s m => (M.mem_I s).1 m z)
    (fun y m => (M.exists_star m).elim fun γ h => ⟨⟨γ, h.1⟩, fun x m l => M.mem_of_closed (closed _) fun x' l' c => (mem _ _ c).2 (h.2 x m l x' l' c)⟩)
    fun γ β x p y q c d => by
      have (x : M.X.Point) (c : IsMax x) (p : x ∈ W γ ∩ W β) :
          G.Joined (𝔊.disc 𝔊.k) (2 * 𝔖.radius + 2 * 𝔖.radius) (𝔊.const _ γ.1) (𝔊.const _ (s γ x * (s β x)⁻¹).1 * 𝔊.const _ β.1) := by
        obtain ⟨z, a, rfl⟩ := (mem γ x c).1 p.1
        obtain ⟨z', b, e⟩ := (mem β _ c).1 p.2
        obtain ⟨δ, d, p⟩ := M.pt_eq_iff.1 e
        rw [hs γ z a, ← e, hs β z' b, eq (δ := ⟨δ, d⟩) p, mul_inv_cancel_right, ← map_mul]
        exact Chevalley.Joined.trans a (b.moves p).symm
      have := Subtype.ext (𝔖.eq_of_joined γ.2 (s γ x * (s β x)⁻¹).2 (s γ y * (s β y)⁻¹).2 (this x c p) (this y d q) (by omega))
      rw [mul_inv_eq_iff_eq_mul.1 this]; group
  exact ⟨C, e, small, fun γ => (h γ).imp fun T h z a => (h _ _ (max z)).2 ⟨(mem γ _ (max z)).2 ⟨z, a, rfl⟩, (hs γ z a).symm⟩⟩

include M in
theorem nonempty_moduli : Nonempty E.Moduli := by
  obtain ⟨sheet, eq⟩ := M.exists_sheet
  obtain ⟨C, e, small, h⟩ := M.exists_cover eq
  suffices piece : ∀ b : Ball 𝔖, ∃ T : C.Piece, ∀ z, ((M.germ z).pt, sheet z) ∈ T.pts ↔ z ∈ b.paths from ⟨⟨M, C, e, sheet, M.pt_eq_iff, eq, piece⟩⟩
  intro b
  obtain ⟨T, h⟩ := h ⟨b.γ, b.mem⟩
  obtain ⟨V, c, mV⟩ := M.closed (b.isProper E)
  replace mV (z : Path 𝔊.k 𝔖) := mV (M.germ z).pt (Coords.isMax_pt _)
  replace h {z} (m : z ∈ b.paths) := h z ⟨b.u, ((b.exists_moves z).1 m).imp fun _ => .intro b.le⟩
  refine ⟨T.restrict V c, fun z => ⟨fun t => ?_, fun m => ⟨h m, (mV z).2 ⟨z, m, rfl⟩⟩⟩⟩
  obtain ⟨y, m, q⟩ := (mV z).1 t.2
  obtain ⟨δ, d, p⟩ := M.pt_eq_iff.1 q
  have e := h m
  rw [q] at e
  replace e := T.unique t.1 e
  rw [eq (δ := ⟨δ, d⟩) p, mul_eq_right, Subgroup.mk_eq_one] at e
  exact Exists.imp (fun _ => .imp fun _ h => by simpa only [e, mul_one] using h.trans p) m

end Germs.Model
end ArthurParameters.Carrier
