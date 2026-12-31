import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.FiltrationFreeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.StableFamilyData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.WideSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.BoundedHulls

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Tower
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Diagonal.LatticeTranslates Submodule
open GaussianFoundations.TestsBoundedBy (even)
open Grand.Limit (Divisors IsConvex)
open Words (length)
open scoped NNReal ENNReal

section
variable {K F P J Q N : Type} [OpField K] [OpField F] [Consts K F] {S : Boxes.Surface K F P} {r : ℕ} {A R v : P → ℝ} [Divisors Q] {X : Summit.Model Q r} {V : Bound.Flat.Values} [AddCommGroup N]
  [Module V.R N] {w : X.self.flat.Fn →+* Module.End V.R N} {π : Boxes.Link S X} {D₀} {B : J → Boxes.Rows S r D₀ (Boxes.space V (w.comp π.j))} [Fintype J] [Nonempty J] (T : Tower A R v B)
  (k₁ : ℕ) (γ : Site ↪ Site)

variable (J N V) in
def diagonal : Module.End V.R N →+* Module.End V.R (J → N) := ⟨⟨⟨(·.compLeft J), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

variable (B) in
abbrev sheet : Boxes.Sheet S r D₀ := ⟨V, J → N, _, (Boxes.Rows.pi B (ψ := (diagonal J N V).comp (w.comp π.j)) fun _ => rfl).move γ⟩

abbrev whole : TwistedSubquotient (sheet B γ).rows.bundle A R (T.g + T.k + r + k₁ + r) :=
  TwistedSubquotient.move (B := ⟨V, J → N, (diagonal J N V).comp (w.comp π.j), .pi B fun _ => rfl⟩) (.pi (fun _ => rfl) (T.blockSubquotient k₁)) γ

abbrev blocks (i : ℕ) : Submodule V.R (J → N) := .pi .univ fun j => T.hull j (T.gen j i) 0

include T in
theorem hasAxes : HasAxes (sheet B γ) {x | ∀ a, Commute x (((diagonal J N V).comp w).comp (moveHom γ) a)} := fun L m => by
  obtain ⟨x, mem, sum⟩ := Wild.Base.exists_axes X.self (π.convex m)
  have keeps {E a} (k : a ∈ X.self.wideSec (π.pull E)) {D u} (i : u ∈ (sheet B γ).rows.row D) : diagonal J N V (w a) u ∈ (sheet B γ).rows.row (D + E) :=
    fun j t => T.keeps j j D E le_rfl (mem_spanned (by rwa [sub_self, zero_smul, zero_add]) (i j t))
  refine ⟨((diagonal J N V).comp w <| x ·), fun i _ => ((x i).2.comm _).map _, fun i _ => ((x i).2.comm _).map ((diagonal J N V).comp w), fun i D => map_le_iff_le_comap.2 fun _ => keeps (mem i),
    fun E e l D _ u k => ?_⟩
  obtain ⟨b, p, eq⟩ := sum (π.convex e) (X.self.wide.one (by simpa only [map_zero, map_add, map_nsmul] using π.mono l))
  rw [← show ∑ i, diagonal J N V (w (x i)) (diagonal J N V (w (b i)) u) = u by simpa using congr(diagonal J N V (w $eq) u)]
  exact sum_mem fun i _ => mem_iSup_of_mem i (mem_map_of_mem (keeps (by rw [map_add, map_nsmul]; exact p i) k))

theorem divides_whole (room : IsConvex (T.a - r • π.pull v⁺)) : (T.whole k₁ γ).Y.Divides v ∧ (T.whole k₁ γ).N.Divides v :=
  ⟨fun D m => (pi_mono (R := V.R) (φ := fun _ => N) fun j _ => T.divides_top j room D m).trans (Boxes.pi_sup (R := V.R) (N := N) ..).le,
    fun D m => (pi_mono (R := V.R) (φ := fun _ => N) fun j _ => T.divides j D m).trans (Boxes.pi_sup (R := V.R) (N := N) ..).le⟩

structure HasSmallDefect (t t' : ℕ) (δ : ℝ≥0) : Prop where
  room : IsConvex (T.a - r • π.pull v⁺)
  rungs : 0 < T.m ∧ ∃ s ≥ r, 2 * s + (k₁ + r) ≤ T.g ∧ t ≤ T.m * s
  near : ∑ j, length V (T.hull j (T.gen j T.m) 0) (T.hull j (T.gen j 0) 0) ≤ δ
  far : r + t' ≤ T.m * T.g
  deep (j : J) : (B j).row ((T.g + T.k + r + r + t') • A + k₁ • R) ≤ T.hull j (T.rel (T.m + T.m)) 0
  pure : ∑ j, length V (T.hull j (T.gen j 0) 0 ⊓ T.hull j (T.rel (T.m + T.m)) 0) (T.hull j (T.rel 0) 0) ≤ δ

theorem HasSmallDefect.steady {t t' δ ξ} (h : T.HasSmallDefect k₁ t t' δ) (unit : IsScalar S v ξ) : (T.whole k₁ γ).IsSteady v (T.blocks 0) (T.blocks T.m) t t' δ := by
  obtain ⟨-, ⟨pos, s, room, wide, long⟩, -, far, deep, pure⟩ := id h
  have top D := Twisted.piece_pi (ψ := (diagonal J N V).comp (w.comp π.j)) (fun _ => rfl) (T.blockSubquotient k₁ · |>.Y) R D
  have bot D := Twisted.piece_pi (ψ := (diagonal J N V).comp (w.comp π.j)) (fun _ => rfl) (T.blockSubquotient k₁ · |>.N) R D
  refine ⟨fun _ m j t => T.hull_le_blockSubquotient_row j 0 (m j t), fun u l => (top _).trans_le ((pi_mono (R := V.R) (φ := fun _ => N) fun j _ => T.spans j unit room wide pos (l.trans long)).trans
    ((Boxes.pi_sup (R := V.R) (N := N) ..).trans_le (sup_le_sup_left (bot _).ge _))), ((length V).pi ..).trans_le h.near, le_trans ((length V).mono ?_ ?_) (((length V).pi _ _).trans_le
      ((Finset.sum_congr rfl fun j _ => (length V).self_inf ..).trans_le pure))⟩
  exacts [fun _ m j t => ⟨m.1 j t, T.blockSubquotient_row_le_hull j far (deep j) (m.2 j t)⟩,
    (bot 0).ge.trans' (pi_mono (R := V.R) (φ := fun _ => N) fun j _ => (inf_le_inf (inf_le_left.trans (T.hull_mono j ((T.mono j).1 T.m.zero_le) le_rfl))
      (T.hull_mono j ((T.mono j).2 T.m.zero_le) le_rfl)).trans (T.torsion_le j))]

theorem HasSmallDefect.kills {t t' δ ξ z} {u c : ℕ} (h : T.HasSmallDefect k₁ t t' δ) (unit : IsScalar S v ξ) (le : u ≤ t) (mem : z ∈ S.sec (c • R⁺)) (short : c ≤ T.g)
    (dead : ∀ j, T.hull j (T.gen j T.m) 0 ≤ (T.hull j (T.rel T.m) 0).comap (w (π.j (move γ z)))) :
    (T.whole k₁ γ).Y.piece R (u • v⁺) ≤ ((T.whole k₁ γ).N.piece R (u • v⁺)).comap ((sheet B γ).φ z) := by
  have cone := nsmul_mem (S.sup_mem T.mem.2.1 (zero_mem _)) c
  refine ((h.steady T k₁ γ unit).spans u le).trans (sup_le (fun x m => (T.whole k₁ γ).N.piece_mono (nsmul_nonneg (posPart_nonneg v) u) ?_)
    (iSup_le fun a => map_le_iff_le_comap.1 (((T.whole k₁ γ).N.keeps _ cone mem).trans ((T.whole k₁ γ).N.le_piece (a + c) (le_of_eq (by rw [posPart_def R]; module))))))
  exact (Twisted.piece_pi (ψ := (diagonal J N V).comp (w.comp π.j)) (fun _ => rfl) (T.blockSubquotient k₁ · |>.N) R 0).ge fun j t => T.short_le j ⟨dead j (m j t),
    T.hull_le j (D := c • R⁺) le_rfl ((nsmul_le_nsmul_right T.flat c).trans (T.le short)) (spanned_keeps (by rw [map_zero, add_zero, add_sub_cancel_left]; exact π.sec cone (S.copy _ mem)) (m j t))⟩

structure IsWild (O : Set Site) (x : Module.End V.R (J → N)) : Prop where
  form : ∃ M s, Lies O s ∧ (∀ a, Commute M (diagonal J N V a)) ∧ M * diagonal J N V (w (move γ s)) = x
  keeps (D) : (T.whole k₁ γ).Y.row D ≤ ((T.whole k₁ γ).Y.row D).comap x ∧ (T.whole k₁ γ).N.row D ≤ ((T.whole k₁ γ).N.row D).comap x

theorem isWild_zero {O} : T.IsWild k₁ γ O 0 := ⟨⟨0, 0, .of_fixed smul_zero, fun _ => .zero_left _, zero_mul _⟩, fun _ => ⟨le_top.trans (comap_zero _).ge, le_top.trans (comap_zero _).ge⟩⟩

theorem isWild_send [DecidableEq J] {O y j j'} {c : ℝ} (lies : Lies O y) (mem : move γ y ∈ X.self.wideSec (c • T.H)) (le : c ∈ Set.Icc 0 (T.lv j' - T.lv j : ℝ) ∧ T.gen j 0 ≤ T.gen j' 0) :
    T.IsWild k₁ γ O (.single V.R (fun _ => N) j' ∘ₗ w (move γ y) ∘ₗ .proj j) :=
  have key {Z : J → Submodule V.R N} (l : Z j ≤ (Z j').comap (w (move γ y))) : .pi .univ Z ≤ (Submodule.pi .univ Z).comap (.single V.R (fun _ => N) j' ∘ₗ w (move γ y) ∘ₗ .proj j) :=
    fun _ i => le_comap_single_pi Z (l (i j trivial))
  ⟨⟨.single V.R (fun _ => N) j' ∘ₗ .proj j, y, lies, fun a => LinearMap.ext fun v => Pi.single_op (fun _ => a) (fun _ => a.map_zero) j' (v j), rfl⟩,
    fun D => ⟨key (T.wild (k₁ := k₁) j mem le.1 le.2 D).1, key (T.wild (k₁ := k₁) j mem le.1 le.2 D).2⟩⟩

variable (ι : F →ₒ X.self.flat.Fn) (eq : ∀ x, ι x = π.j x)
include eq

omit [Fintype J] [Nonempty J] in
theorem move_link (x) : move γ (ι x) = π.j (move γ x) := (map_move γ _ (map_smul ι) x).symm.trans (eq _)

theorem isWild_base {O x} (lies : Lies O x) (mem : x ∈ S.sec 0) : T.IsWild k₁ γ O ((sheet B γ).φ x) :=
  have key (Z : Twisted (sheet B γ).rows.bundle) D := map_le_iff_le_comap.1 ((Z.keeps D (zero_mem _) mem).trans (Z.mono (add_zero D).le))
  ⟨⟨1, ι x, ι.lies_iff.2 lies, fun _ => .one_left _, by rw [one_mul, move_link γ ι eq]; rfl⟩, fun _ => ⟨key .., key ..⟩⟩

end

section
open Wild.Base (surface Fn)
variable {P Ω₀ J W Q N : Type} [Graph.Meets 1 P] [AddCommGroup Ω₀] [Module ℚ Ω₀] {Ω : Submodule ℚ Ω₀} {X₀ : Summit.Model P 2} {σ : Far.Steady.Strip Ω} {τ : Far.Torus Ω₀ X₀} {Y : X₀.Over}
  {r n u k₁ : ℕ} {s : End.Stairs σ τ Y r} [Divisors Q] {X : Summit.Model Q r} {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] {w : X.self.flat.Fn →+* Module.End V.R N}
  {π : Boxes.Link (surface Y ⊤) X} {D₀} {B : J → Boxes.Rows (surface Y ⊤) r D₀ (Boxes.space V (w.comp π.j))} [Fintype J] [Nonempty J] (T : Tower (s.cross n).A (s.foot.R (s.j n)) (-τ.ord σ.ξ) B)

local notation "𝐤" => Tower.g T + Tower.k T + r + k₁ + r

abbrev blockTower {γ O δ} (ι : Fn Y →ₒ X.self.flat.Fn) (eq : ∀ x, ι x = π.j x) (calm : T.HasSmallDefect k₁ (s.G n * 𝐤 * s.Λ n) (4 * (s.G n * 𝐤) + 3 * (polesPerDepth r + 8) * 𝐤) δ)
    {x : W → _} (wild : ∀ e, T.IsWild k₁ γ O (x e)) (side : s.G n * 𝐤 ∈ Set.Icc (4 * (Cone.steps n ^ 6 * (u + 1))) (5 * (Cone.steps n ^ 6 * (u + 1))))
    (size : (Cone.steps n ^ 6 * (u + 1)) ^ 2 * ∑ j, (B j).u ≤ s.M n) : s.StableSubquotientData W n u D₀ O :=
  have h := exists_wilds (B := sheet B γ) (X := s.foot.cross Y (s.allows n).le) ι (ψ := ((diagonal J N V).comp w).comp (moveHom γ))
    (fun x => congrArg ((diagonal J N V).comp w) (move_link γ ι eq x)) (T.hasAxes γ)
  letI := h.choose; have k := h.choose_spec.choose_spec
  { B := sheet B γ, β := T.whole k₁ γ, b := T.blocks 0, b' := T.blocks T.m, δ, side, size, box := h.choose_spec.choose, rank := k.1, rel := k.2.1
    steady := calm.steady T k₁ γ (s.foot.crosses Y).fast
    divides := T.divides_whole k₁ γ calm.room
    wild e := ⟨x e, let ⟨M, a, lies, comm, e⟩ := (wild e).form; e ▸ mul_mem ((k.2.2 O).1 M fun _ => comm _) ((k.2.2 O).2 a lies)⟩
    keeps e D := ((wild e).keeps D).imp map_le_iff_le_comap.2 map_le_iff_le_comap.2 }

end

open Subquotient₃ (Script Block valuesOf)
variable {P P' P₀ K Ψ α : Type} [Divisors P] [Divisors P'] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Fintype α] [DecidableEq α]
  {list : Option α → Subquotient₃.Terms X X'} {H : (Summit.convex P).Convex} {g : Deg H} {U : P' → ℝ} {t : ℝ} {Λ₀ Λ : Degrees K Ψ}

theorem isWild_block_tower {S : Diagonal.Pairing X'} {ℓ : Far.Link X X'} {δ : ℓ.Lowering S Λ₀} (s : Script list δ n (t • g) U) {fl : Subquotient₃.Flow X Λ t} {E c} {𝓢 : S.Scene (B := E) c} [Algebra ℚ 𝓢.R]
    [RamanujanBound.BigLength 𝓢.R] {V : Boxes.Surface K Ψ P₀} (C : Boxes.Chart V) {π : Boxes.Link V X'} {w : X'.self.flat.Fn →+* Module.End (valuesOf 𝓢).R 𝓢.N} {D₀ A R v}
    {B : Block α → Boxes.Rows V d' D₀ (Boxes.space (valuesOf 𝓢) (w.comp π.j))} (T : Tower A R v B) (k₁ γ) (ι : Ψ →ₒ X'.self.flat.Fn) (eq : ∀ x, ι x = π.j x)
    (acts : ∀ x, w (π.j (move γ (fl.back x))) = s.b.base 𝓢 x) {a : ℝ} (low : ∀ k ≠ .top, a ∈ Set.Icc 0 (T.lv .top - T.lv k : ℝ) ∧ T.gen k 0 ≤ T.gen .top 0)
    (wide : ∀ x ∈ sectionsOnSites X' s.Q (s.a • U), ∃ y, Lies (even '' s.Q) y ∧ move γ y ∈ X'.self.wideSec (a • T.H) ∧ s.b.wild 𝓢 x = w (move γ y)) (κ e) : T.IsWild k₁ γ (even '' s.Q) (s.wild 𝓢 κ e) := by
  obtain ⟨k, x⟩ | x := e <;> simp only [Script.wild] <;> split_ifs with m <;> try exact T.isWild_zero k₁ γ
  · obtain ⟨y, lies, mem, e⟩ := wide _ m.2
    rw [e]; exact T.isWild_send k₁ γ lies mem (low k m.1)
  rw [← acts]; refine T.isWild_base k₁ γ ι eq (fl.back.lies_iff.2 (lies_move even (lies_emb (κ.lies_iff.2 m)))) ?_
  rw [show ev (emb K Ψ (κ x)) = _ from (map_move even _ (map_smul (emb K Ψ)) _).symm, fl.const]; exact V.mono (zero_nsmul _).le (C.degrees.const 0 _)

theorem _root_.FormsAsCovers.Summit.Far.Subquotient₃.Script.exists_lying [NeZero d'] {ι : Type} [Fintype ι] {E wide β F₀} {κ : Diagonal.Kernel (X := X') E wide β F₀} (f : Subquotient₃.ScaledKernel κ t) {π : Lined ι X X'}
    {δ : π.link.Lowering κ.S Λ₀} (s : Script list δ n (t • g) U) {A : Diagonal.Native X'} (L : A.Limit) (pos : 0 < t) {x} (m : x ∈ sectionsOnSites X' s.Q (s.a • U)) :
    letI γ := (s.b.g⁻¹ : Site ≃ Site).toEmbedding; ∃ y, Lies (even '' s.Q) y ∧ move γ y ∈ X'.self.wideSec ((s.a / t) • U) ∧ s.b.wild (f.scene L.host) x = L.w (move γ y) := by
  obtain ⟨y, rfl⟩ := f.flows.onto x
  obtain ⟨γ, e⟩ := exists_move_eq even y
  refine ⟨Diagonal.termwise X' (ev y), (Diagonal.termwise X').lies_iff.2 (lies_move even (f.φ.lies_iff.1 m.2)), ?_⟩
  rw [move_eq _ (Nominal.lies _) (g := s.b.g⁻¹) fun _ _ => rfl, ← map_smul (Diagonal.termwise X')]
  exact ⟨Diagonal.mem_sections_iff_termwise.1 (Diagonal.smul_mem_sections₃ _ (Set.mem_of_eq_of_mem e (Diagonal.smul_mem_sections₃ γ (f.flows.secs.1 (by rw [smul_smul, mul_div_cancel₀ _ pos.ne']; exact m.1))))), s.wild_eq f L y⟩

end FormsAsCovers.Summit.Far.Long.Tower
