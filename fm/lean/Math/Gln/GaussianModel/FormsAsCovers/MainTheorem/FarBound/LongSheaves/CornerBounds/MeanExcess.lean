import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.SimplicityAndGenericity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.ExcessOverLargerField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.DirectSumExcess

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Words
open GaussianFoundations.TestsBoundedBy (even)
open Grand.Limit (Divisors)
open Ser (C)
open Cone (StableLatticeDatum steps Variable induced graded into)
open Lift.Worlds (Part ruleOf weight)
open scoped NNReal ENNReal FormsAsCovers.Summit.Far.Cone

section
variable {F R N : Type} [OpField F] [Ring R] [AddCommGroup N] [Module R N] {G : Gauge R} {φ : F →+* Module.End R N} [Variable φ]

theorem closure_takes {M : Type} [AddCommGroup M] [Module R M] {f : N →ₗ[R] M} {Y Z} (l : Y ≤ Submodule.comap f Z) {v} (m : v ∈ G.closure Y) : f v ∈ G.closure Z := by
  rw [← Submodule.mem_comap, ← Gauge.closure_comap]; exact G.closure_mono l m

theorem into_mem_word {A : Subring F} {Z i v} : into φ i v ∈ word G (induced φ) (A.map C.toRingHom) (graded φ Z) ↔ v ∈ word G φ A (Z i) := by
  rw [show word G (induced φ) (A.map C.toRingHom) (graded φ Z) = _ from congrArg G.closure (Cone.times_graded (A : Set F))]
  exact ⟨fun m => by simpa [word] using closure_takes (Cone.out_mem i) m, closure_takes (f := into φ i) fun _ => Cone.into_mem (X := (times φ A <| Z ·))⟩

end

theorem isGeneric_hom {F Φ N : Type} [OpField F] [OpField Φ] {V : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module V.R N] {φ : Φ →+* Module.End V.R N} (j : F →ₒ Φ) {W m η x}
    (h : Line.IsGeneric (φ.comp j.toRingHom) W m η x) : Line.IsGeneric φ W m η (j x) := by rwa [Line.IsGeneric, j.rank_map]

variable {K F P Γ J I E κ P₁ P₂ ι : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {r q w : ℕ} {Q : Set Site} [Divisors P₁] [Divisors P₂] [Fintype κ] {d d' : ℕ} [NeZero d']
  {X : Summit.Model P₁ d} {X' : Summit.Model P₂ d'} {H : (Summit.convex P₁).Convex} {H' : (Summit.convex P₂).Convex} {v : κ → Γ → ℤ}

local notation "𝐀" => X'.self.all.rich H'

section
variable {Λ Θ : Degrees K F} (x : Cone.Chain (Cone.coarse Λ w) Θ q) [Variable x.φ]

theorem word_keeps {A : Subring F} (t) {a : Module.End x.V.R x.N} {b : Module.End x.lat.V.R x.lat.N}
    (same : ∀ i u, b (into x.φ i u) = into x.φ i (a u)) (keeps : b ∈ (x.lat.pair (A := A.map C.toRingHom) t).ring) {W : Words.Pair x.N x.V} {i} (l : i < q)
    (eq : W.hi = word (length x.V) x.φ A (x.hi i) ∧ W.lo = word (length x.V) x.φ A (x.lo i)) : a ∈ W.ring := by
  have key {Z} (k : ∀ v ∈ word (length x.V) (induced x.φ) (A.map C.toRingHom) (graded x.φ Z), b v ∈ word (length x.V) (induced x.φ) (A.map C.toRingHom) (graded x.φ Z)) :
      ∀ u ∈ word (length x.V) x.φ A (Z i), a u ∈ word (length x.V) x.φ A (Z i) := fun u m => by rw [← into_mem_word, ← same]; exact k _ (into_mem_word.2 m)
  have hi := keeps.1
  simp only [Words.Lat.pair, Words.Lat.span, x.hi_eq] at hi
  refine ⟨?_, ?_⟩
  · rw [eq.1]; exact key (Z := x.hi) hi
  rw [eq.2, ← show x.cut i = x.lo i from ite_eq_left l]; exact key (Z := x.cut) keeps.2

theorem exists_piece [NeZero q] {𝔠} {L : Words.Letters (Lift.Sym 𝐀) I E Λ Q} (cone : Cone.Contracted Θ 𝔠 w L) {p : κ → Part 𝐀} {wild : J → Module.End x.V.R x.N}
    {ω : J → Module.End x.V.R (Cone.Amb x.φ)} (same : ∀ j i u, ω j (into x.φ i u) = into x.φ i (wild j u)) (keeps comm) {part o ε U} {y : Bool → FreeRing (J ⊕ I ⊕ E)} (count : Q.Countable)
    (one : (L.letter (.inl o)).1 = 1) (bits : ∀ k a, weight v part k a = 0 ∨ weight v part k a = 1) (made : Orders.Made U ((Orders.Formula.map ⊤ (y false)).comap (y true)))
    (le : letI z := (Case.scale (q : ℝ≥0)⁻¹ ⟨_, cone.letters, ruleOf p v, x.lat, ω, keeps, comm⟩).excess part o ((Orders.Formula.map ⊤ (y false)).comap (y true)); z 0 - z 1 ≤ ε)
    (W : Fin q → Words.Pair x.N x.V) (eq : ∀ i, (W i).hi = word (length x.V) x.φ L.ring (x.hi i) ∧ (W i).lo = word (length x.V) x.φ L.ring (x.lo i)) :
    ∃ (i : _) (z : κ → ℝ), ∑ k, (weight v part k 0 - weight v part k 1 : ℝ) * z k ≤ ε ∧
      ∀ k, Double.Lifted (p k) (W i) (fun s => x.φ (QuaternionForms.move L.J (L.arrow s))) (FreeRing.lift (Sum.elim wild (x.φ <| L.letter ·)) <| y ·) (z k) := by
  let Z : Case K (Ser F) _ Γ J I E Q := ⟨_, cone.letters, ruleOf p v, x.lat, ω, keeps, comm⟩
  let a := Sum.elim (fun s => x.φ (QuaternionForms.move L.J (L.arrow s))) (Sum.elim wild (x.φ <| L.letter ·))
  let b : _ → Module.End x.V.R (Cone.Amb x.φ) := Sum.elim (fun s => Z.P.φ (QuaternionForms.move Z.F.J (Z.F.arrow s))) (Subquotient₃.symbols Z)
  replace same : ∀ g i u, b g (into x.φ i u) = into x.φ i (a g u) := by
    rintro (s | j | e) i u
    exacts [(congrArg (induced x.φ · _) (Cone.moveHom_C ..)).trans (Cone.C_into _ u), same j i u, Cone.C_into (φ := x.φ) _ u]
  have mem : ∀ g, b g ∈ (Subquotient₃.wordOf Z).ring := by
    rintro (s | g)
    · obtain m | ⟨⟨c, mem⟩, lies⟩ := Z.F.central s
      · exact let h := Subquotient₃.sends_word Z (Z.F.move_mem m); ⟨h.1, h.2⟩
      have comm z := ((Nominal.lies z).apart lies (by simp)).commute.map Z.P.φ
      exact Set.mem_of_eq_of_mem (s := (Subquotient₃.wordOf Z).ring) (congrArg Z.P.φ (move_eq_self _ lies nofun))
        ⟨Subquotient₃.word_map _ _ comm (Subquotient₃.mem_base Z.P mem).1, Subquotient₃.word_map _ _ comm (Subquotient₃.mem_base Z.P mem).2⟩
    exact let h := (Subquotient₃.onPencil_eq Z count g).1; ⟨h.1, h.2⟩
  have each (g) (i : Fin q) := word_keeps x Z.F.isRing.tame (same g) (mem g) i.2 (eq i)
  obtain ⟨z, lifted, sum⟩ := Double.excess_sum (Y := Z) (p := p) (W := W) (o := o) (ω := fun s => x.φ (QuaternionForms.move L.J (L.arrow s))) (σ := Sum.elim wild (x.φ <| L.letter ·))
    count rfl (Subtype.ext ((congrArg C one).trans (map_one _))) bits each (by
      rintro (j | e) s
      swap; exact (L.comm e s).map x.φ
      have : Commute (b (.inr (.inl j))) (b (.inl s)) := comm j _ ((lies_move _ (Nominal.lies _)).mono ((Set.image_subset_range ..).trans L.aside.subset_compl_left))
      exact LinearMap.ext fun u => by simpa [same] using! congrArg (Cone.out x.φ 0) (LinearMap.congr_fun this (into x.φ 0 u)))
    (x.type_eq Z.F.isRing.tame rfl W (ω := a) eq (fun g => ⟨mem g, each g⟩) same) y
  have q0 : (0 : ℝ≥0) < q := Nat.cast_pos.2 (NeZero.pos q)
  change (Z.scale _).excess _ _ _ _ - (Z.scale _).excess _ _ _ _ ≤ _ at le
  simp only [Z.excess_scale part (inv_pos.2 q0) made, sum, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul] at le
  rw [NNReal.coe_inv, inv_mul_le_iff₀ (NNReal.coe_pos.2 q0)] at le
  obtain ⟨i, -, small⟩ := Finset.exists_le_of_sum_le (s := .univ) (f := fun i => ∑ k, (weight v part k 0 - weight v part k 1 : ℝ) * z i k) (g := fun _ => ε) Finset.univ_nonempty
    (by rw [Finset.sum_comm]; simpa [Finset.mul_sum] using le)
  exact ⟨i, z i, small, lifted i⟩

end

variable [Algebra ℚ F] {V : Boxes.Surface K F P} {D₀ : V.Excess}

variable (J) in
def Decides {Arr : Type} (T : ℕ → Cone.Stage V r D₀) (c top : ℝ≥0) (count : Q.Countable) (b : Blocks Q) (part : Fin 3 → Option Γ) (o : I) (good : StableLatticeDatum Arr Γ J I E Q T → Prop) : Prop :=
  ∀ ⦃α : Type⦄ ⦃𝓘 : Ultrafilter α⦄ ⦃μ M⦄ ⦃Z : α → StableLatticeDatum Arr Γ J I E Q T⦄, Tendsto (fun i => ((Z i).n, (Z i).w)) 𝓘 (atTop.curry atTop) → (∀ᶠ i in 𝓘, good (Z i)) → Tendsto (Z · |>.η) 𝓘 (𝓝 0) →
    0 < μ → (∀ᶠ i in 𝓘, (Z i).case.len ∈ Set.Icc μ M) → ∀ ⦃𝓕 : ∀ i, Filter (Words.Lat (Z i).case.Λ)⦄, (∀ i, Words.Lat.Closed (𝓕 i)) → (∀ i, pure (Z i).Y ≤ 𝓕 i) →
    (∀ n, ∀ η > 0, ∀ᶠ i in 𝓘, ∀ᶠ M in 𝓕 i, ((Z i).case.F.setup J b part).Simple (Z i).R η c top n M) →
      ∃ 𝒰 𝒱, Case.IsLimit c count b part (.map (Z · |>.case) 𝓘) 𝒰 ∧ Orders.Compares (𝒰.map (.comap (.op <| .own ·))) 𝒱 o

variable [Nonempty P₁] [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α] (list : Option α → Subquotient₃.Terms X X') {S : Diagonal.Pairing X'} {π : Far.Lined ι X X'}
  {Λ₀ : Degrees K F} (δ : π.link.Lowering S Λ₀) (N : ℕ) (g : Deg H) (U : P₂ → ℝ) (ψ : F →ₒ F) (const : X.k →ₒ K) {M : ℕ} {G : ℝ} {top : ℝ≥0}

variable (V r H') in
theorem eventually_small [RamanujanBound.IsHard (lin K)] {part : Fin 3 ↪ Γ} (bits : ∀ k p, weight v (some ∘ part) k p = 0 ∨ weight v (some ∘ part) k p = 1)
    (rounds : Line.HasRounds ι d d' M N G) (G0 : 0 ≤ G) (far : (Lift.numbers d').N < M ∧ M ≤ N) (big : 3 * (Fintype.card κ * Lift.huge d') ≤ top) {c₀ : ℝ≥0} (c0 : 0 < c₀) (c₁ m : ℝ≥0)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ s : Subquotient₃.Script list δ N g U, s.IsTied const θ → ∀ c ∈ Set.Icc c₀ c₁, ∀ ⦃D₀⦄ ⦃T : ℕ → Cone.Stage V r D₀⦄ ⦃b good⦄,
      Decides (Subquotient₃.WildSymbols X X' α) T c top (s.countable.image even) b (some ∘ part) none good → ∀ ⦃A : Subring F⦄, (∀ n o, (T n).ρ.cross.degrees.IsTame (Wide.rings b A o)) →
      ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃f : Line.Product ι X X'⦄ ⦃fits : f.lines.Fits H H'⦄ ⦃a e⦄ (Z : I → StableLatticeDatum (Lift.Sym 𝐀) Γ (Subquotient₃.WildSymbols X X' α) (Subquotient₃.OwnSymbol X) (Subquotient₃.Shared X) (even '' s.Q) T),
      Tendsto (fun i => ((Z i).n, (Z i).w)) l (atTop.curry atTop) → Tendsto (Z · |>.η) l (𝓝 0) → AreEventuallySlim b A l Z → (∀ᶠ i in l, (Z i).Y.base.space.len ≤ m) →
      (∀ i, (∀ y ∈ s.flat, ψ y ∈ A ⊓ (Z i).L.ring) ∧ ∀ e, (Z i).L.letter e = ψ (s.letter e)) → (∀ i, ∃ p : κ → Part 𝐀, (Z i).R = ruleOf p v) →
      (∀ i a, Laurent.Lies s.Q a → (Z i).wild (.inr a) = (Z i).Y.φ (C (ψ (ev (emb K F (const a)))))) → (∀ᶠ i in l, good (Z i) ∧ IsGlobal N M A κ fits a c (e / 2 ^ (Z i).n) (Z i)) →
        ∀ᶠ i in l, letI x := (Z i).case.excess (some ∘ part) none ((Orders.Formula.map ⊤ (Subquotient₃.polyOf list false)).comap (Subquotient₃.polyOf list true)); x 0 - x 1 ≤ ε := by
  obtain ⟨size, rules⟩ : ∃ size, ∀ p : κ → Part 𝐀, ∃ R : κ → Lift.Worlds.Family (Lift.Sym 𝐀) size, ruleOf p v = Lift.Worlds.rule R v := ⟨_, fun p => ⟨(p · |>.family), rfl⟩⟩
  refine (Subquotient₃.Script.eventually_accurate (Arr := Lift.Sym 𝐀) (n := N) (list := list) (g := g) (U := U) (δ := δ) (ψ := C.comp ψ) (κ := const) size bits c0 c₁ m pos).mono ?_
  intro θ main s tied c bounds D₀ T b good decides A tame I l f fits a e Z late inside slim short letters rule consts paired
  have simple k η := eventually_simple b (Z := Z) (η := η) rounds G0 far big tame late short (paired.mono fun _ => And.right) slim (some ∘ part) k
  refine mem_iff_ultrafilter.2 fun 𝓘 le => ?_
  specialize main s tied c bounds (𝓘 := 𝓘) (Y := (Z · |>.case)) (count := s.countable.image even) (b := b)
  refine main (fun i => ⟨⟨fun y m => ?_, fun e => ?_, consts i⟩, ?_⟩) (le short) (fun y m η z => le ((simple 0 η z).mono fun i h => ?_)) fun μ μ0 large => ?_
  · exact Subring.mem_map.2 ⟨ψ y, ((letters i).1 y m).2, rfl⟩
  · exact congrArg C ((letters i).2 e)
  · obtain ⟨p, e⟩ := rule i; exact (rules p).imp fun _ => e.trans
  · exact isGeneric_hom C (h.2 _ ((letters i).1 y m))
  exact decides (Z := Z) (M := m) (late.mono_left le) (le (paired.mono fun _ => And.left)) (inside.mono_left le) μ0 (large.and (le short)) (fun i => closed_likes (P := (Z i).Y))
    (fun _ => pure_le_principal _ |>.2 mem_likes) fun k η z => le ((simple k η z).mono fun _ => And.left)

end FormsAsCovers.Summit.Far.End
