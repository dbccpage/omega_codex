import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open Matrix Module
open SiegelZilberPink.MumfordTateComplexityBound (Fld)
open Fintype (card)

structure Leaves : Prop where
  is1 : IS1
  is2 : ConjugationAlongIsogenies
  avg : AVG
  key : KeyAveragingOfFull
  tate : LatticeTate
  primeProjectorOfAveraging₂ : PrimeProjectorOfAveraging
  tor : LatticeTorsionBound
  sub : StableSubgroupOfIsogenyBound
  img : GaloisImageOfStableSubgroups
  iso : LatticeIsogenyBound
  ord : EndomorphismOrderBound
  num : NumericalBounds₂
  auxiliaryClaim : ComplexityDegreeBound₂
  mumfordTateSpan : MumfordTateSmallSpan
  prj : HomProjectionBound
  hdg : SmallHodgeAlgebra
  markingSum₂ : MarkingSum
  markingConjugate₂ : MarkingConjugate
  markingIsogeny₂ : MarkingIsogeny
  zarhinTrick₃ : ZarhinTrick

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {L : Sys Γ ι} {L' : Sys Γ κ}
  {X Y R h : ℕ} {k : Fld} {r : FixingAutomorphisms k →* Γ} {χ : Γ → ProfiniteIntegerRing} {Δ : Subgroup Γ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem Small.mono {S : Set (Matrix κ ι ℤ)} (l : X ≤ Y) (s : Small X S) : Small Y S := fun _ m =>
  AddSubgroup.closure_mono (fun _ b => by exact ⟨b.1, fun i j => (b.2 i j).trans (Nat.cast_le.2 l)⟩) (s m)
theorem Order.mono {O : Subring (Matrix ι ι ℤ)} (l : X ≤ Y) (s : Order X O) : Order Y O :=
  ⟨s.1.mono l, s.2.imp fun _ => Exists.imp fun _ b => ⟨b.1, b.2.trans (Nat.cast_le.2 l)⟩⟩
theorem Datum.mono {x} (l : X ≤ Y) (s : Datum (ι := ι) X x) : Datum Y x :=
  ⟨s.1.mono l, fun i j => (s.2.1 i j).trans (Nat.cast_le.2 l), s.2.2.trans (Nat.cast_le.2 l)⟩
theorem Full.mono (l : X ≤ Y) (s : Full L Δ X) : Full L Δ Y := fun L₁ i =>
  (s L₁ i).imp fun _ b => ⟨b.1.trans l, b.2⟩
theorem Ord.mono (l : X ≤ Y) : Ord L Δ X → Ord L Δ Y := fun ⟨γ, O, a, b⟩ => ⟨γ, O, a.mono l, b⟩
theorem Hdg.mono {j : Matrix ι ι ℝ} (l : X ≤ Y) : Hdg j X → Hdg j Y := fun ⟨γ, j₁, E, a, b, c⟩ => ⟨γ, j₁, E, a, b, c.mono l⟩
theorem Iso.mono (l : X ≤ Y) (s : Iso L L' Δ X) : Iso L L' Δ Y := fun a =>
  let ⟨b, m, δ, c, d⟩ := s a; ⟨b, m, δ, c.trans l, d⟩
theorem Pack.mono {c} (l : X ≤ Y) (p : Pack L L' r c X) : Pack L L' r c Y :=
  ⟨fun Δ => (p.ord Δ).mono l, p.hdg.mono l, fun Δ => (p.iso Δ).mono l, p.tat.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n H s => let ⟨N, u, m, a, b, d⟩ := p.sub n H s; ⟨N, u, m, a, b.trans l, d⟩,
    fun n H s a b => p.hasPrimeProjectors₂ n H s a (l.trans_lt b), fun n => (p.img n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n => (p.tor n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩⟩
theorem hom_bare : Hom L L' ⊥ = Hom (.bare L.j) (.bare L'.j) ⊥ := by
  ext a
  refine and_congr Iff.rfl (iff_of_true ?_ ?_) <;> intro s m <;> rw [Subgroup.mem_bot.1 m, map_one, map_one] <;> simp
theorem Isog.comap (i : Isog L L') : Isog (L.comap r) (L'.comap r) :=
  let ⟨a, T, m, b⟩ := i; ⟨a, T, ⟨m.1, fun s _ => m.2 (r s) trivial⟩, b⟩
theorem IsScaleUpToGenus.mono {h'} (s : IsScaleUpToGenus h R) (l : h' ≤ h) : IsScaleUpToGenus h' R := ⟨s.1, fun _ a => s.2 _ (a.trans l)⟩

namespace Leaves
variable (o : Leaves) (s : IsScaleUpToGenus h R) (f : FiniteDimensional ℚ k)
include o s f

theorem core {L : Sys (FixingAutomorphisms k) ι} (l : 4 * card ι ≤ h) (m : IsMarkedOver k L) :
    (∃ N ≤ pw 18 R (finrank ℚ k), Proj (Hom (.bare L.j) (.bare L.j) ⊥) N) ∧ Hdg L.j (pw 25 R (finrank ℚ k)) := by
  obtain ⟨τ, a, b⟩ := o.zarhinTrick₃ k ι L m
  obtain ⟨γ, 𝔥, c, d, e⟩ := o.auxiliaryClaim _ R k τ (s.mono l) f a
  have q := (s.2 _ l).2.2
  have b' := (o.prj ι _ R 0 τ _ s.1 q b a.1).1 γ
  have x : Core _ _ := ⟨c, o.mumfordTateSpan _ R _ _ 𝔥 s.1 q d e⟩
  have y := o.num.1 9 16 17 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  obtain ⟨N, n₁, n₂, -⟩ := (o.prj ι _ R _ _ _ s.1 q b' c.1).2 x
  exact ⟨⟨N, n₁.trans (o.num.1 4 17 18 R _ _ s.1 (by omega) (by omega) y), n₂⟩,
    (o.hdg ι _ R _ _ _ (s.mono l) b' x).mono (o.num.1 24 17 25 R _ _ s.1 (by omega) (by omega) y)⟩

theorem full (l : 4 * card ι ≤ h) (g : Good k r χ L) (Δ) : Full L Δ (pw 19 R (finrank ℚ k)) := fun L₁ i => by
  obtain ⟨N, a, b⟩ := (o.core s f l ((o.markingIsogeny₂ k ι ι _).1 _ i.comap g.marking₂)).1
  obtain ⟨m, c, d⟩ := o.avg _ _ L₁ χ N Δ (((o.is1 _ _ _ L₁ L).2.2.1 i).2.2 χ g.pol) ((o.is2 _ _ _ L₁ L).1 i g.nor)
    (hom_bare (L := L₁) (L' := L₁) ▸ b)
  have q := (s.2 _ l).2.2
  exact ⟨_, ((Nat.mul_le_mul_right N c).trans ((o.num.2.1 0 R N s.1).2.2 _ (by omega)).1).trans
    (o.num.1 1 18 19 R _ _ s.1 (by omega) (by omega) a), d⟩

omit s f in
theorem sum (g : Good k r χ L) (g' : Good k r χ L') (n : Nor L L') (n' : Nor L' L) : Good k r χ (L.sum L') :=
  let ⟨E, e⟩ := g.pol; let ⟨E', e'⟩ := g'.pol
  ⟨⟨_, (o.is1 _ _ _ L L').2.2.2.2 χ E E' e e'⟩, (o.is2 _ _ _ L L').2.1 g.nor n n' g'.nor, o.markingSum₂ k ι κ _ _ g.marking₂ g'.marking₂⟩

theorem subs (l : 8 * card ι ≤ h) (g : Good k r χ L) : Sub L (pw 20 R (finrank ℚ k)) := o.sub _ _ L _ fun L₁ i => by
  have q := (s.2 _ l).2.2
  have a := o.full s f (by rw [Fintype.card_sum]; omega) (o.sum g g g.nor g.nor) ⊤
  have b := (o.is1 _ _ _ L L).2.2.2.1 L L₁ (o.is1 _ _ _ L L).2.1 i
  exact (o.iso _ _ _ L L₁ R _ χ ⊤ s.1 (by omega) g.pol (((o.is1 _ _ _ L₁ L).2.2.1 i).2.2 χ g.pol)
    fun L₂ c => a L₂ (((o.is1 _ _ _ _ _).2.2.1 b).2.1 L₂ c)).mono (o.num.1 16 19 20 R _ _ s.1 (by omega) (by omega) le_rfl)

end Leaves

theorem lat_of (o : Leaves) : LatticeUniformBounds := by
  intro Γ ι κ _ _ _ _ _ L L' g R k r c χ l l' s f hc G G' n n'
  have q := (s.2 _ le_rfl).2.2
  have up : ∀ a < 59, pw a R (finrank ℚ k) ≤ pw 60 R (finrank ℚ k) := fun a b =>
    o.num.1 a 0 60 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1
  have u := o.num.1 16 19 60 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  have e : 16 * g ≤ 32 * (g + 1) ^ 2 ∧ 8 * (card ι * card ι) ≤ 32 * (g + 1) ^ 2 := by
    have := Nat.mul_le_mul l l
    constructor <;> nlinarith
  have two := o.full s f (by rw [Fintype.card_sum]; omega) (o.sum G G' n n')
  have sb : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] {M : Sys Γ μ}, Sub M (pw 20 R (finrank ℚ k)) →
      Sub M (pw 60 R (finrank ℚ k)) := fun p n H s =>
    let ⟨N, u, m, a, b, d⟩ := p n H s; ⟨N, u, m, a, b.trans (up _ (by omega)), d⟩
  have pz := (o.is2 _ _ _ L L).2.2 ι
  refine ⟨fun Δ => (o.ord _ _ L R _ χ Δ s.1 (by omega) G.pol (o.full s f (by omega) G Δ)).mono u,
    (o.core s f (by omega) G.marking₂).2.mono (up _ (by omega)),
    fun Δ => (o.iso _ _ _ L L' R _ χ Δ s.1 (by omega) G.pol G'.pol (two Δ)).mono u,
    o.tate _ _ _ L L' χ _ G.pol G'.pol (o.key _ _ _ _ _ ((two ⊤).mono (up _ (by omega)))),
    sb (o.subs s f (by omega) G), o.primeProjectorOfAveraging₂ _ _ L χ _ G.pol (o.key _ _ _ _ _ ((o.full s f
      (by rw [Fintype.card_sum]; omega) (o.sum G G G.nor G.nor) ⊤).mono (up _ (by omega)))),
    o.img _ _ L _ (sb (o.subs s f (by rw [Fintype.card_prod]; exact e.2)
      ⟨pz.2 χ G.pol, pz.1 G.nor, (o.markingIsogeny₂ k ι ι _).2 G.marking₂⟩)),
    o.tor _ _ _ c _ G.pol.choose_spec.1 (o.key _ _ _ _ _ fun L₁ i => ?_)⟩
  obtain ⟨N, a, b⟩ := (o.core s f (by rw [Fintype.card_sum]; omega)
    ((o.markingIsogeny₂ k _ _ _).1 L₁ i (o.markingSum₂ k ι ι _ _ G.marking₂ (o.markingConjugate₂ k ι _ c hc G.marking₂)))).1
  exact ⟨N, a.trans (up _ (by omega)), hom_bare (L := L₁) (L' := L₁) ▸ b⟩

end AbelianUniformBounds
