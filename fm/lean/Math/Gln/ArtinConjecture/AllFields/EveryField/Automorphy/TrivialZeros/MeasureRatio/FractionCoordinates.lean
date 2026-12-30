import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.OverconvergentCoordinates
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.HolomorphicFraction
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.SectionsHolomorphic
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology Companions₂.HyperplaneSections
open _root_.ArtinAllFields.EF.An (HolOn)
open ArtinSoluble.L.Rep.Minors (Frames)
open GreenLemma.ThickeningCoordinates (Thick)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : L.Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : Companions₂.CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}
  {Λ B A I : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing B] [IsCNL B] [PComplete p B] [Fintype I] [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A]
attribute [local instance] qp

structure Lies (f : Λ →+* B) (e : I → B) (ι₀ : Λ →+* C) (ι : B →+* A) (ρ : A →A[C] C) : Prop where
  one : NormOneClass A
  pt₀ : IsPoint ι₀
  pt : IsPoint ι
  com : ι.comp f = (algebraMap C A).comp ι₀
  nil : ∃ j : ℕ, ∀ x, (algebraMap C A (ρ x) - x) ^ j = 0
  form : ∀ i, ∃ l : A →L[C] C, ∀ c : I → C, l (∑ i, ι (e i) * algebraMap C A (c i)) = c i

variable (𝔈 𝒯 t m) in
structure Pair (ι : B →+* A) (θ θ' : 𝒯.E.𝔸 B) (g g' : Chars 𝒯.G C → A) : Prop where
  hol : HolOn (𝒯.hyp t C m) g
  hol' : HolOn (𝒯.hyp t C m) g'
  far : ∃ l, (l * θ).IsOver ∧ (l * θ').IsOver ∧ ∀ᶠ y in 𝒯.far 𝔈 t C m, ∃ κ, g y.2 = κ * 𝒯.E.val ι (l * θ) y.2 ∧ g' y.2 = κ * 𝒯.E.val ι (l * θ') y.2

variable (𝔈) in
def IsGood (γ : Companions₂.Path 𝒯 t C m) (first : Bool) (ι : Λ →+* C) (a a' : 𝒯.E.𝔸 Λ) : Prop := a' ≠ 0 ∧ ∃ (e e' : 𝒯.E.𝔸 Λ) (f f' : Chars 𝒯.G C → C), e.IsOver ∧ e'.IsOver ∧ e' ≠ 0 ∧
  a * e' = a' * e ∧ HolOn (𝒯.hyp t C m) f ∧ HolOn (𝒯.hyp t C m) f' ∧ γ.jet f' ≠ 0 ∧ γ.jet f' ∣ γ.jet f ∧ (first ∨ f' γ.χ ≠ 0) ∧
  (∃ᶠ y in 𝒯.far 𝔈 t C m, 𝒯.E.val ι e' y.2 ≠ 0) ∧ ∀ᶠ y in 𝒯.far 𝔈 t C m, f y.2 * 𝒯.E.val ι e' y.2 = f' y.2 * 𝒯.E.val ι e y.2

variable {f : Λ →+* B} {r : B →+* Λ} [IsLocalHom f] [IsLocalHom r] {e : I → B} {ι₀ : Λ →+* C} {ι : B →+* A} {ρ : A →A[C] C}

theorem Lies.has (h : Lies f e ι₀ ι ρ) {x : 𝒯.E.𝔸 Λ} (o : x.IsOver) : Has ι (𝒯.E.spec f x) fun χ : Chars 𝒯.G C => algebraMap C A (𝒯.E.val ι₀ x χ) := by
  have := h.one
  obtain ⟨a, b⟩ := has_spec (C := C) h.pt f o
  exact ⟨a, b.mono fun χ k => by rw [k, h.com, val_comp h.pt₀]⟩

theorem has_const (pt : IsPoint ι) (a : B) : Has ι (algebraMap B (𝒯.E.𝔸 B) a) fun _ : Chars 𝒯.G C => ι a := by
  rw [IsScalarTower.algebraMap_apply B (Iwasawa B 𝒯.G)]
  exact ⟨Bdry.isOver_algebraMap _, (𝒯.E.val_algebraMap pt).mono fun χ k => by rw [k, L.ev_algebraMap]⟩

theorem sub_den {R T : Type} [CommRing R] [CommRing T] [Algebra R T] (S : Subalgebra R T) {x y : T} (hx : x ∈ S) (hy : y ∈ S) (n : IsNilpotent (y - x)) :
    ∃ j : ℕ, ∃ q ∈ S, y ^ j = x * q := by
  obtain ⟨j, z⟩ := n
  obtain ⟨q, e⟩ := dvd_pow_of (B := S) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (j := j) (Subtype.ext z)
  exact ⟨j, q, q.2, congrArg Subtype.val e⟩

theorem val_pow (pt : IsPoint ι) {x : 𝒯.E.𝔸 B} (o : x.IsOver) (j : ℕ) : ∀ᶠ χ in 𝒯.E.near C, 𝒯.E.val ι (x ^ j) χ = 𝒯.E.val ι x χ ^ j := by
  simpa only [Finset.prod_const, Finset.card_range] using 𝒯.E.val_prod (C := C) pt (.range j) (x := fun _ => x) fun _ _ => o

theorem Lies.res (h : Lies f e ι₀ ι ρ) (th : Thick f r) {x : 𝒯.E.𝔸 B} (o : x.IsOver) : ∀ᶠ χ in 𝒯.E.near C, 𝒯.E.val ι₀ (𝒯.E.spec r x) χ = ρ (𝒯.E.val ι x χ) := by
  obtain ⟨j, z⟩ := (thick_edge th 𝒯.E).sub x
  obtain ⟨a, b⟩ := h.has (x := 𝒯.E.spec r x) (Edge.isOver_map r 𝒯.E.isHom_id o)
  filter_upwards [b, val_pow (C := C) h.pt ((Bdry.dagger _ _).sub_mem a o) j, 𝒯.E.val_sub (C := C) h.pt a o, 𝒯.E.val_zero (C := C) h.pt] with χ b k s n
  rw [z, n, s, b] at k
  have := (IsNilpotent.map ⟨j, k.symm⟩ ρ).eq_zero
  rwa [map_sub, AlgHomClass.commutes, sub_eq_zero] at this

theorem cross (l : A →L[C] C) {g g' Q κ x x' q : A} {S s : C} (a : algebraMap C A S = g' * Q) (b : x' * q = algebraMap C A s) (c : g = κ * x) (d : g' = κ * x') :
    l (g * Q) * s = S * l (x * q) := by
  rw [mul_comm _ s, ← smul_eq_mul s, ← smul_eq_mul S, ← l.map_smul, ← l.map_smul, Algebra.smul_def, Algebra.smul_def, a, ← b, c, d]
  congr 1; ring

theorem Lies.good [IsDomain Λ] (h : Lies f e ι₀ ι ρ) (th : Thick f r) (F : Frames f 1 e) {θ θ'} {g g' : Chars 𝒯.G C → A} (pr : Pair 𝔈 𝒯 t m ι θ θ' g g') (γ : Companions₂.Path 𝒯 t C m) {first : Bool}
    (van : first → g γ.χ = 0 ∧ g' γ.χ = 0) (ord : ¬ PowerSeries.X ^ (first.toNat + 1) ∣ γ.jet (ρ ∘ g')) {n : ℕ} {q} {a : I → 𝒯.E.𝔸 Λ}
    (hs : 𝒯.E.spec f (𝒯.E.spec r θ' ^ n) = θ' * q) (ha : θ * q = ∑ i, algebraMap B _ (e i) * 𝒯.E.spec f (a i)) (i) : IsGood 𝔈 γ first ι₀ (a i) (𝒯.E.spec r θ' ^ n) := by
  obtain ⟨hg, hg', l, o, o', far⟩ := pr
  obtain ⟨_, nil⟩ := h.nil
  have near := Companions₂.Torus.far_near (𝔈 := 𝔈) (𝒯 := 𝒯) (t := t) (C := C) (m := m)
  have or : (𝒯.E.spec r (l * θ')).IsOver := Edge.isOver_map r 𝒯.E.isHom_id o'
  have fr : ∃ᶠ y in 𝒯.far 𝔈 t C m, 𝒯.E.val ι₀ (𝒯.E.spec r (l * θ')) y.2 ≠ 0 := fun z => ord <| by
    rw [γ.jet_congr (Companions₂.Torus.eqOn_of_far (𝔈 := 𝔈) (f := ρ ∘ g') (hol_map hg' ⟨ρ.toLinearMap, ρ.cont⟩) (Companions₂.Torus.holOn_const 0) ?_), γ.jet_const, map_zero]
    · exact dvd_zero _
    filter_upwards [z, far, near.eventually (h.res th o')] with y z ⟨κ, _, k⟩ v
    rw [Function.comp_apply, k, map_mul ρ, ← v, not_not.1 z, mul_zero]
  have ne : 𝒯.E.spec r (l * θ') ≠ 0 := fun z => fr (by rw [z]; exact (near.eventually (𝒯.E.val_zero h.pt₀)).mono fun _ => not_not.2)
  obtain ⟨j, q', oq, hs'⟩ := sub_den (Bdry.dagger _ _) o' (h.has or).1 ((thick_edge th 𝒯.E).sub (l * θ'))
  rw [← RingHom.map_pow] at hs'
  have os : (𝒯.E.spec r (l * θ') ^ j).IsOver := (Bdry.dagger _ _).pow_mem or j
  obtain ⟨a', ha', oa⟩ := over_span th 𝒯.E F (o.mul oq)
  obtain ⟨S, Q, hS, hQ, eq, j0, low, dvd⟩ := exists_quot γ hg hg' nil van ord
  obtain ⟨u, hu⟩ := h.form i
  refine ⟨pow_ne_zero _ (right_ne_zero_of_mul ((RingHom.map_mul ..).symm.trans_ne ne)), a' i, _, u ∘ (g * Q), S, oa i, os, pow_ne_zero _ ne,
    coord_cross (frames_edge th 𝒯.E F) hs ha hs' ha' i, hol_map (hg.mul hQ) u, hS, j0, dvd u, low,
    fr.mp ((near.eventually (val_pow h.pt₀ or j)).mono fun _ k n => k.trans_ne (pow_ne_zero _ n)), ?_⟩
  filter_upwards [far, near.eventually (h.has os).2, near.eventually (𝒯.E.val_mul h.pt o' oq), near.eventually (𝒯.E.val_mul h.pt o oq),
    near.eventually (has_sum h.pt .univ fun i => Has.mul h.pt (has_const h.pt (e i)) (h.has (oa i))).2] with y ⟨κ, k, k'⟩ v m' m w
  rw [hs', m'] at v
  rw [← ha', m] at w
  exact (cross u (eq y.2) v k k').trans (by rw [w, hu])

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates
