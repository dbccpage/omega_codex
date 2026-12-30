import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.CommonDenominator
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.MixedProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.SkodaFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ShtukaThickDiagonal
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.MonomialCombinations

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Set Filter Topology Diagonal
open Grand.Variety (emb ev od late tens commute_evenEmbedding_oddEmbedding exists_dvd_all norm_hom)
open FormsAsCovers.Blur.ModuleRanks (Setup sections Graded)
open Diagonal.True (tensAll)
open QuaternionForms (move moveHom)
open Robustness.Polytopes (Absorbs)
open FormsAsCovers.Blur.True (ground)
open Submodule (span subset_span span_le span_mono)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {𝓖 : Setting L n}

local notation "𝕊" => Op (Sht (matrices L) n)
local notation "𝔽" => X.self.Fn

variable (𝓖) in
def thin {F : Type} [OpField F] {E : Submodule ℚ (Exponent n)} (f : 𝕊 →ₒ F) (x : E → F) (j : ℕ) (s : Set E) (R : Set 𝕊) : Set F :=
  tens (f '' R) ((fun ψ => x ψ * f (unit 𝓖 (-ψ : E) j)) '' s)

variable (𝓖 X ι) in
structure Shape where
  E : Submodule ℚ (Exponent n)
  𝓡 : Set (Set 𝕊)
  count : Countable E ∧ Countable 𝓡
  f : ι → 𝕊 →ₒ X.F
  x : ι → AddChar E X.F
  scalar (i) (g : Laurent.Sym) (ψ) : g • x i ψ = x i ψ
  below (i) : range (emb X.k X.F) ⊆ range (f i <| emb (Op (ground 𝓖).k.lin) 𝕊 ·)
  base : Set X.F
  rest : ι → Submonoid X.F
  copy (i J) : ∀ a ∈ rest i, move J a ∈ rest i
  le (i) : base ⊆ rest i ∧ ∀ j, range (f j) ⊆ rest i ∧ (j ≠ i → range (x j) ⊆ rest i)
  twists (i) (c : AddChar E (Op (ground 𝓖).k.lin)) : ∃ θ : X.F →+* X.F, (∀ a ∈ rest i, θ a = ev a) ∧ ∀ ψ, θ (x i ψ) = x i ψ * od (f i (emb _ 𝕊 (c ψ)))
  splits {l : List ι} {δ : ℝ} : l.Nodup → (∀ i, i ∈ l) → 0 < δ → ∀ᶠ N in X.systems 0, ∃ s : Finset E, ∀ᶠ j in late, ∃ B ⊆ base, B.Finite ∧ ∃ R : ι → Set 𝕊,
    (∀ i, R i ∈ 𝓡 ∧ Variety.Cover.Tiny 𝓖.factor.H δ (R i)) ∧ True.Under X.k δ N (tens B (tensAll (fun i => thin 𝓖 (f i) (x i) j s (R i)) l))

theorem finite_thin {F : Type} [OpField F] {E : Submodule ℚ (Exponent n)} {f : 𝕊 →ₒ F} {x j δ R} {s : Finset E} (h : Variety.Cover.Tiny 𝓖.factor.H δ R) :
    (thin 𝓖 f x j (s : Set E) R).Finite := Variety.finite_tens ((finite_tiny h).image _) (s.finite_toSet.image _)

theorem norm_unit_mul {F : Type} [OpField F] {u : F} : IsUnit u → ∀ a, ‖u * a‖ = ‖a‖ := by
  rintro ⟨u, rfl⟩ a; exact (OpField.rank_mul_le_right ..).antisymm (by simpa using OpField.rank_mul_le_right u⁻¹.1 (u * a))

theorem norm_mul_unit {F : Type} [OpField F] {u : F} : IsUnit u → ∀ a, ‖a * u‖ = ‖a‖ := by
  rintro ⟨u, rfl⟩ a; exact (rank_mul_le_left ..).antisymm (by simpa using rank_mul_le_left (a * u) u⁻¹.1)

namespace Shape

def Clears (G : Shape ι X 𝓖) (l : List ι) (𝔅 : Set 𝔽) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ s : Finset G.E, ∀ᶠ j in late, ∀ B ⊆ G.base, B.Finite → ∀ R : ι → Set 𝕊,
  (∀ i, R i ∈ G.𝓡 ∧ Variety.Cover.Tiny 𝓖.factor.H δ (R i)) → Left ε 𝔅 (tens B (tensAll (fun i => thin 𝓖 (G.f i) (G.x i) j s (R i)) l))

def scalars (G : Shape ι X 𝓖) (o : ι) : Submonoid X.F := G.rest o ⊓ FixedPoints.submonoid Laurent.Sym X.F

theorem tens_subset (G : Shape ι X 𝓖) {o} {A B : Set X.F} (a : A ⊆ G.rest o) (b : B ⊆ G.rest o) : tens A B ⊆ G.rest o :=
  Variety.tens_subset.2 fun _ i _ j => mul_mem (G.copy _ _ _ (a i)) (G.copy _ _ _ (b j))

theorem tensAll_subset (G : Shape ι X 𝓖) {o j s} {R : ι → _} : ∀ {l}, o ∉ l → tensAll (fun i => thin 𝓖 (G.f i) (G.x i) j s (R i)) l ⊆ G.rest o
  | [], _ => one_subset.2 (one_mem _)
  | i :: _, h => have k := (G.le o).2 i; G.tens_subset (G.tensAll_subset (by grind)) (G.tens_subset ((image_subset_range ..).trans k.1)
    (image_subset_iff.2 fun _ _ => mul_mem (k.2 (by grind) ⟨_, rfl⟩) (k.1 ⟨_, rfl⟩)))

variable [NeZero (2 * frank n - 2)] [NeZero d] {c : Setup L n} (G : Shape ι X c.𝓖) (sub : ∀ ψ ∈ G.E, ψ.val ∈ c.V) (o : ι) {𝓜 𝓜₀ : Set X.F} {D : ℚ} {κ : Type} {𝓗 : Filter κ}
  {H : κ → P → ℝ}

def Bounds (𝓗 : Filter κ) (H : κ → P → ℝ) (D : ℚ) (𝓜 𝓜₀ : Set X.F) (o₀ := c.γ 0) : Prop := (∀ k, IsConvex (H k)) ∧ 0 ≤ D ∧ 𝓜 ∪ 𝓜₀ ⊆ G.scalars o ∧
  ∃ Q Z, X.ExcessTendstoZero Z 𝓗 H (fun _ => Q) ∧ (∀ m : ℕ, Monomials ((m : ℝ) • Z) 𝓜₀) ∧
  Monomials Q (G.x o '' {φ | power c (D • o₀ + into sub φ) ∈ (sections c.R).sec D} * 𝓜)

variable {G sub o}

set_option maxHeartbeats 1600000 in
theorem Bounds.eventually_mixed {o₀} (h : G.Bounds sub o 𝓗 H D 𝓜 𝓜₀ o₀) (absorbs : Absorbs c G.𝓡) {l 𝔅} (once : (o :: l).Nodup) (all : ∀ i, i ∈ o :: l) (clears : G.Clears l 𝔅) {ε : ℝ} {η : ℚ}
    (pos : 0 < ε) (narrow : 0 < η) : ∀ᶠ k in 𝓗, ∀ᶠ a in (X.self.nearby (H k)).comap X.self.embed, a ∈ G.rest o → ∃ σ β : 𝔽, (1 - ε ≤ ‖σ‖ ∧ ‖σ * X.self.embed (ev (ev a)) - β‖ ≤ ε) ∧
      (∃ S, IsJoint c η 0 S o₀ ∧ σ ∈ mixed (X.self.embed '' 𝓜₀ * 𝔅) (G.f o '' S)) ∧ ∃ S, IsJoint c η D S o₀ ∧ β ∈ mixed (X.self.embed '' (𝓜 * 𝓜₀) * 𝔅) (G.f o '' S) := by
  classical
  obtain ⟨cv, nonneg, central, Q, Z, low, base, gen⟩ := h
  obtain ⟨ξ, z, seven⟩ := exists_pos_mul_lt pos 7
  obtain ⟨⟨δ₁, z₁, clears⟩, δ₂, z₂, joint⟩ := And.intro (clears ξ z) (exists_isJoint absorbs narrow o₀)
  filter_upwards [eventually_monomials cv gen base low (G.splits once all (lt_min z (lt_min z₁ z₂))) z] with _ letters
  filter_upwards [letters] with a ⟨N, ⟨s, splits⟩, σ, den, β, num, large, near⟩ fixed
  clear letters
  generalize e : {φ | power c (D • o₀ + into sub φ) ∈ (sections c.R).sec D} = 𝓒 at num
  obtain ⟨C, num⟩ : ∃ C : Finset G.E, β ∈ span X.kᵐᵒᵖ (G.x o '' (C ∩ 𝓒) * (𝓜 * 𝓜₀) * N) := (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun _ _ l =>
    span_mono (by gcongr))).1 ((span_le (p := ⨆ C : Finset G.E, span X.kᵐᵒᵖ (G.x o '' (C ∩ 𝓒) * (𝓜 * 𝓜₀) * N))).2 (by
      rintro _ ⟨_, ⟨_, ⟨φ, i, rfl⟩, m, j, rfl⟩, b, k, rfl⟩
      exact Submodule.mem_iSup_of_mem {φ} (subset_span (mul_mem_mul (mul_mem_mul ⟨φ, ⟨by simp, i⟩, rfl⟩ j) k))) (mul_assoc _ 𝓜 𝓜₀ ▸ num))
  obtain ⟨ρ, ρ0, few⟩ := exists_pos_mul_lt z (insert 0 C + s).card
  let _ := Variety.algebraAlong ℚ (Variety.exists_lift ((G.f o).comp (emb (Op (ground c.𝓖).k.lin) 𝕊)) (emb X.k X.F) (G.below o ⟨·, rfl⟩)).choose
  obtain ⟨v, avatar, θ, old : ∀ a ∈ G.rest o, θ a = ev a, turn⟩ := exists_unitProductAddClosure (K := Op (ground c.𝓖).k.lin) (fun φ : G.E => unit c.𝓖 φ) (fun _ => isUnit_unit _ _) (G.f o) (G.x o)
    (G.scalar o) (insert 0 C + s) (S := {θ | ∀ a ∈ G.rest o, θ a = ev a}) ρ0 fun χ => (G.twists o χ).imp fun _ => .imp_right fun h ψ _ => h ψ
  let Z (C : Set G.E) := image2 (fun φ ψ j => ev (od (od (unit c.𝓖 (-ψ : G.E) j))) * od (v (φ + ψ) j)) C s
  let J := (TestsBoundedBy.even.trans TestsBoundedBy.odd).trans TestsBoundedBy.even
  have three (A B C) (r : 𝕊) : move ((Function.Embedding.trans A B).trans C) r = moveHom C (moveHom B (moveHom A r)) := (Grand.Variety.move_move' ..).symm.trans (congrArg _ (Grand.Variety.move_move' ..).symm)
  replace joint {D} {C : Set G.E} (p : 0 ≤ D) (f : C.Finite) (mem : ∀ φ ∈ C, power c (D • o₀ + into sub φ) ∈ (sections c.R).sec D) :=
    joint (Z := Z C) (V := (range J)ᶜ) p (f.image2 _ s.finite_toSet) (forall_mem_image2.2 fun φ i ψ _ => ⟨fun j => (lying 𝕊 _).mul_mem
      (mem_of_eq_of_mem (s := lying 𝕊 _) (three ..).symm ((lies_range ..).mono (range_subset_iff.2 (by simp [J])))) ((Variety.lies_range_odd_oddEmbedding _).mono (range_subset_iff.2 (by simp [J]))), _,
      by simpa using! Near.mul (Near.move TestsBoundedBy.even (Near.move TestsBoundedBy.odd (Near.move TestsBoundedBy.odd (unit_near sub (-ψ))))) (Near.move TestsBoundedBy.odd (unitProductAddClosure_le sub _ (avatar (φ + ψ)))), mem φ i⟩)
  obtain ⟨j, ⟨B, inside, fin, R, tiny, under⟩, clears, first, second⟩ := (splits.and ((clears s).and ((joint le_rfl (finite_singleton 0) (by simpa [power] using (sections c.R).one_mem)).and
    (joint nonneg (C.finite_toSet.inter_of_left 𝓒) fun _ m => e.ge m.2)))).exists
  have weak {δ δ' R} (l : δ ≤ δ') : Variety.Cover.Tiny c.𝓖.factor.H δ R → Variety.Cover.Tiny c.𝓖.factor.H δ' R := .weaken l
  obtain ⟨τ₂, w₂, u₂, n₂, clears⟩ := clears B inside fin R fun i => (tiny i).imp_right (weak (by simp))
  obtain ⟨τ₁, u₁, scaled⟩ := exists_scaled ((under.mono (min_le_left ..)).right (show True.Under X.k 0 _ (tens (tens B (tensAll (fun i => thin c.𝓖 (G.f i) (G.x i) j s (R i)) l))
      (thin c.𝓖 (G.f o) (G.x o) j s (R o))) from let ⟨g, e⟩ := Variety.exists_assoc
    True.under_copy (Variety.finite_tens fin (True.finite_tensAll (finite_thin <| tiny · |>.2) _)).countable g⁻¹ (forall_tens.2 fun a i => forall_tens.2 fun b j c k =>
      mem_of_eq_of_mem (inv_smul_eq_iff.2 (by simp only [map_mul, smul_mul', e, mul_assoc])) (Variety.mul_mem_tens (Variety.mul_mem_tens i j) k))))
  obtain ⟨p, q, turn⟩ := turn j
  choose! t eq close using turn
  obtain ⟨y, divides, n₁⟩ := exists_dvd_all (insert 0 C + s) fun ψ => t ψ - G.f o (v ψ j)
  replace n₁ : ‖y‖ ≤ ξ := n₁.trans ((Finset.sum_le_card_nsmul _ _ ρ close).trans (by simpa using few.le))
  obtain ⟨w, left, right, small⟩ := exists_share X (ev (ev w₂)) (od (X.self.embed y))
  let Λ : X.F →+ 𝔽 := .mk' (fun a => ev (ev τ₂) * X.self.embed (od p.1) * X.self.embed (θ a * od q.1)) (by simp [add_mul, mul_add])
  have norm (a) : ‖Λ a‖ = ‖a‖ := (norm_unit_mul (((u₂.map ev).map ev).mul ((p.isUnit.map od).map _)) _).trans (by rw [OpHom.rank_map, norm_mul_unit (q.isUnit.map od)]; simp)
  have key {C' : Set G.E} {𝓦 : Set X.F} (le : C' ⊆ ↑(insert 0 C)) (central : 𝓦 ⊆ G.scalars o) {a} (m : a ∈ span X.kᵐᵒᵖ (G.x o '' C' * 𝓦 * N)) :
      ∃ b ∈ mixed (X.self.embed '' 𝓦 * 𝔅) (G.f o '' (move J '' R o * (· j) '' Z C')), ‖Λ (τ₁ * a) - b‖ ≤ 3 * ξ := by
    obtain ⟨a', m, near⟩ := scaled (by rintro _ ⟨_, ⟨φ, -, rfl⟩, m, i, rfl⟩ s; exact (Apart.of_fixed (G.scalar o · φ)).commute.mul_left (Apart.of_fixed (central i).2).commute) a m
    refine (exists_mixed (θ := θ) (τ := ev (ev τ₂) * X.self.embed (od p.1)) (w := w) (q := q) (fun k => old _ ((G.below o ⟨k, rfl⟩).elim fun _ e => ((G.le o).2 o).1 ⟨_, e⟩)) ?_ m).imp
      fun b => .imp_right fun ⟨r, (e : Λ a' - b = _)⟩ => ?_
    swap
    · grw [norm_sub_le_norm_sub_add_norm_sub _ (Λ a'), ← map_sub, norm, e, rank_mul_le_left w, small]
      simp only [norm_hom, OpHom.rank_map]; linarith
    rintro _ ⟨_, ⟨_, ⟨φ, i₁, rfl⟩, m, i₂, rfl⟩, _, ⟨_, ⟨u, i₃, rfl⟩, _, ⟨_, ⟨_, ⟨_, ⟨r, i₄, rfl⟩, rfl⟩, _, ⟨_, ⟨ψ, i₅, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨b, i₆, clear⟩ := clears u i₃
    have sum := Finset.add_mem_add (le i₁) i₅
    let k := ev r * od (unit c.𝓖 (-ψ : G.E) j)
    have fix (ψ) : ev (G.x o ψ) = G.x o ψ ∧ od (G.x o ψ) = G.x o ψ := ⟨G.scalar .., G.scalar ..⟩
    have same : ev (X.self.embed m) = X.self.embed m := (hom_ev ..).symm.trans (congrArg _ ((central i₂).2 _))
    refine ⟨_, AddSubmonoid.subset_closure ⟨_, mul_mem_mul ⟨m, i₂, rfl⟩ i₆, G.f o (ev (od k) * od (v (φ + ψ) j)),
      ⟨_, mul_mem_mul ⟨r, i₄, rfl⟩ ⟨_, ⟨φ, i₁, ψ, i₅, rfl⟩, rfl⟩, congrArg _ (by simp only [J, three, k, map_mul, mul_assoc]; rfl)⟩, (OpHom.lies_iff _).2 ((lying 𝕊 _).mul_mem
        ((congrArg (Lies farᶜ) (Variety.move_move' TestsBoundedBy.odd TestsBoundedBy.even k)).mpr ((lies_range ..).mono (range_subset_iff.2 (by simp))))
        ((Variety.lies_range_odd_oddEmbedding _).mono (range_subset_iff.2 (by simp)))), 1, rfl⟩,
      (((left.trans (map_dvd ev (map_dvd ev clear))).mul_right (X.self.embed m * ev (od (X.self.embed (G.f o k))) * od (X.self.embed (t (φ + ψ))))).add
        ((right.trans (map_dvd od (map_dvd X.self.embed (divides _ sum)))).mul_right (ev (ev (X.self.embed m * b) * od (X.self.embed (G.f o k)))))).trans (dvd_of_eq ?_)⟩
    have : G.x o φ * m * (ev u * od (ev (G.f o r) * od (G.x o ψ * G.f o (unit c.𝓖 (-ψ : G.E) j)))) = m * (ev u * od (G.f o k)) * G.x o (φ + ψ) := by
      rw [← (Apart.of_fixed (G.scalar o · (φ + ψ))).commute.eq, AddChar.map_add_eq_mul]
      have (s t : X.F) := (show Commute (G.x o ψ) s from (Apart.of_fixed (G.scalar o · ψ)).commute).symm.left_comm t
      simp only [k, map_mul, fix, hom_ev, map_odd₂, mul_assoc, this (od _), this (ev _), this m]
    dsimp only
    rw [this, map_mul θ, old _ (mul_mem (central i₂).1 (G.tens_subset (G.tens_subset (inside.trans (G.le o).1) (G.tensAll_subset once.notMem)) ((G.le o).2 o).1
      (Variety.mul_mem_tens i₃ ⟨k, rfl⟩))), mul_assoc (ev (ev τ₂)), ← map_mul X.self.embed (od _), mul_assoc (ev (m * _)), ← (commute_evenEmbedding_oddEmbedding _ p.1).left_comm, ← mul_assoc (od p.1),
      eq _ sum, ← (commute_evenEmbedding_oddEmbedding (ev _ * od _) _).eq]
    have (s t : 𝔽) := (show Commute (X.self.embed m) s from (Apart.of_fixed fun g => (map_smul ..).symm.trans (congrArg _ ((central i₂).2 g))).commute).symm.left_comm t
    simp only [map_mul, map_sub, map_one, mul_one, hom_ev X.self.embed, map_odd₂ X.self.embed, hom_ev (G.f o), map_odd₂ (G.f o), same, mul_sub, sub_mul, mul_assoc, this (ev _), sub_add_sub_cancel]
  obtain ⟨σ', i, x⟩ := key (C' := {0}) (by simp) (subset_union_right.trans central) (a := σ) (by simpa using den)
  obtain ⟨β', k, y⟩ := key (inter_subset_left.trans (by simp)) (mul_subset_iff.2 fun _ a _ b => mul_mem (central (.inl a)) (central (.inr b))) num
  have row (a) (_ : a ∈ R o) : Lies (range J)ᶜᶜ (move J a) := by simpa using lies_range J a
  refine ⟨σ', β', ⟨by linarith [norm_sub_norm_le (Λ (τ₁ * σ)) σ', (norm _).trans (norm_unit_mul u₁ σ)], ?_⟩, ⟨_, first _ (tiny o).1 (weak (by simp) (tiny o).2) J row, i⟩,
    _, second _ (tiny o).1 (weak (by simp) (tiny o).2) J row, k⟩
  have : Λ (τ₁ * (σ * ev a)) = Λ (τ₁ * σ) * X.self.embed (ev (ev a)) := by
    change _ * X.self.embed _ = _ * X.self.embed _ * _
    rw [← mul_assoc τ₁, map_mul θ, old (ev a) (G.copy _ _ _ fixed), (commute_evenEmbedding_oddEmbedding _ q.1).right_comm, map_mul X.self.embed, ← mul_assoc]
  rw [show σ' * X.self.embed (ev (ev a)) - β' = Λ (τ₁ * (σ * ev a - β)) + (Λ (τ₁ * β) - β') - (Λ (τ₁ * σ) - σ') * X.self.embed (ev (ev a)) by rw [mul_sub, map_sub, this, sub_mul]; abel]
  grw [norm_sub_le, norm_add_le, norm, norm_unit_mul u₁, rank_mul_le_left _ (X.self.embed _)]
  linarith

end Shape
end FormsAsCovers.Summit.Far.Halves.Kept
