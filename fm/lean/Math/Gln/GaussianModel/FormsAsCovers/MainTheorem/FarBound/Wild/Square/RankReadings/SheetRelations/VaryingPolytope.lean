import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

section

open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open Grand.Variety (emb ev od commute_evenEmbedding_oddEmbedding)
open Robustness.Bridge (span₀)
open Submodule (span subset_span span_le span_mono)
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Z : P → ℝ} {𝓜 𝓜' : Set X.F} {ε : ℝ}

set_option maxHeartbeats 800000 in
theorem eventually_varying [NeZero d] {κ : Type} {l : Filter κ} {D Q : κ → P → ℝ} (cv : ∀ k, IsConvex (D k)) (gen : ∀ k, Monomials (Q k) 𝓜) (base : ∀ n : ℕ, Monomials ((n : ℝ) • Z) 𝓜')
    (low : X.ExcessTendstoZero Z l D Q) {U} (narrow : U ∈ X.systems 0)
    (pos : 0 < ε) : ∀ᶠ k in l, ∀ᶠ c in (X.self.nearby (D k)).comap X.self.embed,
      ∃ N ∈ U, ∃ σ ∈ span X.kᵐᵒᵖ (𝓜' * N), ∃ β ∈ span X.kᵐᵒᵖ (𝓜 * 𝓜' * N), 1 - ε ≤ ‖σ‖ ∧ ‖σ * ev c - β‖ ≤ ε := by
  obtain ⟨θ, z, sub⟩ := (hasBasis_systems 0).mem_iff.1 narrow
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt (lt_min z pos) 4
  rw [lt_min_iff] at small
  have big := X.isBig_first.smul p
  filter_upwards [low big] with k low
  specialize cv k
  specialize gen k
  generalize D k = D, Q k = Q at cv low gen
  filter_upwards [tendsto_systems.1 ((tendsto_singleton (X := X) cv).2 (tendsto_comap (f := X.self.embed))) η p] with c ⟨_, τ, den, y, large, share, clears⟩
  obtain ⟨b, num, r, eq⟩ := True.mem_sup_ideal.1 (clears _ ⟨c, rfl, rfl⟩)
  obtain ⟨n, siu_theorem⟩ := (tendsto_natCast_atTop_atTop.eventually low).exists
  obtain ⟨t, u, first⟩ := exists_odd_unit siu_theorem
  have all := gen.add (base n)
  obtain ⟨ξ, siu_theorem, ξ0⟩ := ((big.eventually_smul (Divisors.sup_mem all.1 (base n).1)).and self_mem_nhdsWithin).exists
  obtain ⟨t', u', second⟩ := exists_odd_unit siu_theorem
  have two := Divisors.add_mem big.1 big.1
  have key {R R' 𝓜 s} (h : Monomials (X := X) R' 𝓜) (m : s ∈ X.self.secs R) (l : R + (η • X.first + (n : ℝ) • Z - (D - Q)⁺) ≤ R' + (η • X.first + η • X.first))
      (top : R' ≤ (Q + (n : ℝ) • Z) ⊔ (n : ℝ) • Z) := exists_sequences (𝓜 := 𝓜) (s := s * od t * od t') <|
    (AddSubmonoid.closure_le (S := (AddSubmonoid.closure (X.self.embed '' 𝓜 * (X.self.secs (η • X.first + η • X.first + η • X.first) : Set X.self.Fn))).comap
      (AddMonoidHom.mulRight (od t')))).2 (mul_subset_iff.2 fun a i r m => AddSubmonoid.subset_closure
      ⟨a, i, _, second (Divisors.add_mem two big.1) (by grw [smul_le_smul_of_nonneg_left top (le_of_lt ξ0)]; exact le_of_eq (by module)) r m, (mul_assoc ..).symm⟩)
        (h.out ξ0 two _ (first (Divisors.add_mem h.1 two) l s m))
  obtain ⟨σ, A, eσ, fA, mA, sA⟩ := key (s := od τ) (base n) (Over.move_mem_sections_of_mem _ den) (sub_nonneg.1 ((posPart_nonneg (D - Q)).trans_eq (by abel))) le_sup_right
  obtain ⟨β, B, eβ, fB, mB, sB⟩ := key all num (sub_nonneg.1 ((sub_nonneg.2 (le_posPart (D - Q))).trans_eq (by abel))) le_sup_left
  have near : ‖mk₂ (σ * (fun _ => ev c) - β)‖ < ε := by
    rw [map_sub, map_mul, eσ, eβ, show mk₂ (fun _ => ev c) = ev (X.self.embed c) from PartialClassEmbedding.op_move X.self.embed _ c,
      ← (((commute_evenEmbedding_oddEmbedding ..).mul_right (commute_evenEmbedding_oddEmbedding ..)).mul_right (commute_evenEmbedding_oddEmbedding ..)).eq, ← mul_assoc, ← mul_assoc, ← sub_mul, ← sub_mul, eq, mul_assoc, mul_assoc]
    exact ((rank_mul_le_left ..).trans share).trans_lt (by linarith)
  have rank : 1 - ε < ‖mk₂ σ‖ := by
    obtain ⟨v, e⟩ := ((u.map od).mul (u'.map od)).exists_right_inv
    exact lt_of_lt_of_le (by linarith) (large.trans (le_of_eq_of_le (by rw [eσ, mul_assoc (od τ), mul_assoc, e, mul_one]; simp) (rank_mul_le_left _ v)))
  obtain ⟨q, system, x, y⟩ := ((tendsto_systems.1 (tendsto_terms (Divisors.add_mem two big.1) (fA.union fB) fun a m =>
    (m.elim (mA a) (mB a) : mk₂ a ∈ X.self.secs _).elim fun _ k => k.2 ▸ PartialClassEmbedding.fn_mem k.1) η p).and
    (((tendsto_mk₂ σ).eventually_const_le rank).and ((tendsto_mk₂ _).eventually_le_const near))).exists
  have le {a b : ℝ} (l : a ≤ b) := smul_le_smul_of_nonneg_right l X.first_nonneg
  exact ⟨_, sub ⟨system.1, system.2.weaken (by linarith) (le (by linarith)) (le_of_eq_of_le (by module) ((le small.1.le).trans (zero_add _).ge))⟩, _,
    span_mono (mul_subset_mul_left (image_mono subset_union_left)) (sA q), _, span_mono (mul_subset_mul_left (image_mono subset_union_right)) (sB q), x, y⟩

end

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Set Filter Topology Diagonal
open Grand.Variety (emb ev od late tens commute_evenEmbedding_oddEmbedding exists_dvd_all norm_hom)
open FormsAsCovers.Blur.ModuleRanks (Setup sections Graded)
open Diagonal.True (tensAll)
open QuaternionForms (move moveHom)
open Robustness.Polytopes (Absorbs)
open FormsAsCovers.Blur.True (ground)
open Submodule (span subset_span span_le span_mono)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} [NeZero (2 * frank n - 2)] [NeZero d] {c : Setup L n}
  (G : Shape ι X c.𝓖) (sub : ∀ ψ ∈ G.E, ψ.val ∈ c.V) (o : ι) {𝓜 𝓜₀ : Set X.F} {D : ℚ} {κ : Type} {𝓗 : Filter κ} {H : κ → P → ℝ}

local notation "𝕊" => Op (Sht (matrices L) n)
local notation "𝔽" => X.self.Fn
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

def Shape.Exceeds (𝓗 : Filter κ) (H : κ → P → ℝ) (D : ℚ) (𝓜 𝓜₀ : Set X.F) (o₀ : c.V) : Prop := (∀ k, IsConvex (H k)) ∧ 0 ≤ D ∧ 𝓜 ∪ 𝓜₀ ⊆ G.scalars o ∧
  ∃ Q Z, X.ExcessTendstoZero Z 𝓗 H Q ∧ (∀ m : ℕ, Monomials ((m : ℝ) • Z) 𝓜₀) ∧ ∀ k, Monomials (Q k) (G.x o '' {φ | power c (D • o₀ + into sub φ) ∈ (sections c.R).sec D} * 𝓜)

variable {G sub o}

open Shape in
set_option maxHeartbeats 1600000 in
theorem Shape.Exceeds.eventually_mixed {o₀} (h : G.Exceeds sub o 𝓗 H D 𝓜 𝓜₀ o₀) (absorbs : Absorbs c G.𝓡) {l 𝔅} (once : (o :: l).Nodup) (all : ∀ i, i ∈ o :: l) (clears : G.Clears l 𝔅) {ε : ℝ} {η : ℚ}
    (pos : 0 < ε) (narrow : 0 < η) : ∀ᶠ k in 𝓗, ∀ᶠ a in (X.self.nearby (H k)).comap X.self.embed, a ∈ G.rest o → ∃ σ β : 𝔽, (1 - ε ≤ ‖σ‖ ∧ ‖σ * X.self.embed (ev (ev a)) - β‖ ≤ ε) ∧
      (∃ S, IsJoint c η 0 S o₀ ∧ σ ∈ mixed (X.self.embed '' 𝓜₀ * 𝔅) (G.f o '' S)) ∧ ∃ S, IsJoint c η D S o₀ ∧ β ∈ mixed (X.self.embed '' (𝓜 * 𝓜₀) * 𝔅) (G.f o '' S) := by
  classical
  obtain ⟨cv, nonneg, central, Q, Z, low, base, gen⟩ := h
  obtain ⟨ξ, z, seven⟩ := exists_pos_mul_lt pos 7
  obtain ⟨⟨δ₁, z₁, clears⟩, δ₂, z₂, joint⟩ := And.intro (clears ξ z) (exists_isJoint absorbs narrow o₀)
  filter_upwards [eventually_varying cv gen base low (G.splits once all (lt_min z (lt_min z₁ z₂))) z] with _ letters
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

open Robustness.Compare
open scoped ENNReal NNReal

theorem Shape.Exceeds.within {I : Type} {l : Filter I} {A : I → Native X} {δ : ℝ≥0∞} {o₀} (h : G.Exceeds sub o 𝓗 H D 𝓜 𝓜₀ o₀) (absorbs : Absorbs c G.𝓡) {t 𝔅} (once : (o :: t).Nodup)
    (all : ∀ i, i ∈ o :: t) (clears : G.Clears t 𝔅) {U W W' : ∀ i, (A i).Sub} {m : ℝ≥0} (pos : δ ≠ 0) (fin : δ ≠ ∞)
    (num : Passes c (G.f o) l A δ D (X.self.embed '' (𝓜 * 𝓜₀) * 𝔅) U W' o₀) (den : Passes c (G.f o) l A δ 0 (X.self.embed '' 𝓜₀ * 𝔅) W W' o₀)
    (near : ∀ᶠ i in l, 𝔤 (W i) ⊥ ≤ m ∧ 𝔤 (W' i) (W i) ≤ δ) {ε : ℝ} (z : 0 < ε) : ∀ᶠ k in 𝓗, ∀ᶠ a in (X.self.nearby (H k)).comap X.self.embed, a ∈ G.rest o →
      ∀ᶠ i in l, Within (A i) ε (9 * δ) ((U i).map ((A i).y (X.self.embed a))) (W i) := by
  obtain ⟨⟨S, T, rfl, rfl, s, t, num⟩, S', T', rfl, same, s', t', den⟩ := And.intro num den
  have lim : Tendsto (fun ξ : ℝ => ξ + ξ + (ξ + ξ) + (ξ + ξ + (ξ + ξ))) (𝓝[>] 0) (𝓝 0) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨ξ, ⟨small, cheap⟩, p : 0 < ξ⟩ := (((lim.eventually_le_const z).and ((ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal lim) (b := m) (by simp)).eventually_le_const (u := δ)
    (by simpa using pos.bot_lt))).and self_mem_nhdsWithin).exists
  obtain ⟨η, ⟨num, den⟩, q⟩ := (((eventually_all.2 (num · ξ p)).and (eventually_all.2 (den · ξ p))).and self_mem_nhdsWithin).exists
  refine (h.eventually_mixed absorbs once all clears p q).mono fun _ k => k.mono fun a k mem => ?_
  obtain ⟨σ, β, ⟨large, eq⟩, ⟨_, j₁, m₁⟩, _, j₂, m₂⟩ := k mem
  filter_upwards [Tames.within (den · _ j₁) pos fin s' t' m₁, Tames.within (num · _ j₂) pos fin s t m₂, near] with i den num near
  obtain ⟨g, e⟩ := QuaternionForms.exists_move_eq (TestsBoundedBy.even.trans TestsBoundedBy.even) a
  rw [show ev (ev a) = _ from (Variety.move_move' ..).trans e, map_smul] at eq
  exact (within_copy (s.full _ i) (s'.full _ i) (within_fraction (s'.full _ i) near.1 near.2 large eq (same ▸ den) num)).imp fun _ =>
    .imp (·.trans small) (·.trans (by grw [cheap]; exact le_of_eq (by ring)))

end FormsAsCovers.Summit.Far.Halves.Kept
