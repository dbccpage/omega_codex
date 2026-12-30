import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.AdditionLaw.AnalyticGerms
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.DividedPowerSeries
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.GenericModule.IdempotentRank
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.TorsionPoints.GoodPoint

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical Multiplicative
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MumfordTateTateForms MumfordTateTateForms.LU MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MvPolynomial
variable {s N : ℕ} [NeZero N]
def tpt (x : Fin s → ZMod N) : Fin s → ℂ := rq N (8 • fun i => ((x i).val : ℤ))
abbrev cb {M : Type} [AddCommGroup M] (d : ℤ × ℤ) (p : M × M) : M := d.1 • p.1 + d.2 • p.2
theorem torsionPoint_combination_eq_add (d) (p : (Fin s → ZMod N) × (Fin s → ZMod N)) : ∃ l, tpt (cb d p) = cb d (tpt p.1, tpt p.2) + zc l := by
  have : ∀ i, (N : ℤ) ∣ (cb d p i).val - (d.1 * (p.1 i).val + d.2 * (p.2 i).val) := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)
  choose l h using this
  refine ⟨8 • l, funext fun i => ?_⟩
  have := congrArg (Int.cast (R := ℂ)) (h i)
  have n : (N : ℂ) ≠ 0 := NeZero.ne _
  change tpt _ i = d.1 • tpt p.1 i + d.2 • tpt p.2 i + zc _ i
  simp only [tpt, rq, zc, Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul] at this ⊢
  push_cast at this ⊢; field_simp; linear_combination this
def dir (ε : ℤˣ) (i : Option Bool) : ℤ × ℤ := i.elim (1, ε) (cond · (0, 1) (1, 0))
def dirs : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (1, 1), (1, -1)}
theorem dir_mem (ε i) : dir ε i ∈ dirs := by rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases i with _ | _ | _ <;> simp [dir, dirs]
theorem bad_le {M : Type} [AddCommGroup M] [Fintype M] (q : M → Prop) :
    (Finset.univ.filter fun p : M × M => ¬∀ d ∈ dirs, q (cb d p)).card ≤ 4 * (Set.ncard {x | ¬q x} * card M) := by
  rw [Set.ncard_eq_toFinset_card', ← Finset.card_univ, ← Finset.card_product]
  refine (Finset.card_le_card (t := dirs.biUnion fun d => Finset.univ.filter fun p => ¬q (cb d p)) fun p => by simp).trans
    ((Finset.card_biUnion_le_card_mul _ _ _ fun d m => ?_).trans (Nat.mul_le_mul_right _ Finset.card_le_four))
  refine Finset.card_le_card_of_injOn (fun p => (cb d p, if d.1 = 0 then p.1 else p.2)) (fun p => by simp) fun p _ p' _ e => ?_
  simp only [dirs, Finset.mem_insert, Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl <;> simp_all [Prod.ext_iff] <;> grind
def dL (s : ℕ) (d : ℤ × ℤ) : Matrix (Fin s) (Fin s ⊕ Fin s) ℤ := fromCols (d.1 • 1) (d.2 • 1)
theorem levelMatrix_map_mulVec (d) (δ : Fin s ⊕ Fin s → ℂ) : (dL s d).map (↑) *ᵥ δ = cb d (δ ∘ .inl, δ ∘ .inr) := funext fun i => by
  simp [cb, dL, mulVec, dotProduct, Matrix.intCast_apply, apply_ite (Int.cast (R := ℂ))]
theorem blk_mul {A X P : Type} [Fintype A] [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] {e : A → Matrix X X ℂ} (h : CompleteOrthogonalIdempotents e)
    (a b : A → Matrix P P ℂ) : (∑ p, e p ⊗ₖ a p) * ∑ p, e p ⊗ₖ b p = ∑ p, e p ⊗ₖ (a p * b p) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_eq_single x (fun y _ n => by rw [h.ortho n, zero_kronecker]) (by simp)).trans (by rw [(h.idem x).eq])
theorem eval_mem_monomialSpan {𝒜 σ τ : Type} [CommRing 𝒜] [Fintype σ] [Fintype τ] (c : ℂ →+* 𝒜) (R : τ → MvPolynomial σ ℂ) (U : σ ⊕ (Σ y, (R y).support) → 𝒜ˣ)
    (h : ∀ y, (U (.inr y)).1 = c ((R y.1).coeff y.2)) (y) : (R y).eval₂ c (fun s => U (.inl s)) ∈ MonomialBoxSums U (∑ y, (R y).totalDegree + 1) := by
  rw [eval₂_eq']
  refine sum_mem fun d m => AddSubmonoid.subset_closure ⟨Sum.elim d (Pi.single ⟨y, d, m⟩ 1), ?_, by simp [Pi.single_apply, h, mul_comm]⟩
  rintro (s | s)
  · exact (monomial_le_degreeOf s m).trans ((degreeOf_le_totalDegree _ _).trans
      ((Finset.single_le_sum (f := fun y => (R y).totalDegree) (by simp) (Finset.mem_univ y)).trans (by simp)))
  · simp only [Sum.elim_inr, Pi.single_apply]; split_ifs <;> omega
theorem rank_via {I ν k : Type} [Fintype I] [DecidableEq I] [Fintype ν] [DecidableEq ν] [Field k] [CharZero k] {B : Subring ℂ} (Λ : B →+* Matrix ν ν k)
    {t : Matrix I I B} (i : IsIdempotentElem (t.map (↑) : Matrix I I ℂ)) {n m : ℕ} (d : ∀ y, n * (1 - t y y : ℂ) = m) : n * (1 - via Λ t).rank = m * card (I × ν) := by
  have i : IsIdempotentElem t := Matrix.map_injective Subtype.val_injective ((B.subtype.mapMatrix.map_mul t t).trans i)
  have d : ∀ y, n * (1 - t) y y = (m : B) := fun y => Subtype.ext (by simpa using d y)
  refine Nat.cast_injective (R := k) ?_
  rw [show 1 - via Λ t = blockMatrixHom Λ _ (1 - t) by rw [map_sub, map_one]; rfl, Nat.cast_mul, rank_idem _ (i.one_sub.map (blockMatrixHom Λ _)), trace, Finset.mul_sum,
    Finset.sum_congr rfl fun y _ => show _ = (m : k) by
      have := congrFun₂ (congrArg Λ (d y.1)) y.2 y.2
      rwa [← nsmul_eq_mul, map_nsmul, map_natCast, Matrix.smul_apply, nsmul_eq_mul, Matrix.natCast_apply, if_pos rfl] at this]
  simp [mul_comm]
theorem add_mid {𝒜 A κ X P : Type} [CommRing 𝒜] [Fintype A] [Fintype κ] [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] {R : Bool × κ → MvPolynomial (Bool × κ) ℂ}
    {F : Subfield ℂ} (hF : ∀ y d, (R y).coeff d ∈ F) {E : Subring ℂ} (hE : ∀ y d, (R y).coeff d ∈ E) {e : A → Matrix X X ℂ} (eF : ∀ p y x, e p y x ∈ F) {n : ℕ}
    (ed : ∀ p y, n * e p y y = 1) (Pm : 𝒜 →+* Matrix (X × P) (X × P) ℂ) (c : (A → ℂ) →+* 𝒜) (pc : ∀ t, Pm (c t) = ∑ p, e p ⊗ₖ (t p • (1 : Matrix P P ℂ)))
    (gd : A → Prop) [DecidablePred gd] {γ : 𝒜} (hγ : γ = c fun p => if gd p then 1 else 0) (Y : Option Bool → A → ℂ) (hY : ∀ i p, Y i p ∈ F ∧ (gd p → Y i p ≠ 0)) (w : Option Bool → κ → 𝒜)
    (hw : ∀ i k, IsUnit (w i k) ∧ w i k * (1 - γ) = 1 - γ) {D : ℕ} (D0 : 1 ≤ D) {H : Option Bool → (κ → ℕ) → Matrix (X × P) (X × P) ℂ} (HF : ∀ i a y x, H i a y x ∈ F)
    (key : ∀ i a, (∀ k, a k ≤ D) → H i a * Pm γ = Pm (c (Y i) * (∏ k, w i k ^ a k) * γ)) (q : Bool × κ → 𝒜)
    (eq : ∀ y, q y = (R y).eval₂ (c.comp (Pi.constRingHom _ ℂ)) fun y => w y.1 y.2) (hq : ∀ k, IsUnit (q (true, k) * γ + (1 - γ)))
    (law : ∀ k, w none k * q (true, k) * γ = q (false, k) * γ) :
    ∃ S : Set ℂ, S.Finite ∧ S ⊆ F ∧ ∀ (B : Subring ℂ) (ν k : Type) [Fintype ν] [DecidableEq ν] [Field k] [CharZero k] (Λ : B →+* Matrix ν ν k)
      (H' : Option Bool → (κ → ℕ) → Matrix (X × P) (X × P) B), S ⊆ B → (∀ i a, (H' i a).map (↑) = H i a) →
      ∃ (u : Multiplicative (_ ⊕ (Σ y, (R y).support) → ℤ) →* _) (t : _), AdditionLawLevelData (R := k) (fun i a => via Λ (H' i a)) ((fun t => (1 : Matrix (X × P) _ k) ⊗ₖ Λ t) '' {t | t.1 ∈ E})
        (card κ * (∑ y, (R y).totalDegree + 1)) D u t ∧ n * (1 - t).rank = (Finset.univ.filter fun p => ¬gd p).card * card ((X × P) × ν) := by
  let U : Bool × κ ⊕ (Σ y, (R y).support) → 𝒜ˣ := Sum.elim (fun y => (hw y.1 y.2).1.unit) fun y =>
    ((mem_support_iff.1 y.2.2).isUnit.map (c.comp (Pi.constRingHom _ ℂ))).unit
  have mq : ∀ y, q y ∈ MonomialBoxSums U _ := fun y => eq y ▸ eval_mem_monomialSpan _ R U (fun _ => rfl) y
  let 𝓡 := (F.subtype.mapMatrix.range : Subring (Matrix (X × P) (X × P) ℂ))
  have rm : ∀ M, M ∈ 𝓡 ↔ ∀ y x, M y x ∈ F := fun M => ⟨fun ⟨M', a⟩ y x => a ▸ (M' y x).2, fun a => ⟨fun y x => ⟨_, a y x⟩, rfl⟩⟩
  have rc : ∀ t, (∀ p, t p ∈ F) → Pm (c t) ∈ 𝓡 := fun t a => (rm _).2 fun y x => by
    rw [pc, Matrix.sum_apply]
    exact sum_mem fun p _ => mul_mem (eF _ _ _) (by simp only [Matrix.smul_apply, one_apply]; split_ifs <;> simp [a])
  have rγ : Pm γ ∈ 𝓡 := hγ ▸ rc _ fun p => by split_ifs <;> simp
  have ri : ∀ V : 𝒜ˣ, Pm V ∈ 𝓡 → Pm V⁻¹.1 ∈ 𝓡 := fun V a => (rm _).2 (inv_mem_sub (by rw [← map_mul, V.mul_inv, map_one]) ((rm _).1 a))
  have rU : ∀ s, Pm (U s) ∈ 𝓡 := by
    rintro (⟨i, k⟩ | y)
    · have := add_mem (mul_mem (rc (Y i)⁻¹ fun p => inv_mem (hY _ _).1) (mul_mem ((rm _).2 (HF i (Pi.single k 1))) rγ)) (sub_mem (one_mem _) rγ)
      have o : c (Y i)⁻¹ * c (Y i) * γ = γ := by
        rw [hγ, ← map_mul, ← map_mul]; congr; ext p; by_cases b : gd p <;> simp [b, (hY i p).2]
      rw [key _ _ fun k' => by rw [Pi.single_apply]; split_ifs <;> omega, ← map_one Pm, ← map_mul, ← map_sub, ← map_add,
        show ∏ k', w i k' ^ (Pi.single k 1 : κ → ℕ) k' = w i k by simp [Pi.single_apply]] at this
      convert this using 2
      change w i k = _
      linear_combination (hw i k).2 - w i k * o
    · exact rc _ fun _ => hF _ _
  have rq : ∀ y, Pm (q y) ∈ 𝓡 := fun y => (AddSubmonoid.closure_le (S := (𝓡.comap Pm).toAddSubmonoid)).2
    (by rintro _ ⟨a, -, rfl⟩; exact prod_mem (S := 𝓡.comap Pm) fun s _ => pow_mem (S := 𝓡.comap Pm) (rU s) _) (mq y)
  have γγ : γ * γ = γ := by rw [hγ, ← map_mul]; congr; ext p; by_cases b : gd p <;> simp [b]
  let J := insert γ (Set.range (fun k => (hq k).unit⁻¹.1) ∪ Set.range (fun s => (U s).1) ∪ Set.range fun s => (U s)⁻¹.1)
  refine ⟨(⋃ V ∈ J, Set.range fun y : _ × _ => Pm V y.1 y.2) ∪ Set.range fun y : Σ y, (R y).support => (R y.1).coeff y.2,
    ((Set.toFinite J).biUnion fun _ _ => Set.finite_range _).union (Set.finite_range _),
    Set.union_subset (Set.iUnion₂_subset fun V m => Set.range_subset_iff.2 fun y => (rm _).1 ?_ _ _) (Set.range_subset_iff.2 fun _ => hF _ _), fun B ν k _ _ _ _ Λ H' s e' => ?_⟩
  · rcases m with rfl | (⟨k, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩
    exacts [rγ, ri _ (by simpa using add_mem (mul_mem (rq _) rγ) (sub_mem (one_mem _) rγ)), rU s, ri _ (rU s)]
  obtain ⟨u, t, a, b⟩ := add_core Pm Λ U γ w (fun k => q (false, k)) (fun k => q (true, k)) _ H'
    (fun V m y x => s (.inl (Set.mem_biUnion (t := fun V => Set.range fun y : _ × _ => Pm V y.1 y.2) m ⟨(y, x), rfl⟩))) (fun _ _ => rfl)
    (fun y => ⟨⟨_, s (.inr ⟨y, rfl⟩)⟩, hE _ _, (pc _).trans (by
      have := pc 1
      rw [map_one, map_one] at this
      simp [this, kronecker_smul, Finset.smul_sum])⟩)
    (fun i a l => by
      rw [e', e', mul_comm _ γ, map_mul, ← mul_assoc, key i a l, key i 0 fun _ => Nat.zero_le D, ← map_mul]
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, mul_right_comm _ γ])
    fun k => ⟨mq _, mq _, law k, by linear_combination γ * (hq k).mul_val_inv - (q (true, k) - 1) * (hq k).unit⁻¹.1 * γγ⟩
  refine ⟨u, _, b, rank_via Λ (by rw [a, IsIdempotentElem, ← map_mul, γγ]) fun y => ?_⟩
  have := congrFun₂ (pc (1 - fun p => if gd p then 1 else 0)) y y
  rw [map_sub, map_sub, map_one, map_one, ← hγ, ← a] at this
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, one_apply_eq, Matrix.sub_apply, map_apply, smul_eq_mul, mul_one] at this
  rw [this, Finset.mul_sum, Finset.card_filter]
  simp only [← mul_assoc, ed]; push_cast
  exact Finset.sum_congr rfl fun p _ => by by_cases b : gd p <;> simp [b]
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {Z : Set Φ.T} (G : Gens Φ K Z) (τ : Φ.T) (ε : ℤˣ)
def AdL (R : Bool × Fin G.κ → MvPolynomial (Bool × Fin G.κ) ℂ) : Prop := ∀ k (x : Fl g × Fl g), (∀ d ∈ dirs, Φ.Ψ Φ.o (cb d x) τ 0 ≠ 0) →
  let v := eval fun y : Bool × Fin G.κ => G.fn y.2 (cb (dir ε y.1) x) τ
  v (R (true, k)) ≠ 0 ∧ G.fn k (cb (dir ε none) x) τ * v (R (true, k)) = v (R (false, k))
theorem adL : ∃ R, AdL G τ ε R ∧ ∀ y d, (R y).coeff d ∈ (at' Φ K τ).range := by
  choose P Q h using fun k => G.add k ε
  refine ⟨fun y => map (at' Φ K τ) (rename (Sum.elim (false, ·) (true, ·)) (cond y.1 (Q y.2) (P y.2))), fun k x a => ?_, fun y d => ⟨_, (coeff_map _ _ _).symm⟩⟩
  have := h k τ x.1 x.2 (by simpa [cb] using a (1, 0) (by simp [dirs])) (by simpa [cb] using a (0, 1) (by simp [dirs])) (by simpa [cb] using a (1, 1) (by simp [dirs]))
    (by simpa [cb, sub_eq_add_neg] using a (1, -1) (by simp [dirs]))
  simp only [eval_map, eval₂_rename, cond, Sum.comp_elim]
  simp only [Function.comp_def, cond, dir, Option.elim, cb, one_smul, zero_smul, add_zero, zero_add]
  exact ⟨this.1, (mul_comm _ _).trans this.2⟩
variable {G τ ε}
theorem add_lev {X P : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] (h : Φ.Fam l) {R} (hR : AdL G τ ε R) (F : Subfield ℂ) (hF : ∀ y d, (R y).coeff d ∈ F) {E : Subring ℂ} (hE : ∀ y d, (R y).coeff d ∈ E)
    (e : (Fin (g + g) → ZMod N) × (Fin (g + g) → ZMod N) → Matrix X X ℂ) (he : CompleteOrthogonalIdempotents e) (eF : ∀ p y x, e p y x ∈ F)
    (ed : ∀ p y, (card (Fin (g + g) → ZMod N) : ℂ) ^ 2 * e p y y = 1) (T : Matrix P P (MvPolynomial (Fin (g + g) ⊕ Fin (g + g)) ℤ)) (T₀ : T.map constantCoeff = 1)
    (T₁ : T.map (aeval fun i => (.X (.inl i) + .X (.inr i) : MvPolynomial (_ ⊕ _) ℤ)) = T.map (rename .inl) * T.map (rename .inr))
    (Ω : Mx g ℂ) (Y : (Fin (g + g) → ZMod N) → ℂ) (hY : ∀ x, Y x ∈ F ∧ (Gd G τ (tpt x) → Y x ≠ 0)) {D : ℕ} (D0 : 1 ≤ D)
    (H : Option Bool → (Fin G.κ → ℕ) → Matrix (X × P) (X × P) ℂ) (HF : ∀ i a y x, H i a y x ∈ F)
    (hH : ∀ i a, (∀ k, a k ≤ D) → H i a = ∑ p, e p ⊗ₖ (Y (cb (dir ε i) p) • T.map fun t => differentialPairing (fun δ => ∏ k, G.fn k (tpt (cb (dir ε i) p) + Ω *ᵥ δ) τ ^ a k)
      (aeval (fun r => ∑ r', dL _ (dir ε i) r' r • (.X r' : MvPolynomial _ ℤ)) t))) :
    ∃ S : Set ℂ, S.Finite ∧ S ⊆ F ∧ ∀ (B : Subring ℂ) (ν k : Type) [Fintype ν] [DecidableEq ν] [Field k] [CharZero k] (Λ : B →+* Matrix ν ν k)
      (H' : Option Bool → (Fin G.κ → ℕ) → Matrix (X × P) (X × P) B), S ⊆ B → (∀ i a, (H' i a).map (↑) = H i a) →
      ∃ (u : Multiplicative (_ ⊕ (Σ y, (R y).support) → ℤ) →* _) (t : _), AdditionLawLevelData (R := k) (fun i a => via Λ (H' i a)) ((fun t => (1 : Matrix (X × P) _ k) ⊗ₖ Λ t) '' {t | t.1 ∈ E})
        (card (Fin G.κ) * (∑ y, (R y).totalDegree + 1)) D u t ∧ (1 - t).rank * card (Fin (g + g) → ZMod N) ≤ 4 * Set.ncard {x : Fin (g + g) → ZMod N | ¬Gd G τ (tpt x)} * card ((X × P) × ν) := by
  obtain ⟨φ, φ₁, φ₂⟩ := AnG.exists_germ_ringHom_matrix T T₀ T₁
  let A := Fin (g + g) → ZMod N
  let Pm := blkH he φ
  let μ : (A × A → AnS (Fin (g + g) ⊕ Fin (g + g))) →+* (A × A → AnG _) := AnG.mk.compLeft _
  let c : (A × A → ℂ) →+* (A × A → AnS (Fin (g + g) ⊕ Fin (g + g))) := ((Pi.constRingHom _ ℂ).codRestrict _ fun _ => analyticAt_const).compLeft _
  let ev := fun p δ => (((Pi.evalRingHom _ δ).comp (AnS _).subtype).comp (Pi.evalRingHom (fun _ : A × A => AnS (Fin (g + g) ⊕ Fin (g + g))) p))
  have ext : ∀ x y, (∀ p, ∀ᶠ δ in 𝓝 0, ev p δ x = ev p δ y) → μ x = μ y := fun x y a => funext fun p => AnG.eq (a p)
  have un : ∀ x, (∀ p, ev p 0 x ≠ 0) → IsUnit (μ x) := fun x a => Pi.isUnit_iff.2 fun p => AnG.unit (a p)
  have pc : ∀ t, Pm (μ (c t)) = ∑ p, e p ⊗ₖ (t p • (1 : Matrix P P ℂ)) := fun t => Finset.sum_congr rfl fun p _ => congrArg (e p ⊗ₖ ·) (φ₂ (t p) analyticAt_const)
  let gd := fun p : A × A => ∀ d ∈ dirs, Gd G τ (tpt (cb d p))
  let x := fun (p : A × A) (δ : Fin (g + g) ⊕ Fin (g + g) → ℂ) => (tpt p.1 + Ω *ᵥ (δ ∘ .inl), tpt p.2 + Ω *ᵥ (δ ∘ .inr))
  have xl : ∀ d p, ∃ l, ∀ δ, tpt (cb d p) + Ω *ᵥ (dL _ d).map (↑) *ᵥ δ = cb d (x p δ) + zc l := fun d p => (torsionPoint_combination_eq_add d p).imp fun l a δ => by
    rw [a, levelMatrix_map_mulVec]
    simp only [x, cb, mulVec_add, mulVec_smul, smul_add]; abel
  have om : ∀ y, AnalyticAt ℂ (fun δ => y + Ω *ᵥ δ) 0 := fun y => analyticAt_const.add (Ω.mulVecLin.toContinuousLinearMap.analyticAt 0)
  have xa : ∀ d p, AnalyticAt ℂ (fun δ => cb d (x p δ)) 0 := fun d p => by
    obtain ⟨l, a⟩ := xl d p
    rw [← funext fun δ => sub_eq_of_eq_add (a δ)]
    simp only [mulVec_mulVec]
    exact (analyticAt_const.fun_add ((Ω * (dL _ d).map (Int.cast (R := ℂ))).mulVecLin.toContinuousLinearMap.analyticAt 0)).fun_sub analyticAt_const
  have x0 : ∀ p, gd p → ∀ d ∈ dirs, Gd G τ (cb d (x p 0)) := fun p a d m => by
    obtain ⟨l, b⟩ := xl d p
    rw [← (analyticAt_generators_and_good_periodic G h τ _).2.2 l, ← b]; simpa using a d m
  let w : Option Bool → Fin G.κ → A × A → AnS _ := fun i k p => ⟨fun δ => if gd p then G.fn k (cb (dir ε i) (x p δ)) τ else 1, by
    split_ifs with a
    exacts [((analyticAt_generators_and_good_periodic G h τ _).2.1 (x0 p a _ (dir_mem ε i)).1 k).comp_of_eq (xa _ p) rfl, analyticAt_const]⟩
  have evw : ∀ i k p δ, ev p δ (w i k) = if gd p then G.fn k (cb (dir ε i) (x p δ)) τ else 1 := fun _ _ _ _ => rfl
  let γ := c fun p => if gd p then 1 else 0
  have evγ : ∀ p δ, ev p δ γ = if gd p then 1 else 0 := fun _ _ => rfl
  have key : ∀ i a, (∀ k, a k ≤ D) → H i a * Pm (μ γ) = Pm (μ (c (fun p => Y (cb (dir ε i) p)) * (∏ k, w i k ^ a k) * γ)) := fun i a l => by
    rw [hH i a l, pc, blk_mul he]
    refine Finset.sum_congr rfl fun p _ => congrArg (e p ⊗ₖ ·) ?_
    change _ = φ (AnG.mk (c _ p * (∏ k, w i k ^ a k) p * γ p))
    rw [map_mul, map_mul, map_mul, map_mul, show φ (AnG.mk (γ p)) = (if gd p then 1 else 0 : ℂ) • 1 from φ₂ _ analyticAt_const, 
      show φ (AnG.mk (c _ p)) = Y (cb (dir ε i) p) • 1 from φ₂ _ analyticAt_const, smul_mul_assoc _ 1, one_mul, φ₁]
    split_ifs with b
    · obtain ⟨l, q⟩ := xl (dir ε i) p
      refine congrArg (fun M => Y (cb (dir ε i) p) • T.map M * (1 : ℂ) • (1 : Matrix P P ℂ)) (funext fun t => (differentialPairing_comp_mulVec (Finset.analyticAt_fun_prod _ fun k _ =>
        (((analyticAt_generators_and_good_periodic G h τ _).2.1 (b _ (dir_mem ε i)).1 k).comp_of_eq (om (tpt (cb (dir ε i) p))) (by simp)).fun_pow _) _ t).symm.trans (congrArg (differentialPairing · t) (funext fun δ => ?_)))
      change ∏ k, G.fn k _ τ ^ a k = ev p δ (∏ k, w i k ^ a k)
      simp only [map_prod, map_pow, evw, if_pos b, q, G.per _ _ _ _ τ.2]
    · simp
  let q := fun y => (R y).eval₂ (c.comp (Pi.constRingHom _ ℂ)) fun y => w y.1 y.2
  have evq : ∀ y p δ, gd p → ev p δ (q y) = eval (fun y : Bool × Fin G.κ => G.fn y.2 (cb (dir ε y.1) (x p δ)) τ) (R y) := fun y p δ b => by
    rw [hom_eval₂]; simp only [evw, if_pos b]; rfl
  have law := fun k p (b : gd p) => ((dirs.eventually_all.2 fun d m =>
    ((analyticAt_generators_and_good_periodic G h τ _).1.comp_of_eq (xa d p) rfl).continuousAt.eventually_ne (x0 p b d m).1).mono fun δ => hR k (x p δ))
  have hq : ∀ k, IsUnit (μ (q (true, k) * γ + (1 - γ))) := fun k => un _ fun p => by
    by_cases b : gd p
    · simpa only [map_add, map_mul, map_sub, map_one, evγ, if_pos b, evq _ _ _ b, mul_one, sub_self, add_zero] using (law k p b).self_of_nhds.1
    · simp [evγ, b]
  obtain ⟨S, a, b, d⟩ := add_mid hF hE eF (n := card A ^ 2) (by simpa only [Nat.cast_pow] using ed) Pm (μ.comp c) pc gd (γ := μ γ) rfl (fun i p => Y (cb (dir ε i) p))
    (fun i p => ⟨(hY _).1, fun b => (hY _).2 (b _ (dir_mem ε i))⟩) (fun i k => μ (w i k)) (fun i k => ⟨un _ fun p => by
      rw [evw]; split_ifs with b; exacts [(x0 p b _ (dir_mem ε _)).2 _, one_ne_zero], by
      rw [← map_one μ, ← map_sub, ← map_mul]
      exact ext _ _ fun p => .of_forall fun δ => by by_cases b : gd p <;> simp [evγ, evw, b]⟩) D0 HF
    (fun i a l => by rw [key i a l, map_mul μ, map_mul μ, map_prod μ]; simp only [map_pow]; rfl) (fun y => μ (q y)) (fun y => hom_eval₂ _ _ _ _)
    (fun k => by simpa only [map_add, map_mul, map_sub, map_one] using hq k) fun k => by
      rw [← map_mul, ← map_mul, ← map_mul]
      refine ext _ _ fun p => if b : gd p then (law k p b).mono fun δ a => ?_ else .of_forall fun δ => by simp [evγ, b]
      simpa only [map_mul, evγ, if_pos b, evq _ _ _ b, evw, mul_one] using a.2
  refine ⟨S, a, b, fun B ν k _ _ _ _ Λ H' s e' => (d B ν k Λ H' s e').imp fun u => .imp fun t z => ⟨z.1, Nat.le_of_mul_le_mul_left ?_ (card_pos (α := A))⟩⟩
  have := Nat.mul_le_mul_right (card ((X × P) × ν)) (bad_le fun x : A => Gd G τ (tpt x))
  exact (le_of_eq ((by ring : _ = _).trans z.2)).trans (this.trans_eq (by ring))

end TranscendenceDegreeOne.E
