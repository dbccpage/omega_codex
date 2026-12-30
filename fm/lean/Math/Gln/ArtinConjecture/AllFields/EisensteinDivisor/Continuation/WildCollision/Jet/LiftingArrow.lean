import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.Reciprocity
import Gln.ArtinConjecture.AllFields.GaloisPoints.RepresentationLemmas
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Matrix TrivSqZeroExt Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] {v : F.Prime}
  [CharP k p]
local notation "𝛔" => cst k (Fld.σ F)

def dualNumberColumn : DualNumber k →ₗ[k] Unit × Fin 2 → k := .pi fun i => ![sndHom k k, (fstHom k k k).toLinearMap] i.2
def dualNumberRow : DualNumber k →ₗ[k] Unit × Fin 2 → k := .pi fun i => ![(fstHom k k k).toLinearMap, sndHom k k] i.2

variable {X : Dat F k} (H : Coll S A X)
include H
theorem Coll.exists_rep : ∃ (ρ : MatRep F.G Unit k) (M : MatRep F.G (Unit × Fin 2) k), ρ.IsRep A S.set ∧ Plain ρ ∧ M.IsRep A S.set ∧
    (∀ g, 𝛔 g = 0 → M g = blockDiagonal fun _ => ρ g) ∧ (∀ g x, M g *ᵥ dualNumberColumn x = dualNumberColumn (tw X.ℓ 𝛔 g * x)) ∧
    ∀ g x, M.dual g *ᵥ dualNumberRow x = dualNumberRow (tw X.ℓ 𝛔 g⁻¹ * x) := by
  have σ := cst_hom A k S.σ_mem
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MatRep F.G Unit k, ∀ g, ρ g = diagonal fun _ => X.ℓ g := ⟨(scalar Unit).toMonoidHom.comp X.ℓ, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : MatRep F.G (Unit × Fin 2) k, ∀ g i j, M g i j = !![X.ℓ g, 𝛔 g * X.ℓ g; 0, X.ℓ g] i.2 j.2 := by
    refine ⟨⟨⟨fun g => of fun i j => !![X.ℓ g, 𝛔 g * X.ℓ g; 0, X.ℓ g] i.2 j.2, ?_⟩, fun g h => ?_⟩, fun _ _ _ => rfl⟩
    · simpa [← Matrix.ext_iff, one_apply] using σ.mul 1 1
    · simp [← Matrix.ext_iff, Matrix.mul_apply, Fintype.sum_prod_type, σ.mul]; ring
  obtain ⟨γ, a, b⟩ := H.inf
  refine ⟨ρ, M, ⟨H.hp, fun _ _ => by simpa [hρ] using H.cont, fun g m => by simp [hρ, H.unr g m]⟩,
    ⟨eq_top_iff.2 fun x _ => ?_, γ, fun _ => X.ℓ γ, a, by rw [hρ, charpoly_diagonal], fun s h => by simpa [h.eq_univ] using b⟩,
    ⟨H.hp, ?_, fun g m => ?_⟩, fun g z => ?_, fun g x => ?_, fun g x => ?_⟩
  · rw [show x = x () () • ρ 1 by ext; simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp, rfl⟩)
  · simp [MatRep.Cont, hM, H.cont, σ.cont.mul H.cont, IsCont.const]
  · simp [← Matrix.ext_iff, one_apply, hM, H.unr g m, σ.unr g m]
  · simp [← Matrix.ext_iff, blockDiagonal_apply, hM, hρ, z]
  all_goals simp [funext_iff, mulVec, dotProduct, Fintype.sum_prod_type, hM, dualNumberColumn, dualNumberRow, add_comm]

variable (S A X) in
def Moves : Prop := ∃ ξ : (Fin 3 → k) →ₗ[k] F.G → k, ∀ a, ξ a ∈ S.homs k ∧ (∀ w, Wild w → ∀ g ∈ Dec w, ξ a g = 0) ∧
  ((∀ b t, Arr S A (up X.v) (tw X.ℓ 𝛔) b t → Lifts S A (up X.v) (tw X.ℓ 𝛔) b (fun g => inl (ξ a g)) t) → a = 0)

open Tate in
theorem Coll.moves_of {b t m} (hb : Arr S A (up X.v) (tw X.ℓ 𝛔) b t) (eb : ∀ g, X.b g = (b g).fst + (X.ℓ g * m - m))
    {c : (Fin 3 → k) →ₗ[k] F.G → DualNumber k} (hc : ∀ x, (∃ t, Arr S A (!up X.v) (fun g => tw X.ℓ 𝛔 g⁻¹) (c x) t) ∧
      ∀ m, (∀ g, c x g = tw X.ℓ 𝛔 g⁻¹ * m - m) → x = 0) :
    ∀ᶠ T in big F, S ≤ T → (∀ w ∈ T, w ∉ S → ∃ g : F.G, ↑g ∈ w.D ∧ X.ℓ g ≠ 1) → Moves T A X := by
  obtain ⟨ρ, M, hρ, pl, hM, hΓ, col, row⟩ := H.exists_rep
  choose s hs using fun x => (hc x).1
  have σ0 {g} (h : F.ε g = 1) : 𝛔 g = 0 := by
    obtain ⟨c, -, -, a, b, -⟩ := F.exists_cyc
    simp [cst, ← a, (b g).2 h]
  have coc {M : MatRep F.G (Unit × Fin 2) k} {f : DualNumber k →ₗ[k] _} {L b} (h : Coc S A L b) (e : ∀ g x, M g *ᵥ f x = f (L g * x)) :
      IsContCocycle A M.lin (inertiaOff F.G S.set) fun g => f (b g) :=
    ⟨fun g g' => by rw [h.mul, f.map_add, ← e]; rfl, h.cont.map (f.restrictScalars A), fun g m => by simp [h.unr g m]⟩
  have pair {β : F.G → DualNumber k} (βc : IsCont A β) {w} (hw : w ∈ S.primes) (mul : ∀ g ∈ Dec w, ∀ h, β (g * h) = β g + tw X.ℓ 𝛔 g * β h)
      (r) (sp : up w = up X.v → Spl (tw X.ℓ 𝛔) β w r) (x) : pairAt A (fun g => dualNumberColumn (β g)) (fun g => dualNumberRow (c x g)) w = 0 := by
    have T := Mx.tate_eq (A := A) M ▸ hM.isTate w.place
    by_cases u : up w = up X.v
    · have C := coc (hs x).1 row
      refine .trans (congrArg (Tate.pair A · _) (funext fun g => ?_))
        (T.pair_cobd (h' := Tate.loc w.place fun g => dualNumberRow (c x g)) (dualNumberColumn r) ⟨fun g h => C.mul (toK g) (toK h), C.cont.comp continuous_toK₃, by simp⟩)
      exact (congrArg dualNumberColumn (sp u (toK g) g.2.1)).trans (by rw [_root_.map_sub, ← col]; rfl)
    · refine .trans (congrArg (Tate.pair A _) (funext fun g => ?_)) (T.pair_cobd' (h := Tate.loc w.place fun g => dualNumberColumn (β g))
        ⟨fun g h => ?_, (βc.map (dualNumberColumn.restrictScalars A)).comp continuous_toK₃, by simp⟩ (dualNumberRow (s x w)))
      · exact (congrArg dualNumberRow ((hs x).spl w hw (Bool.eq_not.2 u) (toK g) g.2.1)).trans (by rw [_root_.map_sub, ← row]; rfl)
      · exact (congrArg dualNumberColumn (mul (toK g) g.2.1 (toK h))).trans (by rw [_root_.map_add, ← col]; rfl)
  have nb (x y) (h : ∀ g, F.ε g = 1 → x * (b g).fst = X.ℓ g * y - y) : x = 0 :=
    (H.nb x (y + x * m) fun g e => by linear_combination h g e + x * eb g).1
  have ev := pl.eventually_moves hρ H.f1 H.full.l1 hM (fun g h => hΓ g (σ0 h)) (coc hb.1 col) ?_
    (c := fun i g => dualNumberRow (c (Pi.single i 1) g)) (fun i => coc (hs _).1 row) ?_ fun i w hw => pair hb.cont hw (fun g _ => hb.mul g) _ (hb.spl w hw) _
  · filter_upwards [ev, eventually_deep] with T h dp l sp
    obtain ⟨ξ, -, h⟩ := h l
    refine ⟨ξ, fun a => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h a
    refine ⟨h1, fun w i => h2 w (i.mem S), fun K => ?_⟩
    obtain ⟨t', ht, -⟩ := (H.mono l dp sp).arr (hb.1.mono l) (by simp [isUnit_iff_isUnit_fst, sub_eq_zero]) fun w i => hb.spl w (i.mem S)
    obtain ⟨β, r, hβ, e, -⟩ := K _ _ ht
    refine funext fun i => (h4 (fun g => dualNumberColumn (β g).snd) ⟨fun g g' => ?_, (cont_snd hβ.cont).map (dualNumberColumn.restrictScalars A), fun g m => ?_⟩ i).symm.trans
      (Finset.sum_eq_zero fun w hw => pair (cont_snd hβ.cont) hw (fun g m _ => by simp [hβ.mul, h2 w hw g m]) (r w).snd
        (fun u g m => by simp [hβ.spl w (primes_subset.2 l hw) u g m, h2 w hw g m]) _)
    · rw [← _root_.map_smul, ← _root_.map_add, col, ← _root_.map_add, ← inl_mul_eq_smul]
      exact congrArg _ (by simp [hβ.mul, e]; ring)
    have z := h3 g m
    obtain ⟨w, n, m⟩ := m
    replace n : w ∉ S := fun h => n (.inl (S.prime_mem_primes.2 h))
    by_cases i : w ∈ T
    · obtain ⟨x, hx, ne⟩ := sp w i n
      obtain ⟨y, hy⟩ := hβ.1.deep ((dp.deepLE l).deep w i n) hx (by simpa [isUnit_iff_isUnit_fst, sub_eq_zero])
      simp [hy g (w.I_le_D m), tw, z, H.unr g ⟨w, n, m⟩, (cst_hom A k S.σ_mem).unr g ⟨w, n, m⟩]
    · simp [hβ.unr g ⟨w, i, m⟩, z]
  · intro a y h
    obtain ⟨f, hf⟩ : ∃ f : F.G → k, ∀ g, f g = a 0 * (b g).snd + a 1 * (b g).fst - (X.ℓ g * y () - y ()) := ⟨_, fun _ => rfl⟩
    have z (g) (e : F.ε g = 1) : f g = 0 := by
      have := congrFun (col g 1) ((), 1)
      simp [hΓ g (σ0 e), mulVec, dotProduct, Fintype.sum_prod_type, dualNumberColumn] at this
      simpa [hf, sub_eq_zero, dualNumberColumn, mulVec, dotProduct, this] using h g e ()
    have fm (g h) : f (g * h) = f g + X.ℓ g * (f h + 𝛔 g * a 0 * (b h).fst) := by simp [hf, hb.mul]; ring
    obtain ⟨γ, ne⟩ := Function.ne_iff.1 F.σ_ne_zero
    have a0 := nb (X.ℓ γ * 𝛔 γ * a 0) (f γ) fun g e => by
      have e' : F.ε (γ * g * γ⁻¹) = 1 := by simp [e]
      have := fm (γ * g * γ⁻¹) γ
      rw [inv_mul_cancel_right, fm γ, z _ e', σ0 e', z g e, X.ℓ.map_mul, mul_comm _ (X.ℓ γ⁻¹), ← X.ℓ.map_mul, inv_mul_cancel_left] at this
      linear_combination this
    replace a0 := (mul_eq_zero_iff_left (mul_ne_zero ((Group.isUnit γ).map X.ℓ).ne_zero ((map_ne_zero (ZMod.castHom dvd_rfl k)).2 ne))).1 a0
    exact funext (Fin.forall_fin_two.2 ⟨a0, nb _ (y ()) fun g e => by simpa [hf, a0, sub_eq_zero] using z g e⟩)
  · rintro a ⟨y, h⟩
    obtain ⟨y, rfl⟩ : ∃ y', dualNumberRow y' = y := ⟨inl (y ((), 0)) + inr (y ((), 1)), by simp [funext_iff, dualNumberRow]⟩
    refine (hc a).2 y fun g => ?_
    suffices e : dualNumberRow (c a g) = dualNumberRow (tw X.ℓ 𝛔 g⁻¹ * y - y) from TrivSqZeroExt.ext (congrFun e ((), 0)) (congrFun e ((), 1))
    rw [_root_.map_sub, ← row, pi_eq_sum_univ' a]
    exact .trans (by simp) (congrFun h g).symm

end ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
