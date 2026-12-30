import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Defs
noncomputable section
namespace ArtinSoluble.L.Rep.Point
open Matrix Lines Tate Module
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [Fintype κ] [DecidableEq κ] {S T Z : Set (Place p)} {Q : ι → Marked p} {q : Marked p}
  {W : MatRep K.toSubgroup ν k} {e : Fin (2 * half K ν) → Chain K k ν} {ℓ : ι → ν → k}

theorem det_cross {n : Type} [Fintype n] [DecidableEq n] {B : Matrix n (n ⊕ κ) k} {X : Matrix (n ⊕ κ) κ k} (h : B * X = 0)
    (C C' : Matrix κ (n ⊕ κ) k) : (fromRows B C).det * (C' * X).det = (fromRows B C').det * (C * X).det := by
  by_cases h0 : ∀ C : Matrix κ (n ⊕ κ) k, (fromRows B C).det = 0
  · simp [h0]
  obtain ⟨C₀, h0⟩ := not_forall.1 h0
  have hP : B * (fromRows B C₀)⁻¹.toCols₁ = 1 := by
    ext i j; simpa [mul_apply, one_apply] using congrFun₂ (mul_nonsing_inv _ (Ne.isUnit h0)) (.inl i) (.inl j)
  have : ∀ C : Matrix κ (n ⊕ κ) k, (C * X).det = (fromRows B C).det * (fromCols (fromRows B C₀)⁻¹.toCols₁ X).det := fun C => by
    rw [← det_mul, fromRows_mul_fromCols, h, hP, det_fromBlocks_zero₁₂, det_one, one_mul]
  rw [this, this, mul_left_comm]

omit [Fact p.Prime] [CA.IsCNL A] in
theorem isDet (hW : W.IsRep A T) (hZ : IsPrimeSet K Z) (inv : ∀ w ∈ Z, localInv W.lin w = ⊥) (M : GModel A W T Z κ) :
    IsDet W (W.selmerCocyclesTrivialOn A T Z) M.det := by
  have sZ : ∀ g : K.toSubgroup, ∀ z ∈ Z, g • z ∈ Z := fun g => hZ.stable g g.2
  have P := M.presents k
  let co (x : Fin M.n ⊕ κ → k) (g : K.toSubgroup) := M.u (M.z, g • M.z) *ᵥ x
  obtain ⟨C, hd, hC⟩ : ∃ C : (κ → Chain K k ν) → Matrix κ (Fin M.n ⊕ κ) k,
      (∀ c, M.det c = (fromRows M.B (C c)).det) ∧ ∀ c x i, ev (c i) (co x) = (C c *ᵥ x) i :=
    ⟨_, fun _ => rfl, fun c x i => by
      show _ = ((c i).sum fun g a => a ᵥ* M.u (M.z, g • M.z)) ⬝ᵥ x
      simp only [ev_apply, Finsupp.sum, sum_dotProduct, co, dotProduct_mulVec]⟩
  have sy : ∀ x, M.B *ᵥ x = 0 → IsSymbol A W.lin (inertiaOff K T) Z fun t => M.u t *ᵥ x := fun x hx => P.1 hx
  have h1 : ∀ x, M.B *ᵥ x = 0 → co x ∈ W.selmerCocyclesTrivialOn A T Z := fun x hx =>
    ⟨(sy x hx).cocycle sZ M.mem, (sy x hx).mem_trivialOn sZ M.mem⟩
  have h2 : ∀ h ∈ W.selmerCocyclesTrivialOn A T Z, ∃ x y, M.B *ᵥ x = 0 ∧ h = co x + cobd W.lin y := fun h hh => by
    obtain ⟨n, v, hv⟩ := hZ.exists_reps
    obtain ⟨o, -⟩ := hv.surj _ M.mem
    choose y hy using fun i => hh.2 _ (hv.mem i)
    obtain ⟨b, hb, e⟩ := IsContCocycle.exists_symbol hh.1 hW.cobd (Selmer.mem_iff_of_reps hv hZ.stable)
      (fun i j g => hv.inj i j g g.2) y hy
    obtain ⟨x, hx, ex⟩ := P.2.2 hb
    refine ⟨x, y o - b (v o, M.z), hx, funext fun g => ?_⟩
    have a : co x g = b (M.z, g • M.z) := congrFun ex _
    rw [Pi.add_apply, a, cobd_apply, map_sub, hb.cocycle_eq sZ M.mem (hv.mem o)]
    linear_combination hb.eq_sub M.mem (hv.mem o) (sZ g _ (hv.mem o)) - e o o g
  have h3 : ∀ x, M.B *ᵥ x = 0 → co x ∈ LinearMap.range (cobd W.lin) → x = 0 := fun x hx ⟨y, hy⟩ => by
    have b := sy x hx
    have : ∀ z ∈ Z, M.u (z, M.z) *ᵥ x = y := fun z hz => sub_eq_zero.1 <| (Submodule.mem_bot k).1 <| (inv z hz).le fun g hg => by
      have := (congrFun hy g).trans (b.cocycle_eq sZ M.mem hz g)
      rw [hg, cobd_apply] at this
      rw [map_sub]; linear_combination -this
    refine P.2.1 hx (by simp) (funext fun ⟨z, z'⟩ => Eq.trans ?_ (mulVec_zero _).symm)
    by_cases h : z ∈ Z ∧ z' ∈ Z
    · exact (b.eq_sub M.mem h.1 h.2).trans (by rw [this z h.1, this z' h.2, sub_self])
    · exact b.zero _ _ h
  have h4 : ∀ c x y, fromRows M.B (C c) *ᵥ x = Sum.elim (0 : Fin M.n → k) y ↔ M.B *ᵥ x = 0 ∧ ∀ i, ev (c i) (co x) = y i := by
    simp [funext_iff, hC]
  refine ⟨fun c hc => ?_, fun c hc y => ?_, fun h hh c c' hc hc' => ?_⟩
  · rw [hd]
    refine ⟨fun h0 h hh H => ?_, fun H h0 => ?_⟩
    · obtain ⟨x, y, hx, rfl⟩ := h2 h hh
      simp only [map_add, mem_closed.1 (hc _), add_zero] at H
      rw [eq_zero_of_mulVec_eq_zero h0 (((h4 c x 0).2 ⟨hx, H⟩).trans Sum.elim_zero_zero)]
      exact ⟨y, funext fun g => by simp [co]⟩
    · obtain ⟨x, n, hx⟩ := exists_mulVec_eq_zero_iff.2 h0
      obtain ⟨a, b⟩ := (h4 c x 0).1 (hx.trans Sum.elim_zero_zero.symm)
      exact n (h3 x a (H _ (h1 x a) b))
  · obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (hd c ▸ hc).isUnit) (Sum.elim 0 y)
    exact ⟨_, ((h4 _ _ _).1 hx).imp_left (h1 x)⟩
  · choose x y hx e using fun j => h2 _ (hh j)
    have : ∀ c : κ → Chain K k ν, (∀ i, c i ∈ closed W) → (of fun i j => ev (c i) (h j)) = C c * (of x)ᵀ := fun c hc => by
      ext i j; rw [of_apply, e, map_add, mem_closed.1 (hc _), add_zero, hC]; rfl
    rw [this c hc, this c' hc', hd, hd]
    exact det_cross (Matrix.ext fun i j => congrFun (hx j) i) _ _

end ArtinSoluble.L.Rep.Point
