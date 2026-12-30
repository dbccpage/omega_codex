import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.Group

namespace AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hs_comm (g : ℕ) (a b : Fin g → PadicHeisenbergGroup₂ p) :
    (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = hm 0 (∑ i, 2 * wf (h1 (a i)) (h1 (b i))) := by
  induction g with
  | zero => simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ g ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ]
    exact hs_ext (by simp) (by simp [wf]; ring)

theorem hs_fst (n : ℕ) (x : Fin n → PadicHeisenbergGroup₂ p) : h1 (List.ofFn x).prod = ∑ j, h1 (x j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, h1_mul, ih, Fin.sum_univ_succ]

theorem hs_shift (n : ℕ) (x : Fin n → PadicHeisenbergGroup₂ p) (ζ : Fin n → ℤ_[p]) :
    (List.ofFn fun j => hm (h1 (x j)) (h2 (x j) + ζ j)).prod =
      hm (h1 (List.ofFn x).prod) (h2 (List.ofFn x).prod + ∑ j, ζ j) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun j => x j.succ), Fin.sum_univ_succ, List.ofFn_succ (f := x),
      List.prod_cons]
    exact hs_ext (by simp only [h1_mul, heisenberg_mk_fst]) (by simp only [h2_mul, heisenberg_mk_fst, heisenberg_mk_snd]; ring)

theorem hs_rel {g n : ℕ} (a b : Fin g → PadicHeisenbergGroup₂ p) (x : Fin n → PadicHeisenbergGroup₂ p) (ζ : Fin n → ℤ_[p])
    (e1 : h1 (rel a b x) = 0) (e2 : h2 (rel a b x) + ∑ j, ζ j = 0) :
    rel a b (fun j => hm (h1 (x j)) (h2 (x j) + ζ j)) = 1 := by
  unfold rel at e1 e2 ⊢
  rw [hs_shift]
  refine hs_ext e1 ?_
  simp only [h2_mul, heisenberg_mk_fst, heisenberg_mk_snd, h2_one] at e2 ⊢
  linear_combination e2

def hpr (i : Fin 4) : PadicHeisenbergGroup₂ p →* Multiplicative ℤ_[p] :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (h1 a i)) fun _ _ => rfl
theorem continuous_hpr (i : Fin 4) : Continuous (hpr (p := p) i) :=
  continuous_ofAdd.comp ((continuous_apply i).comp h1_cont)

variable {F : Type} [Group F] [TopologicalSpace F]

def lHom {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : F →* Multiplicative ℤ_[p] :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (l x)) fun x y =>
    congrArg Multiplicative.ofAdd (hl.2 x (Subgroup.mem_top _) y (Subgroup.mem_top _))
theorem lHom_cont {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : Continuous (lHom hl) :=
  continuous_ofAdd.comp (by simpa using hl.1)

def IsCharacterQuadruple (L : F → Fin 4 → ℤ_[p]) : Prop := ∀ i : Fin 4, IsHom p ⊤ fun x : F => L x i
def IsCochainWithCoboundary (W : F → F → ℤ_[p]) (D : Subgroup F) (c : F → ℤ_[p]) : Prop :=
  ContinuousOn c D ∧ ∀ x ∈ D, ∀ y ∈ D, c (x * y) = c x + c y + W x y
def PulledBackHeisenbergForm (L : F → Fin 4 → ℤ_[p]) (x y : F) : ℤ_[p] := wf (L x) (L y)

variable {L : F → Fin 4 → ℤ_[p]} {D : Subgroup F} {c : F → ℤ_[p]}

theorem characterQuadruple_map_mul (hL : IsCharacterQuadruple L) (x y : F) : L (x * y) = L x + L y :=
  funext fun i => (hL i).2 x (Subgroup.mem_top _) y (Subgroup.mem_top _)
theorem characterQuadruple_continuous (hL : IsCharacterQuadruple L) : Continuous L := continuous_pi fun i => by simpa using (hL i).1
theorem characterQuadruple_map_one (hL : IsCharacterQuadruple L) : L 1 = 0 := by simpa using characterQuadruple_map_mul hL 1 1
theorem characterQuadruple_map_inv (hL : IsCharacterQuadruple L) (x : F) : L x⁻¹ = -L x :=
  eq_neg_of_add_eq_zero_left (by rw [← characterQuadruple_map_mul hL, inv_mul_cancel, characterQuadruple_map_one hL])

def coHom (hL : IsCharacterQuadruple L) (hc : IsCochainWithCoboundary (PulledBackHeisenbergForm L) D c) : D →* PadicHeisenbergGroup₂ p :=
  MonoidHom.mk' (fun d => hm (L d) (c d)) fun x y => hs_ext (characterQuadruple_map_mul hL x y) (hc.2 x x.2 y y.2)
theorem coHom_cont (hL : IsCharacterQuadruple L) (hc : IsCochainWithCoboundary (PulledBackHeisenbergForm L) D c) : Continuous (coHom hL hc) :=
  continuous_heisenberg_mk ((characterQuadruple_continuous hL).comp continuous_subtype_val) (continuousOn_iff_continuous_restrict.1 hc.1)

theorem co_of_hom (t : D →* PadicHeisenbergGroup₂ p) (ht : Continuous t) (e : ∀ d : D, h1 (t d) = L d) :
    ∃ c : F → ℤ_[p], IsCochainWithCoboundary (PulledBackHeisenbergForm L) D c ∧ ∀ d : D, c d = h2 (t d) := by
  classical
  let c : F → ℤ_[p] := fun x => if h : x ∈ D then h2 (t ⟨x, h⟩) else 0
  have hc : ∀ d : D, c d = h2 (t d) := fun d => dif_pos d.2
  refine ⟨c, ⟨continuousOn_iff_continuous_restrict.2 ((h2_cont.comp ht).congr fun d => (hc d).symm),
    fun x hx y hy => ?_⟩, hc⟩
  have h := hc (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul, h2_mul, e, e, ← hc, ← hc] at h
  exact h

theorem co_conj (hL : IsCharacterQuadruple L) (hc : IsCochainWithCoboundary (PulledBackHeisenbergForm L) D c) {d x : F} (hd : d ∈ D) (hx : x ∈ D) :
    c (d * x * d⁻¹) = c x + 2 * PulledBackHeisenbergForm L d x := by
  have h := congrArg h2 (show coHom hL hc (⟨d, hd⟩ * ⟨x, hx⟩ * ⟨d, hd⟩⁻¹) =
    coHom hL hc ⟨d, hd⟩ * coHom hL hc ⟨x, hx⟩ * (coHom hL hc ⟨d, hd⟩)⁻¹ by rw [map_mul, map_mul, map_inv])
  refine Eq.trans h ?_
  change h2 (hm (L d) (c d) * hm (L x) (c x) * (hm (L d) (c d))⁻¹) = _
  simp [PulledBackHeisenbergForm, wf]
  ring

end
end AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
