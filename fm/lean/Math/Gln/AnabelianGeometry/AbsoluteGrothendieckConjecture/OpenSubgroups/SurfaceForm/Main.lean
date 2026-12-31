import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Grp
variable {F : Type} [Group F] [TopologicalSpace F]

theorem h2_hom_restrict {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p (⊤ : Subgroup F) l) :
    IsHom p V l :=
  ⟨hl.1.mono (fun x _ => Subgroup.mem_top x),
    fun x _ y _ => hl.2 x (Subgroup.mem_top x) y (Subgroup.mem_top y)⟩

theorem h2_hom_comp {T : MulAut F} (hT : Continuous T) {l : F → ℤ_[p]}
    (hl : IsHom p (⊤ : Subgroup F) l) : IsHom p (⊤ : Subgroup F) (fun x => l (T x)) := by
  refine ⟨?_, fun x _ y _ => by
    simp only [map_mul]; exact hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)⟩
  have hc : Continuous l := by simpa using hl.1
  exact (hc.comp hT).continuousOn

theorem h2_cont_pow {φ : MulAut F} (hφ : Continuous φ) (n : ℕ) :
    Continuous (φ ^ n : MulAut F) := by
  induction n with
  | zero => rw [pow_zero]; exact continuous_id
  | succ n ih => rw [pow_succ]; exact ih.comp hφ

theorem surfaceForm_comp_aut_pow {φ : MulAut F} (hφ : Continuous φ) {E : ℤ_[p] → ℤ_[p]} {m : ℤ_[p]} {g : ℕ}
    {A B : Fin g → (⊤ : Subgroup F)} (hO : ActsOnSurfaceFormBy p φ E m A B) (n : ℕ) :
    ∀ l l', IsHom p (⊤ : Subgroup F) l → IsHom p (⊤ : Subgroup F) l' →
      om p A B (fun x => l ((φ ^ n : MulAut F) x)) (fun x => l' ((φ ^ n : MulAut F) x)) =
        E m ^ n * om p A B l l' := by
  induction n with
  | zero => intro l l' _ _; simp
  | succ n ih =>
    intro l l' hl hl'
    have h := hO _ _ (h2_hom_comp p (h2_cont_pow hφ n) hl) (h2_hom_comp p (h2_cont_pow hφ n) hl')
    beta_reduce at h
    simp only [pow_succ, MulAut.mul_apply]
    rw [h, ih l l' hl hl']
    ring

theorem h2_exp_succ {E : ℤ_[p] → ℤ_[p]} (hE : IsExp p E) (m : ℤ_[p]) (n : ℕ) :
    E (((n + 1 : ℕ) : ℤ_[p]) * m) = E m ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (((n + 1 + 1 : ℕ)) : ℤ_[p]) * m = ((n + 1 : ℕ) : ℤ_[p]) * m + m by push_cast; ring,
      hE.2.1, ih]
    ring

theorem h2_exp_p {E : ℤ_[p] → ℤ_[p]} (hE : IsExp p E) (m : ℤ_[p]) (j : ℕ) :
    E ((p : ℤ_[p]) ^ j * m) = E m ^ (p ^ j) := by
  have hpos : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  obtain ⟨q, hq⟩ : ∃ q, p ^ j = q + 1 := ⟨p ^ j - 1, by omega⟩
  rw [show (p : ℤ_[p]) ^ j = ((q + 1 : ℕ) : ℤ_[p]) by rw [← hq]; push_cast; rfl, hq,
    h2_exp_succ p hE]

def h2_Good {g : ℕ} (A B : Fin g → (⊤ : Subgroup F)) (V : Subgroup F) : Prop :=
  ∃ (g' : ℕ) (a b : Fin g' → V), SurfSys p V g' a b ∧ ∃ y : ℤ_[p], y ≠ 0 ∧
    ∀ l l', IsHom p (⊤ : Subgroup F) l → IsHom p (⊤ : Subgroup F) l' →
      om p a b l l' = y * om p A B l l'

theorem h2_good_all [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hCH : OpenSubgroupIndexPInduction p) (hSS : SurfStep_Cut p) (hP : ProP p F)
    {g : ℕ} {A B : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g A B) :
    ∀ V : Subgroup F, IsOpen (V : Set F) → h2_Good p A B V := by
  refine hCH F hP (h2_Good p A B) ⟨g, A, B, hS, 1, one_ne_zero, fun l l' _ _ => (one_mul _).symm⟩ ?_
  rintro U U' hU ⟨g1, a, b, hS1, y, hy, hom⟩ hI
  obtain ⟨g2, a2, b2, hS2, hom2⟩ := hSS F U U' g1 a b hU hI hS1
  refine ⟨g2, a2, b2, hS2, (p : ℤ_[p]) * y, mul_ne_zero ?_ hy, fun l l' hl hl' => ?_⟩
  · exact_mod_cast (Fact.out : p.Prime).ne_zero
  · rw [hom2 l l' (h2_hom_restrict p hl) (h2_hom_restrict p hl'), hom l l' hl hl', mul_assoc]

end Grp

theorem h2_main (hCH : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.OpenSubgroupIndexPInduction p) (hSS : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfStep_Cut p)
    (hA : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.LemmaA_Cut p) : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2ConditionOpenSubgroup p := by
  intro F _ _ _ _ _ _ φ E m g A B hP hφ hE hS hO V hV
  obtain ⟨g1, a, b, hS1, y, hy, hom⟩ := h2_good_all p hCH hSS hP hS V hV
  refine ⟨g1, a, b, hS1, fun j hK l l' hl hl' => ?_⟩
  let ψ : V →* V :=
    { toFun := fun x => ⟨(φ ^ p ^ j : MulAut F) x, (hK _).2 x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
  have hrel : (List.ofFn fun i => ψ (a i) * ψ (b i) * (ψ (a i))⁻¹ * (ψ (b i))⁻¹).prod = 1 := by
    have h0 := congrArg ψ hS1.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h0
    simpa [Function.comp_def] using h0
  obtain ⟨z, hz⟩ := hA F V g1 g1 a b (fun i => ψ (a i)) (fun i => ψ (b i)) hS1 hrel
  have hc := h2_cont_pow hφ (p ^ j)
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p hS
  have e1 : om p a b (fun x => l0 ((φ ^ p ^ j : MulAut F) x))
      (fun x => m0 ((φ ^ p ^ j : MulAut F) x)) = z * om p a b l0 m0 :=
    hz l0 m0 (h2_hom_restrict p hl0) (h2_hom_restrict p hm0)
  rw [hom _ _ (h2_hom_comp p hc hl0) (h2_hom_comp p hc hm0), surfaceForm_comp_aut_pow p hφ hO (p ^ j) l0 m0 hl0 hm0,
    hom l0 m0 hl0 hm0, h1] at e1
  have hz0 : z = E m ^ p ^ j := by
    apply mul_left_cancel₀ hy
    linear_combination -e1
  have e2 : om p a b (fun x => l ((φ ^ p ^ j : MulAut F) x))
      (fun x => l' ((φ ^ p ^ j : MulAut F) x)) = z * om p a b l l' := hz l l' hl hl'
  rw [e2, hz0, h2_exp_p p hE]

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
