import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.Main

noncomputable section

namespace FormsAsCovers.Hall

open CategoryTheory Limits GaussianFoundations.Laurent Grand Grand.Variety
open RamanujanBound (len rank rank_action)

variable {K R E V J : Type} [OpField K] [OpField R] [AddCommGroup E] [Module ℚ E] {X : Pads K E} {j : K →ₒ R} {S Q : Set GaussianFoundations.Site}
  {deg : V → Val E → ℝ} {M M' : SecMod X j S deg} {δ ε : ℝ} [Fintype J] {C C' : Type*} [Category C] [Abelian C] [RamanujanBound.SemiLength C]
  [Category C'] [Abelian C'] [RamanujanBound.SemiLength C']

variable (R J C' Q) in
structure Coeffs where
  (src mid tgt : C')
  ρ₀ : R →+* End src
  ρ : R →+* End mid
  ρ₁ : R →+* End tgt
  c : J → (src ⟶ mid)
  c' : J → (mid ⟶ tgt)
  wild (l) : ActsOn ρ₀ ρ Q (c l)
  wild' (l) : ActsOn ρ ρ₁ Q (c' l)

namespace Coeffs

variable (f : Coeffs R J Q C')

def value (A : J → R) : f.src ⟶ f.tgt := ∑ l, f.c l ≫ (f.ρ (A l)).asHom ≫ f.c' l

def corank (e : R) (A : J → R) : ℝ := len f.tgt * ‖e‖ - rank (f.value A)

omit [RamanujanBound.SemiLength C'] in
theorem value_comp {x : R} (o : Lies Qᶜ x) (A) : f.value A ≫ (f.ρ₁ x).asHom = f.value fun l => x * A l := by
  simp only [value, Preadditive.sum_comp, Category.assoc, map_mul, End.mul_def]
  exact Finset.sum_congr rfl fun l _ => by rw [End.asHom, ← f.wild' l x o]

omit [RamanujanBound.SemiLength C'] in
theorem comp_value {x : R} (o : Lies Qᶜ x) (A) : (f.ρ₀ x).asHom ≫ f.value A = f.value fun l => A l * x := by
  simp only [value, Preadditive.comp_sum, Category.assoc, map_mul, End.mul_def]
  exact Finset.sum_congr rfl fun l _ => (reassoc_of% f.wild l x o) _

theorem rank_le (A B) : rank (f.value A) ≤ rank (f.value B) + len f.mid * ∑ l, ‖A l - B l‖ := by
  have : f.value A = f.value B + f.value fun l => A l - B l := by
    simp only [value, ← Finset.sum_add_distrib, ← Preadditive.comp_add, ← Preadditive.add_comp]
    congr! 3 with l; exact .trans (by rw [add_sub_cancel]) (map_add f.ρ _ _)
  rw [this, Finset.mul_sum]
  exact (RamanujanBound.rank_add_le ..).trans (add_le_add le_rfl ((RamanujanBound.rank_sum_le ..).trans
    (Finset.sum_le_sum fun l _ => (RamanujanBound.rank_comp_comp_le ..).trans (rank_action ..).le)))

theorem corank_le {e ψ χ : R} (oe : Lies Qᶜ e) (oψ : Lies Qᶜ ψ) (oχ : Lies Qᶜ χ) {A : J → R} (into : ∀ l, e * A l = A l) (e' A') :
    f.corank e' A' ≤ f.corank e A + len f.tgt * (‖e'‖ - ‖χ * e‖) + len f.mid * ∑ l, ‖χ * A l - A' l * ψ‖ := by
  have frob := RamanujanBound.rank_frobenius (f.value A) (f.ρ₁ e).asHom (f.ρ₁ χ).asHom
  have r x : rank (f.ρ₁ x).asHom = _ := rank_action f.ρ₁ x
  rw [← Category.assoc, f.value_comp oe, f.value_comp oχ, show (f.ρ₁ e).asHom ≫ (f.ρ₁ χ).asHom = (f.ρ₁ (χ * e)).asHom from (map_mul f.ρ₁ ..).symm, r, r] at frob
  simp only [into] at frob
  have := f.comp_value oψ A' ▸ RamanujanBound.rank_comp_le_right (f.ρ₀ ψ).asHom (f.value A')
  unfold corank; linarith [f.rank_le (χ * A ·) (A' · * ψ)]

end Coeffs

namespace SecMod

variable {Y : C} {ρ : R →+* End Y} {φ : V → End Y} {u v w : V}

variable (M M' ρ φ) in
def OntoAt (v : V) : Prop := 0 < len Y ∧ len Y * ‖M'.one v‖ ≤ rank (φ v * ρ (M.one v)).asHom

theorem IsHom.calmWith (hom : M.IsHom M' ρ φ) (onto : OntoAt M M' ρ φ v) (h : M.SmallJointImageWith v w δ ε) : M'.SmallJointImageWith v w δ ε := by
  intro ι _ f y m l d
  have := Fintype.ofFinite ι
  obtain ⟨z, small, dvd⟩ := h f y m l d
  obtain ⟨z', -, e⟩ := QuaternionForms.saturated_iff_img.1 (QuaternionForms.saturated_iff_fg.2 (Submodule.fg_span (R := Rᵐᵒᵖ) (Set.finite_range fun i => M'.act v w (f i))))
  refine ⟨z', le_trans (le_of_mul_le_mul_left ?_ onto.1) small, fun i => QuaternionForms.mem_img.1 (e.le (Submodule.subset_span ⟨i, rfl⟩))⟩
  obtain ⟨x, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e.ge (QuaternionForms.mem_img.2 dvd_rfl))
  have r x : rank (ρ x).asHom = _ := rank_action ρ x
  have mul (a b : End Y) : b.asHom ≫ a.asHom = (a * b).asHom := rfl
  let π := cokernel.π (φ w * ρ z).asHom
  have zero i : rank ((ρ (M'.act v w (f i))).asHom ≫ π) ≤ 0 := by
    have frob := RamanujanBound.rank_frobenius (φ v).asHom (ρ (M'.one v)).asHom ((ρ (M'.act v w (f i))).asHom ≫ π)
    obtain ⟨a, e⟩ := dvd i
    rw [← Category.assoc (ρ _).asHom, mul, mul, ← map_mul, M'.act_one (m i), ← Category.assoc, mul, ← hom.comm (m i), e, map_mul, ← mul_assoc,
      ← mul _ (ρ a), Category.assoc, cokernel.condition, comp_zero, RamanujanBound.rank_zero, r,
      ← show φ _ * ρ (M.one v) = ρ (M'.one _) * _ from hom.comm (one_mem_sections _)] at frob
    linarith [onto.2]
  replace zero : rank ((ρ z').asHom ≫ π) ≤ 0 := by
    rw [show (ρ z').asHom = ∑ i, (ρ (x i).unop).asHom ≫ (ρ (M'.act v w (f i))).asHom from
      e ▸ (map_sum ρ ..).trans (Finset.sum_congr rfl fun _ _ => map_mul ρ ..), Preadditive.sum_comp]
    exact (RamanujanBound.rank_sum_le ..).trans (Finset.sum_nonpos fun i _ => by rw [Category.assoc]; exact (RamanujanBound.rank_comp_le_right ..).trans (zero i))
  have := mul (φ w) (ρ z) ▸ RamanujanBound.rank_comp_le_left (ρ z).asHom (φ w).asHom
  linarith [RamanujanBound.rank_sylvester (ρ z').asHom π, RamanujanBound.rank_of_epi π, RamanujanBound.len_cokernel (φ w * ρ z).asHom, r z, r z']

variable [RamanujanBound.IsHard (lin R)]

theorem IsHom.corank_le_of_acts (hom : M.IsHom M' ρ φ) (onto : OntoAt M M' ρ φ w) {D t} {s : J → X.Lim} {A A' : J → R} (pad : ∀ l, Padded X D t δ (s l))
    (lo : t • X.H ≤ deg v - deg u) (hi : D + t • X.H ≤ deg w - deg u) (gen : M.Generates u v δ ε) (acts : ∀ l, M.Acts u v w (s l) (A l) δ ε)
    (acts' : ∀ l, M'.Acts u v w (s l) (A' l) δ ε) (into : ∀ l, M.one w * A l = A l) (on : ∀ l, A l * M.one v = A l) (cQ : Q.Countable) (dQ : Disjoint S Q)
    (f : Coeffs R J Q C') (pos : 0 < ε) : f.corank (M'.one w) A' ≤ f.corank (M.one w) A + (len f.tgt + 4 * Fintype.card J * len f.mid) * ε := by
  obtain ⟨ψ, o, e, large, comm⟩ := hom.exists_near_of_acts (J := J) (cond · w v) (fun _ => u) (fun _ => false) (fun _ => true) pad (fun _ => lo) (fun _ => hi)
    (fun _ => gen) acts acts' cQ dQ pos
  have a : ‖M'.one w‖ - ‖ψ true * M.one w‖ ≤ ε := by
    rw [show ψ true * M.one w = _ from (e true).2, sub_le_iff_le_add']; exact le_of_mul_le_mul_left (onto.2.trans (large true)) onto.1
  have b := Finset.sum_le_card_nsmul .univ (fun l => ‖ψ true * A l - A' l * ψ false‖) (4 * ε) fun l _ => by
    have h := comm l
    rwa [sub_mul, mul_assoc, mul_assoc, (e _).2, Bool.cond_false, on] at h
  have := RamanujanBound.len_nonneg f.tgt; have := RamanujanBound.len_nonneg f.mid
  grw [f.corank_le ((M.lies_one w).mono dQ.subset_compl_right) (o.apply false) (o.apply true) into, a, b, nsmul_eq_mul, Finset.card_univ]; linarith

theorem IsHom.corank_le (hX : X.Axioms) (hom : M.IsHom M' ρ φ) (onto : ∀ v, OntoAt M M' ρ φ v) (thick : M.ThickAt v) (calm : M.HasSmallImages) {s : J → X.F}
    (mem : ∀ l, UltraPower.diag late (s l) ∈ X.𝒜 (deg w - deg v)) (cQ : Q.Countable) (dQ : Disjoint S Q) (f : Coeffs R J Q C') :
    f.corank (M'.one w) (fun l => M'.act v w (UltraPower.diag late (s l))) ≤ f.corank (M.one w) fun l => M.act v w (UltraPower.diag late (s l)) := by
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (len f.tgt + 4 * Fintype.card J * len f.mid)
  obtain ⟨u, t, t0, lo, δ, δ0, gen⟩ := thick.generates calm pos
  obtain ⟨δ', δ1, calm⟩ := calm u w ε pos
  replace calm := calm.mono (min_le_right δ δ')
  exact (hom.corank_le_of_acts (onto w) (fun l => padded_of_mem hX (mem l) t0 (lt_min δ0 δ1)) lo (by grw [lo]; simp) (gen.mono (by simp))
    (fun l => calm.acts (mem l)) (fun l => (hom.calmWith (onto u) calm).acts (mem l)) (fun l => M.one_act (mem l)) (fun l => M.act_one (mem l))
    cQ dQ f pos).trans (by linarith)

end SecMod

end FormsAsCovers.Hall
