import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi
import Gln.AnabelianGeometry.Foundations.GroupTheory.Words.ProductSplitting

noncomputable section

namespace PadicSections
namespace G
namespace WordOperators

open TruncatedWittModel HzMdG PsiSemilinearData

variable {W : Type} [CommRing W] {p : W} {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

theorem red_psi (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) (a : G.A (κ + 1)) :
    G.red κ (psi (G.D (κ + 1)) a) = psi (G.D κ) (G.red κ a) := by
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := hA
  set e' := Equiv.ofBijective _ (G.D (κ + 1)).dec with he'
  set e := Equiv.ofBijective _ (G.D κ).dec with he
  have ha : (∑ i, (G.D (κ + 1)).si (e'.symm a i) * (G.D (κ + 1)).y ^ (i : ℕ)) = a :=
    Equiv.ofBijective_apply_symm_apply _ (G.D (κ + 1)).dec a
  have hr : e (fun i => G.red κ (e'.symm a i)) = G.red κ a := by
    calc e (fun i => G.red κ (e'.symm a i))
        = ∑ i, (G.D κ).si (G.red κ (e'.symm a i)) * (G.D κ).y ^ (i : ℕ) := rfl
      _ = G.red κ (∑ i, (G.D (κ + 1)).si (e'.symm a i) * (G.D (κ + 1)).y ^ (i : ℕ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, h6, h7]
      _ = G.red κ a := by rw [ha]
  have : e.symm (G.red κ a) = fun i => G.red κ (e'.symm a i) := by
    rw [← hr, Equiv.symm_apply_apply]
  show G.red κ (e'.symm a _) = e.symm (G.red κ a) _
  rw [this]

def psiL (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) : Module.End (PowerQuotientRing W p κ) (G.A κ) where
  toFun := psi (G.D κ)
  map_add' a b := (SemilinearSection.semi_holds _ q (G.D κ) a b 0).1
  map_smul' c a := by
    obtain ⟨h1, -⟩ := hA
    simp only [Algebra.smul_def, RingHom.id_apply]
    conv_lhs => rw [← h1 κ c]
    exact (SemilinearSection.semi_holds _ q (G.D κ) a 0 _).2

theorem psiLinear_apply (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) (a : G.A κ) :
    psiL G hA κ a = psi (G.D κ) a := rfl

def hp (G : Geo W p ι q) (κ : ℕ) (d : ι → Fin q) : G.A κ := ∏ i, G.H κ i ^ ((d i : ℕ))

theorem T_eq (G : Geo W p ι q) (hA : G.IsGeometricModel) (d : ι → Fin q) (κ : ℕ) :
    G.T d κ = psiL G hA κ * LinearMap.mulLeft (PowerQuotientRing W p κ) (hp G κ d) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hA
  ext a
  rw [h9]; rfl

theorem red_T (G : Geo W p ι q) (hA : G.IsGeometricModel) (d : ι → Fin q) (κ : ℕ) (a : G.A (κ + 1)) :
    G.red κ (G.T d (κ + 1) a) = hp G κ d * psi (G.D κ) (G.red κ a) := by
  have hA' := hA
  obtain ⟨-, h2, -, -, -, -, -, h8, h9, -⟩ := hA
  rw [h9, red_psi G hA', map_mul]
  have : G.red κ (∏ i, G.H (κ + 1) i ^ ((d i : ℕ))) = (G.D κ).si (hp G κ d) := by
    rw [map_prod, hp, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, h8, h2]
  rw [this, WordProductSplitting.psi_section_mul]

theorem ps_eq (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) (a : G.A (κ + 1)) :
    G.Ps κ a = psi (G.D κ) (G.red κ a) := by
  have hA' := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hA
  rw [h10, red_psi G hA']

theorem ps_T (G : Geo W p ι q) (hA : G.IsGeometricModel) (d : ι → Fin q) (κ : ℕ) (a : G.A (κ + 1)) :
    G.Ps κ (G.T d (κ + 1) a) = G.T d κ (G.Ps κ a) := by
  rw [ps_eq G hA, red_T G hA, ps_eq G hA, T_eq G hA]
  rfl

def tw (G : Geo W p ι q) (κ : ℕ) (u : List (ι → Fin q)) : Module.End (PowerQuotientRing W p κ) (G.A κ) :=
  u.foldl (fun B d => G.T d κ * B) 1

theorem tw_model (G : Geo W p ι q) (κ : ℕ) (u : List (ι → Fin q)) :
    G.toModel.ModelWordOperator κ u = tw G κ u := rfl

theorem tw_concat (G : Geo W p ι q) (κ : ℕ) (u : List (ι → Fin q)) (d : ι → Fin q) :
    tw G κ (u ++ [d]) = G.T d κ * tw G κ u := by
  simp only [tw, List.foldl_append, List.foldl_cons, List.foldl_nil]


theorem ps_tw (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) (u : List (ι → Fin q)) (a : G.A (κ + 1)) :
    G.Ps κ (tw G (κ + 1) u a) = tw G κ u (G.Ps κ a) := by
  induction u using List.reverseRecOn generalizing a with
  | nil => rfl
  | append_singleton u d ih =>
    rw [tw_concat, tw_concat, Module.End.mul_apply, Module.End.mul_apply, ps_T G hA, ih]

theorem red_tw (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) (u : List (ι → Fin q)) (d : ι → Fin q)
    (a : G.A (κ + 1)) :
    G.red κ (tw G (κ + 1) (u ++ [d]) a) =
      hp G κ d * tw G κ u (psi (G.D κ) (G.red κ a)) := by
  rw [tw_concat, Module.End.mul_apply, red_T G hA, ← ps_eq G hA, ps_tw G hA, ps_eq G hA]

end WordOperators
end G
end PadicSections
