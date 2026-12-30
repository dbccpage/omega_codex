import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.BoundedUniformizer
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Part02
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField
namespace LimitRiemannRochSpaceAE

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] {S : IntermediateField (UP U k) (UP U L)}
  {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}

theorem finrank (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (hA : A3 S pl)
    (good : ℕ → Prop) (hg : ∀ᶠ i in (U : Filter ℕ), good i) (hne : ∀ i, Nonempty (B.HPlace (k i) (L i))) (N : ℕ)
    (hu : ∀ i, ∀ q : B.HPlace (k i) (L i), ∃ t, B.IsUnif q t ∧ (good i → functionDegree₂ (k i) (L i) t ≤ N))
    (hfin : ∀ i, ∀ D : B.HDiv (k i) (L i), FiniteDimensional (k i) (B.LSp D))
    {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) (M : ℕ)
    (hM : ∀ i, ∀ f ∈ B.LSp (divAt P n i), functionDegree₂ (k i) (L i) f ≤ M) (d : ℕ)
    (hd : ∀ᶠ i in (U : Filter ℕ), Module.finrank (k i) (B.LSp (divAt P n i)) = d) :
    Module.finrank (UP U k) (B.LSp (divLim pl P n)) = d := by
  have hb : ∀ i, ∃ b : Fin d → L i, Module.finrank (k i) (B.LSp (divAt P n i)) = d →
      (∀ j, b j ∈ B.LSp (divAt P n i)) ∧
      (∀ c : Fin d → k i, ∑ j, c j • b j = 0 → ∀ j, c j = 0) ∧
      (∀ v ∈ B.LSp (divAt P n i), ∃ c : Fin d → k i, v = ∑ j, c j • b j) := fun i => by
    have := hfin i (divAt P n i)
    exact exists_fin_basis_of_finrank_eq _ d
  choose b hb using hb
  let e : Fin d → S := fun j => ⟨mk U (fun i => b i j), by
    rw [← SetLike.mem_coe, hS]
    refine ⟨_, rfl, M, ?_⟩
    filter_upwards [hd] with i hi
    exact hM i _ ((hb i hi).1 j)⟩
  have heL : ∀ j, e j ∈ B.LSp (divLim pl P n) := fun j => by
    refine (mem hS hA good hg hne N hu P n (e j) rfl).2 ?_
    filter_upwards [hd] with i hi
    exact (hb i hi).1 j
  let E : Fin d → B.LSp (divLim pl P n) := fun j => ⟨e j, heL j⟩
  have hE : ∀ j, (((E j : S)) : UP U L) = mk U (fun i => b i j) := fun _ => rfl
  have hli : LinearIndependent (UP U k) E := by
    refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    choose cc hcc using fun j => ultraproduct_exists_mk_eq (U := U) (c j)
    have hc' : ∑ j, mk U (cc j) • E j = 0 := by simpa only [hcc] using hc
    have h0 := congrArg (fun z : B.LSp (divLim pl P n) => ((z : S) : UP U L)) hc'
    simp only [coe_comb E b hE cc] at h0
    rw [show (((0 : B.LSp (divLim pl P n)) : S) : UP U L) = mk U 0 from rfl,
      ultraproduct_mk_eq_mk_iff₂] at h0
    rw [← hcc j, ← map_zero (Ideal.Quotient.mk (eventuallyZeroIdeal U k))]
    refine ultraproduct_mk_eq_mk_iff₂.2 ?_
    filter_upwards [h0, hd] with i h1 h2
    refine (hb i h2).2.1 (fun j => cc j i) ?_ j
    simpa only [Algebra.smul_def, Pi.zero_apply] using h1
  have hsp : ⊤ ≤ Submodule.span (UP U k) (Set.range E) := by
    rintro y -
    obtain ⟨h, hh⟩ := ultraproduct_exists_mk_eq (U := U) ((y : S) : UP U L)
    have hy := (mem hS hA good hg hne N hu P n (y : S) hh).1 y.2
    have hc : ∀ i, ∃ c : Fin d → k i,
        (Module.finrank (k i) (B.LSp (divAt P n i)) = d ∧ h i ∈ B.LSp (divAt P n i)) →
          h i = ∑ j, c j • b i j := fun i => by
      by_cases hi : Module.finrank (k i) (B.LSp (divAt P n i)) = d ∧ h i ∈ B.LSp (divAt P n i)
      · obtain ⟨c, hc⟩ := (hb i hi.1).2.2 _ hi.2
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h' => absurd h' hi⟩
    choose cc hcc using hc
    have hyeq : y = ∑ j, mk U (fun i => cc i j) • E j := by
      apply Subtype.ext; apply Subtype.ext
      rw [coe_comb E b hE (fun j i => cc i j), ← hh]
      refine ultraproduct_mk_eq_mk_iff₂.2 ?_
      filter_upwards [hd, hy] with i h1 h2
      rw [hcc i ⟨h1, h2⟩]
      simp only [Algebra.smul_def]
    rw [hyeq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]


theorem a4 {g : ℤ} : AeA4 (k := k) (L := L) U g := by
  intro hs S hS pl hA
  let good : ℕ → Prop := fun i => B.IsGenus (k i) (L i) g
  have hu : ∀ i, ∀ q : B.HPlace (k i) (L i), ∃ t, B.IsUnif q t ∧
      (good i → functionDegree₂ (k i) (L i) t ≤ (2 * g + 1).toNat) := by
    intro i q
    by_cases hi : good i
    · obtain ⟨t, ht, hd⟩ := (hasBoundedDegreeUniformizers_of_isGenus (hs.1 i).1 (hs.1 i).2 hi).2 q
      exact ⟨t, ht, fun _ => by omega⟩
    · obtain ⟨n, hn⟩ := LimitPlacesAE.genus_at hs i
      obtain ⟨t, ht, -⟩ := (hasBoundedDegreeUniformizers_of_isGenus (hs.1 i).1 (hs.1 i).2 hn).2 q
      exact ⟨t, ht, fun h => absurd h hi⟩
  have hne : ∀ i, Nonempty (B.HPlace (k i) (L i)) := fun i => by
    obtain ⟨n, hn⟩ := LimitPlacesAE.genus_at hs i
    exact (hasBoundedDegreeUniformizers_of_isGenus (hs.1 i).1 (hs.1 i).2 hn).1
  have hfin : ∀ i, ∀ D : B.HDiv (k i) (L i), FiniteDimensional (k i) (B.LSp D) := fun i D => by
    obtain ⟨n, hn⟩ := LimitPlacesAE.genus_at hs i
    exact (hn.1 D).1
  have hD : ∀ i, riemannRochElementDegreeBound (k i) (L i) := fun i => by
    obtain ⟨n, hn⟩ := LimitPlacesAE.genus_at hs i
    exact riemannRochElementDegreeBound_of_isGenus (hs.1 i).1 (hs.1 i).2 hn
  have hg : ∀ᶠ i in (U : Filter ℕ), good i := hs.2
  intro r P n
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun d hd => ?_⟩
  · obtain ⟨h, hh⟩ := ultraproduct_exists_mk_eq (U := U) (x : UP U L)
    exact ⟨h, hh, (mem hS hA good hg hne _ hu P n x hh).1 hx⟩
  · rintro ⟨f, hf, hae⟩
    exact (mem hS hA good hg hne _ hu P n x hf).2 hae
  · exact finrank hS hA good hg hne _ hu hfin P n (∑ j, (n j).natAbs)
      (fun i f hf => hD i r (fun j => P j i) n f hf) d hd

end LimitRiemannRochSpaceAE
end UltralimitFunctionField
end G
end PadicSections
