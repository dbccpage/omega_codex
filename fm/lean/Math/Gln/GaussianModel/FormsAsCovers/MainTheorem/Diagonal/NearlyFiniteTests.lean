import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.FiniteTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.PolynomialTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.SheavesOverInfinity

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open Filter Far.Scales
open Grand.Limit (Divisors IsConvex)
open Summit.Fibres (derive polars)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {H h : (convex P).Convex} {b : Band P}

theorem derive_widen (dom : H.1 ∈ Deg h) (same : Deg h = Deg H) (C θ F) : derive H C θ (F ∘ widen dom) = derive h C θ F ∘ widen dom := by
  let φ := AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ (widen dom).toAddMonoidHom
  have one (x) : Summit.Fibres.translate H x (F ∘ widen dom) = Summit.Fibres.translate h (φ x) F ∘ widen dom := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]; rfl
    | single g c => ext; simp [Summit.Fibres.translate, φ]
  have each (u) : φ (Summit.Fibres.difference H u) = Summit.Fibres.difference h u := by
    by_cases m : -u ∈ Deg H
    · rw [Summit.Fibres.difference, Summit.Fibres.difference, dite_eq_left m, dite_eq_left (same.ge m), map_sub, map_one]; simp [φ]; rfl
    · rw [Summit.Fibres.difference, Summit.Fibres.difference, dite_eq_right m, dite_eq_right (mt (same.le ·) m), map_sub, map_one]
  simp only [derive, AlgHom.comp_apply, one, MvPolynomial.comp_aeval_apply, ← Polynomial.aeval_algHom_apply, each]

theorem global_widen (dom : H.1 ∈ Deg h) (same : Deg h = Deg H) (k : List (LinePolynomialData d b)) (F) : global k H (F ∘ widen dom) = global k h F := by
  have one (C θ F) : Summit.Layers.limit H C θ (F ∘ widen dom) = Summit.Layers.limit h C θ F ∘ widen dom := funext fun g => by
    simp only [Summit.Layers.limit, Function.comp_apply]
    refine congrArg Summit.Fibres.exists_linearLimit.choose (funext fun j => ?_)
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [← (widen dom).map_zero]
    exact .trans (congrArg (derive H C (θ j) · 0) (funext fun _ => congrArg F (map_add ..))) (congrFun (derive_widen dom same C (θ j) (F <| · + widen dom g)) 0)
  have all (C) : (k.map (Summit.Layers.limit H C ·.θ)).prod (F ∘ widen dom) = (k.map (Summit.Layers.limit h C ·.θ)).prod F ∘ widen dom := by
    induction k with
    | nil => rfl
    | cons x k e => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, e, one]
  simp only [global, product, LinearMap.comp_apply, LinearMap.proj_apply, all, Function.comp_apply, map_zero]

theorem eventually_nearlyFinite (k : List (LinePolynomialData d b)) {𝓖 : Filter (P → P)} {Γ : Set (P → P)} (one : pure id ≤ 𝓖) (pulls : ∀ᶠ ρ in 𝓖, Summit.Exact.Pulls ρ ∧ b.Z ∘ ρ = b.Z)
    (settles : ∀ x ∈ k, x.HasPolynomialApproximation 𝓖) (few : Γ.Countable) : ∀ᶠ G in polars P, ∀ (X : Model P d) {I : Type} {l : Filter I} {H : I → (convex P).Convex} {p : ∀ i, Deg (H i)} {N : I → ℝ},
      Tendsto N l atTop → (∀ᶠ i in l, IsLarge (p i).1 ∧ G.1 ∈ Deg (H i) ∧ IsConvex ((p i).1 - (2 : ℝ) • b.U) ∧ IsConvex ((p i).1 - N i • b.Z)) →
        NearlyFinite X (𝓖 ⊓ 𝓟 Γ) l p fun i => N i ^ k.length • global k (H i) := by
  obtain ⟨M, one, tests⟩ := exists_tests_hasDeepNorm k one pulls settles
  choose π B B1 S mem all using fun n : ℕ => tests _ n.one_div_pos_of_nat
  have pos : 0 < M := one_pos.trans_le one
  refine (eventually_countable_forall.2 fun n => all n (S n ∩ Γ) Set.inter_subset_left (few.mono Set.inter_subset_right)).mono fun G all X I l H p N top good =>
    ⟨M, pos, fun ε z => ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt (K := ℝ) z
  refine ⟨_, inter_mem_inf (inter_mem (mem n) pulls) (mem_principal_self Γ), _, good.and (top.eventually_ge_atTop (2 * B n)), fun J 𝒰 f h dom lim each => ?_⟩
  have same (j) : Deg (h j) = Deg (H (f j)) := le_antisymm (Summit.Fibres.deg_le ((each j).2 ▸ (p _).2)) (Summit.Fibres.deg_le (dom j))
  have fits (j) : IsLarge (h j).1 ∧ G.1 ∈ Deg (h j) ∧ B n ≤ N (f j) ∧ IsConvex ((h j).1 - (2 : ℝ) • b.U) ∧ IsConvex ((h j).1 - N (f j) • b.Z) := by
    obtain ⟨⟨⟨a, c, u, z⟩, late⟩, e⟩ := each j
    rw [same, e]; exact ⟨a, c, by linarith [B1 n], u, z⟩
  obtain ⟨T, good, calm⟩ := all n X (top.comp lim) fits
  refine ⟨T, fun j => ⟨(good j).1.plain, (good j).1.γ⟩, fun j Y E thick => ?_, fun ρ => ?_⟩
  · have up : IsConvex ((h j).1 - b.U) := Set.mem_of_eq_of_mem (s := {D | IsConvex D}) (by module)
      (Divisors.add_mem (Divisors.smul_mem (c := 2⁻¹) (by simp) (h j).2) (Divisors.smul_mem (c := 2⁻¹) (by simp) (fits j).2.2.2.1) :
        IsConvex ((2⁻¹ : ℝ) • (h j).1 + (2⁻¹ : ℝ) • ((h j).1 - (2 : ℝ) • b.U)))
    obtain ⟨full, near⟩ := (good j).2 (h := (convex P).polar (h j)) (E := E) .polar up up _ (fits j).2.2.1 (fits j).2.2.2.2 (thick_on_majorant_of_thick thick)
    have late : 2 * B n ≤ N (f j) := (each j).1.2
    replace near := near (1 / 2) ⟨(div_le_iff₀ (by linarith [B1 n])).2 (by linarith), le_rfl⟩
    have value : M * Transport.value (T j).lin E = N (f j) ^ k.length * derive (h j) (FormsAsCovers.Tests.Cox.const d 0) (π n ⌈N (f j)⌉₊) E.obj.chi 0 := by
      rw [show Transport.value (T j).lin E = _ from Eq.trans (by simp [PartialClassEmbedding.Test.lin, Finsupp.sum, Transport.value]) ((good j).1.eq E.obj.chi), map_smul]
      dsimp; field_simp
    simp only [Function.comp_id, show (fun x : P → ℝ => x) = id from rfl, MvPolynomial.rename_id, AlgHom.id_apply, ← value] at full near
    rw [abs_mul, abs_of_pos pos] at full
    rw [← global_widen (dom j) (same j)] at near
    exact ⟨le_of_mul_le_mul_left full pos, near.trans (by simpa [drift] using mul_le_mul_of_nonneg_right lt.le (Transport.size_nonneg ..))⟩
  obtain ⟨D, differs, norm⟩ := calm id (ρ ·) (ρ · |>.2.1.2.1) tendsto_id fun j => ⟨(ρ j).2.1.1, (ρ j).2.2⟩
  exact ⟨_, D, differs, fun _ z 𝒱 le R _ _ _ Q deep e p => (norm z 𝒱 le R deep e p).mono fun _ k => k.trans (by gcongr; exact Transport.size_nonneg ..)⟩

end FormsAsCovers.Summit.Diagonal
