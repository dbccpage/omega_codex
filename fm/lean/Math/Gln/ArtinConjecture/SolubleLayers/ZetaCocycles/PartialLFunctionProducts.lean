import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.CyclicExtensions.Global

noncomputable section
namespace ArtinSoluble.Z.PartialLFunctionIdentity
open Polynomial Function C.Zeta.CyclicExtensions

variable {G G₁ : Subgroup GQ} {π π₁ : Form} {S : Set QPlace} {a : GQ} {M : Type} [CommMonoid M]

theorem wt_out (g : GQ) : π.wt (g : GQ ⧸ π.G).out = π.wt g := (QuotientGroup.mk_out_eq_mul π.G g).elim fun a e => e ▸ wt_mul g a.2

theorem per_conj (f : ℤ → M) (h : ∀ g, a * g * a⁻¹ ∈ π₁.G ↔ g ∈ π.G) (w : ∀ g, π₁.wt g = π.wt (g * a)) :
    ∏ᶠ σ : GQ ⧸ π₁.G, ∏ k ∈ π₁.wt σ.out, f k = ∏ᶠ σ : GQ ⧸ π.G, ∏ k ∈ π.wt σ.out, f k := by
  let e : GQ ⧸ π₁.G ≃ GQ ⧸ π.G := Quotient.congr (.mulRight a) fun x y => by simp [QuotientGroup.leftRel_apply, ← h, mul_assoc]
  exact finprod_eq_of_bijective e e.bijective (QuotientGroup.mk_surjective.forall.2 fun g => by rw [wt_out, w, ← wt_out (g * a)]; rfl)

theorem per_res (f : GQ → M) (le : G₁ ≤ G) (op : IsOpen (G₁ : Set GQ)) (hf : ∀ g, ∀ a ∈ G, f (g * a) = f g) :
    ∏ᶠ σ : GQ ⧸ G₁, f σ.out = (∏ᶠ σ : GQ ⧸ G, f σ.out) ^ G₁.relIndex G := by
  have := G₁.quotient_finite_of_isOpen op
  have := G₁.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le le
  have := Fintype.ofFinite (GQ ⧸ G)
  have := Fintype.ofFinite (G ⧸ G₁.subgroupOf G)
  rw [finprod_eq_of_bijective (g := fun x => f x.1.out) _ (Subgroup.quotientEquivProdOfLE le).bijective]
  · simp [finprod_eq_prod_of_fintype, Fintype.prod_prod_type, Finset.prod_pow, Subgroup.relIndex, Subgroup.index]
  · intro σ
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul G σ.out
    conv_rhs => rw [← σ.out_eq]
    rw [← hf σ.out a a.2, ← e]; rfl

theorem exists_above (π π₁ : Form) (v) : ∃ s : Finset QPlace, Set.BijOn π₁.pl s (π₁.pl '' {w | π.pl w = π.pl v}) := by
  obtain ⟨s, -, b⟩ := Set.exists_subset_bijOn {w | π.pl w = π.pl v} π₁.pl
  lift s to Finset QPlace using b.finite_iff_finite.2 (C.Zeta.finite_place_image π₁.K ((Set.finite_singleton v.char).subset
    (Set.image_subset_iff.2 fun w h => (place_eq_iff_exists_smul₃.1 h).elim fun g e => by simp [← e.2])))
  exact ⟨s, b⟩

theorem hasProd_euler {F} (b : π.IsBracket S ∅ F) {K : IntermediateField ℚ Qb} [NumberField K] (h : π.G = C.Zeta.grp K) :
    ∃ (P : RamanujanSelberg.Pl K → ℂ[X]) (c : ℝ), (∀ v, P (C.Zeta.pl K v) = π.euler (π.pl v)) ∧ ∀ s : ℂ, c < s.re →
      HasProd (fun w : ↥(C.Zeta.pl K '' S)ᶜ => ((P w).eval (((LocalCorrespondence.lf w.1).q : ℂ) ^ (-s)))⁻¹) (F s) := by
  obtain rfl := C.Zeta.TateFactors.field_eq h
  exact ⟨π.euler, b.2.imp fun c h => ⟨fun _ => rfl, fun s hs => (h s hs).elim fun L k => by
    rw [k.2, Set.image_empty, finprod_mem_empty, mul_one]; exact k.1⟩⟩

theorem bracket_prod {I : Type} [Fintype I] {ρ : I → Form} (le : π₁.G ≤ π.G) (hρ : ∀ i, (ρ i).G = π.G) (hS : IsFinitePlaceSet π.G S)
    {t : QPlace → Finset QPlace} (ht : ∀ v, Set.BijOn π₁.pl (t v) (π₁.pl '' {w | π.pl w = π.pl v}))
    (eu : ∀ v, ∏ i, (ρ i).euler ((ρ i).pl v) = ∏ w ∈ t v, (π₁.euler (π₁.pl w)).comp (X ^ (resDeg π₁.G w / resDeg π.G w)))
    {A} {F : I → ℂ → ℂ} (a : π₁.IsBracket S ∅ A) (b : ∀ i, (ρ i).IsBracket S ∅ (F i)) : π₁.bracket S ∅ = ∏ i, F i := by
  have sub : π.K ≤ π₁.K := InfiniteGalois.fixedField_fixingSubgroup π₁.K ▸ (IntermediateField.le_iff_le _ _).2 le
  choose P x hP hx using fun i => hasProd_euler (K := π.K) (b i) (hρ i)
  obtain ⟨y, hy⟩ := a.2
  obtain ⟨z, hz⟩ := Finite.exists_le x
  refine bracket_eq ⟨Differentiable.finset_prod fun i _ => (b i).1, max y z, fun s hs => ?_⟩
  obtain ⟨L, hL, -⟩ := hy s (max_lt_iff.1 hs).1
  refine ⟨L, hL, ?_⟩
  rw [Set.image_empty, finprod_mem_empty, mul_one, Finset.prod_apply]
  rw [show π₁.pl '' S = _ from image_place_eq_preimage_placeBelow sub hS.stable] at hL
  let f (w) := ((π₁.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)))⁻¹
  refine (hasProd_prod fun i _ => hx i s ((hz i).trans_lt (max_lt_iff.1 hs).2)).unique (hasProd_push (d := dn π.K π₁.K) (f := f)
    (g := fun w => ∏ i, ((P i w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)))⁻¹) (place_surjective₅.forall.2 fun v => ?_) hL)
  have fib : π₁.pl '' {w | π.pl w = π.pl v} = {w | dn π.K π₁.K w = C.Zeta.pl π.K v} :=
    Set.Subset.antisymm (Set.image_subset_iff.2 fun w h => (placeBelow_place sub w).trans h) (place_surjective₅.forall.2 fun w h => ⟨w, (placeBelow_place sub w).symm.trans h, rfl⟩)
  have := hasProd_finite ((t v).finite_toSet.image π₁.pl) f
  rw [finprod_mem_image (ht v).injOn, finprod_mem_coe_finset, (ht v).image_eq, fib] at this
  refine (congrArg (HasProd _ ·) ?_).mp this
  simp only [f, Finset.prod_inv_distrib, hP]
  rw [← eval_prod, eu, eval_prod, inv_inj]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [show C.Zeta.pl π.K v = π.pl w from place_eq_iff_exists_smul₃.2 (of_above le ((ht v).1 hw)), eval_comp, eval_pow, eval_X, ← Complex.cpow_nat_mul,
    Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow, residueCard_place_eq_char_pow_resDeg, residueCard_place_eq_char_pow_resDeg, ← pow_mul, Nat.mul_div_cancel' (resDeg_dvd le w)]

end ArtinSoluble.Z.PartialLFunctionIdentity
