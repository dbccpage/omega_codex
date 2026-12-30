import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeterminantAtPoint.CharacterPower
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFieldsProofs.DeterminantAtPoint
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem main {C : Const p} {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) {I : Type} {E : PField p} {B : Dom E}
    {w : B.R} {ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B.R} {z : I → Fin C.N → B.R} (hl : ∀ u, IsLift (ρ u))
    (δ : I → Fin C.N → 𝒦.fixingSubgroup →* B.R) (hδ : ∀ u i, IsEpsUnr C i (z u i) (δ u i))
    {X : 𝒦.fixingSubgroup → B.R} (hX : IsPow C w X) (b : B.Pt) (hc : CrysPt w ρ z b) (u : I) (s : 𝒦.fixingSubgroup) :
    b.f (ρ u s).det = b.f (X s * ∏ i, δ u i s) := by
  have hR : C.B.j C.B.root ∈ 𝒦 := h𝒦.1 (IntermediateField.mem_adjoin_simple_self _ _)
  have := hasQuad C hR
  obtain ⟨w', hw, hd, hu⟩ := exists_det 𝒦 hl b hc
  obtain ⟨χ, hv, hχ⟩ := hu u
  choose θ hθv hθ using fun i => exists_delta 𝒦 i _ (δ u i) (hδ u i) b
  have hq := hχ.div (ArtinAllFields.SL.Loc.Base.IsCrysChar.prod Finset.univ hθ)
  have val : ∀ g, ((χ / ∏ i, θ i) g : PadicAlgCl p) = b.f (ρ u g).det / ∏ i, b.f (δ u i g) := fun g => by
    rw [show (χ / ∏ i, θ i) g = χ g / evalAt 𝒦 g (∏ i, θ i) from rfl, map_prod, Units.val_div_eq_div_val, Units.coe_prod, hv]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => hθv i g)
  have ne : ∀ g, ∏ i, b.f (δ u i g) ≠ 0 := fun g => Finset.prod_ne_zero_iff.2 fun i _ => hθv i g ▸ (θ i g).ne_zero
  have key : ∀ g : weil 𝒦, b.f (ρ u (weilToGalois g)).det = b.f (X (weilToGalois g) * ∏ i, δ u i (weilToGalois g)) := fun g => by
    obtain ⟨m, hm⟩ := (resDeg_spec 𝒦).2.2.2 g
    obtain ⟨e, he⟩ := even_deg g
    have p2 : 2 ∣ w' := dvd_trans (by
      obtain ⟨j, rfl⟩ := (Fact.out : p.Prime).odd_of_ne_two C.B.odd
      exact ⟨2 * j * j + 2 * j, Nat.sub_eq_of_eq_add (by ring)⟩) hd
    have f := formula 𝒦 (fun σ => Fix C σ) w' hq (fun γ σ h => by
      simp only [Pi.sub_apply, Finset.sum_apply, sub_sub_cancel_left, fix_iff hR h]
      split_ifs <;> simp) g m hm
    rw [val, div_eq_iff (ne _)] at f
    rw [f, map_mul, map_prod, pow_eq hX hR b hw hd g]
    congr 1
    have pne : ∏ i, (p : PadicAlgCl p) ^ (-(ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * C.h i) * b.f (z u i) ≠ 0 :=
      (ArtinAllFields.SL.Loc.Base.IsCrysChar.prod Finset.univ hθ).ne_zero
    rw [mul_div_cancel_left₀ _ pne, chi, mul_pow, ← zpow_mul, ← zpow_natCast ((p : PadicAlgCl p) ^ (-(deg g.1 / 2))), ← zpow_mul]
    congr 2
    obtain ⟨v, rfl⟩ := p2
    rw [show deg g.1 / 2 = e by omega, Nat.mul_div_cancel_left v two_pos]
    rw [show e + e = 2 * e by ring] at he
    push_cast
    linear_combination (-(v : ℤ)) * (hm.symm.trans he)
  have c1 : Continuous fun g : 𝒦.fixingSubgroup => b.f (ρ u g).det := by
    simp only [← hv]
    exact Units.continuous_val.comp χ.continuous_toFun
  have c2 : Continuous fun g : 𝒦.fixingSubgroup => b.f (X g * ∏ i, δ u i g) := by
    simp only [map_mul, map_prod]
    exact (continuous_pt hX.1 b).mul (continuous_finsetProd _ fun i _ => continuous_pt (hδ u i).1 b)
  exact congrFun (denseRange_weilToGalois.equalizer c1 c2 (funext key)) s

end ArtinAllFieldsProofs.DeterminantAtPoint
