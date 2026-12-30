import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.TwistRelation
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section std
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem std_at (h𝔟 : 𝔟 ≠ ⊤) (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟))
    (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {j : ℕ} (hj : S.m ≤ j) (hDC : LiftsDifferByCocycle)
    {H : Subgroup G} (hH : H ≤ Gal S.F) (hHδ : ∀ h ∈ H, h S.δ = S.δ)
    (ρ'' σv1 : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m))) (hσ : LocHom S.δ H σv1)
    (hσC : ∀ h ∈ H, push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hj.trans (Nat.le_add_right j S.m)))) σv1 h =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb h)
    (x : Matrix (Fin p) (Fin p) (GradedQuotientModule S 𝔟))
    (hx : ∀ h ∈ H, (ρ'' h).val = op ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))))
      (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) (adM S.δ S.rb h x - x)) * (σv1 h).val) :
    ∃ X : GL (Fin p) (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m)), ∀ h ∈ H, ρ'' h = X * σv1 h * X⁻¹ := by
  have hm1 : 1 ≤ S.m := by unfold NewtonLiftingData.m; omega
  obtain ⟨X, hX⟩ := ((hDC p S.δ S.s S.F _ _ S.mod.p7 S.mod.ok (isComplete_baseRing_quotient_level S 𝔟 h𝔟 (by omega))
    (finite_transitionKernel S 𝔟 hfin hfree j) (Jk_mul_Jk_eq_bot S 𝔟 (by omega)) H hH σv1 hσ).2.2) ρ''
    (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) x) (fun h hh => by
      rw [hx h hh, map_sub]
      congr 3
      exact (adjointAction_map_gradedModuleAddEquiv S 𝔟 hfree S.δ σv1 S.rb h (hσC h hh) x).symm)
  refine ⟨X, fun h hh => ?_⟩
  rw [hX h hh, chi_one (hHδ h hh), th_one]

theorem isHom_push {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {H : Subgroup G}
    {r : Rep n A} (h : IsHom H r) : IsHom H (push f r) := fun a ha b hb => by
  simp only [push, h a ha b hb, map_mul]

theorem std_transport {l : ℕ} (ρ'' : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l)) (hρ : IsTwistedGroupHom (chi S.δ) (Gal S.F) ρ'')
    {P₀ : Ideal Zb} (hP₀ : P₀ ∈ S.V) {g' : G} (hg' : g' ∈ Gal (kF S.δ S.F₀))
    (X' : GL (Fin p) (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l))
    (hX' : ∀ h ∈ loc S.F (g' • P₀), ρ'' h = X' * push (Ideal.Quotient.mk _) (S.ρl P₀) (g'⁻¹ * h * g') * X'⁻¹)
    {g : G} (hg : g ∈ Gal (kF S.δ S.F₀)) (hs : Same S.F (g' • P₀) (g • P₀)) :
    ∃ X : GL (Fin p) (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l), ∀ y ∈ loc (kF S.δ S.F) (g • P₀),
      ρ'' y = X * push (Ideal.Quotient.mk _) (S.ρl P₀) (g⁻¹ * y * g) * X⁻¹ := by
  obtain ⟨d, -, hd⟩ := S.mod.ok.im
  obtain ⟨c, hc, hcP⟩ := hs
  have hgF : g ∈ Gal S.F₀ := gal_anti le_sup_left hg
  have hg'F : g' ∈ Gal S.F₀ := gal_anti le_sup_left hg'
  have hcF : c ∈ Gal S.F₀ := gal_anti S.le hc
  let u := g⁻¹ * c * g'
  have hu1 : u ∈ Dec P₀ := by
    show u ∈ MulAction.stabilizer G P₀
    rw [MulAction.mem_stabilizer_iff]
    simp only [u, mul_smul]
    rw [← hcP, inv_smul_smul]
  have hu2 : u ∈ Gal S.F₀ := (Gal _).mul_mem ((Gal _).mul_mem ((Gal _).inv_mem hgF) hcF) hg'F
  have huδ : u S.δ = S.δ := spl_fix S hP₀ ⟨hu1, hu2⟩
  have huk : u ∈ loc (kF S.δ S.F₀) P₀ := ⟨hu1, mem_gal_adjoinField_iff.2 ⟨hu2, huδ⟩⟩
  have hcδ : c S.δ = S.δ := by
    have e : c = g * u * g'⁻¹ := by simp only [u]; group
    rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, inv_fix (mem_gal_adjoinField_iff.1 hg').2, huδ, (mem_gal_adjoinField_iff.1 hg).2]
  have hρl : IsHom (loc (kF S.δ S.F₀) P₀) (push (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 l)) (S.ρl P₀)) :=
    isHom_push _ (S.loc P₀ hP₀).1
  refine ⟨ρ'' c * X' * (push (Ideal.Quotient.mk _) (S.ρl P₀) u)⁻¹, fun y hy => ?_⟩
  have hyF : y ∈ Gal S.F := (mem_gal_adjoinField_iff.1 hy.2).1
  have hx : c⁻¹ * y * c ∈ loc S.F (g' • P₀) := by
    refine ⟨?_, (Gal _).mul_mem ((Gal _).mul_mem ((Gal _).inv_mem hc) hyF) hc⟩
    have := hy.1
    rw [hcP] at this
    exact mem_dec_smul.1 this
  have hxδ : (c⁻¹ * y * c) S.δ = S.δ := conj_fix' hd (mem_gal_adjoinField_iff.1 hy.2).2
  have hw : g⁻¹ * y * g ∈ loc (kF S.δ S.F₀) P₀ := by
    refine ⟨mem_dec_smul.1 hy.1, ?_⟩
    exact (Gal _).mul_mem ((Gal _).mul_mem ((Gal _).inv_mem hg) (gal_anti (adjoinField_mono S.le) hy.2)) hg
  have e1 : y = c * (c⁻¹ * y * c) * c⁻¹ := by group
  have e2 : g'⁻¹ * (c⁻¹ * y * c) * g' = u⁻¹ * (g⁻¹ * y * g) * u := by simp only [u]; group
  rw [e1, twistedHom_conj hρ hc (hx.2) hxδ, chi_one hcδ, th_one, hX' _ hx, e2, isHom_conj₂ hρl huk hw]
  have e3 : c⁻¹ * (c * (c⁻¹ * y * c) * c⁻¹) * c = c⁻¹ * y * c := by group
  group

end std
end ArtinGaloisProofs.LiftingIterationStep
