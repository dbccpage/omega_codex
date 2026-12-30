import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.AdjointAction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.LevelField
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGalois.DeformationLinkStatements
open ArtinGaloisProofs.AdjointCocycleLevel

theorem n_b72_holds : N_b72 := by
  intro PF PT L71 p _ m ν δ s F W A _ ρ M _ _ _ ι _ Q hM hQ hfull
  obtain ⟨N, hN, hN1⟩ := level hM.ok hM.ringComplete hM.lift hM.fin hM.unr
  have hr := hM.lift.hom
  have hδ := sqrt_fix hM.ok
  have hF : FiniteDimensional ℚ F := hM.ok.tr.1
  obtain ⟨hproj, -, -⟩ := PF p δ s F A ρ hM.p7 hM.ok hM.ringComplete hM.lift
  have hk'F : Gal (compositumField δ s F) ≤ Gal F := gal_anti le_sup_left
  have hkF : Gal (kF δ F) ≤ Gal F := gal_anti le_sup_left
  have hcyc : ∀ g, Refl p s F W g → g ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m)) := fun g hg => hM.w.cyc m hg.2.1
  have hgk : ∀ g, Refl p s F W g → g ∈ Gal (kF δ F) := fun g hg =>
    gal_anti (hM.w.k.trans le_sup_left) hg.2.1
  have shift : ∀ g u, Refl p s F W g → InTrivialisingFieldGroup p m δ s F ρ u →
      (g * u) ∈ Gal (kF δ F) ∧ (g * u) s ≠ s ∧ ρ (g * u) = ρ g ∧ (g * u) ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m)) := by
    intro g u hg hu
    have hus : u s = s := gal_mem hu.1 ((le_sup_right : IntermediateField.adjoin ℚ {δ, s} ≤ compositumField δ s F)
      (IntermediateField.subset_adjoin ℚ _ (by simp)))
    refine ⟨mul_mem (hgk g hg) (gal_anti (adjoinField_le_compositumField δ s F) hu.1), ?_, ghom_mul_right_of_eq_one hr hg.1 (hk'F hu.1) hu.2.2,
      mul_mem (hcyc g hg) hu.2.1⟩
    show g (u s) ≠ s
    rw [hus]
    exact hg.2.2
  have hφ : ∀ i, Q.φ i ∈ Gal (kF δ F) ∧ Q.φ i s ≠ s ∧ Q.φ i ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m)) := fun i => by
    obtain ⟨g, hg, hu⟩ := hfull.1 i
    obtain ⟨a, b, _, c⟩ := shift g _ hg hu.1
    rw [mul_inv_cancel_left] at a b c
    exact ⟨a, b, c⟩
  have hQm : Q.Ok p m F := ⟨hQ.max, hQ.inj, hQ.frob, hQ.tame,
    fun i => norm_modEq m (hQ.max i).1 (hQ.max i).2 (hQ.frob i) (inv_mem (hφ i).2.2)⟩
  choose e he hpe huniq using fun i => hproj (Q.φ i) (hφ i).1 (hφ i).2.1
  let E : ι → AddSubgroup (Matrix (Fin p) (Fin p) M) := fun i => (tensorAddMonoidHom (e i)).range
  have a1 : ∀ x : Matrix (Fin p) (Fin p) M, act δ ρ 1 x = x := fun x =>
    adjointAction_eq_self_of_trivial (twistedHom_apply_one hr) rfl x
  have amul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x : Matrix (Fin p) (Fin p) M,
      act δ ρ (g * h) x = act δ ρ g (act δ ρ h x) := fun g hg h hh x => adjointAction_mul₂ hr hδ hg hh x
  have aN : ∀ u ∈ Gal N ⊓ Gal F, ∀ x : Matrix (Fin p) (Fin p) M, act δ ρ u x = x := fun u hu x =>
    adjointAction_eq_self_of_trivial (hN1 u hu.1).1 (hN1 u hu.1).2 x
  have aC : C1S F (fun P => (p : Zb) ∈ P)
      (act δ ρ : G → Matrix (Fin p) (Fin p) M →+ Matrix (Fin p) (Fin p) M) := by
    refine ⟨N, hN, fun g hg u hu => AddMonoidHom.ext fun x => ?_⟩
    rw [amul g hg u hu.1, aN u ⟨hu.2, hu.1⟩]
  have pm0 : ∀ x : Matrix (Fin p) (Fin p) M, p ^ m • x = 0 := by
    intro x
    have e : ((p ^ m : ℕ) : A) = 0 := by rw [Nat.cast_pow, hM.pm]
    ext i j
    rw [Matrix.smul_apply, ← Nat.cast_smul_eq_nsmul A, e, zero_smul, Matrix.zero_apply]
  have LevelThetaFixedPoints : ∀ i, ∀ x ∈ E i, ∀ g ∈ loc F (Q.P i), act δ ρ g x = x := by
    rintro i _ ⟨x, rfl⟩ g hg
    refine loc_fix hF (hQ.max i).1 (hQ.frob i) a1 amul N hN.1 aN (fun u hu x => ?_) ?_ g hg
    · have := hM.unr _ (hQ.max i).1 (hQ.max i).2 u hu
      exact adjointAction_eq_self_of_trivial this.1 this.2 x
    · exact adjointAction_tensor_of_commute (gal_mem (hφ i).1 (generator_mem_adjoinField δ F)) (hpe i).2.1 x
  have dual : ∀ y : G → Matrix (Fin p) (Fin p) M →+ ZMod (p ^ m),
      Z1d p m (Gal F) (fun g => act δ ρ g) y → C1S F (fun P => (p : Zb) ∈ P) y →
      (∀ i, ∀ x ∈ E i, y (Q.φ i) x = 0) → B1d p m (p ^ ν) (Gal F) (fun g => act δ ρ g) y := by
    intro y hy ⟨N₀, hN₀, hyN⟩ hyE
    refine L71 p m ν δ s F W A ρ M y hM hy ⟨N₀, hN₀.1, hyN⟩ ?_
    have y1 : ∀ x, y 1 x = 0 := by
      intro x
      have := hy 1 (Gal F).one_mem 1 (Gal F).one_mem x
      simp only [mul_one, inv_one, cyclotomicMod_eq_one m (Subgroup.one_mem _), one_mul] at this
      rw [a1] at this
      simpa using this
    have yN : ∀ u ∈ Gal F ⊓ Gal N₀, ∀ x, y u x = 0 := by
      intro u hu x
      have := hyN 1 (Gal F).one_mem u hu
      rw [one_mul] at this
      rw [this, y1]
    intro g hg e' he' x
    obtain ⟨i, hi⟩ := hfull.2 g hg
    obtain ⟨-, -, hρ, -⟩ := shift g _ hg hi.1
    rw [mul_inv_cancel_left] at hρ
    have hee : e' = e i := huniq i e' (by rw [hρ]; exact he')
    have hu0 : ∀ z, y (g⁻¹ * Q.φ i) z = 0 := fun z => by
      refine hi.2 (fun a => y a z) (fun a b ha hb => ?_) ⟨N₀, hN₀.1, fun a ha ha1 => yN a ⟨hk'F ha1.1, ha⟩ z⟩
        fun P hP hPp a ha ha1 => yN a ⟨hk'F ha1.1, hN₀.2.2 P hP hPp ⟨ha, hk'F ha1.1⟩⟩ z
      have haF := hk'F ha.1
      have had : a δ = δ := gal_mem ha.1 (adjoinField_le_compositumField δ s F (generator_mem_adjoinField δ F))
      have hax : act δ ρ a⁻¹ z = z := by
        have h2 := amul _ (inv_mem haF) _ haF z
        rw [inv_mul_cancel, a1] at h2
        rw [show act δ ρ a z = z from adjointAction_eq_self_of_trivial ha.2.2 had z] at h2
        exact h2.symm
      have h3 := hy a haF b (hk'F hb.1) z
      rw [cyclotomicMod_eq_one m ha.2.1, one_mul] at h3
      simp only at h3 ⊢
      rw [h3, hax]
    have h := hy g hg.1 _ (hk'F hi.1.1) (tn e' x)
    rw [mul_inv_cancel_left, hu0, mul_zero, add_zero] at h
    rw [← h, hee]
    exact hyE i _ ⟨x, rfl⟩
  obtain ⟨Pa, Pb⟩ := PT p m (p ^ ν) F (Matrix (Fin p) (Fin p) M) (act δ ρ) ι Q E
    (by have := hM.p7; omega) hF pm0 a1 amul aC hQm LevelThetaFixedPoints dual
  refine ⟨fun c hc hB => Pa c hc hB, fun V zp zq hV hzp hzq => ?_⟩
  obtain ⟨z, hz1, hz2, hz3, hz4⟩ := Pb V zp zq hV hzp hzq
  refine ⟨z, hz1, hz2, hz3, fun i e' he' => ?_⟩
  obtain ⟨x, hx⟩ := hz4 i
  exact ⟨x, by rw [huniq i e' he']; exact hx.symm⟩

end ArtinGalois.DeformationLinkStatements
