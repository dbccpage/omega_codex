import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.ProjectorCondition
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound
open ArtinGaloisProofs.AdjointCocycleLevel (adjointAction_eq_self_of_trivial adjointAction_mul₂ ghom_mul_right_of_eq_one twistedHom_apply_one gal_mem adjoinField_le_compositumField generator_mem_adjoinField cyclotomicMod_eq_one sqrt_fix)

variable {p : ℕ} [Fact p.Prime]

def xb (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E) :
    S.B.R ⧸ Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)} →+* IntegersModPrimePow₃ S.E (2 * S.ν + 1) :=
  Ideal.quotientMap _ (x₀ : S.B.R →+* OE S.E) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    simp only [RingHom.coe_coe, map_pow, map_natCast]
    exact Ideal.mem_span_singleton_self _)

theorem xb_quotient_mk (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E) (a : S.B.R) :
    xb S x₀ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (x₀ a) := Ideal.quotientMap_mk

theorem xb_surjective (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E) : Function.Surjective (xb S x₀) := by
  intro y
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ (algebraMap (OE S.E) S.B.R o), by rw [xb_quotient_mk, AlgHom.commutes]; rfl⟩

theorem map_point_base_eq_push (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E) (r₀ : Rep p (OE S.E))
    (hat : AtPt (Gal S.F) _ S.r' (x₀ : S.B.R →+* OE S.E) r₀) {g : G} (hg : g ∈ Gal S.F) :
    Matrix.GeneralLinearGroup.map (xb S x₀) (S.rb g) = push (Ideal.Quotient.mk _) r₀ g := by
  ext i j
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((S.r' g).val i j)
  have e := hat g hg i j a ha
  show xb S x₀ ((S.rb g).val i j) = Ideal.Quotient.mk _ ((r₀ g).val i j)
  simp only [NewtonLiftingData.rb, push, ArtinGaloisProofs.LiftingIterationStep.generalLinearGroup_map_val, Matrix.map_apply]
  rw [← ha, Ideal.Quotient.factor_mk, xb_quotient_mk, ← e]
  rfl

theorem step (PF : ProjFacts) (L71 : LemmaB7_1) (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E)
    (r₀ : Rep p (OE S.E)) (hl0 : IsLift S.δ S.s S.F r₀)
    (hat : AtPt (Gal S.F) _ S.r' (x₀ : S.B.R →+* OE S.E) r₀) {ι : Type} (φ : ι → G) (hfull : S.Full φ)
    {m : ℕ} (hm : 2 * S.ν + 1 ≤ m) (z : G → TorsionMatrixDual S.E m)
    (hz1 : Z1d p m (Gal S.F) (fun g => am S.E S.δ r₀ m g) z) (hzs : IsLocallyConstantOnSubgroup (Gal S.F) z)
    (hzi : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ u ∈ Ine P ⊓ Gal S.F, z u = 0)
    (hzk : ∀ g x, p ^ (2 * S.ν + 1) • z g x = 0)
    (hzφ : ∀ i e, IsProj (push (Ideal.Quotient.mk _) r₀ (φ i)) e → ∀ x : IntegersModPrimePow₃ S.E m, z (φ i) (x • e) = 0) :
    ∃ F : TorsionMatrixDual S.E m, (∀ x, p ^ (2 * S.ν + 1) • F x = 0) ∧
      ∀ g ∈ Gal S.F, ∀ x, ((p ^ S.ν : ℕ) : ZMod (p ^ m)) * z g x =
        epm p m g * F (am S.E S.δ r₀ m g⁻¹ x) - F x := by
  have hM' : Mod p (2 * S.ν + 1) S.ν S.δ S.s S.F S.W S.rb := S.mod
  have hk1 : 1 ≤ 2 * S.ν + 1 := by omega
  let y := down S.E hm z
  have hy1 := dualCocycle_down S.E S.δ r₀ hm z hzk (Gal S.F) hz1
  have hys : IsLocallyConstantOnSubgroup (Gal S.F) y := by
    obtain ⟨N, hN, hf⟩ := hzs
    exact ⟨N, hN, down_fac S.E hm z hzk _ N hf⟩
  have hyi : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ u ∈ Ine P ⊓ Gal S.F, y u = 0 :=
    fun P hP hp u hu => down_zero S.E hm z hzk u (hzi P hP hp u hu)
  have hk'F : Gal (compositumField S.δ S.s S.F) ≤ Gal S.F := ArtinGaloisProofs.AdjointCocycleLevel.gal_anti le_sup_left
  have hkF : Gal (kF S.δ S.F) ≤ Gal S.F := ArtinGaloisProofs.AdjointCocycleLevel.gal_anti le_sup_left
  have hr := hM'.lift.hom
  have hgk : ∀ g, Refl p S.s S.F S.W g → g ∈ Gal (kF S.δ S.F) := fun g hg =>
    ArtinGaloisProofs.AdjointCocycleLevel.gal_anti (hM'.w.k.trans le_sup_left) hg.2.1
  have shift : ∀ g u, Refl p S.s S.F S.W g → InTrivialisingFieldGroup p (2 * S.ν + 1) S.δ S.s S.F S.rb u →
      (g * u) ∈ Gal (kF S.δ S.F) ∧ (g * u) S.s ≠ S.s ∧ S.rb (g * u) = S.rb g := by
    intro g u hg hu
    have hus : u S.s = S.s := gal_mem hu.1 ((le_sup_right : IntermediateField.adjoin ℚ {S.δ, S.s} ≤ compositumField S.δ S.s S.F)
      (IntermediateField.subset_adjoin ℚ _ (by simp)))
    refine ⟨mul_mem (hgk g hg) (ArtinGaloisProofs.AdjointCocycleLevel.gal_anti (adjoinField_le_compositumField S.δ S.s S.F) hu.1), ?_,
      ghom_mul_right_of_eq_one hr hg.1 (hk'F hu.1) hu.2.2⟩
    show g (u S.s) ≠ S.s
    rw [hus]
    exact hg.2.2
  have hφ : ∀ i, φ i ∈ Gal (kF S.δ S.F) ∧ φ i S.s ≠ S.s := fun i => by
    obtain ⟨g, hg, hu⟩ := hfull.1 i
    obtain ⟨a, b, _⟩ := shift g _ hg hu.1
    rw [mul_inv_cancel_left] at a b
    exact ⟨a, b⟩
  have hyφ : ∀ i e, IsProj (push (Ideal.Quotient.mk (Ideal.span {(p : OE S.E) ^ (2 * S.ν + 1)})) r₀ (φ i)) e →
      ∀ x : IntegersModPrimePow₃ S.E (2 * S.ν + 1), y (φ i) (x • e) = 0 := fun i =>
    down_phi PF S.E S.fd r₀ hM'.p7 hM'.ok hl0 hk1 hm z hzk (hφ i).1 (hφ i).2 (hzφ i)
  letI : Module (S.B.R ⧸ Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)}) (IntegersModPrimePow₃ S.E (2 * S.ν + 1)) :=
    Module.compHom _ (xb S x₀)
  haveI : Finite (IntegersModPrimePow₃ S.E (2 * S.ν + 1)) := ArtinGaloisProofs.LiftingIterationStep.finite_integers_quotient_prime_pow S _
  have hsm : ∀ (c : S.B.R ⧸ Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)}) (v : IntegersModPrimePow₃ S.E (2 * S.ν + 1)),
      c • v = xb S x₀ c * v := fun _ _ => rfl
  have hact : ∀ g ∈ Gal S.F, ∀ x : TorsionMatrixModule S.E (2 * S.ν + 1), adM S.δ S.rb g x = am S.E S.δ r₀ _ g x := by
    intro g hg x
    ext i j
    have e1 : ∀ a, xb S x₀ ((S.rb g).val i a) = (push (Ideal.Quotient.mk _) r₀ g).val i a := fun a => by
      rw [← map_point_base_eq_push S x₀ r₀ hat hg]; rfl
    have e2 : ∀ b, xb S x₀ (((S.rb g)⁻¹).val b j) = ((push (Ideal.Quotient.mk _) r₀ g)⁻¹).val b j := fun b => by
      rw [← map_point_base_eq_push S x₀ r₀ hat hg, ArtinGaloisProofs.LiftingIterationStep.generalLinearGroup_map_inv_val]; rfl
    simp only [am, adA, AddMonoidHom.mk'_apply, adM, hsm, map_mul, e1, e2, smul_eq_mul]
  have hy1' : Z1d p (2 * S.ν + 1) (Gal S.F) (adM S.δ S.rb) y := fun g hg h hh x => by
    show y (g * h) x = y g x + epm p _ g * y h (adM S.δ S.rb g⁻¹ x)
    rw [hact g⁻¹ (inv_mem hg)]
    exact hy1 g hg h hh x
  have hsm1 : IsLocallyConstantOnSubgroup (Gal S.F) y := hys
  have hrefl : ∀ g, Refl p S.s S.F S.W g → ∀ e, IsProj (S.rb g) e →
      ∀ x : IntegersModPrimePow₃ S.E (2 * S.ν + 1), y g (tn e x) = 0 := by
    have y1 : ∀ x, y 1 x = 0 := by
      intro x
      have := hy1' 1 (Gal S.F).one_mem 1 (Gal S.F).one_mem x
      simp only [mul_one, inv_one, cyclotomicMod_eq_one _ (Subgroup.one_mem _), one_mul] at this
      rw [adjointAction_eq_self_of_trivial (twistedHom_apply_one hr) rfl x] at this
      simpa using this
    obtain ⟨N₀, hN₀, hyN⟩ := hys
    have yN : ∀ u ∈ Gal S.F ⊓ Gal N₀, ∀ x, y u x = 0 := by
      intro u hu x
      have := hyN 1 (Gal S.F).one_mem u hu
      rw [one_mul] at this
      rw [this, y1]
    intro g hg e' he' x
    obtain ⟨i, hi⟩ := hfull.2 g hg
    obtain ⟨-, -, hρ⟩ := shift g _ hg hi.1
    rw [mul_inv_cancel_left] at hρ
    have hu0 : ∀ z', y (g⁻¹ * φ i) z' = 0 := fun z' => by
      refine hi.2 (fun a => y a z') (fun a b ha hb => ?_) ⟨N₀, hN₀, fun a ha ha1 => yN a ⟨hk'F ha1.1, ha⟩ z'⟩
        fun P hP hPp a ha ha1 => by
          change y a z' = 0
          rw [hyi P hP hPp a ⟨ha, hk'F ha1.1⟩]
          rfl
      have haF := hk'F ha.1
      have had : a S.δ = S.δ := gal_mem ha.1 (adjoinField_le_compositumField S.δ S.s S.F (generator_mem_adjoinField S.δ S.F))
      have hax : adM S.δ S.rb a⁻¹ z' = z' := by
        have h2 := adjointAction_mul₂ hr (sqrt_fix hM'.ok) (inv_mem haF) haF z'
        rw [inv_mul_cancel, adjointAction_eq_self_of_trivial (twistedHom_apply_one hr) rfl] at h2
        rw [show adM S.δ S.rb a z' = z' from adjointAction_eq_self_of_trivial ha.2.2 had z'] at h2
        exact h2.symm
      have h3 := hy1' a haF b (hk'F hb.1) z'
      have he1 : epm p (2 * S.ν + 1) a = 1 := cyclotomicMod_eq_one (2 * S.ν + 1) ha.2.1
      rw [he1, one_mul] at h3
      change y (a * b) z' = y a z' + y b z'
      rw [h3, hax]
    have h := hy1' g hg.1 _ (hk'F hi.1.1) (tn e' x)
    rw [mul_inv_cancel_left, hu0, mul_zero, add_zero] at h
    rw [← h]
    have hφF : φ i ∈ Gal S.F := hkF (hφ i).1
    have hp : IsProj (push (Ideal.Quotient.mk _) r₀ (φ i)) (e'.map (xb S x₀)) := by
      have := ArtinGaloisProofs.LiftingIterationStep.isProj_map (xb S x₀) (xb_surjective S x₀) (hρ ▸ he')
      rwa [map_point_base_eq_push S x₀ r₀ hat hφF] at this
    have ht : tn e' x = x • e'.map (xb S x₀) := by
      ext a b
      show xb S x₀ (e' a b) * x = x * xb S x₀ (e' a b)
      exact mul_comm _ _
    rw [ht]
    exact hyφ i _ hp x
  have hb := L71 p (2 * S.ν + 1) S.ν S.δ S.s S.F S.W _ S.rb (IntegersModPrimePow₃ S.E (2 * S.ν + 1)) y hM' hy1' hsm1 hrefl
  have hb' : B1d p (2 * S.ν + 1) (p ^ S.ν) (Gal S.F) (fun g => am S.E S.δ r₀ _ g) y := by
    obtain ⟨f, hf⟩ := hb
    refine ⟨f, fun g hg x => ?_⟩
    have := hf g hg x
    rw [hact g⁻¹ (inv_mem hg)] at this
    exact this
  exact exists_torsion_dualCoboundary_eq_pow_mul S.E S.δ r₀ hm z hzk S.ν (Gal S.F) hb'

end ArtinGaloisProofs.DualModuleBound
