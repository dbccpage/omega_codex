import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.GlobalTwist
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section misc
variable {n : ℕ} {A : Type} [CommRing A]

theorem adjointAction_one₂ {M : Type} [AddCommGroup M] [Module A M] (δ : Qb) {ρ : Rep n A} (h : ρ 1 = 1)
    (x : Matrix (Fin n) (Fin n) M) : adM δ ρ 1 x = x := by
  ext i j
  simp [adM, h, Matrix.one_apply]

theorem z1_one {M : Type} [AddCommGroup M] [Module A M] (δ : Qb) {ρ : Rep n A} (h : ρ 1 = 1)
    {H : Subgroup G} {z : G → Matrix (Fin n) (Fin n) M} (hz : Z1 H (adM δ ρ) z) : z 1 = 0 := by
  have := hz 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, adjointAction_one₂ δ h] at this
  exact (add_eq_left.1 this.symm)

theorem cocycle_eq_zero_on_inertia {M : Type} [AddCommGroup M] [Module A M] (δ : Qb) {ρ : Rep n A} (h : ρ 1 = 1)
    {F : Fld} {S : Ideal Zb → Prop} {z : G → Matrix (Fin n) (Fin n) M} (hz : Z1 (Gal F) (adM δ ρ) z)
    (hC : C1S F S z) {P : Ideal Zb} (hP : P.IsMaximal) (hS : ¬ S P) :
    ∀ g ∈ Ine P ⊓ Gal F, z g = 0 := by
  intro g hg
  obtain ⟨N, hN, hf⟩ := hC
  have h1 := hf 1 (one_mem _) g ⟨hg.2, hN.2.2 P hP hS hg⟩
  rw [one_mul] at h1
  rw [h1, z1_one δ h hz]

theorem isHom_conj₂ {B : Type} [Monoid B] {H : Subgroup G} {f : G → Bˣ} (h : IsHom H f) {u w : G}
    (hu : u ∈ H) (hw : w ∈ H) : f (u⁻¹ * w * u) = (f u)⁻¹ * f w * f u := by
  have h1 : f 1 = 1 := by
    have := h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have h2 : f u⁻¹ = (f u)⁻¹ := by
    have := h u⁻¹ (inv_mem hu) u hu
    rw [inv_mul_cancel, h1] at this
    exact (eq_inv_of_mul_eq_one_left this.symm)
  rw [h _ (mul_mem (inv_mem hu) hw) u hu, h _ (inv_mem hu) w hw, h2]

end misc

section proj
variable {p : ℕ} [Fact p.Prime]

theorem proj_cong (hPF : ProjFacts) {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (hf : Function.Surjective f) {δ s : Qb} {F : Fld} (h7 : 7 ≤ p) (hok : Ok δ s F) (hcpl : IsCompleteNoetherianLocal₅ p A')
    {r : Rep p A'} (hr : IsLift δ s F r) {g : G} (hg : g ∈ Gal (kF δ F)) (hgs : g s ≠ s)
    {X Y : GL (Fin p) A} (hX : Matrix.GeneralLinearGroup.map f X = r g)
    (hY : Matrix.GeneralLinearGroup.map f Y = r g) {e e' : Matrix (Fin p) (Fin p) A}
    (he : IsProj X e) (he' : IsProj Y e') : e.map f = e'.map f := by
  obtain ⟨e0, -, -, huniq⟩ := (hPF p δ s F A' r h7 hok hcpl hr).1 g hg hgs
  have h1 := isProj_map f hf he
  have h2 := isProj_map f hf he'
  rw [hX] at h1; rw [hY] at h2
  rw [huniq _ h1, huniq _ h2]

variable (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem ker_mem {j l : ℕ} (h : j ≤ l) {a b : S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l}
    (hab : Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 h) a = Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 h) b) :
    a - b ∈ (FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 l)) := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at hab
  rw [← map_sub]
  exact Ideal.mem_map_of_mem _ hab

theorem dm1_mul {j : ℕ} {d : S.B.R} (hd : d - 1 ∈ pa p S.m S.𝔞) {y : S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m)}
    (hy : y ∈ (FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)))) :
    (Ideal.Quotient.mk _ d - 1) * y = 0 := by
  obtain ⟨c, hc, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
  rw [← map_one (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))), ← map_sub, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.1 hc
  rw [mul_add]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hb)) (Ideal.mem_sup_right ?_)
  have := mul_mem_powMulIdeal S.𝔞 S.m j _ _ hd ht
  rwa [add_comm] at this

end proj
end ArtinGaloisProofs.LiftingIterationStep
