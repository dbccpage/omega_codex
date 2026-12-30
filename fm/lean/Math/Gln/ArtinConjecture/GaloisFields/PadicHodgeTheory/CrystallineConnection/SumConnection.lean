import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.BlockDiagonal
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3approx
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem reg_comp_sm (a : Alg) {H : Subgroup G} (hH : Good p H) (w : Rep m (Ol p)) (hw : IsRep H w)
    {ρ₀ : Rep n (Ol p)} :
    (∀ f : Rep (n + m) (Ol p) → Ql p, Reg H (red (sm ρ₀ w)) f → Reg H (red ρ₀) fun σ => f (sm σ w)) ∧
    ∀ f : Rep (m + n) (Ol p) → Ql p, Reg H (red (sm w ρ₀)) f → Reg H (red ρ₀) fun σ => f (sm w σ) := by
  obtain ⟨E, fd, e⟩ := a.defFld p m H w hH hw
  obtain ⟨wE, w1, w2, w3⟩ := a.lift_self fd hw e
  have k : ∀ {A B : Type} [CommRing A] [CommRing B] (j : OE E →+* A) (π : A →+* B)
      (t : Ol p →+* B), π.comp j = t.comp (coefficientRingInclusion₂ E) → ∀ g ∈ H,
      push π (push j wE) g = Matrix.GeneralLinearGroup.map t (w g) :=
    fun j π t e g hg => by rw [← w1 g hg, push, push, push, map_map', map_map', e]
  have cw := fun {A : Type} [CommRing A] (j : OE E →+* A) (𝔞 : Ideal A)
    (h : ∀ o : OE E, ‖(o : Ql p)‖ < 1 → j o ∈ 𝔞) =>
      Cont.push j (fun o ho => h o ((a.self_mem fd o).1 ho)) w3
  refine ⟨fun f hf => a.op hH (fun σ => sm σ w) fd (fun A _ j 𝔞 ρ h c lam => ⟨sm ρ (push j wE),
    isHom_blockSum h (IsHom.isHom_push₂ j w2), continuous_blockSum c (cw j 𝔞 lam), fun π e q g hg => ?_, fun x σ e q g hg => ?_⟩) hf,
    fun f hf => a.op hH (fun σ => sm w σ) fd (fun A _ j 𝔞 ρ h c lam => ⟨sm (push j wE) ρ,
    isHom_blockSum (IsHom.isHom_push₂ j w2) h, continuous_blockSum (cw j 𝔞 lam) c, fun π e q g hg => ?_, fun x σ e q g hg => ?_⟩) hf⟩
  · rw [push_blockSum, reduction_blockSum]; exact congrArg₂ bd (q g hg) (k j π _ e g hg)
  · rw [push_blockSum, generic_blockSum]; exact congrArg₂ bd (q g hg) (k j x _ (e.trans sub_comp) g hg)
  · rw [push_blockSum, reduction_blockSum]; exact congrArg₂ bd (k j π _ e g hg) (q g hg)
  · rw [push_blockSum, generic_blockSum]; exact congrArg₂ bd (k j x _ (e.trans sub_comp) g hg) (q g hg)

theorem connects_blockSum (a : Alg) {H : Subgroup G} (hH : Good p H) {S : Rep n (Ol p) → Prop}
    {S₂ : Rep m (Ol p) → Prop} {S' : Rep (n + m) (Ol p) → Prop} {ρ₁ ρ₂ : Rep n (Ol p)}
    {w₁ w₂ : Rep m (Ol p)} (c : Conn H S ρ₁ ρ₂) (d : Conn H S₂ w₁ w₂)
    (hm : ∀ σ w, IsRep H σ → IsRep H w → S σ → S₂ w → S' (sm σ w)) :
    Conn H S' (sm ρ₁ w₁) (sm ρ₂ w₂) := by
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c
  obtain ⟨Y, y1, y2, y3, y4, y5⟩ := d
  have rd : ∀ σ ∈ Z, ∀ w ∈ Y, ∀ g ∈ H, red (sm σ w) g = red (sm ρ₁ w₁) g :=
    fun σ x w y g hg => by
      rw [reduction_blockSum, reduction_blockSum]; exact congrArg₂ bd ((z1 x).2 g hg) ((y1 y).2 g hg)
  refine ⟨{t | ∃ σ ∈ Z, ∃ w ∈ Y, t = sm σ w}, ?_, ?_, fun f g hf hg e => ?_,
    ⟨_, z4, _, y4, rfl⟩, ⟨_, z5, _, y5, rfl⟩⟩
  · rintro _ ⟨σ, x, w, y, rfl⟩; exact ⟨isRep_blockSum (z1 x).1 (y1 y).1, rd σ x w y⟩
  · rintro _ ⟨σ, x, w, y, rfl⟩; exact hm σ w (z1 x).1 (y1 y).1 (z2 σ x) (y2 w y)
  · have L := fun f (hf : Reg H (red (sm ρ₁ w₁)) f) w (y : w ∈ Y) =>
      (reg_comp_sm a hH w (y1 y).1).1 f (hf.congr fun g hg => (rd _ z4 w y g hg).symm)
    have R := fun f (hf : Reg H (red (sm ρ₁ w₁)) f) σ (x : σ ∈ Z) =>
      (reg_comp_sm (ρ₀ := w₁) a hH σ (z1 x).1).2 f
        (hf.congr fun g hg => (rd σ x _ y4 g hg).symm)
    by_contra t
    push Not at t
    obtain ⟨⟨_, ⟨σ, x, w, y, rfl⟩, p⟩, _, ⟨σ', x', w', y', rfl⟩, q⟩ := t
    have : ∃ v ∈ Y, f (sm σ v) * g (sm σ' v) ≠ 0 := by
      by_contra t
      push Not at t
      exact (y3 _ _ (R f hf σ x) (R g hg σ' x') t).elim (fun z => p (z w y)) fun z => q (z w' y')
    obtain ⟨v, v1, v2⟩ := this
    exact (z3 _ _ (L f hf v v1) (L g hg v v1) fun τ t => e _ ⟨τ, t, v, v1, rfl⟩).elim
      (fun z => left_ne_zero_of_mul v2 (z σ x)) fun z => right_ne_zero_of_mul v2 (z σ' x')

end ArtinGaloisProofs.B3approx
