import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.Gluing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.GenericPoint
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Function

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} [X.Principal] {κ : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ]
  {F : Forms D κ} {w w₀ : Lifts D κ} {lam : ℤ_[p]ˣ}

theorem LagrangianSigns.exists_chars [CharP κ p] (h2 : (2 : κ) ≠ 0) {B : D.Layer} (a : B.IsAnticyclotomic₂) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra κ A) (π : A →ₐ[κ] κ) (η : Bool → B.Gal →* A), (∀ x, π x ≠ 0 → IsUnit x) ∧
      (∀ b g, π (η b g) = br κ B b g) ∧ (∀ b g, g * g = 1 → η b g = br A B b g) ∧ ∀ c : B.Gal → κ, (∀ b, ∑ g, c g • η b g = 0) → c = 0 := by
  obtain ⟨k, hk⟩ := B.exists_exponent
  let _ : CommGroup B.Gal := { mul_comm := a.abelian.mul_comm }
  obtain ⟨A, _, _, π, η, loc, hη, h1, sep⟩ := R.Red.exists_univ κ hk
  refine ⟨A, _, _, π, fun b => br A B b * (Units.coeHom A).comp η, loc, fun b g => by cases b <;> simp [h1], fun b g e => ?_, fun c hc => funext fun g => ?_⟩
  · simp [(R.Red.odd_pow (by rw [sq, ← map_mul, e, map_one]) D.p_odd.pow).symm.trans (hη g)]
  obtain ⟨θ, hθ⟩ := sep g
  have z : ∀ b, ∑ h, c h * (br κ B b h * if h ^ 2 = g ^ 2 then 1 else 0) = 0 := fun b => by
    have : ∀ h, (br A B b * (Units.coeHom A).comp η) h = br κ B b h • (η h).1 := by cases b <;> simp [Algebra.smul_def]
    simpa only [this, map_sum, map_smul, hθ, map_zero, smul_eq_mul] using congrArg θ (hc b)
  have s := congrArg₂ (fun x y : κ => (B.ωGal g : ℤ) * x + y) (z false) (z true)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib] at s
  rw [Fintype.sum_eq_single g fun h ne => ?_] at s
  · rcases Int.units_eq_one_or (B.ωGal g) with e | e <;> simpa [e, ← two_mul, h2] using s
  by_cases e : h ^ 2 = g ^ 2
  · have : B.ωGal h = -B.ωGal g := Int.units_ne_iff_eq_neg.1 fun w => ne (div_eq_one.1
      (R.Red.eq_one_of_sq (by rw [div_pow, e, div_self']) (by rw [map_div, w, div_self'])))
    simp [e, this, mul_comm]
  simp [e]

open LagrangianSigns in
theorem exists_relabel (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ))
    (h₀ : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → B.Sufficient (⊥ : D.Pt X) Q → IsTrue X B Q F w₀)
    (h : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → B.Splits Q → Solves B Q F lam w ∧
      ∀ t (A : Type) [CommRing A] (f : κ →+* A) η, HasBlock lam (F.blk B Q t) (space (w B Q t)) f η) :
    ∃ j : R.Relabel D, j.lam = lam ∧ ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → B.Sufficient (⊥ : D.Pt X) Q →
      ∀ t, ∃ e : ℤˣ, SignedPerm.vec (j.perm B Q) (j.signs B Q) (w B Q t) = e • w₀ B Q t := by
  have H : Hyp X F w w₀ lam := ⟨inj, h₀, fun a s => h a s.splits⟩
  have := H.charP
  have : Infinite κ := let ⟨γ, n⟩ := exists_ne (1 : D.Γ)
    .of_injective _ (inj.comp (Iwasawa.of_injective.comp (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree n))))
  choose δ hδ using H.all
  obtain ⟨j, hj⟩ : ∃ j : R.Relabel D, j = ⟨lam, δ false, fun i => if δ true i = δ false i then 1 else D.σK⟩ := ⟨_, rfl⟩
  refine ⟨j, hj ▸ rfl, fun {B Q} a s t => ?_⟩
  have σσ : B.toGal D.σK * B.toGal D.σK = 1 := by rw [← map_mul]; exact B.toGal_eq_one.2 (B.N_le D.σ_sq)
  have sq : ∀ i, B.toGal (j.shift i) * B.toGal (j.shift i) = 1 := fun i => by simp only [hj]; split_ifs <;> simp [σσ]
  have inv : ∀ i g, j.fibre B i g⁻¹ = (j.fibre B i g)⁻¹ := fun i g => by
    rw [j.fibre_apply, j.fibre_apply, mul_inv_rev, inv_eq_of_mul_eq_one_left (sq i), inv_pow, a.abelian.mul_comm]
  obtain ⟨x, -, n⟩ := (H.fine₀ a).ne s s subset_rfl t
  obtain ⟨x, x0, n⟩ := exists_slope _ x n
  refine vec_eq (x := x ∘ Prod.fst) ((H.fine a).vec s t) ((H.fine₀ a).vec s t) (fun ⟨_, _⟩ => by simp) ((H.fine a).iso s t) ((H.fine₀ a).iso s t) _ _ _
    (fun z => ⟨x0 _, rfl, rfl, rfl⟩) (fun z => ⟨Prod.ext rfl (inv ..), Prod.ext rfl (inv ..), rfl, rfl⟩) (fun v m => ?_) (H.phi_eq a s t x) (H.phi_eq a s t x ▸ n)
  obtain ⟨A, _, _, π, η, loc, red, val, sep⟩ := exists_chars H.two_ne a
  obtain ⟨_, bas⟩ := (H.fine₀ a).bas' s t n
  obtain ⟨u, hu, e⟩ := sl_surj ((H.fine₀ a).vec s t) n (sl (x ∘ Prod.fst) (j.equiv B Q κ v))
  have exp : expOf lam B = j.exp B := hj ▸ rfl
  refine bas.mem_of_blk (η · ^ expOf lam B) (fun c hc => ?_) hu e fun b => ?_
  · let f := (Equiv.inv _).trans (.ofBijective _ (j.bijective_pow B))
    refine f.symm.surjective.injective_comp_right (sep _ fun b => ?_)
    rw [← hc b, ← f.sum_comp]
    simp only [comp, f.symm_apply_apply, Algebra.smul_def, MonoidHom.pow_apply, ← map_pow, exp, Algebra.commutes]; rfl
  have key : ∀ i (f : B.Gal → κ), ∑ g, (η b ^ expOf lam B) g⁻¹ * algebraMap κ A (j.sgn i • f (j.fibre B i g)) =
      (δ b i : ℤ) * ∑ g, η b g⁻¹ * algebraMap κ A (f g) := fun i f => by
    have : (δ b i : ℤ) = (j.sgn i : ℤ) * η b (B.toGal (j.shift i)) := by
      rw [val _ _ (sq i)]; simp only [hj]
      split_ifs with e
      · cases b <;> simp [e]
      · cases b <;> simp [Int.units_ne_iff_eq_neg.1 e]
    rw [this, mul_assoc, ← sum_right, Finset.mul_sum]
    exact Fintype.sum_bijective _ (j.bijective_pow B) _ _ fun g => by
      rw [← inv_pow, map_pow]; simp [exp, j.fibre_apply, Units.smul_def, mul_left_comm]
  convert hδ b B Q a s A π loc (η b) (red b) t _ (proj_mem _ m) using 1
  ext (q | q)
  exacts [key (.inl q) fun g => v (.inl (q, g)), key (.inr q) fun g => v (.inr (q, g))]

end ArtinSoluble.L.LagrangianBundles
