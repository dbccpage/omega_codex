import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Generators
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.JetSize
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.JetPolynomial
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Translation

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

open MvPolynomial
theorem hat_eq (h : Φ.Fam l) {Z} (G : Gens Φ K Z) {τ} (t : τ ∈ Φ.T) (x δ : Fl g) (k) :
    G.fn k (x + ((2 * Real.pi * I : ℂ) • Φ.per τ)⁻¹ *ᵥ δ) τ = aeval (Sum.elim (fun i => Φ.Ψ i x τ fun k => δ (k.castAdd g))
      fun k => pd k (Φ.Ψ Φ.o x τ) (fun k => δ (k.castAdd g)) - δ (k.natAdd g) * Φ.Ψ Φ.o x τ fun k => δ (k.castAdd g)) (G.A (some k)) /
      (Φ.Ψ Φ.o x τ fun k => δ (k.castAdd g)) ^ G.e := by
  obtain ⟨c, c0, hc⟩ := (nu_shift h t x δ).2
  rw [G.fn_eq, form_eq, form_eq, funext hc, hom_mul (G.hom.1 (some k)), hom_mul (G.hom.1 none), mul_div_mul_left _ _ (pow_ne_zero _ c0),
    G.hom.2, map_pow, aeval_X, Sum.elim_inl]
theorem ev_aeval {S V : Type} [CommRing S] [Algebra ℤ S] (ev : S →+* ℂ) {F : MvPolynomial V ℤ} {e} (f : F.IsHomogeneous e) {x : V → S} {c : ℂ} {y : V → ℂ}
    (h : ∀ v, ev (x v) = c * y v) : ev (aeval x F) = c ^ e * aeval y F := by
  rw [map_aeval, ← hom_mul f c y, funext h, RingHom.ext_int (ev.comp _) (algebraMap ℤ ℂ)]; rfl

theorem thetaJet_zero_eq_twistedTheta (N m i) (τ : Φ.T) : dz Φ N m i 0 τ = Φ.Ψ i (rq N (8 • m)) τ 0 := by
  rw [dz]; generalize Φ.Ψ i _ τ = F; simp [tc, MvPowerSeries.coeff_apply]
theorem tow_ev {N} (X : Tow Φ K N) (σ : X.G) (τ : Φ.T) {m m' : Fin (g + g) → ℤ}
    (e : (fun i => (m' i : ZMod N)) = X.r σ *ᵥ fun i => (m i : ZMod N)) : ∃ (ev : X.S →+* ℂ) (c : ℂ), (∀ f, (σ.1 f).1 τ = ev f) ∧
      ∀ i α, ev ⟨_, X.fibreDerivative_mem m i α⟩ = c * dz Φ N m' i α τ := by
  obtain ⟨j, hj⟩ := X.law σ m m' e
  obtain ⟨ev, hev⟩ : ∃ ev : X.S →+* ℂ, ∀ f, f.1 τ = ev f := ⟨(Pi.evalRingHom _ τ).comp X.S.subtype, fun _ => rfl⟩
  refine ⟨ev.comp σ.1.toRingHom, ev (⟨_, X.rootOfUnity_mem₃⟩ ^ j), fun f => hev _, fun i α => ?_⟩
  exact (congrArg ev (hj i α)).trans ((map_mul _ _ _).trans (congrArg _ (hev _).symm))

theorem hat_core {N} (X : Tow Φ K N) (σ : X.G) (τ : Φ.T) {m m' : Fin (g + g) → ℤ}
    (e : (fun i => (m' i : ZMod N)) = X.r σ *ᵥ fun i => (m i : ZMod N)) {F : MvPolynomial (Φ.ι × (Fin g →₀ ℕ)) ℤ} {k : ℕ} (f : F.IsHomogeneous k)
    {u w : ℂ} (h : aeval (fun v => dz Φ N m' v.1 v.2 τ) F = Φ.Ψ Φ.o (rq N (8 • m')) τ 0 ^ k * u * w) :
    (σ.1 (aeval (fun v => (⟨_, X.fibreDerivative_mem m v.1 v.2⟩ : X.S)) F)).1 τ = (σ.1 ⟨_, X.fibreDerivative_mem m Φ.o 0⟩).1 τ ^ k * u * w := by
  obtain ⟨ev, c, hev, e1⟩ := tow_ev X σ τ e
  have a := ev_aeval ev f (x := fun v => ⟨_, X.fibreDerivative_mem m v.1 v.2⟩) (y := fun v => dz Φ N m' v.1 v.2 τ) fun v => e1 v.1 v.2
  have b := (hev _).trans ((e1 Φ.o 0).trans (congrArg (c * ·) (thetaJet_zero_eq_twistedTheta N m' Φ.o τ)))
  refine (hev _).trans (a.trans ((congrArg (c ^ k * ·) h).trans (Eq.trans ?_ (congrArg (· ^ k * u * w) b.symm))))
  generalize Φ.Ψ Φ.o _ τ 0 = y
  ring
theorem expansionPolynomial_taylorSeries (h : Φ.Fam l) {Z} (G : Gens Φ K Z) {τ} (t : τ ∈ Φ.T) (a : Fin G.κ →₀ ℕ) (N m) {x} (hx : x = rq N (8 • m)) :
    hat Φ (fun x τ => ∏ k, G.fn k x τ ^ a k) N m τ = tc fun δ : Fl g => ∏ k, (aeval (Sum.elim (fun i => Φ.Ψ i x τ fun k => δ (k.castAdd g))
      fun k => pd k (Φ.Ψ Φ.o x τ) (fun k => δ (k.castAdd g)) - δ (k.natAdd g) * Φ.Ψ Φ.o x τ fun k => δ (k.castAdd g)) (G.A (some k)) /
      (Φ.Ψ Φ.o x τ fun k => δ (k.castAdd g)) ^ G.e) ^ a k := by
  rw [hat, ← hx]; simp only [hat_eq h G t]

theorem hat_poly (h : Φ.Fam l) {Z} (G : Gens Φ K Z) : ∃ C₁, ∀ (a : Fin G.κ →₀ ℕ) (d : Fin (g + g) →₀ ℕ) (W : ℕ), a.degree + d.degree < W →
    ∃ F : MvPolynomial (Φ.ι × (Fin g →₀ ℕ)) ℤ, F.IsHomogeneous (C₁ * W) ∧ (∀ μ ∈ F.support, (μ.sum fun v m => m * v.2.degree) ≤ C₁ * W) ∧
      ∑ μ ∈ F.support, |F.coeff μ| ≤ (W + 1) ^ (C₁ * W) ∧ ∀ N m (τ : Φ.T), Φ.Ψ Φ.o (rq N (8 • m)) τ 0 ≠ 0 →
        aeval (fun v => dz Φ N m v.1 v.2 τ) F = Φ.Ψ Φ.o (rq N (8 • m)) τ 0 ^ (C₁ * W) * W.factorial *
          MvPowerSeries.coeff d (hat Φ (fun x τ => ∏ k, G.fn k x τ ^ a k) N m τ) := by
  obtain ⟨C₁, H⟩ := jet_poly (e := G.e) Φ.o (fun k => G.A (some k)) fun k => G.hom.1 (some k)
  refine ⟨C₁, fun a d W hW => ?_⟩
  obtain ⟨F, f1, f2, f3, f4⟩ := H C₁ le_rfl a d W hW
  refine ⟨F, f1, f2, f3, fun N m τ z => ?_⟩
  rw [expansionPolynomial_taylorSeries h G τ.2 a N m rfl]
  simp only [dz]
  generalize rq N (8 • m) = x at z ⊢
  exact f4 (fun i => Φ.Ψ i x τ) (nu_shift h τ.2 x 0).1 z

theorem expansionPolynomial_holds : HatProperty := by
  intro K₀ n g l _ Φ K h hK hf _ Z G C₀
  obtain ⟨C₁, H⟩ := hat_poly h G
  obtain ⟨C, hC⟩ := nice_jet (Φ := Φ) (K := K) (l := l) ⟨h, hK, hf⟩ (ι := Φ.ι) C₀ C₁
  refine ⟨C, C₁, fun ν hν => ?_⟩
  intro X hX a d W hW
  obtain ⟨F, f1, f2, f3, f4⟩ := H a d W hW
  refine ⟨fun m => aeval (fun v => (⟨_, X.fibreDerivative_mem m v.1 v.2⟩ : X.S)) F, fun m => ⟨?_, fun σ m' τ e z => ?_⟩⟩
  · beta_reduce
    exact hC ν hν W (Nat.ne_zero_of_lt hW) (l ^ ν) X (fun v => ⟨_, X.fibreDerivative_mem m v.1 v.2⟩) F (fun v => hX m v.1 v.2) f1 f2 f3
  · beta_reduce
    have z' : Φ.Ψ Φ.o (rq (l ^ ν) (8 • m')) τ 0 ≠ 0 := by rwa [Raw.Y] at z
    have r := hat_core X σ τ (m := m) (m' := m') e f1 (f4 (l ^ ν) m' τ z')
    with_reducible exact r

end MumfordTateTateForms.LG
