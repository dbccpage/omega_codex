import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.Exponential
noncomputable section
namespace ArtinSoluble.C.Loc10
open IsLocalRing LocalPair FamDual
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [Algebra ℤ_[p] Λ]
  [Finite (ResidueField Λ)] [Nonempty (Λ →ₐ[ℤ_[p]] ℤ_[p])]

theorem cc_of_mem [CompactSpace H] (hp : (p : Λ) ∈ maximalIdeal Λ) [Algebra Λ (Qp p)] [IsScalarTower ℤ_[p] Λ (Qp p)] {χ : H →* Λ}
    {μ : Γ p → (Qp p)ˣ} (hμ : ∀ g : H, μ g = algebraMap Λ (Qp p) (χ g)) {c} (mem : c ∈ P.Z1 H (P.ofChar μ)) : IsContinuousCocycle₂ χ fun g : H => c g :=
  ⟨fun a b => (mem.1 a a.2 b b.2).trans (by rw [Algebra.smul_def, ← hμ]; rfl),
    (P.isCont_cocycle (fun g : H => P.ofChar μ g) (c := fun g : H => c g) (fun a b => mem.1 a a.2 b b.2) fun φ => (mem.2 φ).restrict).extend (by
      simpa [ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span] using hp)⟩

theorem mem_of_cc (f : Λ →ₐ[ℤ_[p]] Qp p) {χ : H →* Λ} {μ : Γ p → (Qp p)ˣ} (hμ : ∀ g : H, μ g = f (χ g)) {E : H → Λ} (c : IsContinuousCocycle₂ χ E) :
    f ∘ Function.extend Subtype.val E 0 ∈ P.Z1 H (P.ofChar μ) := by
  have fin : Module.Finite ℤ_[p] f.range := by
    obtain ⟨n, t, -, h⟩ := D.BoundaryPointRing.pt_gen f
    exact (Module.Finite.iff_fg (N := f.range.toSubmodule)).2 ((Submodule.fg_span (Set.finite_range t)).of_le (by
      rintro _ ⟨a, rfl⟩; exact (Submodule.mem_span_range_iff_exists_fun _).2 (h a)))
  obtain ⟨_, hf⟩ : ∃ _ : Algebra Λ (Qp p), ∀ x, algebraMap Λ (Qp p) x = f x := ⟨f.toAlgebra, fun _ => rfl⟩
  have : IsScalarTower ℤ_[p] Λ (Qp p) := .of_algebraMap_eq (by simp [hf])
  have cP : IsContinuousCocycle₂ χ fun g => algebraMap Λ (Qp p) (E g) := c.map (Algebra.linearMap Λ (Qp p))
  have v (g : H) : (f ∘ Function.extend Subtype.val E 0) g = algebraMap Λ _ (E g) := by
    rw [hf, Function.comp, Subtype.val_injective.extend_apply]
  generalize f ∘ Function.extend Subtype.val E 0 = h at v
  refine ⟨fun a ha b hb => ?_, fun φ => continuousOn_iff_continuous_restrict.2 (P.continuous_dual
    ((cP.cont.congr fun g => (v g).symm).restrict_padic f fun r z x => by rw [Algebra.smul_def, hf, z, zero_mul]) φ)⟩
  lift a to H using ha
  lift b to H using hb
  rw [← H.coe_mul, v, cP.mul, ← v, ← v, Algebra.smul_def, hf, ← hμ]; rfl

set_option maxHeartbeats 600000 in
theorem exists_pairing (z : P.Roots p) (odd : p ≠ 2) (o : IsOpen (H : Set (Γ p))) (hp : (p : Λ) ∈ maximalIdeal Λ) (χ : H →* Λ)
    (cont : IsCont Λ χ) (one : ∀ g, residue Λ (χ g) = 1) (one' : ∀ g, residue Λ (FamDual.cyc H Λ g) = 1) :
    ∃ (T : Type) (_ : Fintype T) (x y : T → H) (B : T → Λ) (u : Γ p → Qp p),
      ∀ (f : Λ →ₐ[ℤ_[p]] Qp p) (μ : Γ p → (Qp p)ˣ), P.IsChar H μ → (∀ g : H, μ g = f (χ g)) → ∀ s c Ω, IsExpAt z H (epsL / μ) s c Ω →
        ∀ h ∈ P.Z1 H (P.ofChar μ), expStar z μ s h = (u s * ∑ t, f (B t) * (c (x t) * h (y t)) : Qp p) / Ω := by
  obtain ⟨K, w, e, hw, he⟩ := FamDual.exists_place o
  have : CompactSpace H := e.toHomeomorph.compactSpace
  have hε (g : LG K w) : epsA Λ (g : 𝔾 p) = χ (e g) * FamDual.dag χ (e g) := by rw [mul_dagger_eq_cyclotomic, epsA_eq_map_eps hp (algebraMap _ _), he]; rfl
  have cont' : IsCont Λ (FamDual.dag χ) := IsCont.mul (((isCont_epsA hp).comp (map_continuous e.symm)).congr fun g => by rw [hε, mul_dagger_eq_cyclotomic, e.apply_symm_apply])
    (cont.comp continuous_inv)
  have d1 (g) : residue Λ (FamDual.dag χ g) = 1 := by simp [dagger_apply, one, one']
  have pr (χ : H →* Λ) (c : IsCont Λ χ) (one : ∀ g, residue Λ (χ g) = 1) (g x) :
      ∃ (R : DemushkinPresentation (Fin (H.index + 2)) χ) (t : _), R.r ⬝ᵥ t = x * (χ g - FamDual.cyc H Λ g) ∧ ∀ i, residue Λ (R.r i) = 0 := by
    have m (g) : χ g - FamDual.cyc H Λ g ∈ maximalIdeal Λ := by rw [← residue_eq_zero_iff, map_sub, one, one', sub_self]
    obtain ⟨y, r, u, h1, h2, h3⟩ := Demushkin.exists_pres (ε := FamDual.cyc H Λ) (LocEuler.euler_char hp o χ fun j => by simpa using isCont_self_iff.1 c j 1) m
    obtain ⟨t, ht⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.mul_mem_left _ x (h2.ge (Ideal.subset_span ⟨g, rfl⟩)))
    exact ⟨⟨y, r, u, h1, fun M _ _ k => h3 M fun v a h => k.imp fun n k => k _ (Ideal.pow_mem_pow (by rwa [ringJacobson_eq_maximalIdeal]) n) v⟩,
      t, (dotProduct_comm ..).trans ht, fun i => (residue_eq_zero_iff _).2 (Ideal.span_le.2 (Set.range_subset_iff.2 m) (h2.le (Ideal.subset_span ⟨i, rfl⟩)))⟩
  obtain ⟨R, -⟩ := pr χ cont one 1 1
  obtain ⟨R', -⟩ := pr _ cont' d1 1 1
  obtain ⟨B, hB⟩ := exists_matrix e hp hε R R'
  choose u hu using pair_exp z odd o hw e fun g => by rw [he]; rfl
  refine ⟨Fin (H.index + 2) × Fin (H.index + 2), inferInstance, fun t => R'.x t.1, fun t => R.x t.2, fun t => B t.1 t.2, fun s => algebraMap ℤ_[p] _ (u s),
    fun f μ ch hμ s c Ω ex h hh => ?_⟩
  have fin : Module.Finite ℤ_[p] f.range := by
    obtain ⟨n, t, -, h⟩ := D.BoundaryPointRing.pt_gen f
    exact (Module.Finite.iff_fg (N := f.range.toSubmodule)).2 ((Submodule.fg_span (Set.finite_range t)).of_le (by
      rintro _ ⟨a, rfl⟩; exact (Submodule.mem_span_range_iff_exists_fun _).2 (h a)))
  obtain ⟨_, hf⟩ : ∃ _ : Algebra Λ (Qp p), ∀ x, algebraMap Λ (Qp p) x = f x := ⟨f.toAlgebra, fun _ => rfl⟩
  have : IsScalarTower ℤ_[p] Λ (Qp p) := .of_algebraMap_eq (by simp [hf])
  obtain ⟨two, eq⟩ := hB (Qp p) _ _ (cc_of_mem hp (fun a => by
    rw [hf, Pi.div_apply, Units.val_div_eq_div_val, div_eq_iff (μ a).ne_zero, hμ, mul_comm, ← map_mul, mul_dagger_eq_cyclotomic, cyc_apply, f.commutes]; rfl)
    (ex.mem z odd o (P.DeRhamPeriods₂.char_div P.PadicPeriodWeights.isChar_eps ch))) (cc_of_mem hp (fun a => by rw [hf, hμ]) hh)
  rw [← inv_padic (by rwa [show IsScalarTower.toAlgHom ℤ_[p] Λ (Qp p) = f from AlgHom.ext hf]) two, ← FamDual.pair_eq] at eq
  rw [← hu s μ c Ω ch ex h hh, eq, Fintype.sum_prod_type]
  simp only [Algebra.smul_def, hf]

end ArtinSoluble.C.Loc10
