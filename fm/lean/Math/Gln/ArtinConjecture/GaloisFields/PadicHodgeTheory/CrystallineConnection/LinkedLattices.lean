import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.SymmetryRestriction
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3approx
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem latticesConnectOverExtension_holds : T.LatticesConnectOverExtension PadicHodge.D := LocalLiftingRing.latticesConnectOverExtension_of_laws padicHodge_properties.L padicHodge_properties.K

theorem simB_restrict {k k' : Fld} {P : Ideal Zb} (f' : FiniteDimensional ℚ k') (le : loc k' P ≤ loc k P)
    {ρ ρ' : Rep n (Ol p)} (s : simB PadicHodge.D n p k P ρ ρ') : simB PadicHodge.D n p k' P ρ ρ' :=
  padicHodge_properties.res f' le (Iso.refl _ _) (Iso.refl _ _) s

theorem cris_res {k k' : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) (f' : FiniteDimensional ℚ k')
    (le : loc k' P ≤ loc k P) {ρ : Rep n (Ol p)} (r : IsRep (loc k P) ρ) (c : PadicHodge.D.cris n p k P ρ) :
    PadicHodge.D.cris n p k' P ρ :=
  (padicHodge_properties.L.res n p k k' P ρ ρ t ⟨f', t.2⟩ le r (r.mono le) (Iso.refl _ _)).1 c

theorem lat_link {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U : Rep n (Ql p)} {ρ σ : Rep n (Ol p)}
    (l₁ : ArtinGalois.Loc.Lat k P U ρ) (l₂ : ArtinGalois.Loc.Lat k P U σ) (r₁ : IsRep (loc k P) ρ) (r₂ : IsRep (loc k P) σ)
    (c : PadicHodge.D.cris n p k P ρ) : ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ simB PadicHodge.D n p k' P ρ σ :=
  latticesConnectOverExtension_holds n p k P ρ σ t r₁ r₂ (l₁.symm.trans l₂) c

open ArtinGalois.Loc in
theorem approx_trans {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U U' U'' : Rep n (Ql p)}
    (a : Approx k P U U') (b : Approx k P U' U'') : Approx k P U U'' := by
  obtain ⟨k₁, le₁, f₁, ρ, ρ', l₁, l₂, s₁, -, c₁⟩ := exists_simB_of_approx t a
  obtain ⟨k₂, le₂, f₂, σ, σ', m₁, m₂, s₂, -, -⟩ := exists_simB_of_approx t b
  have f₃ := fd_sup f₁ f₂
  have e₁ : loc (k₁ ⊔ k₂) P ≤ loc k₁ P := loc_mono le_sup_left
  have e₂ : loc (k₁ ⊔ k₂) P ≤ loc k₂ P := loc_mono le_sup_right
  have t₁ : ArtinGalois.Loc.IsPadicPlace p k₁ P := ⟨f₁, t.2⟩
  obtain ⟨k₄, le₄, f₄, s₃⟩ := lat_link ⟨f₃, t.2⟩ (l₂.mono e₁) (m₁.mono e₂) (s₁.2.2.2.1.mono e₁)
    (s₂.2.2.1.mono e₂) (cris_res t₁ f₃ e₁ s₁.2.2.2.1 c₁)
  have e₄ : loc k₄ P ≤ loc (k₁ ⊔ k₂) P := loc_mono le₄
  have u := padicHodge_properties.trans t.2.2 (padicHodge_properties.trans t.2.2 (simB_restrict f₄ (e₄.trans e₁) s₁) s₃)
    (simB_restrict f₄ (e₄.trans e₂) s₂)
  exact approx_of_simB t (le₁.trans (le_sup_left.trans le₄)) f₄ (l₁.mono (e₄.trans e₁))
    (m₂.mono (e₄.trans e₂)) u

theorem isRep_of_lat {k : Fld} {P : Ideal Zb} {U : Rep n (Ql p)} {ρ : Rep n (Ol p)}
    (hU : ArtinGalois.Loc.RepAt k P U) (l : ArtinGalois.Loc.Lat k P U ρ) : IsRep (loc k P) ρ := by
  obtain ⟨X, e⟩ := l
  have inj : ∀ A B : GL (Fin n) (Ol p), Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) A =
      Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) B → A = B := fun A B h =>
    Units.ext (Matrix.ext fun i j => Subtype.ext (congrArg (fun M : GL (Fin n) (Ql p) => M.val i j) h))
  refine ⟨fun a ha b hb => inj _ _ ?_, ?_⟩
  · rw [map_mul]
    change gen ρ (a * b) = gen ρ a * gen ρ b
    rw [e _ (mul_mem ha hb), e a ha, e b hb, hU.1 a ha b hb]
    group
  · refine ContinuousOn.congr (f := fun g => X.val * (U g).val * X⁻¹.val)
      ((continuousOn_const.mul hU.2).mul continuousOn_const) fun g hg => ?_
    simp [e g hg]

open ArtinGalois.Loc in
theorem approx_big {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U U' : Rep n (Ql p)}
    {ρ ρ' : Rep n (Ol p)} (a : Approx k P U U') (hU : RepAt k P U) (hU' : RepAt k P U')
    (l : Lat k P U ρ) (l' : Lat k P U' ρ') : ∃ k₁, k ≤ k₁ ∧ FiniteDimensional ℚ k₁ ∧
      ∀ k' : Fld, FiniteDimensional ℚ k' → loc k' P ≤ loc k₁ P → Connect k' P ρ ρ' := by
  obtain ⟨k₀, le₀, f₀, σ, σ', m, m', s, c, c'⟩ := exists_simB_of_approx t a
  have t₀ : ArtinGalois.Loc.IsPadicPlace p k₀ P := ⟨f₀, t.2⟩
  have e₀ : loc k₀ P ≤ loc k P := loc_mono le₀
  have r := (isRep_of_lat hU l).mono e₀
  have r' := (isRep_of_lat hU' l').mono e₀
  obtain ⟨k₅, le₅, f₅, s₅⟩ := lat_link t₀ m (l.mono e₀) s.2.2.1 r c
  obtain ⟨k₆, le₆, f₆, s₆⟩ := lat_link t₀ m' (l'.mono e₀) s.2.2.2.1 r' c'
  have f₇ := fd_sup f₅ f₆
  have e₅ : loc (k₅ ⊔ k₆) P ≤ loc k₅ P := loc_mono le_sup_left
  have e₆ : loc (k₅ ⊔ k₆) P ≤ loc k₆ P := loc_mono le_sup_right
  have u := padicHodge_properties.trans t.2.2 (padicHodge_properties.trans t.2.2 (padicHodge_properties.symm (simB_restrict f₇ e₅ s₅))
    (simB_restrict f₇ (e₅.trans (loc_mono le₅)) s)) (simB_restrict f₇ e₆ s₆)
  obtain ⟨k₁, le₁, f₁, H⟩ := connect_of_simB ⟨f₇, t.2⟩ u
  exact ⟨k₁, le₀.trans (le₅.trans (le_sup_left.trans le₁)), f₁, fun k' fk hk => by
    simpa [conjRep_one₂] using H k' fk hk 1 1⟩

end ArtinGaloisProofs.B3approx
