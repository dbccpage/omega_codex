import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.Eigenvalues
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {sq : Om} {A : Sat ka K Om}
  {l l' : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ} {φ : Fam ka K (k + 1) → Om}

theorem selfTwistCoprimeDegree_of_premises : B2.CuspFormTwistsAndAdjoints → HoweIwahoriTypeLine → CoprimePlaceDegrees → TwoPlaceOperatorRelation → MultiplicityOneAndUniqueness → SelfTwistCoprimeDegree := by
  intro tw _ dgg _ sb ka K Om _ _ _ _ gen K0 om ψ k fr pi T un hK sq m D v ω hsq ok hT ty A a e cop
  have b := sb ka K Om gen K0 om ψ k fr pi T un hK sq m D v ω hsq ok hT ty A a
  subst hT
  obtain ⟨Ψ, E⟩ := exists_affineGenericHypotheses fr un hK ok ty
  beta_reduce at b ⊢
  intro h hA
  obtain ⟨b1, b2⟩ := b h
  have hB := E.hB
  have := fr.1
  rw [E.ys] at h
  obtain ⟨φ, ⟨h1, h2⟩, g₀, h0⟩ := exists_apply_ne_zero_of_span_ne_bot h
  have ad : ∀ g, φ g ≠ 0 → IsAdelicFamily g := fun g h0 => by_contra fun e => h0 (h1.2.1 g e)
  have t := fun V (hV : D.N V = 0) => tw ka K Om gen K0 om ψ (k + 1) fr sq D.N φ φ V (A V) hsq (au_top_of_isC0 h1.1) hV (h1.2.2.2 V hV)
  have ek : e ^ (k + 1) = 1 := by
    obtain ⟨F, hF, F0⟩ := dgg ka K D.T fr.2.1
    rw [← orderOf_eq_one_iff, ← Nat.dvd_one, ← Int.natCast_dvd_natCast, Nat.cast_one, ← hF]
    refine Finset.dvd_sum fun V hV => Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one ?_)) _
    have hV : V ∉ D.T := fun e => Finsupp.mem_support_iff.1 hV (F0 V e)
    have n := E.n0.2 hV
    have p := congrArg Multiset.prod (hA V hV)
    rw [Sat.tw, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', (h1.2.2.2 V n).1, pow_right_comm] at p
    exact mul_right_cancel₀ (Multiset.prod_ne_zero ((t V n).2.1 _ ⟨g₀, ad _ h0, h0⟩ (h1.2.2.2 V n)).2) (p.symm.trans (one_mul _).symm)
  have e0 : e ≠ 0 := by rintro rfl; simp at ek
  have key : ∀ φ', IsCuspidalEigenform D sq A φ' → TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ (LastCoordUnit k a)) φ' → ∃ c : Om, ∀ g, c * φ g = φ' g := fun φ' g1 g2 => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨φ, E.ys a ▸ Submodule.subset_span ⟨h1, h2⟩⟩ : Ys om ψ pi m D sq A v a)
      fun z => h0 (congrFun (congrArg Subtype.val z) g₀)).1 b1 ⟨φ', E.ys a ▸ Submodule.subset_span ⟨g1, g2⟩⟩
    exact ⟨c, congrFun (congrArg Subtype.val hc)⟩
  obtain ⟨c, hc⟩ := key (fun g => e ^ dg g * φ g) ⟨⟨h1.1.1, fun g hg γ => by beta_reduce; rw [(deg_mul_of_isDeg hB hg (affineSimpleCoord_cst hB γ).2).2, add_zero, h1.1.2.1 g hg],
      fun g u hg hu => by simp only [dg, isDeg_mul_of_mem_Kx g fun V => (hu V).1, h1.1.2.2.1 g u hg hu], fun j j1 j2 g hg => by
        obtain ⟨D₀, H⟩ := h1.1.2.2.2 j j1 j2 g hg
        refine ⟨D₀, fun D hD R hR nu hnu => ?_⟩
        have : ∀ u, IsDeg (nu u * g) = IsDeg g := fun u => isDeg_eq_of_valuation_det_eq fun V => by rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, det_eq_one_of_un (hnu u), one_mul]
        simp only [dg, this]
        rw [← Finset.mul_sum, H D hD R hR nu hnu, mul_zero]⟩, fun g hg => by simp [h1.2.1 g hg], fun g => by
      beta_reduce
      by_cases hg : IsAdelicFamily g
      · rw [h1.2.2.1, az_one_eq_centralElementAtPlace, (deg_mul_of_isDeg hB hg (isDeg_centralElementAtPlace _ _ ok.2.1 _)).2, zpow_add₀ e0, mul_comm (D.M : ℤ), mul_assoc ((k + 1 : ℕ) : ℤ), _root_.zpow_mul, zpow_natCast, ek, _root_.one_zpow, mul_one]
      · simp [h1.2.2.1, h1.2.1 g hg],
      fun V hV => hA V (E.n0.1 hV) ▸ (t V hV).1 e e0⟩ fun x hx g hg u hu => by
    have : ∀ V, (Pi.mulSingle x u : Fam ka K _) V ∈ Kx _ V := fun V => by
      by_cases e : V = x
      · subst e; simpa using E.kx (E.nl hx) hu
      · simp [e]
    simp only [dg, isDeg_mul_of_mem_Kx g this, h2 x hx g hg u hu, mul_left_comm]
  obtain ⟨d, d1, d2⟩ := E.rot (sq := sq) (A := A) (LastCoordUnit k a)
  obtain ⟨d', d3, d4⟩ := E.tor (sq := sq) (A := A) (l := fun i => LastCoordUnit k a (i - 1)) (l' := LastCoordUnit k a) (Equiv.prod_comp (Equiv.subRight 1) _)
  obtain ⟨g1, g2⟩ := d4 _ (d2 φ h1 h2).1 (d2 φ h1 h2).2
  obtain ⟨c', hc'⟩ := key _ g1 g2
  have h3 : φ (g₀ * (d' * d)⁻¹) ≠ 0 := right_ne_zero_of_mul (by rw [hc']; simpa [mul_assoc] using h0)
  have h4 := (deg_mul_of_isDeg hB (ad _ h3) (isDeg_mul_add₂ d3 d1)).1
  have h5 := (mul_right_cancel₀ h0 (hc _)).symm.trans (mul_right_cancel₀ h3 (hc _))
  rw [inv_mul_cancel_right] at h4
  rw [h4, zpow_add₀ e0, mul_eq_left₀ (zpow_ne_zero _ e0), zero_add, _root_.zpow_neg, inv_eq_one, zpow_natCast] at h5
  exact (pow_eq_one_iff_of_coprime cop).1 ⟨h5, ek⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
