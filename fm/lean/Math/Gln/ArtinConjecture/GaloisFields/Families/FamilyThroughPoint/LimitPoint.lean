import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.FiniteExtensionIntegers
set_option autoImplicit false
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_21pt
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem satR_unique (hI : StrongMultiplicityOneHypothesis) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hN : 0 < D.N) (hC : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl D.K}
    {a b : Multiset ℂ} (ha : HasSatakeParameters₂ w φ a) (hb : HasSatakeParameters₂ w φ b) : a = b ∧ (0 : ℂ) ∉ a ∧ a.card = D.N := by
  obtain ⟨-, -, ψ, -, hψ, hs⟩ := hI D.K D.N φ hN hC
  exact ⟨ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne (hs w a ha) (hs w b hb), ArtinGaloisProofs.WeakTransferDataEquality.sat_zero hψ.1.ne (hs w a ha),
    (hs w a ha).1⟩

theorem N_pos (D : Datum B) : 0 < D.N := Nat.lt_of_le_of_lt (Nat.zero_le _) (lastIndex₂ D).2

theorem exists_any (n : ℕ) : Nonempty (AbstractLevelHeckeAlgebra D c n →+* Ql B.p) := by
  refine ⟨Ideal.Quotient.lift (heckeRelationIdeal D c n)
    (MvPolynomial.eval₂Hom ((Oof B c.Ep).subtype.comp (levelAlgebraAugmentation D c n)) fun _ => 1) ?_⟩
  intro x hx
  refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval₂Hom ((Oof B c.Ep).subtype.comp (levelAlgebraAugmentation D c n))
    fun _ => (1 : Ql B.p)))).2 ?_ hx
  rintro _ ⟨w, rfl⟩
  simp

theorem exists_evF (hI : StrongMultiplicityOneHypothesis) (hS : WeightRingProperties) {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsForm n χ φ)
    (hs : ArtinGalois.Aut.Sph φ) : ∃ f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ φ f := by
  obtain ⟨-, -, h3, -⟩ := hS B D c
  obtain ⟨g, hg, -⟩ := ((h3 χ).2 n hF.2.1).1
  have hC : IsAlmostSphericalCuspForm φ := ⟨hF.1, hs⟩
  have hex : ∀ w : PlaceOutsideLevel D n, ∃ a, HasSatakeParameters₂ w.1 φ a := by
    intro w
    obtain ⟨-, ψ, h1, h2, a, h4⟩ := hF.2.2.2.1 w.1 w.2
    exact ⟨a, ψ, h1, h2, h4⟩
  choose A hA using hex
  let v : PlaceOutsideLevel D n → ℕ → Ql B.p := fun w i =>
    B.iC.symm ((Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ^ (i * (D.N - i)) * (A w).esymm i)
  have hv : ∀ w, v w D.N ≠ 0 := by
    intro w h
    obtain ⟨-, h0, hc⟩ := satR_unique hI (N_pos D) hC (hA w) (hA w)
    have e : (A w).esymm D.N = (A w).prod := by
      rw [Multiset.esymm, ← hc, Multiset.powersetCard_self]; simp
    simp only [v, Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, e, map_eq_zero] at h
    exact Multiset.prod_ne_zero h0 h
  let ev := MvPolynomial.eval₂Hom g
    (Sum.elim (fun p : PlaceOutsideLevel D n × Fin D.N => v p.1 (p.2.val + 1)) fun w => (v w D.N)⁻¹)
  have hk : ∀ x ∈ heckeRelationIdeal D c n, ev x = 0 := by
    intro x hx
    refine (Ideal.span_le (I := RingHom.ker ev)).2 ?_ hx
    rintro _ ⟨w, rfl⟩
    have e : (lastIndex₂ D).val + 1 = D.N := Nat.sub_add_cancel (N_pos D)
    simp [ev, e, hv w]
  refine ⟨Ideal.Quotient.lift _ ev hk, ?_, fun w i a hi hiN ha => ?_⟩
  · have e : (Ideal.Quotient.lift _ ev hk : AbstractLevelHeckeAlgebra D c n →+* Ql B.p).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = g := by
      ext s
      show ev (MvPolynomial.C s) = g s
      simp [ev]
    exact (congrArg (EvS χ n) e).mpr hg
  · rw [T, dif_pos ⟨hi, hiN⟩]
    show ev (MvPolynomial.X _) = _
    simp only [ev, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
    rw [Nat.sub_add_cancel hi, (satR_unique hI (N_pos D) hC ha (hA w)).1]

theorem lim_exists {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} [FiniteDimensional ℚ_[B.p] Ep] (z : ℕ → Ql B.p)
    (hz : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), z n ∈ Oof B Ep) :
    ∃ x, Tendsto z (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := (ArtinGaloisProofs.F8R_O.compact_Oof Ep).ultrafilter_le_nhds ((Filter.hyperfilter ℕ).map z)
    (le_principal_iff.2 hz)
  exact ⟨x, hx⟩

theorem isLim_exists {f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hf : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∀ t, f n t ∈ Oof B c.Ep) :
    ∃ y : bT D c →+* Ql B.p, IsLim y f := by
  have := c.fin
  choose y hy using fun t : bT D c => lim_exists (fun n => f n (t n)) (hf.mono fun n h => h (t n))
  let R : RingHom (bT D c) (Ql B.p) :=
    { toFun := y
      map_one' := tendsto_nhds_unique (hy 1) (tendsto_const_nhds.congr fun n => (map_one (f n)).symm)
      map_zero' := tendsto_nhds_unique (hy 0) (tendsto_const_nhds.congr fun n => (map_zero (f n)).symm)
      map_add' := fun a b => tendsto_nhds_unique (hy (a + b))
        (((hy a).add (hy b)).congr fun n => (map_add (f n) _ _).symm)
      map_mul' := fun a b => tendsto_nhds_unique (hy (a * b))
        (((hy a).mul (hy b)).congr fun n => (map_mul (f n) _ _).symm) }
  exact ⟨R, hy⟩

end ArtinGaloisProofs.f2_21pt

theorem ArtinGalois.Fam.anchorPointOfInputs_holds : ArtinGalois.Fam.AnchorPointOfInputs := by
  intro hI hS B D c χ0 φ0 hA hs hO
  have hold : IsOld χ0 φ0 := hA.2.1
  let f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p := fun n =>
    if h : ∃ f, EvF n χ0 φ0 f then h.choose else (ArtinGaloisProofs.f2_21pt.exists_any n).some
  have hf : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), IsForm n χ0 φ0 ∧ EvF n χ0 φ0 (f n) := by
    filter_upwards [hold.2] with n hn
    have h := ArtinGaloisProofs.f2_21pt.exists_evF (c := c) hI hS hn hs
    refine ⟨hn, ?_⟩
    show EvF n χ0 φ0 (dite _ _ _)
    rw [dif_pos h]
    exact h.choose_spec
  obtain ⟨y, hy⟩ := ArtinGaloisProofs.f2_21pt.isLim_exists (hf.mono fun n h => hO.1 n (f n) h.2)
  exact ⟨y, hold, f, hf, hy⟩
