import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam

theorem satAt_unique (hI : AutomorphicInputs) {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hn : 0 < n) (hφ : IsAlmostSphericalCuspForm φ)
    {w : RamanujanSelberg.Pl K} {a b : Multiset ℂ} (ha : SatAt w φ a) (hb : SatAt w φ b) : a = b := by
  obtain ⟨-, -, ⟨ar, ε, r, hL⟩, -⟩ := hI.llc
  obtain ⟨⟨V, hV⟩, -, hS⟩ := (hI.smo K n φ hn hφ).1 ar ε r hL w
  have hA := (hS V a hV).1 ha
  have hB := (hS V b hV).1 hb
  by_cases hΦ : ∃ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1
  · obtain ⟨Φ, hΦ⟩ := hΦ
    rw [← hA.2 Φ hΦ, hB.2 Φ hΦ]
  · push Not at hΦ
    exfalso
    have hc : SatAt w φ (Multiset.replicate (n + 1) 0) :=
      (hS V _ hV).2 ⟨hA.1, fun Φ h => absurd h (hΦ Φ)⟩
    obtain ⟨ψ, -, -, hψ⟩ := hc
    have := hψ.1
    simp at this

theorem isLim_unique {B : Base} {D : Datum B} {c : Coef B} {y y' : bT D c →+* DworkFamily.St.Ql B.p}
    {f f' : ∀ n, AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p} (hy : IsLim y f) (hy' : IsLim y' f')
    (h : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n = f' n) : y = y' := by
  ext t
  have h1 := hy t
  have h2 : Tendsto (fun n => f n (t n)) (Filter.hyperfilter ℕ : Filter ℕ) (nhds (y' t)) :=
    (hy' t).congr' (h.mono fun n hn => by simp only [hn])
  exact tendsto_nhds_unique h1 h2

theorem eigensystem_unique_of_satake (hS : WeightRingProperties) {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {f f' : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p} (hLev : χ.Lev n) (hsat : ∀ w : PlaceOutsideLevel D n, ∃ a, HasSatakeParameters₂ w.1 φ a)
    (hf : EvF (c := c) n χ φ f) (hf' : EvF (c := c) n χ φ f') : f = f' := by
  have hSn : f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = f'.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) :=
    (((hS B D c).2.2.1 χ).2 n hLev).1.unique hf.1 hf'.1
  have hgen : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) =
      f' (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) := by
    intro w j
    obtain ⟨a, ha⟩ := hsat w
    have hT : T D c n w (j.val + 1) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j))) := by
      have h1 : 0 < j.val + 1 ∧ j.val + 1 ≤ D.N := ⟨by omega, j.2⟩
      simp only [T, dif_pos h1]
      congr
    rw [← hT, hf.2 w (j.val + 1) a (by omega) j.2 ha, hf'.2 w (j.val + 1) a (by omega) j.2 ha]
  have key : f.comp (Ideal.Quotient.mk (heckeRelationIdeal D c n)) = f'.comp (Ideal.Quotient.mk (heckeRelationIdeal D c n)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have := congrArg (fun g => g r) hSn
      exact this
    · intro i
      rcases i with ⟨w, j⟩ | w
      · exact hgen w j
      · have hrel : ∀ g : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p,
            g (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)))) * g (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) = 1 := by
          intro g
          rw [← map_mul, ← map_one g]
          congr 1
          have hm : (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1 :
              MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) ∈ heckeRelationIdeal D c n := Ideal.subset_span ⟨w, rfl⟩
          have := (Ideal.Quotient.eq_zero_iff_mem).2 hm
          rw [map_sub, map_one, sub_eq_zero, map_mul] at this
          exact this
        have e1 := eq_inv_of_mul_eq_one_right (hrel f)
        have e2 := eq_inv_of_mul_eq_one_right (hrel f')
        show f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) = f' (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)))
        rw [e1, e2, hgen w (lastIndex₂ D)]
  exact Ideal.Quotient.ringHom_ext key

end ArtinGaloisProofs.F9_one
