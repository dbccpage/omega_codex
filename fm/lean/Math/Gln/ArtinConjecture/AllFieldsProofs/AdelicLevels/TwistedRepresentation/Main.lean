import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.Basic
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.Unramified
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.ConjugateDual
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.LocalTwist
import Mathlib.FieldTheory.KrullTopology

noncomputable section
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount
open scoped Polynomial Matrix
namespace ArtinAllFieldsProofs.TwistedDualRep.Main
variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]
  {r : DworkFamily.St.Rep p C.N} {χ : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)ˣ}

omit [IsCMField k] in
theorem chi_inv (hχ : TwChar C k r χ) {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal k) : χ g⁻¹ = (χ g)⁻¹ := by
  have h1 : χ 1 = 1 := mul_eq_left.1 ((hχ.mul 1 (one_mem _) 1 (one_mem _)).symm.trans (by rw [mul_one]))
  exact eq_inv_of_mul_eq_one_left (by rw [← hχ.mul _ ((DworkFamily.St.Gal k).inv_mem hg) _ hg, inv_mul_cancel, h1])

theorem isRep' {n : ℕ} {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} {ρ : DworkFamily.St.Rep p n} (hn : f.n = n)
    (h : ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension hn ρ)) : DworkFamily.St.IsRep k ρ := by
  subst hn; exact h.2.1

theorem conj_dual' {n : ℕ} {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} {ρ : DworkFamily.St.Rep p n} (hn : f.n = n)
    (h : ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension hn ρ)) (hd : UnitaryTraceFormula.ConjSelfDual f) :
    ∃ X : GL (Fin n) (DworkFamily.St.Ql p), ∀ g ∈ DworkFamily.St.Gal k,
      (ρ g⁻¹).valᵀ = X.val * (ρ (Qb.conj * g * Qb.conj)).val * X⁻¹.val := by
  subst hn; exact Dual.conj_dual h hd

theorem dual {w : ℕ} {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} (hL : Linked C k w ι f r) (hχ : TwChar C k r χ) :
    Conj (fun g : k.fixingSubgroup => (twist r χ (Qb.conj * g * Qb.conj)).val)
      fun g => (twist r χ g.1⁻¹).val.transpose := by
  obtain ⟨X, hX⟩ := conj_dual' hL.rank hL.bel hL.pol.2.2
  refine ⟨X⁻¹.val, X⁻¹.isUnit, fun g => ?_⟩
  change (twist r χ (Qb.conj * g.1 * Qb.conj)).val * X⁻¹.val = X⁻¹.val * (twist r χ g.1⁻¹).valᵀ
  rw [twist_val, twist_val, Matrix.transpose_smul, hX g.1 g.2, hχ.cdual g.1 g.2, chi_inv hχ g.2]
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc X⁻¹.val, ← Matrix.mul_assoc X⁻¹.val, Units.inv_mul, Matrix.one_mul]

theorem tw (hχ : TwChar C k r χ) {g : 𝔾 p} (op : IsOpen (localGaloisGroupAt C k g : Set (PadicHodge.Γ p))) :
    Loc.IsFiniteOrderTwistOn (localGaloisGroupAt C k g) (at' C r g) (at' C (twist r χ) g) fun s => χ (toAbsoluteGalois p (C.B.dec g s)) where
  op := op
  mul a ha b hb := by rw [map_mul, map_mul, hχ.mul _ (ArtinAllFieldsProofs.TwistedDualRep.mem_gal ha) _ (ArtinAllFieldsProofs.TwistedDualRep.mem_gal hb)]
  cont := hχ.cont.comp ((map_continuous (toAbsoluteGalois p)).comp (map_continuous (C.B.dec g))).continuousOn
    fun s hs => ArtinAllFieldsProofs.TwistedDualRep.mem_gal hs
  fin := by
    obtain ⟨m, hm, h⟩ := hχ.fin
    exact ⟨m, hm, fun s hs => h _ (ArtinAllFieldsProofs.TwistedDualRep.mem_gal hs)⟩
  eq s _ := twist_val r χ _

theorem ord {w : ℕ} {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} (hL : Linked C k w ι f r)
    (hχ : TwChar C k r χ) (g : 𝔾 p) (hg : g ∈ C.B.LimitFieldOfE) (hs : C.sgn g ≠ 1) :
    DworkFamily.St.IsCrystallineRep (localGaloisGroupAt C k g) (at' C (twist r χ) g) ∧
    (∀ τ, DworkFamily.St.HasHodgeTateWeightMultiset (localGaloisGroupAt C k g) (at' C (twist r χ) g) τ (ArtinGalois.Data.stepWeights C.b C.κ)) ∧
    ∀ i, 0 < i → i < C.N → ArtinGalois.Data.Break (localGaloisGroupAt C k g) (at' C (twist r χ) g) C.κ i := by
  obtain ⟨hc, ht, hb⟩ := hL.ord g hg hs
  have T := tw hχ hc.1.1
  have hu := hχ.seven g hg hs
  refine ⟨T.crys hu hc, fun τ => T.hasHodgeTate_twist hu hc (ht τ), fun i h0 hn => ?_⟩
  obtain ⟨a, b, s, hsl, h0s⟩ := hb i h0 hn
  exact ⟨a, b, s, (T.wi C.κ i).slopes hsl, h0s⟩

theorem v1 {w : ℕ} {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} (hL : Linked C k w ι f r)
    (hχ : TwChar C k r χ) :
    ∃ g ∈ C.B.LimitFieldOfE, C.Moves g ∧ LocalEligibilityConditions C k w (at' C (twist r χ) g) g ∧ DetUnr C k (at' C (twist r χ) g) g := by
  obtain ⟨g, hg, hm, ⟨⟨𝒦, hT, hc, hht⟩, rW, hw, hirr⟩⟩ := hL.v1
  refine ⟨g, hg, hm, ⟨?_, ?_⟩, hχ.det g hg hm⟩
  · have T := tw hχ hw.1.1
    obtain ⟨F, hF, hFk⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) (T.ker : Set (PadicHodge.Γ p))).1
      (T.ker_open.mem_nhds T.ker.one_mem)
    have := hF
    let F' : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.normalClosure ℚ_[p] F (PadicAlgCl p)
    have hle : F ≤ F' := IntermediateField.le_normalClosure F
    let 𝒦' : PField p := 𝒦 ⊔ F'
    have st : ∀ s ∈ IntermediateField.fixingSubgroup 𝒦, ∀ x ∈ 𝒦', s x ∈ 𝒦' := by
      intro s hs x hx
      have h : 𝒦'.map s.toAlgHom ≤ 𝒦' := by
        rw [IntermediateField.map_sup]
        refine sup_le_sup ?_ (IntermediateField.normal_iff_forall_map_le.1 inferInstance _)
        rintro _ ⟨y, hy, rfl⟩
        have := (IntermediateField.mem_fixingSubgroup_iff 𝒦 s).1 hs y hy
        change s y ∈ 𝒦
        rwa [this]
      exact h ⟨x, hx, rfl⟩
    have h1 : IntermediateField.fixingSubgroup 𝒦' ≤ IntermediateField.fixingSubgroup 𝒦 :=
      IntermediateField.fixingSubgroup_le le_sup_left
    have h2 : IntermediateField.fixingSubgroup 𝒦' ≤ T.ker :=
      (IntermediateField.fixingSubgroup_le (hle.trans le_sup_right)).trans hFk
    have op' : IsOpen (IntermediateField.fixingSubgroup 𝒦' : Set (PadicHodge.Γ p)) := by
      rw [IntermediateField.fixingSubgroup_sup]
      exact hc.1.1.inter (IntermediateField.fixingSubgroup_isOpen F')
    have L := PadicHodge.local_admissibility_laws p
    obtain ⟨rc, -, -, rh, -⟩ := L.res C.N _ (IntermediateField.fixingSubgroup 𝒦') (at' C r g) (at' C (twist r χ) g) 1 1 op'
      (fun s hs => by rw [inv_one, one_mul, mul_one]; exact h1 hs) (fun s hs => by simpa using T.eq_ker s (h2 hs))
    refine ⟨𝒦', hT.tail ⟨le_sup_left, st⟩, rc hc, fun γ => ?_⟩
    exact ((rh (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ hc))).2 γ _).1 (by rw [mul_one]; exact hht γ)
  · have T := tw hχ hw.1.1
    exact ⟨_, T.isWeilDeligne_twist hw, T.wdIrr hirr⟩

end ArtinAllFieldsProofs.TwistedDualRep.Main
