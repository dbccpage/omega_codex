import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
noncomputable section
namespace ArtinSoluble.X.Fr
open NumberField IsDedekindDomain CharactersWithLocalConditions
open LocalCorrespondence (LF Ext lf Pre)
open WeilDeligneTheory (Pt)
open scoped Pointwise
namespace PrescribedCompletions
variable {x z u : Pt} {y : LF}

def HasCompletion₂ (e : Ext (lf x.v) y) (z : Pt) : Prop := ∃ c : z.K ≃+* y.K, Continuous c ∧
  ∀ (a : x.k) (b : z.k), (a : Qb) = b → c (algebraMap z.k z.K b) = e.f (algebraMap x.k x.K a)

theorem exists_equiv (le : z.IsLocalExtension u) (h : z.D = u.D) : ∃ f : z.K ≃+* u.K, z.IsExt u f ∧ Continuous f.symm := by
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext z u le
  obtain ⟨_, r, s, k, -⟩ := ClassFieldsTheory.locGal z u le (fun g a _ b => mul_mem (mul_mem (h.le a) b) (inv_mem (h.le a))) f hf
  let _ := f.toAlgebra
  have bij : Function.Bijective f := ⟨f.injective, fun b => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := z.K) b).2
    (s.forall.2 fun g => by rw [(k g).2 (h.le g.2)]; rfl)⟩
  exact ⟨.ofBijective f bij, hf, (LocalCorrespondence.model_aux_statement_holds (lf z.v) (lf u.v) (.ofBijective f bij) hf.1).symm.cont⟩

theorem is_iff (e : Ext (lf x.v) y) (lx : x.k ≤ z.k) (le : z.IsLocalExtension u) (h : z.D = u.D) : HasCompletion₂ e z ↔ HasCompletion₂ e u := by
  obtain ⟨f, ⟨f1, f2⟩, f3⟩ := exists_equiv le h
  constructor <;> rintro ⟨c, c1, c2⟩
  · exact ⟨f.symm.trans c, c1.comp f3, fun a b h => (congrArg c (f.symm_apply_eq.2 (f2 ⟨a, lx a.2⟩ b h).symm)).trans (c2 a _ rfl)⟩
  · exact ⟨f.trans c, c1.comp f1, fun a b h => (congrArg c (f2 b ⟨b, le.1 b.2⟩ rfl)).trans (c2 a _ h)⟩

theorem exists_pt (x : Pt) (e : Ext (lf x.v) y) : ∃ z, x.IsLocalExtension z ∧ HasCompletion₂ e z ∧
    ((letI := e.f.toAlgebra; IsGalois (lf x.v).K y.K) → ∀ g ∈ x.D, ∀ h ∈ z.D, g * h * g⁻¹ ∈ Gal z.k) := by
  obtain ⟨ι, P⟩ := LocalCorrespondence.dw4.1 (lf x.v) x (.refl _) (LocalCorrespondence.model_aux_statement_holds (lf x.v) (lf x.v) (.refl _) continuous_id)
  obtain ⟨z, c, le, Q⟩ : ∃ z c, x.IsLocalExtension z ∧ Pre y z c (e.up ι) := by
    obtain ⟨z, c, t⟩ := LocalCorrespondence.dw4.2 y
    obtain ⟨κ, Q⟩ := LocalCorrespondence.dw4.1 y z c t
    obtain ⟨z, _, _, _, -, -, Q⟩ := LocalCorrespondence.Fin0.mv _ _ _ _ (e.up ι) Q
    obtain ⟨z, c, le, -, -, Q, -⟩ := LocalCorrespondence.Fin0.finite_extension_statement_holds LocalCorrespondence.dic.ov _ _ e _ _ _ _ _ P Q
    exact ⟨z, c, le, Q⟩
  refine ⟨z, le, ⟨c, Q.tp.cont, fun a b h => (algebraMap y.K y.Kb).injective ?_⟩, fun gal g hg h hh => ?_⟩
  · rw [← Q.alg, ← e.comm, ← h]; exact congrArg e.b (P.alg a)
  have lift {y z c ι} (P : Pre y z c ι) {g} (m : g ∈ z.D) : ∃ γ : y.Kb ≃ₐ[y.K] y.Kb, ∀ a, ι (g a) = γ (ι a) := by
    obtain ⟨r, k, -⟩ := LocalCorrespondence.Fin0.dw1 _ _ _ _ P
    exact ⟨r.symm ⟨g, m⟩, fun a => by rw [← k, r.apply_symm_apply]⟩
  obtain ⟨⟨γ, hγ⟩, η, hη⟩ := And.intro (lift P (inv_mem hg)) (lift Q hh)
  have normal (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [IsGalois K L] (j : L →+* M)
      (h : ∀ a, algebraMap K M a = j (algebraMap K L a)) (γ : M ≃ₐ[K] M) (a : L) : ∃ b, j b = γ (j a) :=
    let _ := j.toAlgebra
    have : IsScalarTower K L M := .of_algebraMap_eq h
    ⟨_, γ.restrictNormal_commutes L a⟩
  let _ := e.f.toAlgebra
  intro (a : z.k)
  obtain ⟨b, hb⟩ := normal (lf x.v).K y.K _ (e.b.symm.toRingHom.comp (algebraMap y.K y.Kb)) (fun a => e.b.eq_symm_apply.2 (e.comm a)) γ
    (c (algebraMap z.k z.K a))
  have : algebraMap y.K y.Kb b = e.up ι (g⁻¹ a) :=
    e.b.symm_apply_eq.1 (hb.trans ((congrArg γ (e.b.symm_apply_eq.2 (Q.alg a).symm)).trans (hγ a).symm))
  have : h (g⁻¹ a) = g⁻¹ a := (e.up ι).injective (by rw [hη, ← this, η.commutes])
  exact (congrArg g this).trans (g.apply_symm_apply _)

theorem exists_galois_map_place_of_under_eq {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M] (w u : RamanujanSelberg.Pl M)
    (h : w.asIdeal.under (𝓞 F) = u.asIdeal.under (𝓞 F)) : ∃ σ : M ≃ₐ[F] M, WeilDeligneTheory.F.PlaceLiesOverAlong₂ σ.toRingEquiv.toRingHom w u := by
  obtain ⟨σ, e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 M) (M ≃ₐ[F] M) w.asIdeal u.asIdeal h
  exact ⟨σ, by rw [WeilDeligneTheory.F.PlaceLiesOverAlong₂, e]; exact Ideal.ext fun a => Ideal.smul_mem_pointwise_smul_iff (a := σ) (x := a)⟩

end PrescribedCompletions

theorem grunwaldWangSoluble_holds : ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble := by
  intro F _ S y e gal
  choose z le is nm using fun v => PrescribedCompletions.exists_pt (WeilDeligneTheory.ptV F v) (e v)
  have ov (v) : (z v).P.under (𝓞 F) = v.asIdeal := (le v).2 ▸ (WeilDeligneTheory.ptV F v).ov
  obtain ⟨M, ⟨h, fd, nor, sol⟩, -, hM, -⟩ := WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂ F F inferInstance ⟨le_rfl, fun _ a _ b => mul_mem (mul_mem a b) (inv_mem a)⟩
    S ∅ (fun v => (z v).P) (fun v => (z v).k) (fun _ => True) fun v m => ⟨(z v).max, ov v, (le v).1, (z v).fd, fun g a h b =>
      Subgroup.mem_inf.2 ⟨mul_mem (mul_mem a.1 b.1) (inv_mem a.1), nm v (gal v m) g (by rw [Pt.D, (le v).2]; exact a) h b⟩⟩
  have nf : NumberField M := { to_finiteDimensional := fd }
  obtain ⟨g, r, surj, -, ker⟩ := ClassFieldsTheory.I.gal_res (k := F) (L := M) ⟨h, fun g a k b => nor.conj_mem ⟨k, Gal_anti h b⟩ b ⟨g, a⟩⟩
  let _ : Algebra F M := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsGalois F M := g
  refine ⟨M, nf, h, g, solvable_of_surjective
    (QuotientGroup.lift_surjective_of_surjective ((Gal M).subgroupOf (Gal F)) r surj fun g m => (ker g).2 m), fun v m w hw => ?_⟩
  have := (z v).fd
  let a := WeilDeligneTheory.ptP M fd (z v).P (z v).max
  let b := WeilDeligneTheory.ptP (M ⊔ (z v).k) inferInstance (z v).P (z v).max
  have d : (z v).D = b.D := by
    change AutomorphyLiftingStatement.loc _ _ = AutomorphyLiftingStatement.loc (M ⊔ (z v).k) (z v).P
    rw [AutomorphyLiftingStatement.loc, AutomorphyLiftingStatement.loc, show Gal (M ⊔ (z v).k) = Gal M ⊓ Gal (z v).k from IntermediateField.fixingSubgroup_sup, inf_inf_distrib_left]
    exact (inf_eq_right.2 (hM v m).ge).symm
  obtain ⟨c, c1, c2⟩ := (PrescribedCompletions.is_iff (x := WeilDeligneTheory.ptV F v) (z := a) (u := b) (e v) h ⟨le_sup_left, rfl⟩ ((hM v m).trans d)).2
    ((PrescribedCompletions.is_iff (x := WeilDeligneTheory.ptV F v) (u := b) (e v) (le v).1 ⟨le_sup_right, rfl⟩ d).1 (is v))
  obtain ⟨σ, o⟩ := PrescribedCompletions.exists_galois_map_place_of_under_eq (F := F) (M := M) w a.v
    ((congrArg HeightOneSpectrum.asIdeal hw).trans (Eq.symm (WeilDeligneTheory.F.liesOver_inclusion_of_le (x := WeilDeligneTheory.ptV F v) (y := a) ⟨h, (le v).2⟩)))
  obtain ⟨f, f1, f2⟩ : ∃ f : (lf w).K ≃+* a.K, Continuous f ∧ ∀ t : M, f (algebraMap M (lf w).K t) = algebraMap a.k a.K (σ t) := o.equiv
  exact ⟨f.trans c, c1.comp f1, fun t => (congrArg c (f2 (algebraMap F M t))).trans (c2 t _ (congrArg Subtype.val (σ.commutes t)).symm)⟩

end ArtinSoluble.X.Fr
