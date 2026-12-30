import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.CyclicBaseChange
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

section
variable {k k' : Fld} [NumberField k] [NumberField k']

def xv (h : k ≤ k') (v : Pl k) (w : Pl k') (e : und h w = v) : Pt :=
  ⟨k, inferInstance, v, (ptV k' w).P, (ptV k' w).max, by rw [← e]; exact under_eq_placeUnder_of_under (ptV k' w).ov⟩

theorem xv_le_ptV (h : k ≤ k') (v : Pl k) (w : Pl k') (e : und h w = v) : (xv h v w e).IsLocalExtension (ptV k' w) := ⟨h, rfl⟩

theorem classFieldHypotheses_holds : ClassFieldsTheory.S.Hy := ClassFieldsTheory.S.hy ClassFieldsTheory.firstInequality_holds ClassFieldsTheory.heckeFunctionalEquation_holds₃

variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem cycN' (C : CycExt k k' d s σ η) (hd : d.Prime) : CyclicExtensionNormCharacter k k' d σ η := C.cyclicExtensionNormCharacter_of_cycExt ClassFieldsTheory.classFieldTheory_of_reciprocity.gr hd

theorem abG (C : CycExt k k' d s σ η) (hd : d.Prime) : AbG k k' := (LocalCoefficients.BaseChangeRankOne.cyc_gal (cycN' C hd)).2.2.2.1

theorem loc_eq_one_iff (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) (w : Pl k') (e : und C.le w = v)
    (b : (ptV k v).Kˣ) : η.loc v b = 1 ↔ b ∈ (xv C.le v w e).LocalNormGroup (ptV k' w) := by
  rw [Hecke.loc_apply, ← LocalCoefficients.BaseChangeRankOne.atI_eq_jI, ← MonoidHom.mem_ker, (LocalCoefficients.BaseChangeRankOne.ker_eq (cycN' C hd)).1]
  exact ClassFieldsTheory.S.loc_a classFieldHypotheses_holds (xv_le_ptV C.le v w e) (abG C hd) b

theorem chi_cont {χ : Gal k →* ℂˣ} (h : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal k') [FiniteDimensional ℚ k'] :
    Continuous χ := by
  have o : IsOpen (Gal k' : Set G) := IntermediateField.fixingSubgroup_isOpen k'
  exact continuous_of_continuousAt_one χ (by
    refine (continuousAt_const (y := 1)).congr ?_
    filter_upwards [(o.preimage continuous_subtype_val).mem_nhds (one_mem (Gal k'))] with g hg
    exact ((h g).2 hg).symm)

theorem loc_pow (C : CycExt k k' d s σ η) (v : Pl k) : η.loc v ^ d = 1 := by
  obtain ⟨χ, hχ, hη⟩ := C.eta
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have c := chi_cont hχ
  ext b
  rw [MonoidHom.pow_apply, Hecke.loc_apply, hη]
  obtain ⟨g, hg⟩ := WeilDeligneTheory.F.toAb_surj (globalArtinMap₂ k (localIdeleEmbedding₂ v b))
  rw [WeilDeligneTheory.F.hecke_spec c _ g hg, inv_pow, ← map_pow]
  have : χ (g ^ d) = 1 := (hχ _).2 ((hξ _).1 (by
    rw [map_pow]
    show Multiplicative.ofAdd (d • (ξ g).toAdd) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl))
  rw [this, inv_one]; rfl

end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem relfinrank_cyc (C : CycExt k k' d s σ η) (hd : d.Prime) : k.relfinrank k' = d :=
  (CharactersWithLocalConditions.relfinrank_eq C.le).1.trans (LocalCoefficients.BaseChangeRankOne.cyc_gal (cycN' C hd)).2.2.2.2.2

theorem finrank_cyc (C : CycExt k k' d s σ η) (hd : d.Prime) :
    (letI := (incl C.le).toAlgebra; Module.finrank k k') = d := by
  have H := LocalCoefficients.BaseChangeRankOne.cyc_gal (cycN' C hd)
  letI := (incl C.le).toAlgebra
  obtain ⟨hG, hs, o, -⟩ := H
  have : FiniteDimensional k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
  exact (IsGalois.card_aut_eq_finrank _ _).symm.trans ((orderOf_eq_card_of_forall_mem_zpowers hs).symm.trans o)

theorem cycQ_D (C : CycExt k k' d s σ η) (hd : d.Prime) (P : Ideal Zb) :
    ClassFieldsTheory.IsCyclicQuotient₂ (AutomorphyLiftingStatement.loc k P) (AutomorphyLiftingStatement.loc k' P) := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  haveI : Fact d.Prime := ⟨hd⟩
  by_cases hall : ∀ g ∈ AutomorphyLiftingStatement.loc k P, g ∈ Gal k'
  · exact ⟨1, one_mem _, fun g hg => ⟨0, by rw [zpow_zero, inv_one, one_mul]; exact ⟨hg.1, hall g hg⟩⟩⟩
  push Not at hall
  obtain ⟨τ, hτ, hτn⟩ := hall
  refine ⟨τ, hτ, fun g hg => ?_⟩
  set c := (ξ ⟨τ, hτ.2⟩).toAdd with hc'
  have hc : c ≠ 0 := fun h0 => hτn ((hξ ⟨τ, hτ.2⟩).1 (by rw [← ofAdd_toAdd (ξ _), ← hc', h0]; rfl))
  set a := (ξ ⟨g, hg.2⟩).toAdd with ha'
  set n : ℕ := (a * c⁻¹ : ZMod d).val
  refine ⟨n, ⟨(Dec P).mul_mem ((Dec P).inv_mem ((Dec P).zpow_mem hτ.1 _)) hg.1, ?_⟩⟩
  have m : ((⟨τ, hτ.2⟩ : Gal k) ^ (n : ℤ))⁻¹ * ⟨g, hg.2⟩ ∈ ξ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, zpow_natCast, ← ofAdd_toAdd (ξ ⟨τ, _⟩),
      ← ofAdd_toAdd (ξ ⟨g, _⟩), ← hc', ← ha', ← ofAdd_nsmul, ← ofAdd_neg, ← ofAdd_add, nsmul_eq_mul,
      ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc, mul_one, neg_add_cancel]
    rfl
  have := (hξ _).1 m
  simpa using this

theorem local_degree_eq_index_ker (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) (w : Pl k') (e : und C.le w = v) (f : (ptV k v).K →+* (ptV k' w).K)
    (hf : WeilDeligneTheory.F.Ex (incl C.le) f) :
    (letI := f.toAlgebra; Module.finrank (ptV k v).K (ptV k' w).K) = (η.loc v).ker.index := by
  have l : (xv C.le v w e).IsLocalExtension (ptV k' w) := xv_le_ptV C.le v w e
  have ab := abG C hd
  have nrm : ∀ g ∈ (xv C.le v w e).D, ∀ h ∈ (ptV k' w).D, g * h * g⁻¹ ∈ (ptV k' w).D := fun g hg h hh => by
    refine ⟨(Dec _).mul_mem ((Dec _).mul_mem hg.1 (l.2 ▸ hh.1)) ((Dec _).inv_mem hg.1), ?_⟩
    have := (Gal k').mul_mem (ab.2.2 g hg.2 h (CharactersWithLocalConditions.Gal_anti C.le hh.2)) hh.2
    have h2 : g * h * g⁻¹ ∈ Gal k' := by simpa [mul_assoc] using this
    exact h2
  have isExt : (xv C.le v w e).IsExt (ptV k' w) f := ⟨hf.1, fun a b hab => by
    have : b = incl C.le a := Subtype.ext hab.symm
    rw [this]; exact hf.2 a⟩
  obtain ⟨hgal, r, rs, rk, -, -⟩ := ClassFieldsTheory.locGal _ _ l nrm f isExt
  have xab : (xv C.le v w e).Ab (ptV k' w) := ⟨l, fun a ha b hb => ⟨(Dec _).mul_mem ((Dec _).mul_mem ((Dec _).mul_mem ha.1 hb.1)
    ((Dec _).inv_mem ha.1)) ((Dec _).inv_mem hb.1), ab.2.2 a ha.2 b hb.2⟩⟩
  have cyc := ClassFieldsTheory.locCyc ClassFieldsTheory.herbrandQuotientProperties_holds _ _ xab (cycQ_D C hd (ptV k' w).P)
  have nm := (ClassFieldsTheory.locNm _ _ l).1
  letI := f.toAlgebra
  haveI := hf.fin
  have e1 : Module.finrank (ptV k v).K (ptV k' w).K = (ptV k' w).D.relIndex (xv C.le v w e).D := by
    have hk : r.ker = (ptV k' w).D.subgroupOf (xv C.le v w e).D := Subgroup.ext fun g => by
      rw [MonoidHom.mem_ker, rk, Subgroup.mem_subgroupOf]
    have i1 : IsGalois (ptV k v).K (ptV k' w).K := hgal
    have i2 : FiniteDimensional (ptV k v).K (ptV k' w).K := hf.fin
    have c1 := @IsGalois.card_aut_eq_finrank (ptV k v).K _ (ptV k' w).K _ _ i2 i1
    rw [← c1, Subgroup.relIndex, ← hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 rs, Subgroup.card_top]
    rfl
  rw [e1, ← cyc]
  congr 1
  ext b
  rw [SetLike.mem_coe.symm, nm, MonoidHom.mem_ker]
  exact (loc_eq_one_iff C hd v w e b).symm

end
end AutomorphicTensorProduct
end
end
