import Mathlib
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianFiniteFlatAbelianScheme
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SpecializationData
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
section
open IsLocalRing
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSchemeReduction

theorem exists_algHom_lift_residue_of_finite_flat {O K C : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] [IsAlgClosed K] [CommRing C] [Algebra O C] [Module.Finite O C] [Module.Flat O C]
    (h : C →ₐ[O] ResidueField O) : ∃ h' : C →ₐ[O] O, ∀ c, residue O (h' c) = h c := by
  have : IsIntegrallyClosed O := inferInstance
  let q : Ideal C := RingHom.ker h.toRingHom
  have hq : q.IsPrime := RingHom.ker_isPrime _
  have hov : q.LiesOver (maximalIdeal O) := by
    refine ⟨?_⟩
    ext a
    simp only [Ideal.under, Ideal.mem_comap, q, RingHom.mem_ker]
    have : h.toRingHom (algebraMap O C a) = residue O a := h.commutes a
    rw [this, residue_eq_zero_iff]
  obtain ⟨q₀, hle, hp, ho⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := ⊥) (q := maximalIdeal O) q bot_le
  have hc : q₀.comap (algebraMap O C) = ⊥ := ho.over.symm
  let D := C ⧸ q₀
  have hinj : Function.Injective (algebraMap O D) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ q₀.comap (algebraMap O C) := by
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]; exact ha
    rwa [hc] at this
  have : FaithfulSMul O D := (faithfulSMul_iff_algebraMap_injective O D).2 hinj
  have : Algebra.IsIntegral O D := inferInstance
  let f : D →ₐ[O] K := IsAlgClosed.lift
  have hfi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have hb : RingHom.ker f.toRingHom = ⊥ := by
      apply Ideal.eq_bot_of_comap_eq_bot (R := O)
      ext a
      simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
      have : f.toRingHom (algebraMap O D a) = algebraMap O K a := f.commutes a
      rw [this]
      exact map_eq_zero_iff _ (IsFractionRing.injective O K)
    have : d ∈ RingHom.ker f.toRingHom := hd
    rwa [hb] at this
  have hint : ∀ d, ∃ a : O, algebraMap O K a = f d := fun d =>
    IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral d).map f)
  choose u hu using hint
  have hOK := IsFractionRing.injective O K
  let g : D →ₐ[O] O :=
    { toFun := u
      map_one' := hOK (by rw [hu, map_one, map_one])
      map_mul' := fun a b => hOK (by rw [hu, map_mul, map_mul, hu, hu])
      map_zero' := hOK (by rw [hu, map_zero, map_zero])
      map_add' := fun a b => hOK (by rw [hu, map_add, map_add, hu, hu])
      commutes' := fun a => hOK (by simp [hu]) }
  have hg : Function.Injective g := fun a b hab => hfi (by
    rw [← hu, ← hu]; exact congrArg _ hab)
  refine ⟨g.comp (Ideal.Quotient.mkₐ O q₀), fun c => ?_⟩
  set a := g (Ideal.Quotient.mk q₀ c) with ha
  have hz : c - algebraMap O C a ∈ q₀ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hg
    rw [map_sub, map_sub, map_zero]
    have : g (Ideal.Quotient.mk q₀ (algebraMap O C a)) = a := g.commutes a
    rw [this, ← ha, sub_self]
  have hz' : h (c - algebraMap O C a) = 0 := hle hz
  rw [map_sub, sub_eq_zero, h.commutes] at hz'
  exact hz'.symm
end AbelianSchemeReduction
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing TensorProduct
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSchemeReduction
abbrev specMapOfRingHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom φ)

theorem spr_comp_spr {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    specMapOfRingHom a ≫ specMapOfRingHom b = specMapOfRingHom (a.comp b) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

section ring
variable {R O C : Type} [CommRing R] [CommRing O] [IsDomain O] [ValuationRing O] [Algebra R O] [CommRing C]

theorem exists_ringHom_lift_residue (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [IsAlgClosed K] (φ : R →+* C) (hf : φ.Finite) (hl : φ.Flat) (u : C →+* ResidueField O)
    (hu : u.comp φ = algebraMap R (ResidueField O)) :
    ∃ v : C →+* O, v.comp φ = algebraMap R O ∧ (residue O).comp v = u := by
  let := φ.toAlgebra
  have : Module.Finite R C := hf
  have : Module.Flat R C := hl
  let u' : C →ₐ[R] ResidueField O := { u with commutes' := fun r => RingHom.congr_fun hu r }
  let h : O ⊗[R] C →ₐ[O] ResidueField O :=
    Algebra.TensorProduct.lift (Algebra.ofId O _) u' (fun _ _ => mul_comm _ _)
  obtain ⟨h', hh⟩ := exists_algHom_lift_residue_of_finite_flat (K := K) h
  let i : C →ₐ[R] O ⊗[R] C := Algebra.TensorProduct.includeRight
  refine ⟨(h'.restrictScalars R).toRingHom.comp i.toRingHom, ?_, ?_⟩
  · ext r
    have : i (φ r) = algebraMap R (O ⊗[R] C) r := i.commutes r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this]
    exact (h'.restrictScalars R).commutes r
  · ext c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars']
    rw [hh]
    change h (1 ⊗ₜ c) = u c
    exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, _root_.one_mul]; rfl)
end ring

theorem exists_iso_spec_of_finite_flat {R : Type} [CommRing R] {Z : Scheme.{0}} (c : Z ⟶ Spec (CommRingCat.of R)) [IsFinite c] [Flat c] :
    ∃ (C : Type) (_ : CommRing C) (φ : R →+* C) (e : Z ≅ Spec (CommRingCat.of C)),
      e.hom ≫ specMapOfRingHom φ = c ∧ φ.Finite ∧ φ.Flat := by
  have : IsAffine Z := isAffine_of_isAffineHom c
  let φ₀ : CommRingCat.of R ⟶ Γ(Z, ⊤) := (Scheme.ΓSpecIso _).inv ≫ c.appTop
  have hs : Z.isoSpec.hom ≫ Spec.map φ₀ = c := by
    simp only [φ₀, Spec.map_comp]
    change Z.toSpecΓ ≫ _ = c
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have e : Spec.map φ₀ = Z.isoSpec.inv ≫ c := by rw [← hs, Iso.inv_hom_id_assoc]
  refine ⟨Γ(Z, ⊤), inferInstance, φ₀.hom, Z.isoSpec, hs, ?_, ?_⟩
  · have : IsFinite (Spec.map φ₀) := by rw [e]; infer_instance
    exact (IsFinite.SpecMap_iff _).1 this
  · have : Flat (Spec.map φ₀) := by rw [e]; infer_instance
    exact Flat.SpecMap_iff.1 this

section sch
variable {R O : Type} [CommRing R] [CommRing O] [IsDomain O] [ValuationRing O] [Algebra R O]

theorem exists_section_lift_residue_point (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [IsAlgClosed K] {Z : Scheme.{0}} (c : Z ⟶ Spec (CommRingCat.of R)) [IsFinite c] [Flat c]
    (y : Spec (CommRingCat.of (ResidueField O)) ⟶ Z) (hy : y ≫ c = specMapOfRingHom (algebraMap R (ResidueField O))) :
    ∃ z : Spec (CommRingCat.of O) ⟶ Z, z ≫ c = specMapOfRingHom (algebraMap R O) ∧ specMapOfRingHom (residue O) ≫ z = y := by
  obtain ⟨C, _, φ, e, he, hf, hl⟩ := exists_iso_spec_of_finite_flat c
  let u : C →+* ResidueField O := (Spec.preimage (y ≫ e.hom)).hom
  have hu : Spec.map (CommRingCat.ofHom u) = y ≫ e.hom := by
    simp [u]
  have huφ : u.comp φ = algebraMap R (ResidueField O) := by
    have : Spec.map (CommRingCat.ofHom (u.comp φ)) = specMapOfRingHom (algebraMap R (ResidueField O)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hu, Category.assoc, he, hy]
    simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  obtain ⟨v, hv, hv'⟩ := exists_ringHom_lift_residue (O := O) K φ hf hl u huφ
  refine ⟨specMapOfRingHom v ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, ← hv, spr_comp_spr]
  · rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hv', hu, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

theorem nsmul_eq_comp_schemeNsmul {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{0}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    (G.nsmul t n x).1 = x.1 ≫ G.schemeNsmul n := by
  have h := G.nsmul_natural f t x.1 x.2 n idPoint
  have e : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (idPoint : SchemeHomOver f f) = x :=
    Subtype.ext (Category.comp_id _)
  rw [e] at h
  rw [← h]; rfl

theorem one_eq {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{0}}
    (t : T ⟶ Spec (CommRingCat.of R)) : (G.one t).1 = t ≫ (G.one (𝟙 _)).1 := by
  rw [← G.one_natural (𝟙 _) t t (Category.comp_id t)]; rfl

variable {g : ℕ} (A : AV R g)

theorem vc (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra R K] [IsScalarTower R O K]
    (x : A.L.AlgPoints A.hc K) :
    ∃! y : A.L.AlgPoints A.hc O, AlgPoints.map (IsScalarTower.toAlgHom R O K) y = x := by
  have := A.ab.proper
  have hv : ValuativeCriterion A.f := by
    have := (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper A.f) :
      (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) A.f)
    exact this.1.1.1
  have w : (AlgPoints.toPoint x).1 ≫ A.f = specMapOfRingHom (algebraMap O K) ≫ specMapOfRingHom (algebraMap R O) := by
    rw [(AlgPoints.toPoint x).2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let S : ValuativeCommSq A.f := ⟨O, K, (AlgPoints.toPoint x).1, specMapOfRingHom (algebraMap R O), ⟨w⟩⟩
  obtain ⟨u⟩ := hv S
  refine ⟨AlgPoints.ofPoint ⟨u.default.l, u.default.fac_right⟩,
    AlgPoints.toPoint_injective (Subtype.ext u.default.fac_left), fun y hy => ?_⟩
  have h1 : specMapOfRingHom (algebraMap O K) ≫ (AlgPoints.toPoint y).1 = (AlgPoints.toPoint x).1 := by
    rw [← hy]; rfl
  have := u.uniq ⟨(AlgPoints.toPoint y).1, h1, (AlgPoints.toPoint y).2⟩
  exact AlgPoints.toPoint_injective (Subtype.ext (congrArg CommSq.LiftStruct.l this))

theorem tors_lift (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [IsAlgClosed K] [IsNoetherianRing R]
    (n : ℕ) (hn : n ≠ 0) (y : A.L.AlgPoints A.hc (ResidueField O)) (hy : n • y = 0) :
    ∃ z : A.L.AlgPoints A.hc O, n • z = 0 ∧ AlgPoints.map (IsScalarTower.toAlgHom R O (ResidueField O)) z = y := by
  have := A.sm
  obtain ⟨h1, h2, -⟩ := isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle A.L A.hc A.ab g n hn
  set t := specMapOfRingHom (algebraMap R (ResidueField O)) with ht
  set tO := specMapOfRingHom (algebraMap R O) with htO
  set e := (A.L.one (𝟙 (Spec (CommRingCat.of R)))).1 with he
  have hy' : (AlgPoints.toPoint y).1 ≫ A.L.schemeNsmul n = t ≫ e := by
    have := congrArg Subtype.val ((AlgPoints.nsmul_eq_zero_iff n y).1 hy)
    rwa [nsmul_eq_comp_schemeNsmul, one_eq] at this
  obtain ⟨z, hz, hz'⟩ := exists_section_lift_residue_point (O := O) K (A.L.schemeKerStr n) (pullback.lift _ _ hy') (pullback.lift_snd _ _ _)
  have hfs : pullback.fst (A.L.schemeNsmul n) e ≫ A.f = pullback.snd _ _ := by
    calc _ = pullback.fst (A.L.schemeNsmul n) e ≫ A.L.schemeNsmul n ≫ A.f := by rw [A.L.schemeNsmul_over]
      _ = _ := by rw [← Category.assoc, pullback.condition, Category.assoc,
        (A.L.one (𝟙 (Spec (CommRingCat.of R)))).2, Category.comp_id]
  let z' : SchemeHomOver tO A.f := ⟨z ≫ pullback.fst _ _, by rw [Category.assoc, hfs]; exact hz⟩
  refine ⟨AlgPoints.ofPoint z', (AlgPoints.nsmul_eq_zero_iff n _).2 (Subtype.ext ?_), AlgPoints.toPoint_injective (Subtype.ext ?_)⟩
  · rw [nsmul_eq_comp_schemeNsmul, one_eq]
    change (z ≫ pullback.fst _ _) ≫ _ = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ e) hz
  · change specMapOfRingHom (residue O) ≫ z ≫ pullback.fst _ _ = _
    rw [← Category.assoc, hz', pullback.lift_fst]
end sch
end AbelianSchemeReduction
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSchemeReduction

section red
variable {R O : Type} [CommRing R] [CommRing O] [IsDomain O] [ValuationRing O] [Algebra R O] {g : ℕ} (A : AV R g)
  (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra R K] [IsScalarTower R O K]

def eK : A.L.AlgPoints A.hc O ≃+ A.L.AlgPoints A.hc K :=
  AddEquiv.ofBijective (AlgPoints.map (IsScalarTower.toAlgHom R O K)) ⟨fun a b h =>
    (vc A K (AlgPoints.map (IsScalarTower.toAlgHom R O K) a)).unique rfl h.symm,
    fun x => (vc A K x).exists⟩

def rd : A.L.AlgPoints A.hc K →+ A.L.AlgPoints A.hc (ResidueField O) :=
  (AlgPoints.map (IsScalarTower.toAlgHom R O (ResidueField O))).comp (eK (O := O) A K).symm.toAddMonoidHom

theorem reduction_map_integral_point (z : A.L.AlgPoints A.hc O) : rd A K (AlgPoints.map (IsScalarTower.toAlgHom R O K) z) =
    AlgPoints.map (IsScalarTower.toAlgHom R O (ResidueField O)) z := by
  have : (eK (O := O) A K).symm (AlgPoints.map (IsScalarTower.toAlgHom R O K) z) = z :=
    (eK (O := O) A K).symm_apply_apply z
  simp only [rd, AddMonoidHom.comp_apply]
  exact congrArg _ this

theorem reduction_map_comm (sK : K →ₐ[R] K) (so : O →ₐ[R] O) (sk : ResidueField O →ₐ[R] ResidueField O)
    (h1 : sK.comp (IsScalarTower.toAlgHom R O K) = (IsScalarTower.toAlgHom R O K).comp so)
    (h2 : sk.comp (IsScalarTower.toAlgHom R O (ResidueField O)) = (IsScalarTower.toAlgHom R O (ResidueField O)).comp so)
    (x : A.L.AlgPoints A.hc K) : rd A K (AlgPoints.map sK x) = AlgPoints.map sk (rd A K x) := by
  obtain ⟨z, rfl⟩ := (eK (O := O) A K).surjective x
  change rd A K (AlgPoints.map sK (AlgPoints.map _ z)) = AlgPoints.map sk (rd A K (AlgPoints.map _ z))
  have e1 : AlgPoints.map sK (AlgPoints.map (IsScalarTower.toAlgHom R O K) z) =
      AlgPoints.map (IsScalarTower.toAlgHom R O K) (AlgPoints.map so z) := by
    rw [← AddMonoidHom.comp_apply, ← AlgPoints.map_comp, h1, AlgPoints.map_comp]; rfl
  rw [e1, reduction_map_integral_point, reduction_map_integral_point, ← AddMonoidHom.comp_apply, ← AlgPoints.map_comp, ← AddMonoidHom.comp_apply,
    ← AlgPoints.map_comp, h2]
end red

theorem inj_abs {M N : Type} [AddCommGroup M] [AddCommGroup N] (r : M →+ N) (Q : ℕ → Prop)
    (h0 : ¬ Q 0) (hm : ∀ a b, Q (a * b) → Q a ∧ Q b)
    (hl : ∀ l : ℕ, l.Prime → Q l → Finite (Submodule.torsionBy ℤ M (l : ℤ)) ∧
      Nat.card (Submodule.torsionBy ℤ M (l : ℤ)) = Nat.card (Submodule.torsionBy ℤ N (l : ℤ)))
    (sur : ∀ n : ℕ, n ≠ 0 → ∀ y : N, n • y = 0 → ∃ x : M, n • x = 0 ∧ r x = y) :
    ∀ n : ℕ, Q n → ∀ x : M, n • x = 0 → r x = 0 → x = 0 := by
  intro n
  induction n using Nat.recOnMul with
  | zero => exact fun h => (h0 h).elim
  | one => exact fun _ x h _ => by simpa using h
  | prime l hp =>
    intro hQ x hx hr
    have hp' : l.Prime := hp
    obtain ⟨hf, hc⟩ := hl l hp' hQ
    have mem : ∀ {G : Type} [AddCommGroup G] (w : G), w ∈ Submodule.torsionBy ℤ G (l : ℤ) ↔ l • w = 0 := by
      intro G _ w; rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
    let f : Submodule.torsionBy ℤ M (l : ℤ) → Submodule.torsionBy ℤ N (l : ℤ) := fun w =>
      ⟨r w, (mem _).2 (by rw [← map_nsmul, (mem _).1 w.2, map_zero])⟩
    have hs : Function.Surjective f := fun y => by
      obtain ⟨w, hw, hy⟩ := sur l hp'.ne_zero y ((mem _).1 y.2)
      exact ⟨⟨w, (mem _).2 hw⟩, Subtype.ext hy⟩
    have hb := (hs.bijective_of_nat_card_le hc.le).1
    have := @hb ⟨x, (mem _).2 hx⟩ 0 (Subtype.ext (by simpa [f] using hr))
    exact congrArg Subtype.val this
  | mul a b iha ihb =>
    intro hQ x hx hr
    obtain ⟨qa, qb⟩ := hm a b hQ
    refine ihb qb x ?_ hr
    refine iha qa (b • x) ?_ (by rw [map_nsmul, hr, smul_zero])
    rw [smul_smul]; exact hx
end AbelianSchemeReduction
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw EtaleCohomologyTheory.Van.Tr UnitaryShimuraModels.AffineOrdinaryLocusAux
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSchemeReduction
section spec
variable (P : Ideal Zb) [P.IsMaximal]

theorem rat_mem (s : ℚ) (hd : ((s.den : ℕ) : Zb) ∉ P) : algebraMap ℚ Qb s ∈ VS P := by
  obtain ⟨w, hw⟩ := (IsLocalization.map_units (UnitarySimilitudeShimura.ClosureValuationRing P) (⟨((s.den : ℕ) : Zb), hd⟩ : P.primeCompl)).exists_right_inv
  have h1 := congrArg (UnitarySimilitudeShimura.ClosureValuationRing.toQ P) hw
  rw [map_mul, map_one] at h1
  have h2 : UnitarySimilitudeShimura.ClosureValuationRing.toQ P (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) ((s.den : ℕ) : Zb)) = (s.den : Qb) := by simp
  rw [h2] at h1
  have h3 : algebraMap ℚ Qb s * (s.den : Qb) = s.num := by
    rw [← map_natCast (algebraMap ℚ Qb), ← map_mul, Rat.mul_den_eq_num, map_intCast]
  refine ⟨(s.num : UnitarySimilitudeShimura.ClosureValuationRing P) * w, ?_⟩
  rw [map_mul, map_intCast, ← h3, _root_.mul_assoc, h1, _root_.mul_one]

theorem exPsi {R : Subalgebra ℤ ℚ} {S : Finset ℚ} (hS : Algebra.adjoin ℤ (S : Set ℚ) = R)
    (hd : ∀ s ∈ S, ((s.den : ℕ) : Zb) ∉ P) : ∃ ψ : R →+* UnitarySimilitudeShimura.ClosureValuationRing P, (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).comp ψ = algebraMap R Qb := by
  have hm' : ∀ r ∈ Algebra.adjoin ℤ (S : Set ℚ), algebraMap ℚ Qb r ∈ VS P := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => exact rat_mem P x (hd x hx)
    | algebraMap z => simpa using intCast_mem (VS P) z
    | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
  have hm : ∀ r : R, algebraMap R Qb r ∈ VS P := fun r => hm' r.1 (hS ▸ r.2)
  refine ⟨((eqv P).symm : VS P →+* UnitarySimilitudeShimura.ClosureValuationRing P).comp ((algebraMap R Qb).codRestrict (VS P) hm), ?_⟩
  ext r
  exact congrArg Subtype.val ((eqv P).apply_symm_apply ((algebraMap R Qb).codRestrict (VS P) hm r))

theorem ringHom_algebraMap_subalgebra_rat {R : Subalgebra ℤ ℚ} {k : Type} [Field k] [Algebra R k] (τ : k →+* k) (r : R) :
    τ (algebraMap R k r) = algebraMap R k r := by
  have e : ((r.1.den : ℕ) : R) * r = (r.1.num : R) := Subtype.ext (by push_cast; exact Rat.den_mul_eq_num _)
  have e' : ((r.1.den : ℕ) : k) * algebraMap R k r = (r.1.num : k) := by
    have := congrArg (algebraMap R k) e
    simpa using this
  have hd : ((r.1.den : ℕ) : k) ≠ 0 := fun h => by
    have hn : (r.1.num : k) = 0 := by rw [← e', h, zero_mul]
    have hc : IsCoprime (r.1.num : ℤ) ((r.1.den : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact r.1.reduced
    obtain ⟨a, b, hab⟩ := hc
    have := congrArg (Int.castRingHom k) hab
    simp [hn, h] at this
  have := congrArg τ e'
  rw [map_mul, map_natCast, map_intCast] at this
  exact mul_left_cancel₀ hd (this.trans e'.symm)

theorem residueMap_eq_zero_iff_mem {z : Zb} : piP P z = 0 ↔ z ∈ P := by
  rw [piP, RingHom.comp_apply, residue_eq_zero_iff]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (UnitarySimilitudeShimura.ClosureValuationRing P) P z

theorem toQ_alg (z : Zb) : UnitarySimilitudeShimura.ClosureValuationRing.toQ P (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) z) = algebraMap Zb Qb z :=
  IsLocalization.lift_eq _ _

variable {R : Subalgebra ℤ ℚ} [Algebra R (UnitarySimilitudeShimura.ClosureValuationRing P)] [IsScalarTower R (UnitarySimilitudeShimura.ClosureValuationRing P) Qb] {g : ℕ} (A : AV R g)

theorem galois (s : G) (σ : UnitarySimilitudeShimura.primeResidueField P →ₐ[R] UnitarySimilitudeShimura.primeResidueField P) (hσ : ∀ z : Zb, σ (piP P z) = piP P (s • z)) (x : A.Pt Qb) :
    rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb (A.act s x) = A.mp σ (rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb x) := by
  let f : Zb →+* Zb := MulSemiringAction.toRingHom G Zb s
  have hP : P = P.comap f := by
    ext z
    rw [Ideal.mem_comap, ← residueMap_eq_zero_iff_mem, ← residueMap_eq_zero_iff_mem]
    change _ ↔ piP P (s • z) = 0
    rw [← hσ]
    exact (map_eq_zero σ).symm
  let so0 : UnitarySimilitudeShimura.ClosureValuationRing P →+* UnitarySimilitudeShimura.ClosureValuationRing P := Localization.localRingHom P P f hP
  have h1 : (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).comp so0 = (s : Qb →+* Qb).comp (UnitarySimilitudeShimura.ClosureValuationRing.toQ P) := by
    refine IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun z => ?_)
    simp only [RingHom.comp_apply, so0, Localization.localRingHom_to_map, toQ_alg]
    rfl
  have h2 : (residue (UnitarySimilitudeShimura.ClosureValuationRing P)).comp so0 = σ.toRingHom.comp (residue (UnitarySimilitudeShimura.ClosureValuationRing P)) := by
    refine IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun z => ?_)
    simp only [RingHom.comp_apply, so0, Localization.localRingHom_to_map]
    exact (hσ z).symm
  let so : UnitarySimilitudeShimura.ClosureValuationRing P →ₐ[R] UnitarySimilitudeShimura.ClosureValuationRing P := { so0 with
    commutes' := fun r => toQ_inj P (by
      have e : UnitarySimilitudeShimura.ClosureValuationRing.toQ P (algebraMap R (UnitarySimilitudeShimura.ClosureValuationRing P) r) = algebraMap R Qb r :=
        (IsScalarTower.algebraMap_apply R (UnitarySimilitudeShimura.ClosureValuationRing P) Qb r).symm
      have h := RingHom.congr_fun h1 (algebraMap R (UnitarySimilitudeShimura.ClosureValuationRing P) r)
      simp only [RingHom.comp_apply] at h
      change UnitarySimilitudeShimura.ClosureValuationRing.toQ P (so0 _) = _
      rw [h, e]
      exact ringHom_algebraMap_subalgebra_rat _ r) }
  let sK : Qb →ₐ[R] Qb := ⟨(s : Qb →+* Qb), fun r => ringHom_algebraMap_subalgebra_rat _ r⟩
  exact reduction_map_comm A Qb sK so σ (AlgHom.ext fun y => (RingHom.congr_fun h1 y).symm)
    (AlgHom.ext fun y => (RingHom.congr_fun h2 y).symm) x
end spec
end AbelianSchemeReduction
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw EtaleCohomologyTheory.Van.Tr UnitaryShimuraModels.AffineOrdinaryLocusAux
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSchemeReduction

theorem den_notMem {S : Finset ℚ} {p : ℕ} {P : Ideal Zb} [P.IsMaximal]
    (ho : Off (∏ s ∈ S, s.den).primeFactors P) (hp : p.Prime) (hpP : (p : Zb) ∈ P) :
    ∀ s ∈ S, ((s.den : ℕ) : Zb) ∉ P := by
  intro s hs hd
  have hD : (∏ s ∈ S, s.den) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => s.den_nz
  have hnd : ¬ p ∣ s.den := fun h =>
    ho p (Nat.mem_primeFactors.2 ⟨hp, h.trans (Finset.dvd_prod_of_mem _ hs), hD⟩) hp hpP
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
  have h1 := congrArg (Int.castRingHom Zb) hab
  simp only [map_add, map_mul, map_one, map_natCast] at h1
  exact (Ideal.IsMaximal.ne_top inferInstance) ((Ideal.eq_top_iff_one P).2
    (h1 ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hd)))

section
variable (hB : T.AbelianBaseChangeBasics) {g : ℕ} {R : Subalgebra ℤ ℚ} (A : AV R g) (P : Ideal Zb) [P.IsMaximal]
  [Algebra R (UnitarySimilitudeShimura.ClosureValuationRing P)] [IsScalarTower R (UnitarySimilitudeShimura.ClosureValuationRing P) Qb] [IsNoetherianRing R]
include hB

theorem surjective_red (n : ℕ) (hn : n ≠ 0) (y : A.Pt (UnitarySimilitudeShimura.primeResidueField P)) (hy : n • y = 0) :
    ∃ x, n • x = 0 ∧ rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb x = y := by
  obtain ⟨z, hz, rfl⟩ := tors_lift (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb n hn y hy
  exact ⟨AlgPoints.map (IsScalarTower.toAlgHom R (UnitarySimilitudeShimura.ClosureValuationRing P) Qb) z, by rw [← map_nsmul, hz, map_zero], reduction_map_integral_point A Qb z⟩

theorem inj_red (n : ℕ) (hn : (n : Zb) ∉ P) (x : A.Pt Qb) (hx : n • x = 0)
    (hr : rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb x = 0) : x = 0 := by
  refine inj_abs (rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb) (fun n => (n : Zb) ∉ P) (by simp) (fun a b h => ?_) (fun l hl hq => ?_)
    (surjective_red hB A P) n hn x hx hr
  · push_cast at h
    exact ⟨fun ha => h (P.mul_mem_right _ ha), fun hb => h (P.mul_mem_left _ hb)⟩
  · have h1 := hB R g A Qb
    have h2 := hB R g A (UnitarySimilitudeShimura.primeResidueField P)
    have hl0 : (l : Qb) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    have hk0 : (l : UnitarySimilitudeShimura.primeResidueField P) ≠ 0 := by
      have := (residueMap_eq_zero_iff_mem P (z := (l : Zb))).not.2 hq
      rwa [map_natCast] at this
    have c1 := h1.2.2.2.2.1 l hl hl0 1
    have c2 := h2.2.2.2.2.1 l hl hk0 1
    rw [pow_one] at c1 c2
    exact ⟨(h1.2.2.2.1 l hl.ne_zero).2, c1.trans c2.symm⟩
end

def frobeniusSubalgebraAlgHom {R : Subalgebra ℤ ℚ} (k : Type) [Field k] [Algebra R k] (p : ℕ) [Fact p.Prime] [CharP k p] : k →ₐ[R] k :=
  ⟨frobenius k p, fun r => ringHom_algebraMap_subalgebra_rat _ r⟩
end AbelianSchemeReduction

open AbelianSchemeReduction in
theorem red (hB : T.AbelianBaseChangeBasics) : T.AbelianPointReduction := by
  intro g R A hR
  obtain ⟨S, hS⟩ := hR
  refine ⟨(∏ s ∈ S, s.den).primeFactors, fun p P _ ho hp hpP => ⟨inferInstance, ?_⟩⟩
  obtain ⟨ψ, hψ⟩ := exPsi P hS (den_notMem ho hp hpP)
  let : Algebra R (UnitarySimilitudeShimura.ClosureValuationRing P) := ψ.toAlgebra
  have : IsScalarTower R (UnitarySimilitudeShimura.ClosureValuationRing P) Qb := .of_algebraMap_eq' hψ.symm
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : UnitarySimilitudeShimura.primeResidueField P) = 0 := by
    have := (residueMap_eq_zero_iff_mem P (z := (p : Zb))).2 hpP
    rwa [map_natCast] at this
  have : CharP (UnitarySimilitudeShimura.primeResidueField P) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  have : IsNoetherianRing R := by
    have : Algebra.FiniteType ℤ R := (Subalgebra.fg_iff_finiteType R).1 ⟨S, hS⟩
    exact Algebra.FiniteType.isNoetherianRing ℤ R
  refine ⟨inferInstance, frobeniusSubalgebraAlgHom (UnitarySimilitudeShimura.primeResidueField P) p, rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb,
    ⟨hp, hp0, ⟨1, one_pos, (pow_one p).symm⟩, fun x => rfl⟩, ⟨?_, ?_, ?_, ?_⟩, ψ, hψ, rfl, fun x => ?_⟩
  · intro φ hφ x
    refine galois P A φ _ (fun z => ?_) x
    have h2 := hφ.2 z
    have e := DworkFamily.M.MonodromyResidueSums.card_bot P p hp hpP
    change φ • z - z ^ (Nat.card (NumberField.RingOfIntegers (⊥ : Fld) ⧸ P.under (NumberField.RingOfIntegers (⊥ : Fld)))) ∈ P at h2
    rw [e] at h2
    have := (residueMap_eq_zero_iff_mem P).2 h2
    rw [map_sub, sub_eq_zero, map_pow] at this
    exact this.symm
  · intro s hs x
    have h := galois P A s (AlgHom.id R _) (fun z => ?_) x
    · rw [h]
      exact congrArg (· (rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb x)) AlgPoints.map_id
    · have := (residueMap_eq_zero_iff_mem P).2 (hs z)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
  · exact fun n hn x hx hr => inj_red hB A P n hn x hx hr
  · exact fun n hn y hy => surjective_red hB A P n hn y hy
  · have h := (eK (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb).apply_symm_apply x
    exact ⟨(AlgPoints.toPoint ((eK (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb).symm x)).1, (AlgPoints.toPoint _).2,
      congrArg (fun w => (AlgPoints.toPoint w).1) h, rfl⟩
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw EtaleCohomologyTheory.Van.Tr UnitaryShimuraModels.AffineOrdinaryLocusAux
open AbelianSurfaceModularity.AbelianSchemeReduction (specMapOfRingHom nsmul_eq_comp_schemeNsmul one_eq exists_section_lift_residue_point residueMap_eq_zero_iff_mem)
noncomputable section
namespace AbelianSurfaceModularity.GoodModelCharpoly
structure AbelianSchemeOfDim (R : Type) [CommRing R] (g : ℕ) where
  X : Scheme.{0}
  f : X ⟶ Spec (CommRingCat.of R)
  L : RelativeGroupLaw R f
  hc : L.IsCommutative
  ab : AbelianSchemePropertyBundle R f
  sm : SmoothOfRelativeDimension g f
def Sub (R : Type) [CommRing R] : Prop := ∀ (S : Type) [CommRing S] (a b : R →+* S), a = b
section
variable {R O : Type} [CommRing R] [CommRing O] [IsDomain O] [ValuationRing O] [Algebra R O] {g : ℕ} (A : AbelianSchemeOfDim R g)
theorem vc (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra R K] [IsScalarTower R O K]
    (x : A.L.AlgPoints A.hc K) :
    ∃! y : A.L.AlgPoints A.hc O, AlgPoints.map (IsScalarTower.toAlgHom R O K) y = x := by
  have := A.ab.proper
  have hv : ValuativeCriterion A.f := by
    have := (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper A.f) :
      (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) A.f)
    exact this.1.1.1
  have w : (AlgPoints.toPoint x).1 ≫ A.f = specMapOfRingHom (algebraMap O K) ≫ specMapOfRingHom (algebraMap R O) := by
    rw [(AlgPoints.toPoint x).2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let S : ValuativeCommSq A.f := ⟨O, K, (AlgPoints.toPoint x).1, specMapOfRingHom (algebraMap R O), ⟨w⟩⟩
  obtain ⟨u⟩ := hv S
  refine ⟨AlgPoints.ofPoint ⟨u.default.l, u.default.fac_right⟩,
    AlgPoints.toPoint_injective (Subtype.ext u.default.fac_left), fun y hy => ?_⟩
  have h1 : specMapOfRingHom (algebraMap O K) ≫ (AlgPoints.toPoint y).1 = (AlgPoints.toPoint x).1 := by
    rw [← hy]; rfl
  have := u.uniq ⟨(AlgPoints.toPoint y).1, h1, (AlgPoints.toPoint y).2⟩
  exact AlgPoints.toPoint_injective (Subtype.ext (congrArg CommSq.LiftStruct.l this))

theorem tors_lift (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [IsAlgClosed K] [IsNoetherianRing R]
    (n : ℕ) (hn : n ≠ 0) (y : A.L.AlgPoints A.hc (ResidueField O)) (hy : n • y = 0) :
    ∃ z : A.L.AlgPoints A.hc O, n • z = 0 ∧ AlgPoints.map (IsScalarTower.toAlgHom R O (ResidueField O)) z = y := by
  have := A.sm
  obtain ⟨h1, h2, -⟩ := isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle A.L A.hc A.ab g n hn
  set t := specMapOfRingHom (algebraMap R (ResidueField O)) with ht
  set tO := specMapOfRingHom (algebraMap R O) with htO
  set e := (A.L.one (𝟙 (Spec (CommRingCat.of R)))).1 with he
  have hy' : (AlgPoints.toPoint y).1 ≫ A.L.schemeNsmul n = t ≫ e := by
    have := congrArg Subtype.val ((AlgPoints.nsmul_eq_zero_iff n y).1 hy)
    rwa [nsmul_eq_comp_schemeNsmul, one_eq] at this
  obtain ⟨z, hz, hz'⟩ := exists_section_lift_residue_point (O := O) K (A.L.schemeKerStr n) (pullback.lift _ _ hy') (pullback.lift_snd _ _ _)
  have hfs : pullback.fst (A.L.schemeNsmul n) e ≫ A.f = pullback.snd _ _ := by
    calc _ = pullback.fst (A.L.schemeNsmul n) e ≫ A.L.schemeNsmul n ≫ A.f := by rw [A.L.schemeNsmul_over]
      _ = _ := by rw [← Category.assoc, pullback.condition, Category.assoc,
        (A.L.one (𝟙 (Spec (CommRingCat.of R)))).2, Category.comp_id]
  let z' : SchemeHomOver tO A.f := ⟨z ≫ pullback.fst _ _, by rw [Category.assoc, hfs]; exact hz⟩
  refine ⟨AlgPoints.ofPoint z', (AlgPoints.nsmul_eq_zero_iff n _).2 (Subtype.ext ?_), AlgPoints.toPoint_injective (Subtype.ext ?_)⟩
  · rw [nsmul_eq_comp_schemeNsmul, one_eq]
    change (z ≫ pullback.fst _ _) ≫ _ = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ e) hz
  · change specMapOfRingHom (residue O) ≫ z ≫ pullback.fst _ _ = _
    rw [← Category.assoc, hz', pullback.lift_fst]

variable (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra R K] [IsScalarTower R O K]
def eK : A.L.AlgPoints A.hc O ≃+ A.L.AlgPoints A.hc K :=
  AddEquiv.ofBijective (AlgPoints.map (IsScalarTower.toAlgHom R O K)) ⟨fun a b h =>
    (vc A K (AlgPoints.map (IsScalarTower.toAlgHom R O K) a)).unique rfl h.symm,
    fun x => (vc A K x).exists⟩

def rd : A.L.AlgPoints A.hc K →+ A.L.AlgPoints A.hc (ResidueField O) :=
  (AlgPoints.map (IsScalarTower.toAlgHom R O (ResidueField O))).comp (eK (O := O) A K).symm.toAddMonoidHom

theorem reduction_algPoints_map (z : A.L.AlgPoints A.hc O) : rd A K (AlgPoints.map (IsScalarTower.toAlgHom R O K) z) =
    AlgPoints.map (IsScalarTower.toAlgHom R O (ResidueField O)) z := by
  have : (eK (O := O) A K).symm (AlgPoints.map (IsScalarTower.toAlgHom R O K) z) = z :=
    (eK (O := O) A K).symm_apply_apply z
  simp only [rd, AddMonoidHom.comp_apply]
  exact congrArg _ this

theorem reduction_algPoints_map_comm (sK : K →ₐ[R] K) (so : O →ₐ[R] O) (sk : ResidueField O →ₐ[R] ResidueField O)
    (h1 : sK.comp (IsScalarTower.toAlgHom R O K) = (IsScalarTower.toAlgHom R O K).comp so)
    (h2 : sk.comp (IsScalarTower.toAlgHom R O (ResidueField O)) = (IsScalarTower.toAlgHom R O (ResidueField O)).comp so)
    (x : A.L.AlgPoints A.hc K) : rd A K (AlgPoints.map sK x) = AlgPoints.map sk (rd A K x) := by
  obtain ⟨z, rfl⟩ := (eK (O := O) A K).surjective x
  change rd A K (AlgPoints.map sK (AlgPoints.map _ z)) = AlgPoints.map sk (rd A K (AlgPoints.map _ z))
  have e1 : AlgPoints.map sK (AlgPoints.map (IsScalarTower.toAlgHom R O K) z) =
      AlgPoints.map (IsScalarTower.toAlgHom R O K) (AlgPoints.map so z) := by
    rw [← AddMonoidHom.comp_apply, ← AlgPoints.map_comp, h1, AlgPoints.map_comp]; rfl
  rw [e1, reduction_algPoints_map, reduction_algPoints_map, ← AddMonoidHom.comp_apply, ← AlgPoints.map_comp, ← AddMonoidHom.comp_apply,
    ← AlgPoints.map_comp, h2]
end
variable (P : Ideal Zb) [P.IsMaximal] {R : Type} [CommRing R] [Algebra R Qb] [Algebra R (UnitarySimilitudeShimura.ClosureValuationRing P)]
  [IsScalarTower R (UnitarySimilitudeShimura.ClosureValuationRing P) Qb] {g : ℕ} (A : AbelianSchemeOfDim R g)

theorem galois (hR : Sub R) (s : G) (sK : Qb →ₐ[R] Qb) (hs : ∀ z, sK z = s z) (σ : UnitarySimilitudeShimura.primeResidueField P →ₐ[R] UnitarySimilitudeShimura.primeResidueField P) (hσ : ∀ z : Zb, σ (piP P z) = piP P (s • z)) (x : A.L.AlgPoints A.hc Qb) :
    rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb (AlgPoints.map sK x) = AlgPoints.map σ (rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb x) := by
  let f : Zb →+* Zb := MulSemiringAction.toRingHom G Zb s
  have hP : P = P.comap f := by
    ext z
    rw [Ideal.mem_comap, ← residueMap_eq_zero_iff_mem, ← residueMap_eq_zero_iff_mem]
    change _ ↔ piP P (s • z) = 0
    rw [← hσ]
    exact (map_eq_zero σ).symm
  let so0 : UnitarySimilitudeShimura.ClosureValuationRing P →+* UnitarySimilitudeShimura.ClosureValuationRing P := Localization.localRingHom P P f hP
  have h1 : (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).comp so0 = (s : Qb →+* Qb).comp (UnitarySimilitudeShimura.ClosureValuationRing.toQ P) := by
    refine IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun z => ?_)
    simp only [RingHom.comp_apply, so0, Localization.localRingHom_to_map, toQ_alg]
    rfl
  have h2 : (residue (UnitarySimilitudeShimura.ClosureValuationRing P)).comp so0 = σ.toRingHom.comp (residue (UnitarySimilitudeShimura.ClosureValuationRing P)) := by
    refine IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun z => ?_)
    simp only [RingHom.comp_apply, so0, Localization.localRingHom_to_map]
    exact (hσ z).symm
  let so : UnitarySimilitudeShimura.ClosureValuationRing P →ₐ[R] UnitarySimilitudeShimura.ClosureValuationRing P := { so0 with
    commutes' := fun r => RingHom.congr_fun (hR _ (so0.comp (algebraMap R _)) (algebraMap R _)) r }
  exact reduction_algPoints_map_comm A Qb sK so σ (AlgHom.ext fun y => (hs _).trans (RingHom.congr_fun h1 y).symm)
    (AlgHom.ext fun y => (RingHom.congr_fun h2 y).symm) x

theorem surjective_red [IsNoetherianRing R] (n : ℕ) (hn : n ≠ 0) (y : A.L.AlgPoints A.hc (UnitarySimilitudeShimura.primeResidueField P)) (hy : n • y = 0) :
    ∃ x, n • x = 0 ∧ rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb x = y := by
  obtain ⟨z, hz, rfl⟩ := tors_lift (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb n hn y hy
  exact ⟨AlgPoints.map (IsScalarTower.toAlgHom R (UnitarySimilitudeShimura.ClosureValuationRing P) Qb) z, by rw [← map_nsmul, hz, map_zero], reduction_algPoints_map A Qb z⟩
end AbelianSurfaceModularity.GoodModelCharpoly
end
end
