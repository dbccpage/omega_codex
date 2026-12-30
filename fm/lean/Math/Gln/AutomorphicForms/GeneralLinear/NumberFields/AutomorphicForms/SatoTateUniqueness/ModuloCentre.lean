import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Topology RamanujanSelberg Matrix Function
open GeneralLinearForms.Unique (Cpt Wreath Generic)

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Unique3.ModelsModuloCentre
open Shape LanglandsGroupUniqueness

theorem wreath {Γ : Cpt} (h : Wreath Γ) (U : Subgroup Γ) (o : IsOpen (U : Set Γ)) : Wreath U := by
  intro V B m hV hB l hm
  have oB : IsOpen (B.map U.subtype : Set Γ) := o.isOpenMap_subtype_val _ hB.2
  have := (B.map U.subtype).quotient_finite_of_isOpen oB
  have := (B.map U.subtype).finiteIndex_of_finite_quotient
  let N := (B.map U.subtype).normalCore
  have oN : IsOpen (N : Set Γ) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ oB))
  obtain ⟨c, h1, h2, h3⟩ := h N N m ⟨inferInstance, oN⟩ ⟨inferInstance, oN⟩ le_rfl hm
  let f : U →* Γ ⧸ N := (QuotientGroup.mk' N).comp U.subtype
  have := Fintype.ofFinite f.range
  have mem {x : U} (k : x.1 ∈ N) : x ∈ B := (Subgroup.mem_map_iff_mem U.subtype_injective).1 (Subgroup.normalCore_le _ k)
  refine Unique.KummerP.push f.rangeRestrict f.rangeRestrict_surjective V B (fun x k => l (mem ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val k))))
    (fun u δ => c u δ) ((h1.comp_continuous continuous_subtype_val).comp fun a (δ : f.range) => a δ) (fun σ τ x => (h2 σ τ x).trans ?_) fun w => ?_
  · obtain ⟨_, y, rfl⟩ := x
    rfl
  · obtain ⟨b, k, e⟩ := h3 (Function.extend Subtype.val w 0)
    obtain ⟨b, k', rfl⟩ := Subgroup.normalCore_le _ k
    exact ⟨b, k', funext fun δ => (congrFun e δ).trans (Subtype.val_injective.extend_apply _ _ _)⟩

variable {L L' : Langlands} (s : Splitting L) (s' : Splitting L') {K : Type} [Field K] [NumberField K] (ε : K →+* Qbar)

theorem mem_fix {σ} : σ ∈ Fix ε ↔ ∀ a, σ (ε a) = ε a := by simp [Subgroup.mem_iInf]
theorem open_fix : IsOpen (Fix ε : Set (Qbar ≃ₐ[ℚ] Qbar)) := by
  let b := Module.finBasis ℚ K
  have : (Fix ε : Set (Qbar ≃ₐ[ℚ] Qbar)) = ⋂ i, (MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (ε (b i))) := Set.ext fun z => by
    rw [Set.mem_iInter]
    refine (mem_fix ε).trans ⟨fun h i => h _, fun h a => ?_⟩
    exact LinearMap.congr_fun (b.ext (f₁ := ((z : Qbar →+* Qbar).comp ε).toRatAlgHom.toLinearMap) (f₂ := ε.toRatAlgHom.toLinearMap) h) a
  rw [this]
  exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (K := ℚ) _

abbrev GaloisGroupOfField : Cpt := Cpt.sub ⟨GaussianFoundations.Motives.GalQ⟩ (Fix ε) (Subgroup.isClosed_of_isOpen _ (open_fix ε))
instance : TotallyDisconnectedSpace (GaloisGroupOfField ε) := have := LanglandsGroupUniqueness.generic.td; Subtype.totallyDisconnectedSpace
theorem generic : Generic (Fix ε) := Unique.t_generic (GaloisGroupOfField ε) (wreath (Γ := ⟨GaussianFoundations.Motives.GalQ⟩) Unique.t_kummer _ (open_fix ε))

theorem isOver (h : Shape L) : Unique.Over (toGaloisGroupOfExtension s ε) := by
  obtain ⟨a, b⟩ := LanglandsGroupUniqueness.isOver s h
  refine ⟨fun σ => let ⟨z, e⟩ := a σ; ⟨⟨z, show gal s z ∈ Fix ε from e ▸ σ.2⟩, Subtype.ext e⟩, ⟨1, one_mem _⟩, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
  convert b.2
  ext x
  exact ⟨fun ⟨y, k, e⟩ => e ▸ congrArg Subtype.val k, fun k => ⟨⟨x, show gal s x ∈ Fix ε from (show gal s x = 1 from k) ▸ one_mem _⟩, Subtype.ext k, rfl⟩⟩

theorem field {O : Set (Qbar ≃ₐ[ℚ] Qbar)} (o : O ∈ 𝓝 1) : ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsGalois K N) (j : N →+* Qbar),
    j.comp (algebraMap K N) = ε ∧ ∀ σ ∈ Fix j, σ ∈ O := by
  obtain ⟨E, t⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1 (inter_mem o ((open_fix ε).mem_nhds (one_mem _)))
  have z (a) : ε a ∈ E.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E.toIntermediateField, IntermediateField.mem_fixedField_iff]
    exact fun τ k => (mem_fix ε).1 (t k).2 a
  have : NumberField E.toIntermediateField := {}
  let := (ε.codRestrict E.toIntermediateField z).toAlgebra
  exact ⟨E.toIntermediateField, _, inferInstance, _, IsGalois.tower_top_of_isGalois ℚ K _, E.toIntermediateField.val, rfl,
    fun σ k => (t ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x m => (mem_fix _).1 k ⟨x, m⟩)).1⟩

theorem artin [Footing] {N : Type} [Field N] [NumberField N] [Algebra K N] {j : N →+* Qbar} {v u} (f : Frob L (j.comp (algebraMap K N)) v u) {σ : Gal(N/K)}
    (h : ∀ y, j (σ y) = L.gal u (j y)) : ModelCorollaries.Statement.IsArtin v σ := by
  obtain ⟨-, p, _, x, γ, pl, dg, e⟩ := f
  obtain ⟨W⟩ := GoodField₂.s_stage
  let p' : Nat.Primes := ⟨p, Fact.out⟩
  obtain ⟨Q, hQ⟩ := ((W.liftingCondition.named N).2 p' ((L.padic p).comp (mv L x j))).1
  obtain ⟨a, b, c⟩ := Twisted.s_dec K N p' _ Q hQ
  obtain rfl : v = Q.under (𝓞 K) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => (pl y).trans (a y).symm)
  refine ⟨Q.asIdeal, Q.isPrime, ⟨rfl⟩, ?_⟩
  have := (c σ _).2 ⟨(γ, 1), by simpa using (Places.hasDegree_iff a (γ, 1) 1).1 dg, fun y => by
    have k := L.gal_fin p (γ, 1) (L.gal x (j y))
    rw [e, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, AlgEquiv.mul_apply] at k
    exact (congrArg (fun a => L.padic p (L.gal x a)) (h y)).trans k⟩
  rwa [← b] at this

theorem galois [Footing] (h : Shape L) (h' : Shape L') (f : Fix ε → ℂ) (c : Unique.IsUnitaryRepCharacter f) : Unique.SameFrobeniusEigenvalues (FrK s ε) (FrK s' ε) (f ∘ toGaloisGroupOfExtension s ε) (f ∘ toGaloisGroupOfExtension s' ε) := by
  obtain ⟨d, ρ, rfl⟩ := c
  have o := (Unique.t_small (GaloisGroupOfField ε) (GaloisGroupOfField ε) (.id _) surjective_id).1 d ρ
  obtain ⟨N, _, _, _, _, j, rfl, k⟩ := field ε (((open_fix ε).isOpenMap_subtype_val _ o).mem_nhds ⟨1, ⟨1, one_mem _, rfl⟩, rfl⟩)
  obtain ⟨r, hr⟩ := ModelCorollaries.Statement.Galois.exists_restriction (E := K) j (Unique.incl (Fix (j.comp (algebraMap K N)))) fun z => (mem_fix _).1 z.2
  have kr {a b} (e : r a = r b) : ρ a = ρ b := by
    obtain ⟨_, ⟨y, m, rfl⟩, q⟩ := k (a⁻¹ * b).1 ((mem_fix j).2 fun x => (hr (a⁻¹ * b) x).symm.trans (by rw [map_mul, map_inv, e, inv_mul_cancel]; rfl))
    obtain rfl : y = a⁻¹ * b := Subtype.ext q
    have m : ρ (a⁻¹ * b) = 1 := m
    rwa [map_mul, map_inv, inv_mul_eq_one] at m
  filter_upwards [ModelCorollaries.Statement.eventually_isConj_artin (E := K) N] with v i x x' ⟨u, f, e⟩ ⟨u', f', e'⟩ n
  obtain ⟨τ, t⟩ := isConj_iff.1 (i (r (toGaloisGroupOfExtension s _ x)) (r (toGaloisGroupOfExtension s' _ x')) (artin f fun y => (hr _ y).trans (by rw [← gal_snd s h, s.snd_apply, e]; rfl))
    (artin f' fun y => (hr _ y).trans (by rw [← gal_snd s' h', s'.snd_apply, e']; rfl)))
  obtain ⟨z, q⟩ := GeneralLinearForms.Langlands.exists_conj j (j.comp (τ : N →+* N))
  let y : Fix (j.comp (algebraMap K N)) := ⟨z, (mem_fix _).2 fun a => (q _).trans (congrArg j (τ.commutes a))⟩
  have : r y = τ := AlgEquiv.ext fun a => j.injective ((hr y a).trans (q a))
  rw [← this, ← map_inv, ← map_mul, ← map_mul] at t
  simp only [Function.comp, map_pow]
  rw [← (Unique.isCh_tr_rep ρ).conj y, ← conj_pow]
  exact congrArg (·.1.trace) ((map_pow ρ _ n).trans ((congrArg (· ^ n) (kr t)).trans (map_pow ρ _ n).symm))

theorem models_agree_modulo_centre [Footing] (k : Foundations K) (m : IsModel K L) (m' : IsModel K L') : Unique.Same (FrK s ε) (FrK s' ε) (toGaloisGroupOfExtension s ε) (toGaloisGroupOfExtension s' ε) :=
  Unique.t_same _ ⟨Part s ε⟩ ⟨Part s' ε⟩ (GaloisGroupOfField ε) _ _ _ _ (generic ε) (isOver s ε m.shape) (isOver s' ε m'.shape) ⟨gives s s' k m m', gives s' s k m' m⟩
    (galois s s' ε m.shape m'.shape)

end GeneralLinearForms.MainStatements₂.Unique3.ModelsModuloCentre
