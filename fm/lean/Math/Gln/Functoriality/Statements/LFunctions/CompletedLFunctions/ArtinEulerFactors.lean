import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FiniteGroupAveraging
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.AbsoluteValueCharacter
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
section
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
noncomputable section
namespace CompletedLFunctionTheory.ArtinEulerFactors₂
open ArtinSatoTate ArtinSatoTate.FiniteGroupAveraging
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {N : ℕ}

theorem fin_dual {ρ ρ' : Gal(L/F) →* GL (Fin N) ℂ} (hd : ∀ g, (ρ' g).val = (ρ g⁻¹).valᵀ) (hf : Finite ρ.range) :
    Finite ρ'.range := by
  have hc : ∀ y : ρ'.range, ∃ g, ρ' g = y.1 := fun y => y.2
  choose c hc using hc
  refine Finite.of_injective (fun y : ρ'.range => (⟨ρ (c y)⁻¹, _, rfl⟩ : ρ.range)) fun a b h => ?_
  have e : ρ (c a)⁻¹ = ρ (c b)⁻¹ := congrArg Subtype.val h
  apply Subtype.ext
  rw [← hc a, ← hc b]
  apply Units.ext
  rw [hd, hd, e]

theorem euler_dual (ρ ρ' : Gal(L/F) →* GL (Fin N) ℂ) (hd : ∀ g, (ρ' g).val = (ρ g⁻¹).valᵀ) (hf : Finite ρ.range)
    {v : ArtinSatoTate.Pl F} (Φ : FrobAt L v) (x : ℂ) (U' : Submodule ℂ (Fin N → ℂ))
    (hU' : ∀ u, u ∈ U' ↔ ∀ i : Gal(L/F), (∀ y : 𝓞 L, i • y - y ∈ Φ.P) → (ρ i).val *ᵥ u = u) :
    WeilDeligneTheory.detOn (1 - x • (ρ (Φ.σ : Gal(L/F))⁻¹).val) U' = Φ.euler ρ' x := by
  let D := MulAction.stabilizer Gal(L/F) Φ.P
  let I := Φ.P.inertia D
  let R : I →* GL (Fin N) ℂ := ρ'.comp (D.subtype.comp I.subtype)
  have hRf : Finite R.range := by
    have hle : R.range ≤ ρ'.range := by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    have := fin_dual hd hf
    exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  let _ := Fintype.ofFinite R.range
  let M : R.range →* Matrix (Fin N) (Fin N) ℂ := (Units.coeHom _).comp R.range.subtype
  let A : Matrix (Fin N) (Fin N) ℂ := (ρ' (Φ.σ : Gal(L/F))).val
  have hA : (ρ (Φ.σ : Gal(L/F))⁻¹).val = Aᵀ := by
    show _ = ((ρ' (Φ.σ : Gal(L/F))).val)ᵀ
    rw [hd, transpose_transpose]
  have hU : ∀ u, u ∈ Representation.invariants (((rep ρ').comp D.subtype).comp I.subtype) ↔
      ∀ h, M h *ᵥ u = u := by
    intro u
    constructor
    · rintro hu ⟨_, i, rfl⟩
      exact hu i
    · intro hu i
      exact hu ⟨R i, i, rfl⟩
  have hde : ∀ i : I, contragredientMatrixHom M ⟨R i, i, rfl⟩ = (ρ (i.1 : Gal(L/F))).val := by
    intro i
    show ((R i)⁻¹).valᵀ = _
    have : ((R i)⁻¹).val = (ρ' (i.1 : Gal(L/F))⁻¹).val := by
      rw [map_inv]; rfl
    rw [this, hd, inv_inv, transpose_transpose]
  have hU2 : ∀ u, u ∈ U' ↔ ∀ h, contragredientMatrixHom M h *ᵥ u = u := by
    intro u
    rw [hU']
    constructor
    · rintro hu ⟨_, i, rfl⟩
      rw [hde]
      exact hu _ i.2
    · intro hu i hi
      have hD : i ∈ D := by
        rw [MulAction.mem_stabilizer_iff]
        exact Ideal.inertia_le_stabilizer Φ.P hi
      let i' : I := ⟨⟨i, hD⟩, hi⟩
      have := hu ⟨R i', i', rfl⟩
      rwa [hde] at this
  have hNm : ∀ h, ∃ h', A * M h = M h' * A := by
    rintro ⟨_, i, rfl⟩
    let i' : I := ⟨Φ.σ * i.1 * Φ.σ⁻¹, Subgroup.Normal.conj_mem inferInstance _ i.2 _⟩
    refine ⟨⟨R i', i', rfl⟩, ?_⟩
    have : ρ' (Φ.σ : Gal(L/F)) * R i = R i' * ρ' (Φ.σ : Gal(L/F)) := by
      show _ = ρ' ((Φ.σ * i.1 * Φ.σ⁻¹ : D) : Gal(L/F)) * _
      simp
      rfl
    exact congrArg Units.val this
  rw [hA]
  refine core M A x _ U' hU hU2 _ (fun u => ?_) hNm
  show (u : Fin N → ℂ) - x • (A *ᵥ (u : Fin N → ℂ)) = _
  simp [sub_mulVec, smul_mulVec]

theorem detOn_conj {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ) (X : GL (Fin n) ℂ) (S U : Submodule ℂ (Fin n → ℂ))
    (hS : ∀ u, X.val *ᵥ u ∈ S ↔ u ∈ U) (hB : ∀ u ∈ U, B *ᵥ (X.val *ᵥ u) = X.val *ᵥ (C *ᵥ u)) :
    LocalCorrespondence.detOn B S = LocalCorrespondence.detOn C U := by
  have hXi : ∀ u, X.val *ᵥ ((X⁻¹).val *ᵥ u) = u := fun u => by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have hiX : ∀ u, (X⁻¹).val *ᵥ (X.val *ᵥ u) = u := fun u => by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hS' : ∀ a, a ∈ S ↔ (X⁻¹).val *ᵥ a ∈ U := fun a => by rw [← hS, hXi]
  have iff : (∀ a ∈ S, B.mulVecLin a ∈ S) ↔ ∀ a ∈ U, C.mulVecLin a ∈ U := by
    constructor
    · intro h a ha
      have := h _ ((hS a).2 ha)
      rw [mulVecLin_apply, hB a ha, hS] at this
      exact this
    · intro h a ha
      have h1 := (hS' a).1 ha
      have h2 := h _ h1
      rw [mulVecLin_apply, ← hS, ← hB _ h1, hXi] at h2
      exact h2
  unfold LocalCorrespondence.detOn
  by_cases h : ∀ a ∈ U, C.mulVecLin a ∈ U
  · rw [dif_pos (iff.2 h), dif_pos h]
    let e : U ≃ₗ[ℂ] S := LinearEquiv.ofLinear
      ((X.val.mulVecLin.comp U.subtype).codRestrict S fun u => (hS _).2 u.2)
      (((X⁻¹).val.mulVecLin.comp S.subtype).codRestrict U fun u => (hS' _).1 u.2)
      (by ext1 u; apply Subtype.ext; exact hXi _)
      (by ext1 u; apply Subtype.ext; exact hiX _)
    have : B.mulVecLin.restrict (iff.2 h) =
        (e : U →ₗ[ℂ] S) ∘ₗ C.mulVecLin.restrict h ∘ₗ (e.symm : S →ₗ[ℂ] U) := by
      ext1 a
      apply Subtype.ext
      have := hB _ ((hS' a).1 a.2)
      rw [hXi] at this
      exact this
    rw [this, LinearMap.det_conj]
  · rw [dif_neg (fun c => h (iff.1 c)), dif_neg h]
end CompletedLFunctionTheory.ArtinEulerFactors₂
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
noncomputable section
namespace CompletedLFunctionTheory.ArtinEulerFactors₂
open CharactersWithLocalConditions (Fld Zb Gal Qb G)
open WeilDeligneDictionary (ptOf)
open LocalCorrespondence (lf)
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]

theorem tr_fact {y : LocalCorrespondence.LF} (M : LocalCorrespondence.LocalFieldModel y) (x : WeilDeligneTheory.Pt) (h : M.pt = x) :
    (∀ w, ((M.θ w : G) ∈ x.W) ∧ WeilDeligneTheory.deg x.k x.P (M.θ w) = LocalCorrespondence.LF.deg w) ∧
      (∀ t ∈ x.W, ∃ w, (M.θ w : G) = t) ∧ x.q = y.q := by
  subst h
  exact ⟨fun w => ⟨(M.θ w).2, M.deg w⟩, fun t ht => ⟨M.θ.symm ⟨t, ht⟩, by simp⟩, M.q⟩

theorem under_eq {σ : k ≃+* F} {j : AlgebraicClosure F ≃+* Qb} (h1 : ∀ a : k, j (algebraMap F _ (σ a)) = a)
    {v : RamanujanSelberg.Pl F} (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) :
    ((ptOf σ v).P).under (𝓞 k) = (Φ.P.comap (RingOfIntegers.mapRingEquiv j).symm).under (𝓞 k) := by
  have e0 : ((ptOf σ v).P).under (𝓞 k) = (AutomorphicRepresentationsGL.plE σ v).asIdeal := (ptOf σ v).ov
  have e1 : v.asIdeal = Φ.P.under (𝓞 F) := Φ.lies.over
  rw [e0]
  ext a
  have e2 := AutomorphicRepresentationsGL.over_placeTransport σ v a
  refine e2.trans ?_
  rw [e1]
  have e3 : (RingOfIntegers.mapRingEquiv j).symm (algebraMap (𝓞 k) Zb a) =
      algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) (RingOfIntegers.mapRingEquiv σ a) := by
    apply RingOfIntegers.ext
    show j.symm ((a : k) : Qb) = algebraMap F _ (σ (a : k))
    rw [← h1, RingEquiv.symm_apply_apply]
  show _ ↔ (RingOfIntegers.mapRingEquiv j).symm (algebraMap (𝓞 k) Zb a) ∈ Φ.P
  rw [e3]
  rfl

theorem reJ {σ : k ≃+* F} {j : AlgebraicClosure F ≃+* Qb} (h1 : ∀ a : k, j (algebraMap F _ (σ a)) = a)
    (up : ∀ g : Gal k, ∃ g' : Gal(AlgebraicClosure F/F), ∀ z, j (g' z) = g.1 (j z))
    (down : ∀ g' : Gal(AlgebraicClosure F/F), ∃ g : Gal k, ∀ z, j (g' z) = g.1 (j z))
    {v : RamanujanSelberg.Pl F} (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) :
    ∃ j' : AlgebraicClosure F ≃+* Qb, (∀ a : k, j' (algebraMap F _ (σ a)) = a) ∧
      (∀ g : Gal k, ∃ g' : Gal(AlgebraicClosure F/F), ∀ z, j' (g' z) = g.1 (j' z)) ∧
      (∀ g' : Gal(AlgebraicClosure F/F), ∃ g : Gal k, ∀ z, j' (g' z) = g.1 (j' z)) ∧
      ∀ y : 𝓞 (AlgebraicClosure F), y ∈ Φ.P ↔ RingOfIntegers.mapRingEquiv j' y ∈ (ptOf σ v).P := by
  have := Φ.prime
  have := (ptOf σ v).max
  let e := RingOfIntegers.mapRingEquiv j
  have : (Φ.P.comap e.symm).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨s, hs, hP⟩ := CharactersWithLocalConditions.trans_primes k (ptOf σ v).P (Φ.P.comap e.symm) (under_eq h1 Φ)
  let si : Gal k := ⟨s, hs⟩
  refine ⟨j.trans (s⁻¹ : G).toRingEquiv, fun a => ?_, fun g => ?_, fun g' => ?_, fun y => ?_⟩
  · have : (s⁻¹ : G) (a : Qb) = a := ((Gal k).inv_mem hs) a
    show (s⁻¹ : G) (j _) = _
    rw [h1, this]
  · obtain ⟨g', hg⟩ := up (si * g * si⁻¹)
    refine ⟨g', fun z => ?_⟩
    show (s⁻¹ : G) (j (g' z)) = g.1 ((s⁻¹ : G) (j z))
    rw [hg]
    show (s⁻¹ : G) ((s * g.1 * s⁻¹ : G) (j z)) = _
    simp [AlgEquiv.mul_apply]
  · obtain ⟨g, hg⟩ := down g'
    refine ⟨si⁻¹ * g * si, fun z => ?_⟩
    show (s⁻¹ : G) (j (g' z)) = (s⁻¹ * g.1 * s : G) ((s⁻¹ : G) (j z))
    rw [hg]
    simp [AlgEquiv.mul_apply]
  · have e1 : y ∈ Φ.P ↔ e y ∈ Φ.P.comap e.symm := by
      rw [Ideal.mem_comap]; simp
    rw [e1, hP, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
end CompletedLFunctionTheory.ArtinEulerFactors₂
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
noncomputable section
namespace CompletedLFunctionTheory.ArtinEulerFactors₂
open CharactersWithLocalConditions (Fld Zb Gal Qb G)
open WeilDeligneDictionary (ptOf)
open LocalCorrespondence (lf)
open AutomorphicRepresentation (Fam)
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]

theorem act {j' : AlgebraicClosure F ≃+* Qb} {g : Gal(AlgebraicClosure F/F)} {t : G} (hT : ∀ z, j' (g z) = t (j' z))
    (y : 𝓞 (AlgebraicClosure F)) : RingOfIntegers.mapRingEquiv j' (g • y) = t • RingOfIntegers.mapRingEquiv j' y :=
  RingOfIntegers.ext (hT _)

theorem mem_iff {j' : AlgebraicClosure F ≃+* Qb} {g : Gal(AlgebraicClosure F/F)} {t : G} (hT : ∀ z, j' (g z) = t (j' z))
    {P : Ideal (𝓞 (AlgebraicClosure F))} {Q : Ideal Zb}
    (hP : ∀ y, y ∈ P ↔ RingOfIntegers.mapRingEquiv j' y ∈ Q) (y : 𝓞 (AlgebraicClosure F)) (b) :
    g • y - b ∈ P ↔ t • RingOfIntegers.mapRingEquiv j' y - RingOfIntegers.mapRingEquiv j' b ∈ Q := by
  rw [hP, map_sub, act hT]

theorem X_inj {n : ℕ} (X : GL (Fin n) ℂ) {a b : Fin n → ℂ} (h : X.val *ᵥ a = X.val *ᵥ b) : a = b := by
  have := congrArg ((X⁻¹).val *ᵥ ·) h
  simpa [mulVec_mulVec, ← Units.val_mul] using this

theorem loc {N : ℕ} {ρ ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} (hc : Continuous ρ)
    (hd : ∀ g, (ρ' g).val = (ρ g⁻¹).valᵀ) {φ : Fam F N} (hφ : φ.Gal ρ) (v : RamanujanSelberg.Pl F)
    (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) (w₀ : (lf v).W) (hw₀ : LocalCorrespondence.LF.deg w₀ = -1) (x : ℂ) :
    LocalCorrespondence.detOn (1 - x • (φ.fin v).ρ w₀) (φ.fin v).inertiaInvariantsKerMonodromy = Φ.euler ρ' x := by
  have hf : Finite ρ.range := (ArtinSatoTate.openKer F _ N ρ).2 ((ArtinSatoTate.openKer F _ N ρ).1.1 hc)
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  obtain ⟨j, R, hM, -, -, up, down, -, -⟩ := WeilDeligneDictionary.galEx k F σ N ρ hc
  obtain ⟨j', a1, up', down', hP⟩ := reJ hM.1 up down Φ
  obtain ⟨M, m1, m2⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
  obtain ⟨t1, t2, t3⟩ := tr_fact M _ m1
  have hk : M.pt.k = k := congrArg WeilDeligneTheory.Pt.k m1
  let ι : AlgebraicClosure F →+* (lf v).Kb := M.ι.comp (j' : AlgebraicClosure F →+* Qb)
  have hι : ∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a) := fun a => by
    let b : k := σ.symm a
    have e1 : j' (algebraMap F _ a) = (b : Qb) := by
      have := a1 b
      rwa [show σ b = a from σ.apply_symm_apply a] at this
    let a' : M.pt.k := ⟨b, hk ▸ b.2⟩
    have e2 := M.alg a'
    rw [m2 a' b rfl, show σ b = a from σ.apply_symm_apply a] at e2
    change M.ι (j' _) = _
    rw [e1]
    exact e2
  obtain ⟨hN, X, hX⟩ := hφ.1 v ι hι
  have hT : ∀ w (g : Gal(AlgebraicClosure F/F)), (∀ z, j' (g z) = (M.θ w : G) (j' z)) →
      (φ.fin v).ρ w * X.val = X.val * (ρ g).val := fun w g h => hX w g fun z => by
    change M.ι (j' (g z)) = _
    rw [h, M.eq]
    rfl
  let x₀ := ptOf σ v
  have h0 : ∀ w, LocalCorrespondence.LF.deg w = 0 → ∃ g : Gal(AlgebraicClosure F/F), (∀ z, j' (g z) = (M.θ w : G) (j' z)) ∧
      ∀ y : 𝓞 (AlgebraicClosure F), g • y - y ∈ Φ.P := fun w hw => by
    obtain ⟨tw, td⟩ := t1 w
    obtain ⟨ha, hb⟩ := Subgroup.mem_inf.1 (((WeilDeligneTheory.weil.ker x₀ _ tw).1).1 (td.trans hw))
    obtain ⟨g, hg⟩ := up' ⟨_, hb⟩
    exact ⟨g, hg, fun y => (mem_iff hg hP y y).2 (ha _)⟩
  have h1 : ∀ i : Gal(AlgebraicClosure F/F), (∀ y : 𝓞 (AlgebraicClosure F), i • y - y ∈ Φ.P) →
      ∃ w, LocalCorrespondence.LF.deg w = 0 ∧ ∀ z, j' (i z) = (M.θ w : G) (j' z) := fun i hi => by
    obtain ⟨t, ht⟩ := down' i
    have hI : (t : G) ∈ WeilDeligneTheory.LocalInertiaGroup x₀.k x₀.P := Subgroup.mem_inf.2 ⟨CharactersWithLocalConditions.mem_Ine.2 fun z => by
      have := (mem_iff ht hP ((RingOfIntegers.mapRingEquiv j').symm z) _).1 (hi _)
      simpa using this, t.2⟩
    have hW := (WeilDeligneTheory.weil.le x₀).1 hI
    obtain ⟨w, hw⟩ := t2 _ hW
    refine ⟨w, ?_, fun z => by rw [hw]; exact ht z⟩
    rw [← (t1 w).2, hw]
    exact ((WeilDeligneTheory.weil.ker x₀ _ hW).1).2 hI
  obtain ⟨tw₀, td₀⟩ := t1 w₀
  have tG : ((M.θ w₀ : G)) ∈ Gal k := WeilDeligneDictionary.GaloisRepresentationFamily.WW_le_galoisGroup tw₀
  obtain ⟨g₀, hg₀⟩ := up' ⟨_, tG⟩
  have hinv : ((M.θ w₀ : G))⁻¹ ∈ x₀.W := inv_mem tw₀
  have hd1 : WeilDeligneTheory.deg x₀.k x₀.P ((M.θ w₀ : G))⁻¹ = 1 := by
    have e := WeilDeligneTheory.weil.mul x₀ _ tw₀ _ hinv
    rw [mul_inv_cancel, td₀, hw₀] at e
    have z : WeilDeligneTheory.deg x₀.k x₀.P (1 : G) = 0 :=
      ((WeilDeligneTheory.weil.ker x₀ 1 (one_mem _)).1).2 (one_mem _)
    rw [z] at e
    omega
  have hF := ((WeilDeligneTheory.weil.ker x₀ _ hinv).2).1 hd1
  have hcard : Nat.card (𝓞 x₀.k ⧸ x₀.P.under (𝓞 x₀.k)) = Ideal.absNorm v.asIdeal := t3
  have hi : ∀ y : 𝓞 (AlgebraicClosure F), ((Φ.σ : Gal(AlgebraicClosure F/F)) * g₀) • y - y ∈ Φ.P := fun y => by
    have f1 := Φ.frob (g₀ • y)
    have f2 : y - (g₀ • y) ^ Ideal.absNorm v.asIdeal ∈ Φ.P := by
      rw [hP, map_sub, map_pow, act hg₀]
      have := hF.2 ((M.θ w₀ : G) • RingOfIntegers.mapRingEquiv j' y)
      rw [hcard, inv_smul_smul] at this
      exact this
    have := Ideal.sub_mem _ f1 f2
    rw [mul_smul]
    simpa using this
  let U' : Submodule ℂ (Fin N → ℂ) :=
    { carrier := {u | ∀ i : Gal(AlgebraicClosure F/F), (∀ y : 𝓞 (AlgebraicClosure F), i • y - y ∈ Φ.P) → (ρ i).val *ᵥ u = u}
      add_mem' := fun {a b} ha hb i h => by rw [mulVec_add, ha i h, hb i h]
      zero_mem' := fun i _ => mulVec_zero _
      smul_mem' := fun c a ha i h => by rw [mulVec_smul, ha i h] }
  have hU' : ∀ u, u ∈ U' ↔ ∀ i : Gal(AlgebraicClosure F/F), (∀ y : 𝓞 (AlgebraicClosure F), i • y - y ∈ Φ.P) →
      (ρ i).val *ᵥ u = u := fun u => Iff.rfl
  have hS : ∀ u, X.val *ᵥ u ∈ (φ.fin v).inertiaInvariantsKerMonodromy ↔ u ∈ U' := fun u => by
    simp only [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, LocalCorrespondence.WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply,
      sub_mulVec, one_mulVec, sub_eq_zero, hN, zero_mulVec, and_true]
    constructor
    · intro h i hi'
      obtain ⟨w, hw, hwT⟩ := h1 i hi'
      have e := h w hw
      rw [mulVec_mulVec, hT w i hwT, ← mulVec_mulVec] at e
      exact X_inj X e
    · intro h w hw
      obtain ⟨g, hg, hgi⟩ := h0 w hw
      rw [mulVec_mulVec, hT w g hg, ← mulVec_mulVec, h g hgi]
  have hB : ∀ u ∈ U', (1 - x • (φ.fin v).ρ w₀) *ᵥ (X.val *ᵥ u) =
      X.val *ᵥ ((1 - x • (ρ (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹).val) *ᵥ u) := fun u hu => by
    have e : (φ.fin v).ρ w₀ *ᵥ (X.val *ᵥ u) = X.val *ᵥ ((ρ (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹).val *ᵥ u) := by
      have e1 : g₀ = (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹ * ((Φ.σ : Gal(AlgebraicClosure F/F)) * g₀) := by simp
      have e2 : (ρ g₀).val *ᵥ u = (ρ (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹).val *ᵥ u := by
        conv_lhs => rw [e1, map_mul, Units.val_mul, ← mulVec_mulVec, hu _ hi]
      rw [mulVec_mulVec, hT w₀ g₀ hg₀, ← mulVec_mulVec, e2]
    simp only [sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, e]
  rw [detOn_conj _ _ X _ U' hS hB]
  exact euler_dual ρ ρ' hd hf Φ x U' hU'
end CompletedLFunctionTheory.ArtinEulerFactors₂
end
end
section
noncomputable section
namespace CompletedLFunctionTheory
theorem artLk : ArtinLFunctionEveryField := fun F _ _ N ρ ρ' φ A hc hφ hd v Φ s => by
  have e : (((LocalCorrespondence.lf v).q : ℕ) : ℂ) = (RamanujanSelberg.q v : ℂ) := by simp [LocalCorrespondence.LF.q, RamanujanSelberg.q]
  have := ArtinEulerFactors₂.loc hc hd hφ v Φ (A.Φ v) (A.frob v) ((RamanujanSelberg.q v : ℂ) ^ (-s))
  show CompletedLFunctionResults.InverseLocalLFactor₂ A φ (.inl v) s = _
  rw [← this]
  show LocalCorrespondence.detOn (1 - (((LocalCorrespondence.lf v).q : ℕ) : ℂ) ^ (-s) • (φ.fin v).ρ (A.Φ v)) (φ.fin v).inertiaInvariantsKerMonodromy = _
  rw [e]
end CompletedLFunctionTheory
end
end
