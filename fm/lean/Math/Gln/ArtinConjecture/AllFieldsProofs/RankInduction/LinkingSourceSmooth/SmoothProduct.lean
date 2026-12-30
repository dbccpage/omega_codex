import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SourceSmoothness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Smo ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient
open scoped ArtinAllFields.EF.Smo

variable {O σ ρ τ B : Type} [CommRing O] [IsCNL O] [CommRing B] [Algebra O B]

variable (O σ ρ) in
abbrev sL : Ser O σ →ₐ[O] Ser O (σ ⊕ ρ) := Ser.ev O fun a => Ser.X O (Sum.inl a)
variable (O σ ρ) in
abbrev sR : Ser O ρ →ₐ[O] Ser O (σ ⊕ ρ) := Ser.ev O fun a => Ser.X O (Sum.inr a)

theorem sL_X (a : σ) : sL O σ ρ (Ser.X O a) = Ser.X O (Sum.inl a) := Ser.ev_X (fun _ => Ser.X_mem _) a
theorem sR_X (a : ρ) : sR O σ ρ (Ser.X O a) = Ser.X O (Sum.inr a) := Ser.ev_X (fun _ => Ser.X_mem _) a

theorem unit_of_alg {I : Ideal (Ser O τ)} (hI : I ≠ ⊤) (o : O) (h : IsUnit (algebraMap O (Ser O τ ⧸ I) o)) : IsUnit o := by
  have : Nontrivial (Ser O τ ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ mk_surjective
  rw [← Ideal.Quotient.mk_algebraMap] at h
  have h' := SerAux.isUnit_iff.1 (isUnit_of_map_unit (Ideal.Quotient.mk I) _ h)
  simpa using h'

omit [IsCNL O] in
theorem locAlg {U V : Type} [CommRing U] [CommRing V] [Algebra O U] [Algebra O V] (g : U →+* V)
    (hg : ∀ o, g (algebraMap O U o) = algebraMap O V o) (hV : ∀ o, IsUnit (algebraMap O V o) → IsUnit o) :
    IsLocalHom (algebraMap O U) := ⟨fun o hu => hV o (by simpa [hg] using hu.map g)⟩

theorem exists_gen {I : Ideal (Ser O τ)} [IsCNL (Ser O τ ⧸ I)] :
    ∃ (m : ℕ) (z : Fin m → Ser O τ), (∀ i, z i ∈ maximalIdeal _) ∧ ∀ r, ∃ g : Ser O (Fin m), r - Ser.ev O z g ∈ I := by
  have hI : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ mk_surjective
  obtain ⟨m, π, s, c⟩ := Smo.exists_pres (algebraMap O (Ser O τ ⧸ I)) (mk_surjective.forall.2 fun r =>
    ⟨Ser.const O r, by rw [← Ideal.Quotient.mk_algebraMap, ← map_sub]; exact map_nonunit _ _ (Ser.sub_const_mem_max r)⟩)
  choose z hz using fun i => mk_surjective (π (MvPowerSeries.X i))
  have zm (i) : z i ∈ maximalIdeal (Ser O τ) := fun u => Smo.X_mem s i (by rw [← hz i]; exact u.map _)
  obtain ⟨e, he⟩ := Ser.exists_equiv (O := O) (σ := Fin m)
  have he' (i) : e.symm (MvPowerSeries.X i) = Ser.X O i := by rw [AlgEquiv.symm_apply_eq, he]
  have key : ∀ y, π y = (Ideal.Quotient.mk I) (Ser.ev O z (e.symm y)) := Smo.ps_ext π
    ((Ideal.Quotient.mk I).comp ((Ser.ev O z).toRingHom.comp (e.symm : MvPowerSeries (Fin m) O →ₐ[O] Ser O (Fin m)).toRingHom))
    (fun i => Smo.X_mem s i)
    (fun a => by
      have : (MvPowerSeries.C a : MvPowerSeries (Fin m) O) = algebraMap O _ a := by simp [MvPowerSeries.algebraMap_apply]
      show π (MvPowerSeries.C a) = Ideal.Quotient.mk I (Ser.ev O z (e.symm (MvPowerSeries.C a)))
      rw [c, this, AlgEquiv.commutes, AlgHom.commutes, Ideal.Quotient.mk_algebraMap])
    (fun i => by simp [he', Ser.ev_X zm, hz])
  refine ⟨m, z, zm, fun r => ?_⟩
  obtain ⟨y, hy⟩ := s (Ideal.Quotient.mk I r)
  exact ⟨e.symm y, Ideal.Quotient.eq.1 (hy.symm.trans (key y))⟩

theorem isCompleteNoetherianLocal_quot_sup {J : Ideal (Ser O σ)} {K : Ideal (Ser O ρ)} [IsCNL (Ser O σ ⧸ J)] [IsCNL (Ser O ρ ⧸ K)]
    (h : J.map (sL O σ ρ) ⊔ K.map (sR O σ ρ) ≠ ⊤) : IsCNL (Ser O (σ ⊕ ρ) ⧸ (J.map (sL O σ ρ) ⊔ K.map (sR O σ ρ))) := by
  generalize hIe : J.map (sL O σ ρ) ⊔ K.map (sR O σ ρ) = I at h ⊢
  have := Ideal.Quotient.nontrivial_iff.2 h
  obtain ⟨m₁, z₁, zm₁, g₁⟩ := exists_gen (I := J)
  obtain ⟨m₂, z₂, zm₂, g₂⟩ := exists_gen (I := K)
  let a : Fin (m₁ + m₂) → Ser O (σ ⊕ ρ) := Fin.addCases (motive := fun _ => Ser O (σ ⊕ ρ)) (fun i => sL O σ ρ (z₁ i))
    fun j => sR O σ ρ (z₂ j)
  have am : ∀ k, a k ∈ maximalIdeal _ := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [a] using (show sL O σ ρ (z₁ i) ∈ maximalIdeal _ from fun u => zm₁ i (isUnit_of_map_unit (sL O σ ρ) _ u))
    · simpa [a] using (show sR O σ ρ (z₂ j) ∈ maximalIdeal _ from fun u => zm₂ j (isUnit_of_map_unit (sR O σ ρ) _ u))
  let F : Ser O (Fin (m₁ + m₂)) →ₐ[O] Ser O (σ ⊕ ρ) := Ser.ev O a
  have e₁ : F.comp (Ser.ev O fun i => Ser.X O (Fin.castAdd m₂ i)) = (sL O σ ρ).comp (Ser.ev O z₁) :=
    Ser.hom_ext _ _ fun i => by
      simp only [AlgHom.comp_apply, F, Ser.ev_X (fun _ => Ser.X_mem _), Ser.ev_X am, Ser.ev_X zm₁, a, Fin.addCases_left]
  have e₂ : F.comp (Ser.ev O fun j => Ser.X O (Fin.natAdd m₁ j)) = (sR O σ ρ).comp (Ser.ev O z₂) :=
    Ser.hom_ext _ _ fun j => by
      simp only [AlgHom.comp_apply, F, Ser.ev_X (fun _ => Ser.X_mem _), Ser.ev_X am, Ser.ev_X zm₂, a, Fin.addCases_right]
  have hw : ∀ v : σ ⊕ ρ, ∃ w, Ser.X O v - F w ∈ I := by
    rintro (b | b)
    · obtain ⟨g, hg⟩ := g₁ (Ser.X O b)
      refine ⟨Ser.ev O (fun i => Ser.X O (Fin.castAdd m₂ i)) g, ?_⟩
      rw [← AlgHom.comp_apply F, e₁, AlgHom.comp_apply, ← sL_X, ← map_sub, ← hIe]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg)
    · obtain ⟨g, hg⟩ := g₂ (Ser.X O b)
      refine ⟨Ser.ev O (fun j => Ser.X O (Fin.natAdd m₁ j)) g, ?_⟩
      rw [← AlgHom.comp_apply F, e₂, AlgHom.comp_apply, ← sR_X, ← map_sub, ← hIe]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hg)
  choose w hw using hw
  have wm : ∀ v, w v ∈ maximalIdeal (Ser O (Fin (m₁ + m₂))) := fun v u =>
    (Submodule.sub_mem_iff_right _ (Ser.X_mem v)).1 (le_maximalIdeal h (hw v)) (u.map F)
  have sur : ∀ r, r - F (Ser.ev O w r) ∈ I := fun r => by
    simpa using Ser.sub_mem (AlgHom.id O _) (F.comp (Ser.ev O w)) (I := I)
      (fun v => by simpa [Ser.ev_X wm] using hw v) r
  obtain ⟨e, -⟩ := Ser.exists_equiv (O := O) (σ := Fin (m₁ + m₂))
  exact isCNL_of_surjective_of_nontrivial ((Ideal.Quotient.mk I).comp
      (F.toRingHom.comp (e.symm : MvPowerSeries (Fin (m₁ + m₂)) O →ₐ[O] Ser O (Fin (m₁ + m₂))).toRingHom))
    fun u => by
      obtain ⟨r, rfl⟩ := mk_surjective u
      exact ⟨e (Ser.ev O w r), by simpa using (Ideal.Quotient.eq.2 (sur r)).symm⟩

theorem smoothAt_prod {f : B →ₐ[O] Ser O σ} {𝔠 : Ideal B} {J 𝔭 : Ideal (Ser O σ)} {K 𝔮 : Ideal (Ser O ρ)}
    {P : Ideal (Ser O (σ ⊕ ρ))} (h₁ : SmoothAt f 𝔠 J 𝔭) (h₂ : SmoothAt (Algebra.ofId O (Ser O ρ)) ⊥ K 𝔮)
    (hP : P.IsPrime) (hI : J.map (sL O σ ρ) ⊔ K.map (sR O σ ρ) ≤ P) (c₁ : P.comap (sL O σ ρ) ≤ 𝔭)
    (c₂ : P.comap (sR O σ ρ) ≤ 𝔮) :
    SmoothAt ((sL O σ ρ).comp f) 𝔠 (J.map (sL O σ ρ) ⊔ K.map (sR O σ ρ)) P := by
  have := h₁.cnl; have := h₁.isCompleteNoetherianLocal_quotient₄; have := h₂.cnl; have := h₂.isCompleteNoetherianLocal_quotient₄
  have hIt : J.map (sL O σ ρ) ⊔ K.map (sR O σ ρ) ≠ ⊤ := ne_top_of_le_ne_top hP.ne_top hI
  have cT := isCompleteNoetherianLocal_quot_sup hIt
  generalize hIe : J.map (sL O σ ρ) ⊔ K.map (sR O σ ρ) = I at hI hIt cT ⊢
  have : Nontrivial (Ser O (σ ⊕ ρ) ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hIt
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ mk_surjective
  have lJ : J ≤ I.comap (sL O σ ρ) := Ideal.map_le_iff_le_comap.1 (by rw [← hIe]; exact le_sup_left)
  have lK : K ≤ I.comap (sR O σ ρ) := Ideal.map_le_iff_le_comap.1 (by rw [← hIe]; exact le_sup_right)
  have lχ : 𝔠 ≤ I.comap ((sL O σ ρ).comp f) := fun x hx => lJ (h₁.le hx)
  let jS : Ser O σ ⧸ J →+* Ser O (σ ⊕ ρ) ⧸ I := Ideal.quotientMap I (sL O σ ρ).toRingHom lJ
  let jQ : Ser O ρ ⧸ K →+* Ser O (σ ⊕ ρ) ⧸ I := Ideal.quotientMap I (sR O σ ρ).toRingHom lK
  let χ : B ⧸ 𝔠 →+* Ser O (σ ⊕ ρ) ⧸ I := Ideal.quotientMap I ((sL O σ ρ).comp f).toRingHom lχ
  have cosetMap_mk₃ (s) : jS (Ideal.Quotient.mk J s) = Ideal.Quotient.mk I (sL O σ ρ s) := Ideal.quotientMap_mk
  have jQ_mk (s) : jQ (Ideal.Quotient.mk K s) = Ideal.Quotient.mk I (sR O σ ρ s) := Ideal.quotientMap_mk
  have χ_mk (b) : χ (Ideal.Quotient.mk 𝔠 b) = Ideal.Quotient.mk I (sL O σ ρ (f b)) := Ideal.quotientMap_mk
  have jS_max (x) (hx : x ∈ maximalIdeal (Ser O σ ⧸ J)) : jS x ∈ maximalIdeal (Ser O (σ ⊕ ρ) ⧸ I) := by
    obtain ⟨s, rfl⟩ := mk_surjective x
    rw [cosetMap_mk₃]
    exact map_nonunit _ _ (show sL O σ ρ s ∈ maximalIdeal _ from fun u => hx ((isUnit_of_map_unit (sL O σ ρ) _ u).map _))
  have jQ_max (x) (hx : x ∈ maximalIdeal (Ser O ρ ⧸ K)) : jQ x ∈ maximalIdeal (Ser O (σ ⊕ ρ) ⧸ I) := by
    obtain ⟨s, rfl⟩ := mk_surjective x
    rw [jQ_mk]
    exact map_nonunit _ _ (show sR O σ ρ s ∈ maximalIdeal _ from fun u => hx ((isUnit_of_map_unit (sR O σ ρ) _ u).map _))
  obtain ⟨a₁, π₁, s₁, hc₁⟩ := Smo.pres (O := O) h₁.le
  obtain ⟨a₂, π₂, s₂, hc₂⟩ := Smo.pres (O := O) h₂.le
  let κ : O ⧸ (⊥ : Ideal O) →+* B ⧸ 𝔠 := Ideal.Quotient.lift ⊥ (algebraMap O (B ⧸ 𝔠)) fun x hx => by
    rw [Ideal.mem_bot] at hx; simp [hx]
  have κ_mk (o) : κ (Ideal.Quotient.mk ⊥ o) = algebraMap O (B ⧸ 𝔠) o := Ideal.Quotient.lift_mk _ _ _
  have Xm {k : ℕ} {A : Type} [CommRing A] [IsLocalRing A] (i : Fin k) : (MvPowerSeries.X i : PS k A) ∈ maximalIdeal (PS k A) := by
    simp [MvPowerSeries.isUnit_iff_constantCoeff]
  obtain ⟨ι₁, ι₁C, ι₁X⟩ := Smo.ev (MvPowerSeries.C : B ⧸ 𝔠 →+* PS (a₁ + a₂) (B ⧸ 𝔠)) (maximalIdeal _)
    (fun i => MvPowerSeries.X (Fin.castAdd a₂ i)) fun i => Xm _
  obtain ⟨ι₂, ι₂C, ι₂X⟩ := Smo.ev ((MvPowerSeries.C : B ⧸ 𝔠 →+* PS (a₁ + a₂) (B ⧸ 𝔠)).comp κ) (maximalIdeal _)
    (fun j => MvPowerSeries.X (Fin.natAdd a₁ j)) fun j => Xm _
  let xs : Fin (a₁ + a₂) → Ser O (σ ⊕ ρ) ⧸ I := Fin.addCases (motive := fun _ => Ser O (σ ⊕ ρ) ⧸ I)
    (fun i => jS (π₁ (MvPowerSeries.X i))) fun j => jQ (π₂ (MvPowerSeries.X j))
  have xm : ∀ k, xs k ∈ maximalIdeal _ := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [xs] using jS_max _ (Smo.X_mem s₁ i)
    · simpa [xs] using jQ_max _ (Smo.X_mem s₂ j)
  obtain ⟨π, πC, πX⟩ := Smo.ev χ (maximalIdeal _) xs xm
  have hπι₁ : ∀ x, π (ι₁ x) = jS (π₁ x) := Smo.ps_ext (π.comp ι₁) (jS.comp π₁)
    (fun i => by simpa [ι₁X, πX] using xm (Fin.castAdd a₂ i))
    (mk_surjective.forall.2 fun b => by simp [ι₁C, πC, hc₁, χ_mk, cosetMap_mk₃])
    (fun i => by simp [ι₁X, πX, xs])
  have hπι₂ : ∀ x, π (ι₂ x) = jQ (π₂ x) := Smo.ps_ext (π.comp ι₂) (jQ.comp π₂)
    (fun j => by simpa [ι₂X, πX] using xm (Fin.natAdd a₁ j))
    (mk_surjective.forall.2 fun o => by
      simp only [RingHom.comp_apply, ι₂C, κ_mk, πC, hc₂]
      rw [← Ideal.Quotient.mk_algebraMap, χ_mk, jQ_mk, AlgHom.commutes, AlgHom.commutes, Algebra.ofId_apply, AlgHom.commutes])
    (fun j => by simp [ι₂X, πX, xs])
  have hJt : J ≠ ⊤ := ne_top_of_le_ne_top h₁.prime.ne_top h₁.mem
  have hKt : K ≠ ⊤ := ne_top_of_le_ne_top h₂.prime.ne_top h₂.mem
  have : IsLocalHom (Ideal.Quotient.mk J) := IsLocalHom.of_surjective _ mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk K) := IsLocalHom.of_surjective _ mk_surjective
  have : IsLocalHom (algebraMap O (Ser O (σ ⊕ ρ) ⧸ I)) := locAlg (RingHom.id _) (fun _ => rfl) (unit_of_alg hIt)
  have : IsLocalHom (algebraMap O (Ser O σ ⧸ J)) := locAlg (RingHom.id _) (fun _ => rfl) (unit_of_alg hJt)
  have : IsLocalHom (algebraMap O (Ser O ρ ⧸ K)) := locAlg (RingHom.id _) (fun _ => rfl) (unit_of_alg hKt)
  have gπ (o : O) : π (algebraMap O (PS (a₁ + a₂) (B ⧸ 𝔠)) o) = algebraMap O (Ser O (σ ⊕ ρ) ⧸ I) o := by
    rw [MvPowerSeries.algebraMap_apply, πC, ← Ideal.Quotient.mk_algebraMap, χ_mk, AlgHom.commutes, AlgHom.commutes,
      Ideal.Quotient.mk_algebraMap]
  have gπ₁ (o : O) : π₁ (algebraMap O (PS a₁ (B ⧸ 𝔠)) o) = algebraMap O (Ser O σ ⧸ J) o := by
    rw [MvPowerSeries.algebraMap_apply, ← Ideal.Quotient.mk_algebraMap, hc₁, AlgHom.commutes, Ideal.Quotient.mk_algebraMap]
  have gπ₂ (o : O) : π₂ (algebraMap O (PS a₂ (O ⧸ (⊥ : Ideal O))) o) = algebraMap O (Ser O ρ ⧸ K) o := by
    rw [MvPowerSeries.algebraMap_apply, Ideal.Quotient.algebraMap_eq, hc₂, Algebra.ofId_apply, Ideal.Quotient.mk_algebraMap]
  have gι₁ (o : O) : ι₁ (algebraMap O (PS a₁ (B ⧸ 𝔠)) o) = algebraMap O (PS (a₁ + a₂) (B ⧸ 𝔠)) o := by
    rw [MvPowerSeries.algebraMap_apply, ι₁C, MvPowerSeries.algebraMap_apply]
  have gι₂ (o : O) : ι₂ (algebraMap O (PS a₂ (O ⧸ (⊥ : Ideal O))) o) = algebraMap O (PS (a₁ + a₂) (B ⧸ 𝔠)) o := by
    rw [MvPowerSeries.algebraMap_apply, ι₂C, RingHom.comp_apply, Ideal.Quotient.algebraMap_eq, κ_mk,
      MvPowerSeries.algebraMap_apply]
  have : IsLocalHom (algebraMap O (PS (a₁ + a₂) (B ⧸ 𝔠))) := locAlg π gπ (unit_of_alg hIt)
  have : IsLocalHom (algebraMap O (PS a₁ (B ⧸ 𝔠))) := locAlg π₁ gπ₁ (unit_of_alg hJt)
  have : IsLocalHom (algebraMap O (PS a₂ (O ⧸ (⊥ : Ideal O)))) := locAlg π₂ gπ₂ (unit_of_alg hKt)
  let πA : PS (a₁ + a₂) (B ⧸ 𝔠) →ₐ[O] Ser O (σ ⊕ ρ) ⧸ I := { π with commutes' := gπ }
  let π₁A : PS a₁ (B ⧸ 𝔠) →ₐ[O] Ser O σ ⧸ J := { π₁ with commutes' := gπ₁ }
  let π₂A : PS a₂ (O ⧸ (⊥ : Ideal O)) →ₐ[O] Ser O ρ ⧸ K := { π₂ with commutes' := gπ₂ }
  let ι₁A : PS a₁ (B ⧸ 𝔠) →ₐ[O] PS (a₁ + a₂) (B ⧸ 𝔠) := { ι₁ with commutes' := gι₁ }
  let ι₂A : PS a₂ (O ⧸ (⊥ : Ideal O)) →ₐ[O] PS (a₁ + a₂) (B ⧸ 𝔠) := { ι₂ with commutes' := gι₂ }
  choose y₁ hy₁ using fun a : σ => s₁ (Ideal.Quotient.mk J (Ser.X O a))
  choose y₂ hy₂ using fun b : ρ => s₂ (Ideal.Quotient.mk K (Ser.X O b))
  have y₁m (a) : y₁ a ∈ maximalIdeal _ := fun u =>
    (show Ideal.Quotient.mk J (Ser.X O a) ∈ maximalIdeal _ from map_nonunit _ _ (Ser.X_mem a)) (hy₁ a ▸ u.map π₁)
  have y₂m (b) : y₂ b ∈ maximalIdeal _ := fun u =>
    (show Ideal.Quotient.mk K (Ser.X O b) ∈ maximalIdeal _ from map_nonunit _ _ (Ser.X_mem b)) (hy₂ b ▸ u.map π₂)
  let zs : σ ⊕ ρ → PS (a₁ + a₂) (B ⧸ 𝔠) := Sum.elim (fun a => ι₁ (y₁ a)) fun b => ι₂ (y₂ b)
  have zm : ∀ v, zs v ∈ maximalIdeal _ := by
    rintro (a | b)
    · have : π (ι₁ (y₁ a)) ∈ maximalIdeal _ := by
        rw [hπι₁, hy₁]; exact jS_max _ (map_nonunit _ _ (Ser.X_mem a))
      exact fun u => this (u.map π)
    · have : π (ι₂ (y₂ b)) ∈ maximalIdeal _ := by
        rw [hπι₂, hy₂]; exact jQ_max _ (map_nonunit _ _ (Ser.X_mem b))
      exact fun u => this (u.map π)
  let Z : Ser O (σ ⊕ ρ) →ₐ[O] PS (a₁ + a₂) (B ⧸ 𝔠) := Ser.ev O zs
  have Z_X (v) : Z (Ser.X O v) = zs v := Ser.ev_X zm v
  have : IsLocalHom (Ideal.Quotient.mkₐ O I) := (Ser.isLocalHom_iff _).2 fun v => by
    simpa using map_nonunit (Ideal.Quotient.mk I) _ (Ser.X_mem v)
  have πZ : Ideal.Quotient.mkₐ O I = πA.comp Z := Ser.hom_ext _ _ fun v => by
    rcases v with a | b
    · simp [πA, Z_X, zs, hπι₁, hy₁, cosetMap_mk₃, sL_X]
    · simp [πA, Z_X, zs, hπι₂, hy₂, jQ_mk, sR_X]
  have hsurj : Function.Surjective π := fun u => by
    obtain ⟨r, rfl⟩ := mk_surjective u
    exact ⟨Z r, by simpa [πA] using (AlgHom.congr_fun πZ r).symm⟩
  let K₀ : Ideal (PS (a₁ + a₂) (B ⧸ 𝔠)) := (RingHom.ker π₁).map ι₁ ⊔ (RingHom.ker π₂).map ι₂
  have hK₀ : K₀ ≤ RingHom.ker π := sup_le
    (Ideal.map_le_iff_le_comap.2 fun y hy => by simp [RingHom.mem_ker, hπι₁, RingHom.mem_ker.1 hy])
    (Ideal.map_le_iff_le_comap.2 fun y hy => by simp [RingHom.mem_ker, hπι₂, RingHom.mem_ker.1 hy])
  have m₁ {y} (hy : π₁ y = 0) : ι₁ y ∈ K₀ := Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hy)
  have m₂ {y} (hy : π₂ y = 0) : ι₂ y ∈ K₀ := Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hy)
  have : Nontrivial (PS (a₁ + a₂) (B ⧸ 𝔠) ⧸ K₀) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (RingHom.ker_ne_top π) hK₀)
  have cQ : IsCNL (PS (a₁ + a₂) (B ⧸ 𝔠) ⧸ K₀) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk K₀) mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk K₀) := IsLocalHom.of_surjective _ mk_surjective
  have : IsLocalHom (algebraMap O (PS (a₁ + a₂) (B ⧸ 𝔠) ⧸ K₀)) :=
    locAlg (Ideal.Quotient.lift K₀ π fun x hx => RingHom.mem_ker.1 (hK₀ hx))
      (fun o => by rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.lift_mk, gπ]) (unit_of_alg hIt)
  have : IsLocalHom (Ideal.Quotient.mkₐ O J) := (Ser.isLocalHom_iff _).2 fun v => by
    simpa using map_nonunit (Ideal.Quotient.mk J) _ (Ser.X_mem v)
  have : IsLocalHom (Ideal.Quotient.mkₐ O K) := (Ser.isLocalHom_iff _).2 fun v => by
    simpa using map_nonunit (Ideal.Quotient.mk K) _ (Ser.X_mem v)
  let Y₁ : Ser O σ →ₐ[O] PS a₁ (B ⧸ 𝔠) := Ser.ev O y₁
  let Y₂ : Ser O ρ →ₐ[O] PS a₂ (O ⧸ (⊥ : Ideal O)) := Ser.ev O y₂
  have hY₁ : Ideal.Quotient.mkₐ O J = π₁A.comp Y₁ := Ser.hom_ext _ _ fun a => by simp [π₁A, Y₁, Ser.ev_X y₁m, hy₁]
  have hY₂ : Ideal.Quotient.mkₐ O K = π₂A.comp Y₂ := Ser.hom_ext _ _ fun b => by simp [π₂A, Y₂, Ser.ev_X y₂m, hy₂]
  have hY₁' (s) : π₁ (Y₁ s) = Ideal.Quotient.mk J s := by simpa [π₁A] using (AlgHom.congr_fun hY₁ s).symm
  have hY₂' (s) : π₂ (Y₂ s) = Ideal.Quotient.mk K s := by simpa [π₂A] using (AlgHom.congr_fun hY₂ s).symm
  have : IsLocalHom (Z.comp (sL O σ ρ)) := (Ser.isLocalHom_iff _).2 fun a => by
    simpa [sL_X, Z_X, zs] using zm (Sum.inl a)
  have : IsLocalHom (Z.comp (sR O σ ρ)) := (Ser.isLocalHom_iff _).2 fun b => by
    simpa [sR_X, Z_X, zs] using zm (Sum.inr b)
  have hZ₁ : Z.comp (sL O σ ρ) = ι₁A.comp Y₁ := Ser.hom_ext _ _ fun a => by
    simp [sL_X, Z_X, zs, ι₁A, Y₁, Ser.ev_X y₁m]
  have hZ₂ : Z.comp (sR O σ ρ) = ι₂A.comp Y₂ := Ser.hom_ext _ _ fun b => by
    simp [sR_X, Z_X, zs, ι₂A, Y₂, Ser.ev_X y₂m]
  have hZ₁' (s) : Z (sL O σ ρ s) = ι₁ (Y₁ s) := by simpa [ι₁A] using AlgHom.congr_fun hZ₁ s
  have hZ₂' (s) : Z (sR O σ ρ s) = ι₂ (Y₂ s) := by simpa [ι₂A] using AlgHom.congr_fun hZ₂ s
  let ψ : Ser O (σ ⊕ ρ) →+* PS (a₁ + a₂) (B ⧸ 𝔠) ⧸ K₀ := (Ideal.Quotient.mk K₀).comp Z.toRingHom
  have hψ : I ≤ RingHom.ker ψ := by
    rw [← hIe]
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun s hs => ?_) (Ideal.map_le_iff_le_comap.2 fun s hs => ?_)
    · simp only [Ideal.mem_comap, RingHom.mem_ker, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        hZ₁', Ideal.Quotient.eq_zero_iff_mem]
      exact m₁ (by rw [hY₁']; exact Ideal.Quotient.eq_zero_iff_mem.2 hs)
    · simp only [Ideal.mem_comap, RingHom.mem_ker, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        hZ₂', Ideal.Quotient.eq_zero_iff_mem]
      exact m₂ (by rw [hY₂']; exact Ideal.Quotient.eq_zero_iff_mem.2 hs)
  let ψ' := Ideal.Quotient.lift I ψ fun r hr => RingHom.mem_ker.1 (hψ hr)
  have ψ'mk (r) : ψ' (Ideal.Quotient.mk I r) = Ideal.Quotient.mk K₀ (Z r) := Ideal.Quotient.lift_mk _ _ _
  have key : ∀ x, Ideal.Quotient.mk K₀ x = ψ' (π x) := Smo.ps_ext (Ideal.Quotient.mk K₀) (ψ'.comp π)
    (fun i => map_nonunit _ _ (Xm i))
    (mk_surjective.forall.2 fun b => by
      rw [RingHom.comp_apply, πC, χ_mk, ψ'mk, hZ₁', Ideal.Quotient.eq, ← ι₁C, ← map_sub]
      exact m₁ (by rw [map_sub, hc₁, hY₁', sub_self]))
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · obtain ⟨s, hs⟩ := mk_surjective (π₁ (MvPowerSeries.X i))
        rw [RingHom.comp_apply, πX]
        simp only [xs, Fin.addCases_left]
        rw [← hs, cosetMap_mk₃, ψ'mk, hZ₁', Ideal.Quotient.eq, ← ι₁X i, ← map_sub]
        exact m₁ (by rw [map_sub, hY₁', hs, sub_self])
      · obtain ⟨s, hs⟩ := mk_surjective (π₂ (MvPowerSeries.X j))
        rw [RingHom.comp_apply, πX]
        simp only [xs, Fin.addCases_right]
        rw [← hs, jQ_mk, ψ'mk, hZ₂', Ideal.Quotient.eq, ← ι₂X j, ← map_sub]
        exact m₂ (by rw [map_sub, hY₂', hs, sub_self]))
  have hker (x) (hx : π x = 0) : x ∈ K₀ := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [key, hx, map_zero])
  have : P.IsPrime := hP
  have cP : IsCNL (Ser O (σ ⊕ ρ) ⧸ P) := Smo.isCompleteNoetherianLocal_quotient_of_le hI le_rfl hP
  have : IsLocalHom (Ideal.Quotient.mk P) := IsLocalHom.of_surjective _ mk_surjective
  let Φ := (factor hI).comp π
  have Φs : Function.Surjective Φ := (factor_surjective hI).comp hsurj
  let φ₁ := (factor hI).comp jS
  let φ₂ := (factor hI).comp jQ
  have φ₁_mk (s) : φ₁ (Ideal.Quotient.mk J s) = Ideal.Quotient.mk P (sL O σ ρ s) := by simp [φ₁, cosetMap_mk₃, factor_mk]
  have φ₂_mk (s) : φ₂ (Ideal.Quotient.mk K s) = Ideal.Quotient.mk P (sR O σ ρ s) := by simp [φ₂, jQ_mk, factor_mk]
  have : IsLocalHom φ₁ := ⟨fun y hu => by
    obtain ⟨s, rfl⟩ := mk_surjective y
    rw [φ₁_mk] at hu
    exact (isUnit_of_map_unit (sL O σ ρ) _ (isUnit_of_map_unit (Ideal.Quotient.mk P) _ hu)).map _⟩
  have : IsLocalHom φ₂ := ⟨fun y hu => by
    obtain ⟨s, rfl⟩ := mk_surjective y
    rw [φ₂_mk] at hu
    exact (isUnit_of_map_unit (sR O σ ρ) _ (isUnit_of_map_unit (Ideal.Quotient.mk P) _ hu)).map _⟩
  obtain ⟨u₁, hu₁, st₁⟩ := h₁.strong φ₁ fun x hx => c₁ (by
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← φ₁_mk]; exact hx)
  obtain ⟨u₂, hu₂, st₂⟩ := h₂.strong φ₂ fun x hx => c₂ (by
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← φ₂_mk]; exact hx)
  have e₁ (x) : Φ (ι₁ x) = (φ₁.comp π₁) x := by simp [Φ, φ₁, hπι₁]
  have e₂ (x) : Φ (ι₂ x) = (φ₂.comp π₂) x := by simp [Φ, φ₂, hπι₂]
  refine Smo.of_pres hP hI lχ π hsurj (fun b => by rw [πC, χ_mk]; rfl) fun l hl => ?_
  obtain ⟨d₁, hd₁, d₁C, d₁k⟩ := st₁.weak MvPowerSeries.C π₁ s₁
    (mk_surjective.forall.2 fun b => by rw [hc₁]; rfl)
    (hl.comp ι₁ e₁ fun x hx => by simp [RingHom.mem_ker, hπι₁, RingHom.mem_ker.1 hx])
  obtain ⟨d₂, hd₂, d₂C, d₂k⟩ := st₂.weak MvPowerSeries.C π₂ s₂
    (mk_surjective.forall.2 fun o => by rw [hc₂]; rfl)
    (hl.comp ι₂ e₂ fun x hx => by simp [RingHom.mem_ker, hπι₂, RingHom.mem_ker.1 hx])
  let v : Fin (a₁ + a₂) → Ser O (σ ⊕ ρ) ⧸ P := Fin.addCases (motive := fun _ => Ser O (σ ⊕ ρ) ⧸ P)
    (fun i => u₂ * d₁ (MvPowerSeries.X i)) fun j => u₁ * d₂ (MvPowerSeries.X j)
  let d : PS (a₁ + a₂) (B ⧸ 𝔠) → Ser O (σ ⊕ ρ) ⧸ P := fun x =>
    ∑ k, v k * Φ (CompatibilityTheory.MvPowerSeries.pderiv (B ⧸ 𝔠) k x)
  have hd : Smo.Der Φ d := ⟨fun x y => by simp only [d, map_add, mul_add, Finset.sum_add_distrib], fun x y => by
    simp only [d, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring⟩
  have pC (k : Fin (a₁ + a₂)) (c : B ⧸ 𝔠) : CompatibilityTheory.MvPowerSeries.pderiv (B ⧸ 𝔠) k (MvPowerSeries.C c) = 0 := by
    simpa [MvPowerSeries.algebraMap_apply] using (CompatibilityTheory.MvPowerSeries.pderiv (B ⧸ 𝔠) k).map_algebraMap c
  have dC (c) : d (MvPowerSeries.C c) = 0 := by simp [d, pC]
  have dX (k) : d (MvPowerSeries.X k) = v k := by
    simp [d, MvPowerSeries.pderiv_X, Pi.single_apply, apply_ite Φ]
  refine ⟨u₁ * u₂, mul_ne_zero hu₁ hu₂, d, hd, dC, ?_⟩
  let N : Ideal (PS (a₁ + a₂) (B ⧸ 𝔠)) :=
    { carrier := {x | π x = 0 ∧ d x = u₁ * u₂ * l x}
      add_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], by rw [hd.add, hl.add x hx.1 y hy.1, hx.2, hy.2]; ring⟩
      zero_mem' := ⟨map_zero π, by
        have a : d 0 = 0 := by simpa using hd.add 0 0
        have b : l 0 = 0 := by simpa using hl.add 0 (map_zero π) 0 (map_zero π)
        show d 0 = u₁ * u₂ * l 0
        rw [a, b, mul_zero]⟩
      smul_mem' := fun c {x} hx => ⟨by simp [hx.1], by
        simp only [smul_eq_mul]
        rw [hd.mul, hl.mul c x hx.1, show Φ x = 0 by simp [Φ, hx.1], hx.2]; ring⟩ }
  have hN : K₀ ≤ N := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun y hy => ⟨by simp [hπι₁, RingHom.mem_ker.1 hy], ?_⟩)
      (Ideal.map_le_iff_le_comap.2 fun y hy => ⟨by simp [hπι₂, RingHom.mem_ker.1 hy], ?_⟩)
    · have D := Smo.Der.ext (φ := φ₁.comp π₁) (fun i => by rw [← e₁, ι₁X]; exact Smo.X_mem Φs _)
        (hd.comp ι₁ e₁) (d' := fun x => u₂ * d₁ x) ⟨fun x y => by rw [hd₁.add]; ring, fun x y => by rw [hd₁.mul]; ring⟩
        (fun c => by simp [ι₁C, dC, d₁C]) (fun i => by simp [ι₁X, dX, v]) y
      show d (ι₁ y) = u₁ * u₂ * l (ι₁ y)
      rw [D, d₁k y (RingHom.mem_ker.1 hy)]; ring
    · have D := Smo.Der.ext (φ := φ₂.comp π₂) (fun j => by rw [← e₂, ι₂X]; exact Smo.X_mem Φs _)
        (hd.comp ι₂ e₂) (d' := fun x => u₁ * d₂ x) ⟨fun x y => by rw [hd₂.add]; ring, fun x y => by rw [hd₂.mul]; ring⟩
        (fun c => by simp [ι₂C, dC, d₂C]) (fun j => by simp [ι₂X, dX, v]) y
      show d (ι₂ y) = u₁ * u₂ * l (ι₂ y)
      rw [D, d₂k y (RingHom.mem_ker.1 hy)]; ring
  exact fun x hx => (hN (hker x hx)).2

end ArtinAllFieldsProofs.SourceSmoothness
