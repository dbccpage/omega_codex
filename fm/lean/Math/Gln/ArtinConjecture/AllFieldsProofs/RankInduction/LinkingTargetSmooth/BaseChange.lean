import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.ClosedConditions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TargetSmoothness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Smo ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient Function

section
variable {O : Type} [CommRing O] [IsCNL O]

theorem mk_local {R : Type} [CommRing R] [IsLocalRing R] {I : Ideal R} (h : I ≠ ⊤) : IsLocalHom (Ideal.Quotient.mk I) :=
  have := Ideal.Quotient.nontrivial_iff.2 h
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) mk_surjective
  IsLocalHom.of_surjective _ mk_surjective

theorem alg_local {ρ : Type} {I : Ideal (Ser O ρ)} (h : I ≠ ⊤) : IsLocalHom (algebraMap O (Ser O ρ ⧸ I)) := by
  have : IsLocalHom (algebraMap O (Ser O ρ)) := AnalyticLocalRing.loc
  have := mk_local h
  rw [IsScalarTower.algebraMap_eq O (Ser O ρ) (Ser O ρ ⧸ I)]
  infer_instance

theorem fin_pres {ρ : Type} {I : Ideal (Ser O ρ)} [IsCNL (Ser O ρ ⧸ I)] :
    ∃ (n : ℕ) (lam : Ser O (Fin n) →ₐ[O] Ser O ρ), ∀ r, ∃ w, r - lam w ∈ I := by
  have hI : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have := mk_local hI
  have := alg_local hI
  have : AnalyticLocalRing O (Ser O ρ ⧸ I) := AnalyticLocalRing.of_isCNL
  obtain ⟨n, π, sπ, hπ⟩ := exists_pres (algebraMap O (Ser O ρ ⧸ I)) fun u => by
    obtain ⟨r, rfl⟩ := mk_surjective u
    refine ⟨Ser.const O r, ?_⟩
    have := map_nonunit (Ideal.Quotient.mk I) _ (Ser.sub_const_mem_max r)
    rwa [map_sub, Ideal.Quotient.mk_algebraMap] at this
  obtain ⟨e, he⟩ := Ser.exists_equiv (O := O) (σ := Fin n)
  let φ : Ser O (Fin n) →ₐ[O] Ser O ρ ⧸ I :=
    { toRingHom := π.comp (e : Ser O (Fin n) →+* MvPowerSeries (Fin n) O)
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
          RingHom.coe_comp, comp_apply, RingHom.coe_coe, AlgEquiv.commutes, MvPowerSeries.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply, hπ] }
  have φX : ∀ j, φ (Ser.X O j) ∈ maximalIdeal _ := fun j => by
    show π (e (Ser.X O j)) ∈ _
    rw [he]; exact X_mem sπ j
  choose v hv using fun j => mk_surjective (φ (Ser.X O j))
  have vmem : ∀ j, v j ∈ maximalIdeal _ := fun j u => φX j (by rw [← hv j]; exact u.map _)
  refine ⟨n, Ser.ev O v, fun r => ?_⟩
  have : IsLocalHom ((mkₐ O I).comp (Ser.ev O v)) := (Ser.isLocalHom_iff _).2 fun j => by
    rw [AlgHom.comp_apply, Ser.ev_X vmem, mkₐ_eq_mk, hv]; exact φX j
  have ext := Ser.hom_ext ((mkₐ O I).comp (Ser.ev O v)) φ fun j => by
    rw [AlgHom.comp_apply, Ser.ev_X vmem, mkₐ_eq_mk, hv]
  obtain ⟨w, hw⟩ := (sπ.comp e.surjective) (Ideal.Quotient.mk I r)
  refine ⟨w, Ideal.Quotient.eq.1 ?_⟩
  have := DFunLike.congr_fun ext w
  rw [AlgHom.comp_apply, mkₐ_eq_mk] at this
  rw [this]; exact hw.symm
end

section
variable {O : Type} [CommRing O]

theorem noeth_of_fin {p : ℕ} [IsScal p O] {κ ι : Type} [Finite ι] {J : Ideal (Ser O κ)} (lam : Ser O ι →ₐ[O] Ser O κ)
    (h : ∀ r, ∃ w, r - lam w ∈ J) : IsNoetherianRing (Ser O κ ⧸ J) := by
  have := RankInduction₂.Rep.isCompleteNoetherianLocal_series_of_finite (p := p) (O := O) (σ := ι)
  refine isNoetherianRing_of_surjective (Ser O ι) _ ((Ideal.Quotient.mk J).comp lam.toRingHom) (mk_surjective.forall.2 fun r => ?_)
  obtain ⟨w, hw⟩ := h r
  exact ⟨w, (Ideal.Quotient.eq.2 hw).symm⟩
end

section
variable {O : Type} [CommRing O]

theorem ser_max [IsCNL O] {σ τ : Type} (f : Ser O σ →ₐ[O] Ser O τ) {x : Ser O σ} (h : x ∈ maximalIdeal _) : f x ∈ maximalIdeal _ :=
  fun u => h (u.of_map f x)

theorem bc {p : ℕ} [IsScal p O] {σ τ ρ κ : Type} {g : Ser O σ →ₐ[O] Ser O τ} {𝔠 : Ideal (Ser O σ)} {I : Ideal (Ser O τ)}
    (α : Ser O σ →ₐ[O] Ser O ρ) {𝔡 : Ideal (Ser O ρ)} [IsCNL (Ser O ρ ⧸ 𝔡)] (hα : 𝔠 ≤ 𝔡.comap α)
    (i₁ : Ser O ρ →ₐ[O] Ser O κ) (i₂ : Ser O τ →ₐ[O] Ser O κ) (e : ρ ⊕ τ ≃ κ)
    (h₁ : ∀ r, i₁ (Ser.X O r) = Ser.X O (e (.inl r))) (h₂ : ∀ t, i₂ (Ser.X O t) = Ser.X O (e (.inr t)))
    {𝔓 : Ideal (Ser O κ)} [pr : 𝔓.IsPrime]
    (hJ : 𝔡.map i₁ ⊔ I.map i₂ ⊔ .span (Set.range fun s => i₂ (g (Ser.X O s)) - i₁ (α (Ser.X O s))) ≤ 𝔓)
    (h : SmoothAt g 𝔠 I (𝔓.comap i₂)) :
    SmoothAt i₁ 𝔡 (𝔡.map i₁ ⊔ I.map i₂ ⊔ .span (Set.range fun s => i₂ (g (Ser.X O s)) - i₁ (α (Ser.X O s)))) 𝔓 := by
  have : IsCNL O := IsScal.toIsCNL (p := p)
  set J : Ideal (Ser O κ) := 𝔡.map i₁ ⊔ I.map i₂ ⊔ .span (Set.range fun s => i₂ (g (Ser.X O s)) - i₁ (α (Ser.X O s))) with hJd
  have hA := h.cnl
  have hU := h.isCompleteNoetherianLocal_quotient₄
  have Jne : J ≠ ⊤ := ne_top_of_le_ne_top pr.ne_top hJ
  have 𝔡ne : 𝔡 ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have Ine : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have m₁ : ∀ x ∈ 𝔡, i₁ x ∈ J := fun x hx => Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx))
  have m₂ : ∀ x ∈ I, i₂ x ∈ J := fun x hx => Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx))
  have l1 : 𝔡 ≤ J.comap i₁ := m₁
  have l2 : I ≤ J.comap i₂ := m₂
  have link : ∀ x, i₂ (g x) - i₁ (α x) ∈ J :=
    Ser.sub_mem (i₂.comp g) (i₁.comp α) (I := J) fun s => Ideal.mem_sup_right (Ideal.subset_span ⟨s, rfl⟩)
  obtain ⟨n₁, lam₁, hlam₁⟩ := fin_pres (I := 𝔡)
  obtain ⟨n₂, lam₂, hlam₂⟩ := fin_pres (I := I)
  have ιmem : ∀ j, (Sum.elim (fun j => i₁ (lam₁ (Ser.X O j))) fun j => i₂ (lam₂ (Ser.X O j)) : Fin n₁ ⊕ Fin n₂ → Ser O κ) j ∈
      maximalIdeal _ := by
    rintro (j | j)
    · exact ser_max (i₁.comp lam₁) (Ser.X_mem j)
    · exact ser_max (i₂.comp lam₂) (Ser.X_mem j)
  set ι : Ser O (Fin n₁ ⊕ Fin n₂) →ₐ[O] Ser O κ := Ser.ev O (Sum.elim (fun j => i₁ (lam₁ (Ser.X O j))) fun j => i₂ (lam₂ (Ser.X O j)))
  have hι := Ser.ev_X (O := O) ιmem
  have cover : ∀ k : κ, ∃ w, Ser.X O k - ι w ∈ J := by
    intro k
    obtain ⟨k, rfl⟩ := e.surjective k
    rcases k with r | t
    · obtain ⟨w, hw⟩ := hlam₁ (Ser.X O r)
      have ext := Ser.hom_ext (ι.comp (Ser.ev O fun j => Ser.X O (Sum.inl j))) (i₁.comp lam₁) fun j => by
        rw [AlgHom.comp_apply, Ser.ev_X (fun _ => Ser.X_mem _), hι]; rfl
      refine ⟨Ser.ev O (fun j => Ser.X O (Sum.inl j)) w, ?_⟩
      have := DFunLike.congr_fun ext w
      rw [AlgHom.comp_apply, AlgHom.comp_apply] at this
      rw [this, ← h₁, ← map_sub]; exact m₁ _ hw
    · obtain ⟨w, hw⟩ := hlam₂ (Ser.X O t)
      have ext := Ser.hom_ext (ι.comp (Ser.ev O fun j => Ser.X O (Sum.inr j))) (i₂.comp lam₂) fun j => by
        rw [AlgHom.comp_apply, Ser.ev_X (fun _ => Ser.X_mem _), hι]; rfl
      refine ⟨Ser.ev O (fun j => Ser.X O (Sum.inr j)) w, ?_⟩
      have := DFunLike.congr_fun ext w
      rw [AlgHom.comp_apply, AlgHom.comp_apply] at this
      rw [this, ← h₂, ← map_sub]; exact m₂ _ hw
  choose w hw using cover
  have wmem : ∀ k, w k ∈ maximalIdeal _ := fun k u => by
    have a := le_maximalIdeal Jne (hw k)
    have b : ι (w k) ∈ maximalIdeal _ := (Submodule.sub_mem_iff_right _ (Ser.X_mem k)).1 a
    exact b (u.map ι)
  have cov : ∀ r, r - ι (Ser.ev O w r) ∈ J := Ser.sub_mem (AlgHom.id O _) (ι.comp (Ser.ev O w)) (I := J) fun k => by
    rw [AlgHom.id_apply, AlgHom.comp_apply, Ser.ev_X wmem]; exact hw k
  have := noeth_of_fin (p := p) ι fun r => ⟨_, cov r⟩
  have isCompleteNoetherianLocal_R : IsCNL (Ser O κ ⧸ J) := Ser.isCompleteNoetherianLocal_series_quotient Jne
  have mkJloc : IsLocalHom (Ideal.Quotient.mk J) := mk_local Jne
  obtain ⟨a, π, sπ, hπ⟩ := Smo.pres (O := O) (f := g) (𝔠 := 𝔠) (I := I) h.le
  set ᾱ : Ser O σ ⧸ 𝔠 →+* Ser O ρ ⧸ 𝔡 := Ideal.quotientMap 𝔡 α.toRingHom hα with hᾱ
  set β : PS a (Ser O σ ⧸ 𝔠) →+* PS a (Ser O ρ ⧸ 𝔡) := MvPowerSeries.map ᾱ with hβ
  set j₁ : Ser O ρ ⧸ 𝔡 →+* Ser O κ ⧸ J := Ideal.quotientMap J i₁.toRingHom l1 with hj₁
  set j₂ : Ser O τ ⧸ I →+* Ser O κ ⧸ J := Ideal.quotientMap J i₂.toRingHom l2 with hj₂
  have j₁mk : ∀ x, j₁ (Ideal.Quotient.mk 𝔡 x) = Ideal.Quotient.mk J (i₁ x) := fun x => Ideal.quotientMap_mk
  have j₂mk : ∀ x, j₂ (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (i₂ x) := fun x => Ideal.quotientMap_mk
  have ᾱmk : ∀ x, ᾱ (Ideal.Quotient.mk 𝔠 x) = Ideal.Quotient.mk 𝔡 (α x) := fun x => Ideal.quotientMap_mk
  have link' : ∀ x, j₂ (Ideal.Quotient.mk I (g x)) = j₁ (Ideal.Quotient.mk 𝔡 (α x)) := fun x => by
    rw [j₁mk, j₂mk]; exact Ideal.Quotient.eq.2 (link x)
  have πX : ∀ i, π (MvPowerSeries.X i) ∈ maximalIdeal _ := Smo.X_mem sπ
  choose z hz using fun i => mk_surjective (π (MvPowerSeries.X i))
  have zmem : ∀ i, z i ∈ maximalIdeal _ := fun i u => πX i (by rw [← hz i]; exact u.map _)
  have xmem : ∀ i, Ideal.Quotient.mk J (i₂ (z i)) ∈ maximalIdeal _ := fun i =>
    map_nonunit (Ideal.Quotient.mk J) _ (ser_max i₂ (zmem i))
  obtain ⟨Pz, Pzc, Pzx⟩ := Smo.ev j₁ (maximalIdeal (Ser O κ ⧸ J)) (fun i => Ideal.Quotient.mk J (i₂ (z i))) xmem
  have e1 : ∀ x, Pz (β x) = j₂ (π x) := Smo.ps_ext (Pz.comp β) (j₂.comp π)
    (fun i => by rw [RingHom.comp_apply, hβ, MvPowerSeries.map_X, Pzx]; exact xmem i)
    (mk_surjective.forall.2 fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hβ, MvPowerSeries.map_C, Pzc, ᾱmk, hπ, link'])
    (fun i => by rw [RingHom.comp_apply, RingHom.comp_apply, hβ, MvPowerSeries.map_X, Pzx, ← hz i, j₂mk])
  have locB := alg_local 𝔡ne
  have locPS : IsLocalHom (algebraMap O (PS a (Ser O ρ ⧸ 𝔡))) := ⟨fun c u => by
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C] at u
    exact locB.1 c u⟩
  have : AnalyticLocalRing O (PS a (Ser O ρ ⧸ 𝔡)) := AnalyticLocalRing.of_isCNL
  have back : ∀ v, Pz v ∈ maximalIdeal _ → v ∈ maximalIdeal _ := fun v hv u => hv (u.map Pz)
  choose y hy using fun t => sπ (Ideal.Quotient.mk I (Ser.X O t))
  set val : κ → PS a (Ser O ρ ⧸ 𝔡) := fun k =>
    Sum.elim (fun r => MvPowerSeries.C (Ideal.Quotient.mk 𝔡 (Ser.X O r))) (fun t => β (y t)) (e.symm k) with hval
  have valPz : ∀ k, Pz (val k) = Ideal.Quotient.mk J (Ser.X O k) := by
    intro k
    obtain ⟨k, rfl⟩ := e.surjective k
    rcases k with r | t
    · rw [hval]; dsimp only; rw [Equiv.symm_apply_apply, Sum.elim_inl, Pzc, j₁mk, h₁]
    · rw [hval]; dsimp only; rw [Equiv.symm_apply_apply, Sum.elim_inr, e1, hy, j₂mk, h₂]
  have valmem : ∀ k, val k ∈ maximalIdeal _ := fun k => back _ (by rw [valPz]; exact map_nonunit _ _ (Ser.X_mem k))
  set H : Ser O κ →ₐ[O] PS a (Ser O ρ ⧸ 𝔡) := Ser.ev O val with hH
  have HX : ∀ k, H (Ser.X O k) = val k := Ser.ev_X valmem
  have Pzalg : ∀ c : O, Pz (algebraMap O _ c) = algebraMap O (Ser O κ ⧸ J) c := fun c => by
    rw [MvPowerSeries.algebraMap_apply, Pzc, ← Ideal.Quotient.mk_algebraMap, j₁mk, AlgHom.commutes,
      Ideal.Quotient.mk_algebraMap]
  set Pza : PS a (Ser O ρ ⧸ 𝔡) →ₐ[O] Ser O κ ⧸ J := { Pz with commutes' := Pzalg } with hPza
  have mkJa : IsLocalHom (mkₐ O J) := ⟨fun x u => mkJloc.1 x u⟩
  have := alg_local Jne
  have : AnalyticLocalRing O (Ser O κ ⧸ J) := AnalyticLocalRing.of_isCNL
  have PzH : ∀ r, Pz (H r) = Ideal.Quotient.mk J r := by
    have := Ser.hom_ext (mkₐ O J) (Pza.comp H) fun k => by
      rw [AlgHom.comp_apply, HX, mkₐ_eq_mk]; exact (valPz k).symm
    exact fun r => (DFunLike.congr_fun this r).symm
  have sPz : Surjective Pz := mk_surjective.forall.2 fun r => ⟨H r, PzH r⟩
  have KPz : ∀ x ∈ RingHom.ker π, β x ∈ RingHom.ker Pz := fun x hx => by
    rw [RingHom.mem_ker, e1, RingHom.mem_ker.1 hx, map_zero]
  set K : Ideal (PS a (Ser O ρ ⧸ 𝔡)) := (RingHom.ker π).map β with hK
  have Kle : K ≤ RingHom.ker Pz := Ideal.map_le_iff_le_comap.2 KPz
  have Kne : K ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top Pz) Kle
  have : Nontrivial (PS a (Ser O ρ ⧸ 𝔡) ⧸ K) := Ideal.Quotient.nontrivial_iff.2 Kne
  have cnlT : IsCNL (PS a (Ser O ρ ⧸ 𝔡) ⧸ K) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk K) mk_surjective
  have mkKloc : IsLocalHom (Ideal.Quotient.mk K) := mk_local Kne
  have locT : IsLocalHom (algebraMap O (PS a (Ser O ρ ⧸ 𝔡) ⧸ K)) := by
    rw [IsScalarTower.algebraMap_eq O (PS a (Ser O ρ ⧸ 𝔡)) (PS a (Ser O ρ ⧸ 𝔡) ⧸ K)]; infer_instance
  have : AnalyticLocalRing O (PS a (Ser O ρ ⧸ 𝔡) ⧸ K) := AnalyticLocalRing.of_isCNL
  set ω : PS a (Ser O σ ⧸ 𝔠) →+* PS a (Ser O ρ ⧸ 𝔡) ⧸ K := (Ideal.Quotient.mk K).comp β with hω
  have ωker : RingHom.ker π ≤ RingHom.ker ω := fun x hx => by
    rw [RingHom.mem_ker, hω, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem _ hx
  set ωb : Ser O τ ⧸ I →+* PS a (Ser O ρ ⧸ 𝔡) ⧸ K := π.liftOfRightInverse (surjInv sπ) (rightInverse_surjInv sπ) ⟨ω, ωker⟩ with hωb
  have ωbπ : ∀ x, ωb (π x) = ω x := fun x => RingHom.liftOfRightInverse_comp_apply π _ _ ⟨ω, ωker⟩ x
  have ωbmk : ∀ x, ωb (Ideal.Quotient.mk I (g x)) = Ideal.Quotient.mk K (MvPowerSeries.C (Ideal.Quotient.mk 𝔡 (α x))) := fun x => by
    rw [← hπ, ωbπ, hω, RingHom.comp_apply, hβ, MvPowerSeries.map_C, ᾱmk]
  have ωbalg : ∀ c : O, ωb (algebraMap O _ c) = algebraMap O (PS a (Ser O ρ ⧸ 𝔡) ⧸ K) c := fun c => by
    rw [← Ideal.Quotient.mk_algebraMap, ← g.commutes, ωbmk, α.commutes, Ideal.Quotient.mk_algebraMap,
      ← MvPowerSeries.algebraMap_apply, Ideal.Quotient.mk_algebraMap]
  set ωa : Ser O τ ⧸ I →ₐ[O] PS a (Ser O ρ ⧸ 𝔡) ⧸ K := { ωb with commutes' := ωbalg } with hωa
  have Hi₂ : ∀ x, Ideal.Quotient.mk K (H (i₂ x)) = ωb (Ideal.Quotient.mk I x) := by
    have : IsLocalHom ((mkₐ O K).comp (H.comp i₂)) := (Ser.isLocalHom_iff _).2 fun t => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h₂, HX, mkₐ_eq_mk]; exact map_nonunit _ _ (valmem _)
    have := Ser.hom_ext ((mkₐ O K).comp (H.comp i₂)) (ωa.comp (mkₐ O I)) fun t => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h₂, HX, mkₐ_eq_mk, AlgHom.comp_apply, mkₐ_eq_mk, hval]
      dsimp only
      rw [Equiv.symm_apply_apply, Sum.elim_inr, ← hy t]
      show _ = ωb (π (y t))
      rw [ωbπ, hω, RingHom.comp_apply]
    exact fun x => DFunLike.congr_fun this x
  have Hi₁ : ∀ x, H (i₁ x) = MvPowerSeries.C (Ideal.Quotient.mk 𝔡 x) := by
    have : IsLocalHom (H.comp i₁) := (Ser.isLocalHom_iff _).2 fun r => by
      rw [AlgHom.comp_apply, h₁, HX]; exact valmem _
    have := Ser.hom_ext (H.comp i₁) ((IsScalarTower.toAlgHom O (Ser O ρ ⧸ 𝔡) (PS a (Ser O ρ ⧸ 𝔡))).comp (mkₐ O 𝔡)) fun r => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h₁, HX, hval, mkₐ_eq_mk, IsScalarTower.coe_toAlgHom', ← MvPowerSeries.c_eq_algebraMap]
      dsimp only
      rw [Equiv.symm_apply_apply, Sum.elim_inl]
    intro x
    have := DFunLike.congr_fun this x
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, mkₐ_eq_mk, IsScalarTower.coe_toAlgHom', ← MvPowerSeries.c_eq_algebraMap] at this
  have Jker : J ≤ RingHom.ker ((Ideal.Quotient.mk K).comp H.toRingHom) := by
    refine sup_le (sup_le (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_))
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun s => ?_))
    · rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Hi₁,
        Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero, map_zero]
    · rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Hi₂,
        Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_sub,
        Hi₂, Hi₁, ωbmk, sub_self]
  set Θ : Ser O κ ⧸ J →+* PS a (Ser O ρ ⧸ 𝔡) ⧸ K := Ideal.Quotient.lift J ((Ideal.Quotient.mk K).comp H.toRingHom) Jker with hΘ
  have Θmk : ∀ r, Θ (Ideal.Quotient.mk J r) = Ideal.Quotient.mk K (H r) := fun r => Ideal.Quotient.lift_mk _ _ _
  have ΘPz : ∀ x, Ideal.Quotient.mk K x = Θ (Pz x) := Smo.ps_ext (Ideal.Quotient.mk K) (Θ.comp Pz)
    (fun i => map_nonunit _ _ (back _ (by rw [Pzx]; exact xmem i)))
    (mk_surjective.forall.2 fun x => by rw [RingHom.comp_apply, Pzc, j₁mk, Θmk, Hi₁])
    (fun i => by
      rw [RingHom.comp_apply, Pzx, Θmk, Hi₂, hz, ωbπ, hω, RingHom.comp_apply, hβ, MvPowerSeries.map_X])
  have kerPz : ∀ x, Pz x = 0 → x ∈ K := fun x hx => Ideal.Quotient.eq_zero_iff_mem.1 (by rw [ΘPz, hx, map_zero])
  refine Smo.of_pres pr hJ l1 Pz sPz (fun x => by rw [Pzc, j₁mk]) fun l hl => ?_
  have cnlD : IsCNL (Ser O κ ⧸ 𝔓) := isCompleteNoetherianLocal_quotient_of_le hJ le_rfl pr
  have locD : IsLocalRing (Ser O κ ⧸ 𝔓) := cnlD.isLocalRing
  have : Nontrivial (Ser O κ ⧸ 𝔓) := Ideal.Quotient.nontrivial_iff.2 pr.ne_top
  have facloc : IsLocalHom (factor hJ) := IsLocalHom.of_surjective _ (factor_surjective hJ)
  have j₂loc : IsLocalHom j₂ := ⟨mk_surjective.forall.2 fun x u => by
    rw [j₂mk] at u
    exact (((mkJloc.1 _ u).of_map i₂ x)).map _⟩
  set φ : Ser O τ ⧸ I →+* Ser O κ ⧸ 𝔓 := (factor hJ).comp j₂ with hφ
  have φmk : ∀ x, φ (Ideal.Quotient.mk I x) = Ideal.Quotient.mk 𝔓 (i₂ x) := fun x => by
    rw [hφ, RingHom.comp_apply, j₂mk, factor_mk]
  obtain ⟨u, hu, st⟩ := h.strong φ fun x hx => by
    rw [φmk] at hx; exact Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
  have eψ : ∀ x, ((factor hJ).comp Pz) (β x) = (φ.comp π) x := fun x => by
    rw [RingHom.comp_apply, RingHom.comp_apply, e1, hφ, RingHom.comp_apply]
  obtain ⟨d', hd', d'c, d'k⟩ := st.weak MvPowerSeries.C π sπ (mk_surjective.forall.2 fun x => by rw [hπ]; rfl)
    (l := fun x => l (β x)) (hl.comp β eψ fun x hx => KPz x hx)
  choose c hc using fun i => ((factor_surjective hJ).comp sPz) (d' (MvPowerSeries.X i))
  set E : Derivation (Ser O ρ ⧸ 𝔡) (PS a (Ser O ρ ⧸ 𝔡)) (PS a (Ser O ρ ⧸ 𝔡)) :=
    ∑ i, c i • CompatibilityTheory.MvPowerSeries.pderiv (Ser O ρ ⧸ 𝔡) i with hE
  have Eap : ∀ x, E x = ∑ i, c i * CompatibilityTheory.MvPowerSeries.pderiv (Ser O ρ ⧸ 𝔡) i x := fun x =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => c i • CompatibilityTheory.MvPowerSeries.pderiv (Ser O ρ ⧸ 𝔡) i) .univ) x).trans
      (Finset.sum_apply ..)
  have hd := der_of E ((factor hJ).comp Pz)
  have dC : ∀ b, ((factor hJ).comp Pz) (E (MvPowerSeries.C b)) = 0 := fun b => by
    rw [MvPowerSeries.c_eq_algebraMap, Derivation.map_algebraMap, map_zero]
  have dX : ∀ i, ((factor hJ).comp Pz) (E (MvPowerSeries.X i)) = d' (MvPowerSeries.X i) := fun i => by
    rw [Eap]
    simp [MvPowerSeries.pderiv_X, Pi.single_apply]
    exact hc i
  have φπX : ∀ i, (φ.comp π) (MvPowerSeries.X i) ∈ maximalIdeal _ := fun i => by
    show ¬ IsUnit ((factor hJ) (j₂ (π (MvPowerSeries.X i))))
    exact fun u => πX i ((u.of_map (factor hJ) _).of_map j₂ _)
  have dβ : ∀ x, ((factor hJ).comp Pz) (E (β x)) = d' x :=
    Smo.Der.ext φπX (hd.comp β eψ) hd' (fun b => by rw [hβ, MvPowerSeries.map_C, dC, d'c])
      (fun i => by rw [hβ, MvPowerSeries.map_X, dX])
  have F := (hl.smul u).sub hd
  have KF : K ≤ F.ker := Ideal.map_le_iff_le_comap.2 fun x hx => ⟨KPz x hx, by
    show u * l (β x) - ((factor hJ).comp Pz) (E (β x)) = 0
    rw [dβ, d'k x hx, sub_self]⟩
  refine ⟨u, hu, fun x => ((factor hJ).comp Pz) (E x), hd, dC, fun x hx => ?_⟩
  exact (sub_eq_zero.1 (KF (kerPz x hx)).2).symm
end

end ArtinAllFieldsProofs.TargetSmoothness
