import Gln.ArtinConjecture.AllFields.SphereSpectrum.OperatorDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldFunctoriality
import Gln.ArtinConjecture.AllFields.Chains.FundamentalFamily
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.FundamentalFamily
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.GaloisAction
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open Matrix Ch ArtinAllFields.Cx EquivariantOperator
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R W W' G : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] [Group G] [MulSemiringAction G K] {X : Side p K} {S : Set (Pl K)} (h : IsGalLev G X S)
include h

variable (N) in
theorem IsGalLev.exists_eqFund : ∃ f, IsEqFund (N := N) (G := G) X f := by
  have := X.totallyComplex
  obtain ⟨f, hf⟩ := exists_fund_tits (latActG (N := N) G X)
  have st (a : Set (GA K N) × G) : stab (latActG G X) [a] = stab X.latAct [a.1] := by ext; simp [Fn.mem_stab₁, latActG, Prod.ext_iff]
  simp only [st] at hf
  let _ : MulDistribMulAction G (GeneralLinearOver K N) :=
    { smul σ := generalLinearEmbeddingMap (gal K σ), one_smul _ := show generalLinearEmbeddingMap _ _ = _ by simp, mul_smul _ _ _ := (generalLinearEmbeddingMap_gal_mul ..).symm,
      smul_mul _ := map_mul (generalLinearEmbeddingMap _), smul_one _ := map_one (generalLinearEmbeddingMap _) }
  let _ : MulAction G (SubspaceFlagVertex K N) := { smul σ := vertexEmbeddingMap (gal K σ), one_smul _ := show vertexEmbeddingMap _ _ = _ by simp, mul_smul _ _ _ := (vertexEmbeddingMap_gal_mul ..).symm }
  let _ : MulAction G (Set (GA K N) × G) :=
    { smul σ x := (adelicGeneralLinearMap (gal K σ) '' x.1, σ * x.2), one_smul _ := Prod.ext (show _ '' _ = _ by simp) (one_mul _),
      mul_smul _ _ _ := Prod.ext (show _ '' _ = _ '' (_ '' _) by simp [Set.image_image]) (mul_assoc ..) }
  obtain ⟨F, a, b⟩ := exists_fund_semi (H := G) hf h.odd (fun _ => vertexEmbeddingMap_smul _) (fun σ γ x => Prod.ext (image_latAct σ h γ x.1) rfl) (fun _ _ => .rfl)
    (fun _ => bd_vertexEmbeddingMap _) (fun σ _ => good_image σ h) Prod.snd fun _ _ _ => rfl
  exact ⟨F, a, b⟩

variable {π : Submodule R (GA K N → W)} {π' : Submodule R (GA K N → W')} (σ : G) (m : W →ₗ[R] W')

theorem IsGalLev.galFn_ind {τ : Representation R (Fin N → (Af K)ˣ) W} {τ' : Representation R (Fin N → (Af K)ˣ) W'}
    (eqv : ∀ t w, m (τ (part S ∘ t) w) = τ' (part S ∘ ideleMap (gal K σ) ∘ t) (m w)) : ∀ φ ∈ ind X S τ, galFn σ m φ ∈ ind X S τ' := fun φ k b t tr a => by
  rw [galFn, galFn, ← k _ _ ((isTri_adelicGeneralLinearMap (h.side σ⁻¹)).2 tr) (adelicGeneralLinearMap _ a), eqv, map_mul, (part_adelicGeneralLinearMap_galois σ⁻¹ h b).1,
    show ideleMap (gal K σ) ∘ ideleMap (gal K σ⁻¹) ∘ t = t from funext fun _ => Units.ext (by simp)]

variable {σ m} (mem : ∀ φ ∈ π, galFn σ m φ ∈ π')
include mem

theorem IsGalLev.galFn_coef : ∀ φ ∈ coef S (cong p K N) π, galFn σ m φ ∈ coef S (cong p K N) π' := fun φ ⟨a, b, c, C, k, o⟩ => by
  have co := isClosedEmbedding_adelicGeneralLinearMap (N := N) (gal K σ⁻¹)
  refine ⟨fun x => ?_, fun u hu x => ?_, ((co.continuous.tendsto' 1 1 (map_one _)).eventually c).mono fun x e a => by simp only [galFn, map_mul, e],
    _, co.isCompact_preimage k, fun a n => by rw [galFn, o _ (by rwa [(part_adelicGeneralLinearMap_galois σ⁻¹ h a).2]), map_zero]⟩
  · convert mem _ (a (adelicGeneralLinearMap (gal K σ⁻¹) x)) using 2; simp only [galFn, map_mul, part_adelicGeneralLinearMap_galois σ⁻¹ h]
  · simp only [galFn, map_mul, ← (part_adelicGeneralLinearMap_galois σ⁻¹ h u).2, b _ ((adelicGeneralLinearMap_mem_cong _).2 hu)]

theorem IsGalLev.isMap_src :
    (srcSys G X (coef S (cong p K N) π)).IsMap (srcSys G X (coef S (cong p K N) π')) (generalLinearEmbeddingMap (gal K σ)) (galoisActVertex σ) (galFn σ m) :=
  ⟨fun _ _ => Prod.ext (vertexEmbeddingMap_smul ..) rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => m.map_add .., fun _ _ _ => funext fun _ => m.map_smul ..⟩,
    fun _ _ _ _ _ => funext fun _ => by simp [galFn, adelicGeneralLinearMap_emb (h.side σ⁻¹)], fun _ _ => h.galFn_coef mem,
    by rintro _ _ _ _ (rfl : _ = _); exact funext fun _ => m.map_zero⟩

theorem IsGalLev.isMap_sys {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ) :
    (X.sys (coef S (cong p K N) π) A).IsMap (X.sys (coef S (cong p K N) π') A) (generalLinearEmbeddingMap (gal K σ)) (vertexEmbeddingMap (gal K σ)) (galFn σ m) := by
  have k := h.isMap_src mem
  refine ⟨vertexEmbeddingMap_smul _, fun _ _ => k.lin [(default, 1)] (by simp), fun γ _ _ => k.eqv γ [(default, 1)] (by simp), fun _ _ => h.galFn_coef mem,
    fun s _ φ _ n a al => ?_⟩
  refine (congrArg m (n _ fun F sh => ?_)).trans m.map_zero
  rcases hA with rfl | rfl; swap; exact .inr (.inr trivial)
  by_contra no
  obtain ⟨F, x, y, sh⟩ := (bd_vertexEmbeddingMap (gal K σ) s).2 ⟨F, (no <| .inl ·), (no <| .inr <| .inl ·), sh⟩
  simpa [Side.Allows, x, y] using al F sh

variable [Algebra ℤ_[p] R] (ch : (p : R) = 0) {f} (hf : IsEqFund (N := N) (G := G) X f) {e} (he : (eqSite N R G X S).IsCocycle (dimX K N - 1) e)
  {la : (Af K)ˣ → R} (cl : IsClassFn S la)
include ch hf he cl

omit mem in
theorem IsGalLev.isCo_eqZeta : (srcSys G X (coef S (cong p K N) π)).IsCo (eqZetaCo X S f e la (X.sys (coef S (cong p K N) π) ∅).of) :=
  (EquivariantOperator.isPull h.1 ch cl).isCo_pull hf.1.1 (isCo_cup ch he)

omit mem in
theorem IsGalLev.isHom_eqZeta : IsHom 0 (eqZeta X S f e la (coef S (cong p K N) π)) := by
  have P := EquivariantOperator.isPull (G := G) (X := X) (π := π) h.1 ch cl
  rw [show eqZeta X S f e la _ = _ from (P.isCo hf.1.1 (isCo_cup ch he)).2]
  exact (((isCocycle_push ch he).isHom P.valid X.valid_sys).comp (P.isHom hf.1.1)).cast (add_neg_cancel _)

theorem IsGalLev.eqZeta_gal (inv : ∀ x, la (ideleMap (gal K σ) x) = la x) (z : (srcSys G X (coef S (cong p K N) π)).Ch) :
    eqZeta X S f e la (coef S (cong p K N) π') (Sys.map _ _ (galoisActVertex σ) (galFn σ m) z) =
      Sys.map _ _ (vertexEmbeddingMap (gal K σ)) (galFn σ m) (eqZeta X S f e la _ z) := by
  refine Sys.Ch.ind (fun s φ hφ => ?_) (fun _ _ a b => by simp only [map_add, a, b]) z
  have hφ' : _ ∈ (srcSys G X (coef S (cong p K N) π')).sub (s.map (galoisActVertex σ)) := h.galFn_coef mem φ hφ
  have P := EquivariantOperator.isPull (G := G) (X := X) (π := π) h.1 ch cl
  have P' := EquivariantOperator.isPull (G := G) (X := X) (π := π') h.1 ch cl
  rw [(h.isMap_src mem).map_of hφ, eqZeta, eqZeta, (h.isCo_eqZeta ch hf he cl).desc_of hφ, (h.isCo_eqZeta ch hf he cl).desc_of hφ', eqZetaCo, eqZetaCo,
    P.map_pull hf.1.1 hφ _ fun r => ((isCo_cup ch he).lin r).zero]
  simp only [Pl.pull_eq, Pl.diag, ← List.map_take, ← List.map_drop, List.length_map]
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  have hu := List.take_subset (n + 1) s
  generalize s.take (n + 1) = u at *
  refine (PullbackFace.sum_iso (𝔉 := tits K N) Cut.valid_tits (vertexEmbeddingMap_gal_bijective σ) (generalLinearEmbeddingMap_bijective σ).2 (vertexEmbeddingMap_smul _) fun γ t => ?_).trans (congrArg _ (funext fun t => ?_))
  · have a := Pl.coef_act P' hf.1.1 hφ' (List.map_subset _ hu) (γ, 1) t
    have b := (PullbackFace.coef_mem P' hf.1.1 hφ' (List.map_subset _ hu) t).1
    simp only [P'.base.ρ_one, P'.base.list_one] at a
    rw [a]
    exact PullbackFace.eilenbergZilber_act_invariant P'.base (isCo_cup ch he) b (P'.valid.sub_act _ [] _ b) t
  have b := (PullbackFace.coef_mem P hf.1.1 hφ hu t).1
  rw [eilenbergZilber_list_map]
  refine congrArg (ez · _ _) (funext fun r => .trans ?_ ((h.isMap_sys mem (.inl rfl)).map_of ((isKer ch he.1).push_mem b _)).symm)
  simp only [cup, ← List.map_take, ← List.map_drop, List.length_map, List.map_map]
  refine congrArg _ (push_gal σ he.1 m b (fun z => ?_) _)
  rw [Pl.coef, Pl.coef, zker_galFn_galPt σ ch h cl inv m hφ, map_zsmul, ← hf.gal σ _ t]
  simp only [List.map_map, Function.comp_def, galoisActVertex, zlat_galPt_eq_image σ h]

end ArtinAllFields.SphereSpectrum
