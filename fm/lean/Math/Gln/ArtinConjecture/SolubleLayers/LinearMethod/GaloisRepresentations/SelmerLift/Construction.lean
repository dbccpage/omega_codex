import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerLift.Comparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.BoundaryRing.BanachLimit
noncomputable section
namespace ArtinSoluble.L.Rep
open ArtinSoluble.R IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {ℭ : Type} [CommRing ℭ]

section
variable (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Algebra R ℭ]

theorem SelmerComparison.exists_noetherian [IsDomain R] [CA.IsBigCM R ℭ] {V} (h : ArtinSoluble.R.Main.IsLift D (ArtinSoluble.R.Main.nn R ℭ) V) :
    ∃ (E : ArtinSoluble.R.Main.LocalExt R) (j : E.A →ₐ[R] ℭ) (W : _), ArtinSoluble.R.Main.IsLift D (maximalIdeal E.A) W ∧ W.map j.toRingHom = V ∧
      Function.Injective j := by
  have := ArtinSoluble.R.Main.nn_complete R ℭ
  have inj := ArtinSoluble.R.Main.algebraMap_injective_bigCohenMacaulay R ℭ
  obtain ⟨E, j, W, hW, rfl, -⟩ := h.descend (A := R) inj (Ideal.le_comap_map.trans Ideal.le_radical)
  let E' := E.quot (RingHom.ker j) (eq_bot_iff.2 fun a ha => inj (a₂ := 0) (by simpa using ha))
  let q : E.A →+* E'.A := Ideal.Quotient.mk _
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  exact ⟨E', Ideal.kerLiftAlg j, W.map q, hW.map q (map_nonunit q), rfl, Ideal.kerLiftAlg_injective j⟩

variable (ℭ) in
theorem SelmerComparison.exists_big : ∃ (P : Type) (_ : CommRing P) (q : (ℕ → ℭ) →+* P), (∀ a, (∀ n, a n ∈ ArtinSoluble.R.Main.nn R ℭ ^ n) → q a = 0) ∧
    ∀ ℓ : ℭ →ₗ[R] R, ∃ μ : P →+ R, (∀ r z, μ (q (algebraMap ℭ _ (algebraMap R ℭ r)) * z) = r * μ z) ∧ ∀ c, μ (q (algebraMap ℭ _ c)) = ℓ c := by
  let J : Ideal (ℕ → ℭ) := Ideal.pi fun n => ArtinSoluble.R.Main.nn R ℭ ^ n
  obtain ⟨l, l1, l0⟩ := exists_limit R
  refine ⟨_ ⧸ J, inferInstance, Ideal.Quotient.mk J, fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha, fun ℓ => ?_⟩
  let m := l ∘ₗ ℓ.compLeft ℕ
  refine ⟨QuotientAddGroup.lift J.toAddSubgroup m.toAddMonoidHom fun a ha => l0 _ fun n => ?_,
    fun r => Ideal.Quotient.mk_surjective.forall.2 fun z => (congrArg m (Algebra.smul_def r z).symm).trans (m.map_smul r z),
    fun c => (congrArg l (Algebra.algebraMap_eq_smul_one (ℓ c))).trans (by simp [l1])⟩
  simpa using Submodule.smul_top_le_comap_smul_top (maximalIdeal R ^ n) ℓ (x := a n) (by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]; exact ha n)
end

theorem SelmerModules.lift_of {D : ArtinSoluble.L.Setting p} {X : Slice D.toR} [X.Principal] (Y : SelmerModules X) [Algebra (Iwasawa X.Λ D.Γ) ℭ] [CA.IsBigCM (Iwasawa X.Λ D.Γ) ℭ]
    (sep : ∀ c : ℭ, (∀ ℓ : ℭ →ₗ[Iwasawa X.Λ D.Γ] Iwasawa X.Λ D.Γ, ℓ c = 0) → c = 0) (lam : Y.relabel.lam = 1)
    {A B : Cplx ℭ D.GK (D.Adm X.n)} {loc : A.Hom B} {V} (h : ArtinSoluble.R.Main.IsLift D.toR (ArtinSoluble.R.Main.nn (Iwasawa X.Λ D.Γ) ℭ) V)
    (I : SelmerComparison.Input loc (ArtinSoluble.R.Main.nn (Iwasawa X.Λ D.Γ) ℭ) V)
    (st : ∀ (L : D.Adm X.n) (y : D.Pt X.toSliceRing) Q, Covered y → L.L.Sufficient y Q →
      Stalk loc L (Y.W true) (Y.W false) L.L.sub Q (denoms y)) : Nonempty Y.Lift := by
  obtain ⟨E, j, W, hW, rfl, inj⟩ := SelmerComparison.exists_noetherian _ h
  obtain ⟨P, _, q, hq, ext⟩ := SelmerComparison.exists_big ℭ (Iwasawa X.Λ D.Γ)
  refine ⟨E, W, hW, lam, P, (q.comp (algebraMap ℭ _)).comp j.toRingHom, fun a ha => ?_, ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := not_forall.1 (mt (sep _) ((map_ne_zero_iff j inj).2 ha))
    obtain ⟨μ, h1, h2⟩ := ext ℓ
    exact ⟨μ, fun r z => by rw [← h1, ← j.commutes]; rfl, (h2 _).trans_ne hℓ⟩
  rintro S hS - L adm hL y Q hy hQ C _ _ _ _ ⟨f, hf⟩ m hm hu η hη
  let := j.toRingHom.toAlgebra
  let := ((f.comp q).comp (algebraMap ℭ _)).toAlgebra
  have : IsScalarTower (Iwasawa X.Λ D.Γ) E.A ℭ := .of_algHom j
  have : IsScalarTower E.A ℭ C := .of_algebraMap_eq' hf.symm
  have := IsScalarTower.to₁₃₄ (Iwasawa X.Λ D.Γ) E.A ℭ C
  have : CA.IsCNL E.A := {}
  have hV : W.IsRep E.A D.pR := ⟨by simpa using map_nonunit (algebraMap _ E.A) _ (PComplete.mem_maximalIdeal p (Iwasawa X.Λ D.Γ)),
    MatRep.cont_iff.2 hW.cont, hW.unr⟩
  exact SelmerComparison.Input.realises (V := W) (L := ⟨L, adm⟩) I hη hS.toIsModulus (hV.mono (Set.union_subset hS.pPlaces_subset hS.R_subset)) hL
    ⟨f.comp q, fun _ => rfl⟩ (fun a ha => (congrArg f (hq a ha)).trans f.map_zero) Y adm hQ (st _ y Q hy hQ) hm hu

end ArtinSoluble.L.Rep
