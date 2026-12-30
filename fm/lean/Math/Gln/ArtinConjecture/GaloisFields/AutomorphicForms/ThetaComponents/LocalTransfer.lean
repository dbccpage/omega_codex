import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SystemExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.RightTranslates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.CongruenceSubgroups
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalUniquenessLemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigensystemFiniteness.FixedVectors
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.LocalComponentTransfer

section gen
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem loc_T {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ) :
    ∃ T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ), (∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding v g)) ∧ (∀ y, y ≠ 0 → T y ≠ 0) ∧
      ∀ y, T y ≠ 0 → RamanujanSelberg.IsCuspForm (T y) ∧ ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u (T y) a := by
  obtain ⟨-, T, hT0, hTi, hTc⟩ := h
  refine ⟨T, hTi, fun y hy hTy => ?_, hTc⟩
  let W : Subrepresentation σ.π := ⟨LinearMap.ker T, by
    intro g z hz
    rw [LinearMap.mem_ker] at hz ⊢
    funext x
    rw [hTi, hz]
    rfl⟩
  have := σ.irr
  rcases IsSimpleOrder.eq_bot_or_eq_top W with hW | hW
  · have hyW : y ∈ W.toSubmodule := LinearMap.mem_ker.2 hTy
    rw [hW] at hyW
    change y ∈ (⊥ : Submodule ℂ σ.V) at hyW
    exact hy ((Submodule.mem_bot ℂ).1 hyW)
  · apply hT0
    ext z x
    have hz : z ∈ W.toSubmodule := by
      rw [hW]
      change z ∈ (⊤ : Submodule ℂ σ.V)
      exact Submodule.mem_top
    rw [LinearMap.mem_ker.1 hz]
    rfl

end gen

theorem iso_vec {x : LocalCorrespondence.LF} {N : ℕ} {σ τ : LocalCorrespondence.Irr x N} (h : σ.Iso τ) {H : Set (GL (Fin N) x.K)}
    {χ : GL (Fin N) x.K → ℂ} {a : σ.V} (ha : a ≠ 0) (hχ : ∀ g ∈ H, σ.π g a = χ g • a) :
    ∃ b : τ.V, b ≠ 0 ∧ ∀ g ∈ H, τ.π g b = χ g • b := by
  obtain ⟨e, he⟩ := h
  refine ⟨e a, by simpa using ha, fun g hg => ?_⟩
  rw [he, hχ g hg, map_smul]
  simp

theorem sc_iso {x : LocalCorrespondence.LF} {N : ℕ} {σ τ : LocalCorrespondence.Irr x N} (h : σ.Iso τ) (hs : σ.SC) : τ.SC := by
  obtain ⟨e, he⟩ := h
  intro i hi hin
  have h0 := hs i hi hin
  have hmap : Submodule.map (e : σ.V →ₗ[ℂ] τ.V)
      (Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk N i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a}) ≤
      Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk N i → x.K) (a : τ.V), c = τ.π (RamanujanSelberg.uni u) a - a} := by
    rw [Submodule.map_span_le]
    rintro _ ⟨u, a, rfl⟩
    apply Submodule.subset_span
    refine ⟨u, e a, ?_⟩
    rw [he]
    simp
  rw [h0, Submodule.map_top, LinearEquiv.range] at hmap
  exact top_le_iff.1 hmap

section core
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {n : ℕ} {w : RamanujanSelberg.Pl k}

theorem ell_core (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {e : ℕ} (hp hp' : 0 < n) {φ φ' : RamanujanSelberg.G k n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ)
    (hc' : RamanujanSelberg.IsCuspForm φ') {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hL : ArtinGalois.Aut.Loc w φ σ) (hL' : ArtinGalois.Aut.Loc w φ' σ')
    (hI : σ.Iso σ') (hop : IsOpen {x : GL (Fin n) (w.adicCompletion k) | ∀ y, φ' (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ' y})
    (hE : ArtinGalois.FieldTowers.Elliptic e w ⟨n, hp, φ, hc⟩) : ArtinGalois.FieldTowers.Elliptic e w ⟨n, hp', φ', hc'⟩ := by
  obtain ⟨he2, ϖ, ψ₀, β, φ₁, hϖ, hψ₀, hirr, hspan, hne, heig⟩ := hE
  have he1 : 0 < e - 1 := by omega
  have hφsp : φ₁ ∈ ArtinGalois.Aut.SatakeSpan φ := ArtinGaloisProofs.EllipticFormTranslates.mem_space_of_inSpan hL.1 hc hspan
  have hop₁ : IsOpen {x : GL (Fin n) (w.adicCompletion k) | ∀ y, φ₁ (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ₁ y} :=
    ArtinGaloisProofs.EllipticFormTranslates.stab_open hϖ he2 (fun X g hg x => heig X g hg x)
  obtain ⟨a, ha0, ha⟩ := hSL k ⟨n, hp, φ, hc⟩ w σ (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) (e - 1)) (ArtinGaloisProofs.EllipticFormTranslates.chi ϖ (e - 1) ψ₀ β) φ₁
    hL hφsp hne hop₁ (fun g hg y => by
      obtain ⟨X, hX⟩ := (ArtinGaloisProofs.EllipticFormTranslates.mem_principalCongruenceSubgroupGL_iff₂ hϖ he1 g).1 hg
      rw [ArtinGaloisProofs.EllipticFormTranslates.chi_eq hX]
      exact heig X g hX y)
  obtain ⟨b, hb0, hb⟩ := iso_vec hI (H := (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) (e - 1) : Set (GL (Fin n) (w.adicCompletion k)))) ha0 ha
  obtain ⟨T, hTi, hTinj, hTc⟩ := loc_T hL'
  have hψ0 : T b ≠ 0 := hTinj b hb0
  have hψsp : T b ∈ ArtinGalois.Aut.SatakeSpan φ' := Submodule.subset_span ⟨hL'.1, (hTc b hψ0).1, (hTc b hψ0).2⟩
  have hψe : ∀ h ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) (e - 1), ∀ y,
      T b (y * RamanujanSelberg.finitePlaceEmbedding w h) = ArtinGaloisProofs.EllipticFormTranslates.chi ϖ (e - 1) ψ₀ β h * T b y := by
    intro h hh y
    rw [← hTi, hb h hh, map_smul]
    rfl
  obtain ⟨φ₂, hsp₂, hne₂, heig₂⟩ := ArtinGalois.GL.f_span_holds ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds k n φ' (T b) w
    (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) (e - 1)) (ArtinGaloisProofs.EllipticFormTranslates.chi ϖ (e - 1) ψ₀ β) hp hc' hL'.1 hop (SymplecticTransfer.principalCongruenceSubgroupGL_open _) (SymplecticTransfer.principalCongruenceSubgroupGL_compact _)
    hψsp hψ0 (ArtinGaloisProofs.LocalComponentUniqueness.open_fix T hTi b) hψe
  exact ⟨he2, ϖ, ψ₀, β, φ₂, hϖ, hψ₀, hirr, hsp₂, hne₂, fun X g hg x => by
    rw [heig₂ g ((ArtinGaloisProofs.EllipticFormTranslates.mem_principalCongruenceSubgroupGL_iff₂ hϖ he1 g).2 ⟨X, hg⟩) x, ArtinGaloisProofs.EllipticFormTranslates.chi_eq hg]⟩

theorem isOpen_integralGL₂ : IsOpen (RamanujanSelberg.KO w n : Set (GL (Fin n) (w.adicCompletion k))) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, ← SymplecticTransfer.principalCongruenceSubgroupGL_zero]
  exact SymplecticTransfer.principalCongruenceSubgroupGL_open 0

theorem isCompact_integralGL₂ : IsCompact (RamanujanSelberg.KO w n : Set (GL (Fin n) (w.adicCompletion k))) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  exact SymplecticTransfer.integralGLSubgroup_compact

theorem cond_core (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {e₀ : ℕ} (hp hp' : 0 < n) {φ φ' : RamanujanSelberg.G k n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ)
    (hc' : RamanujanSelberg.IsCuspForm φ') {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hL : ArtinGalois.Aut.Loc w φ σ) (hL' : ArtinGalois.Aut.Loc w φ' σ')
    (hI : σ.Iso σ') (hop : IsOpen {x : GL (Fin n) (w.adicCompletion k) | ∀ y, φ' (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ' y})
    (hE : ArtinGalois.FieldTowers.CondLe e₀ w ⟨n, hp, φ, hc⟩) : ArtinGalois.FieldTowers.CondLe e₀ w ⟨n, hp', φ', hc'⟩ := by
  obtain ⟨ϖ, φ₁, hϖ, hspan, hne, hh⟩ := hE
  have hφsp : φ₁ ∈ ArtinGalois.Aut.SatakeSpan φ := ArtinGaloisProofs.EllipticFormTranslates.mem_space_of_inSpan hL.1 hc hspan
  have hfix : φ₁ ∈ ArtinGaloisProofs.B3fin.fixSub w e₀ := fun g hg x => hh g (ArtinGaloisProofs.B3fin.mem_integral_of_congruent_one hg) (fun i j _ => by
    rw [map_pow, show Valued.v ϖ.val = WithZero.exp (-1 : ℤ) from hϖ, ← WithZero.exp_nsmul]
    refine le_trans ?_ ((hg i j).trans (WithZero.exp_le_exp.2 (by simp)))
    rw [Matrix.sub_apply]
    rcases eq_or_ne i j with rfl | hne
    · rw [if_pos rfl, Matrix.one_apply_eq]
    · rw [if_neg hne.symm, Matrix.one_apply_ne hne]) x
  have hop₁ : IsOpen {x : GL (Fin n) (w.adicCompletion k) | ∀ y, φ₁ (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ₁ y} :=
    ArtinGaloisProofs.B3fin.open_stab hfix
  set H : Subgroup (GL (Fin n) (w.adicCompletion k)) := ArtinGaloisProofs.B3span.stab w φ₁ ⊓ RamanujanSelberg.KO w n with hH
  have hHo : IsOpen (H : Set (GL (Fin n) (w.adicCompletion k))) := by
    rw [hH, Subgroup.coe_inf]
    exact hop₁.inter isOpen_integralGL₂
  have hHc : IsCompact (H : Set (GL (Fin n) (w.adicCompletion k))) :=
    isCompact_integralGL₂.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hHo) (fun x hx => hx.2)
  obtain ⟨a, ha0, ha⟩ := hSL k ⟨n, hp, φ, hc⟩ w σ H (fun _ => 1) φ₁ hL hφsp hne hop₁ (fun g hg y => by
    rw [one_mul]
    exact hg.1 y)
  obtain ⟨b, hb0, hb⟩ := iso_vec hI (H := (H : Set (GL (Fin n) (w.adicCompletion k)))) ha0 ha
  obtain ⟨T, hTi, hTinj, hTc⟩ := loc_T hL'
  have hψ0 : T b ≠ 0 := hTinj b hb0
  have hψsp : T b ∈ ArtinGalois.Aut.SatakeSpan φ' := Submodule.subset_span ⟨hL'.1, (hTc b hψ0).1, (hTc b hψ0).2⟩
  have hψe : ∀ h ∈ H, ∀ y, T b (y * RamanujanSelberg.finitePlaceEmbedding w h) = (fun _ => (1 : ℂ)) h * T b y := by
    intro h hh y
    rw [← hTi, hb h hh, map_smul]
    rfl
  obtain ⟨φ₂, hsp₂, hne₂, heig₂⟩ := ArtinGalois.GL.f_span_holds ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds k n φ' (T b) w H (fun _ => 1) hp hc'
    hL'.1 hop hHo hHc hψsp hψ0 (ArtinGaloisProofs.LocalComponentUniqueness.open_fix T hTi b) hψe
  exact ⟨ϖ, φ₂, hϖ, hsp₂, hne₂, fun g hgK hrow y => by
    rw [heig₂ g ⟨fun z => hh g hgK hrow z, hgK⟩ y, one_mul]⟩

theorem sc_core (hp : 0 < n) {φ φ' : RamanujanSelberg.G k n → ℂ} {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hL : ArtinGalois.Aut.Loc w φ σ)
    (hL' : ArtinGalois.Aut.Loc w φ' σ') (hI : σ.Iso σ') (hS : ArtinGalois.Aut.IsSupercuspidalAt w φ) : ArtinGalois.Aut.IsSupercuspidalAt w φ' := by
  obtain ⟨σ₁, hL₁, hs₁⟩ := hS
  exact ⟨σ', hL', sc_iso hI (sc_iso (ArtinGaloisProofs.LocalComponentUniqueness.localComponent_unique hp hL₁ hL) hs₁)⟩

end core

theorem ell_tr (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (e N : ℕ) (w : RamanujanSelberg.Pl k)
    (f f' : RamanujanSelberg.Form k) (hf : f.n = N) (hf' : f'.n = N) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f'.n)
    (hL : ArtinGalois.Aut.Loc w f.φ σ) (hL' : ArtinGalois.Aut.Loc w f'.φ σ')
    (hI : LocalCorrespondence.Irr.Iso (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N))
    (hop : IsOpen {x : GL (Fin f'.n) (w.adicCompletion k) | ∀ y, f'.φ (y * RamanujanSelberg.finitePlaceEmbedding w x) = f'.φ y})
    (hE : ArtinGalois.FieldTowers.Elliptic e w f) : ArtinGalois.FieldTowers.Elliptic e w f' := by
  obtain ⟨n, hp, φ, hc⟩ := f
  obtain ⟨n', hp', φ', hc'⟩ := f'
  change n = N at hf
  change n' = N at hf'
  subst hf
  subst hf'
  exact ell_core hSL hp hp' hc hc' hL hL' hI hop hE

theorem cond_tr (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (e₀ N : ℕ) (w : RamanujanSelberg.Pl k)
    (f f' : RamanujanSelberg.Form k) (hf : f.n = N) (hf' : f'.n = N) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f'.n)
    (hL : ArtinGalois.Aut.Loc w f.φ σ) (hL' : ArtinGalois.Aut.Loc w f'.φ σ')
    (hI : LocalCorrespondence.Irr.Iso (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N))
    (hop : IsOpen {x : GL (Fin f'.n) (w.adicCompletion k) | ∀ y, f'.φ (y * RamanujanSelberg.finitePlaceEmbedding w x) = f'.φ y})
    (hE : ArtinGalois.FieldTowers.CondLe e₀ w f) : ArtinGalois.FieldTowers.CondLe e₀ w f' := by
  obtain ⟨n, hp, φ, hc⟩ := f
  obtain ⟨n', hp', φ', hc'⟩ := f'
  change n = N at hf
  change n' = N at hf'
  subst hf
  subst hf'
  exact cond_core hSL hp hp' hc hc' hL hL' hI hop hE

theorem sc_tr {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (N : ℕ) (w : RamanujanSelberg.Pl k)
    (f f' : RamanujanSelberg.Form k) (hf : f.n = N) (hf' : f'.n = N) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f'.n)
    (hL : ArtinGalois.Aut.Loc w f.φ σ) (hL' : ArtinGalois.Aut.Loc w f'.φ σ')
    (hI : LocalCorrespondence.Irr.Iso (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N))
    (hS : ArtinGalois.Aut.IsSupercuspidalAt w f.φ) : ArtinGalois.Aut.IsSupercuspidalAt w f'.φ := by
  obtain ⟨n, hp, φ, hc⟩ := f
  obtain ⟨n', hp', φ', hc'⟩ := f'
  change n = N at hf
  change n' = N at hf'
  subst hf
  subst hf'
  exact sc_core hp hL hL' hI hS
