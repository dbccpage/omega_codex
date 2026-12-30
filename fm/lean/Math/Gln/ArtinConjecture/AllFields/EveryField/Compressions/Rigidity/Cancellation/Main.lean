import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.LimitDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Cancellation.FiniteModuleAction
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Cancellation.Distributions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ProductRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.PolarCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.StableTowers
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity.RigidityCancellation
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (TruncatedStageRing StageRingProduct)
open ArtinSoluble.CA (IsCNL)

section
variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]

theorem lim_ae : Sh.FactorsThroughGerm (Sh.lim Λ) := Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ)) (Sh.Tot.isLim Λ)
theorem lim_surj : Function.Surjective (Sh.lim Λ) := (Sh.Tot.isLim Λ).surj

variable {Λ} [IsLocalRing (OO Λ)]

theorem lim_mem {a : StageIndex₂ → Λ} {n : ℕ} : Sh.lim Λ (Sh.red Λ a) ∈ maximalIdeal _ ^ n ↔ ∀ᶠ i in StageUltrafilter₃, a i ∈ maximalIdeal Λ ^ n := by
  rw [Sh.lim_red]
  exact ArtinSoluble.UltraRing.mk_mem_pow.trans ((eventually_congr (.of_forall fun _ => ArtinSoluble.UltraRing.mk_mem_pow)).trans (Pat.eventually_stageUltrafilter_iff (P := fun i => a i ∈ maximalIdeal Λ ^ n)).symm)

theorem lim_local : maximalIdeal Λ ≤ (maximalIdeal (OO Λ)).comap ((Sh.lim Λ).comp (algebraMap Λ _)) := fun a m =>
  (pow_one (maximalIdeal (OO Λ))).le ((lim_mem (a := fun _ => a)).2 (.of_forall fun _ => by rwa [pow_one]))

theorem lim_small {a} {e : ℕ} (h : Sh.lim Λ a ∈ Ring.jacobson (OO Λ) ^ (e + 1) • (⊤ : Submodule (OO Λ) (OO Λ))) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ φ : TruncatedStageRing Λ i.1 →ₐ[Λ] TruncatedStageRing Λ e, φ (a i) = 0 := by
  obtain ⟨a, rfl⟩ := Sh.red_surjective Λ a
  rw [ringJacobson_eq_maximalIdeal, smul_eq_mul, Ideal.mul_top] at h
  exact (lim_mem.1 h).mono fun i m φ => (φ.commutes (a i)).trans (Ideal.Quotient.eq_zero_iff_mem.2 m)
end

variable {p : ℕ} {A B R Z : Type} [CommRing A] [CommRing B] [CommRing R] [AddCommGroup Z] [Module B Z]

theorem vec_form {Y : ArtinAllFields.OperatorCalculus.Cx A} {j} (c : Vec Y j) : ∃ Φ : (Y.X j ⟶ Y.X j) →ₗ[A] A, IsForm Φ ∧ ∀ T : Y ⟶ Y, Φ (T.f j) = c.val T := by
  refine ⟨⟨⟨fun E => c.ℓ (E.hom c.v), by simp⟩, by simp⟩, fun a b => ?_, fun _ => rfl⟩
  have z (y) : c.ℓ ((Y.d (j - 1) j).hom y) = 0 := by first | exact c.4 y | exact LinearMap.congr_fun c.4 y
  simp [z, c.3]

theorem span_of_ker {M : Type*} {H : Type} [AddCommGroup M] [Module A M] [AddCommGroup H] [Module R H] {x : A →+* B} {y : A →+* R} (su : Function.Surjective x)
    {Ψ : M →ₛₗ[x] Z} {O : M →ₛₗ[y] H} (ker : ∀ T, Ψ T = 0 → O T = 0) (un : IsUnit (p : R)) {s : Set M} {T} {c : ℕ} (h : (p : B) ^ c • Ψ T ∈ Submodule.span B (Ψ '' s)) :
    O T ∈ Submodule.span R (O '' s) := by
  have : RingHomSurjective x := ⟨su⟩
  rw [← Submodule.map_span] at h
  obtain ⟨G, m, e⟩ := h
  have k := ker (G - (p : A) ^ c • T)
  simp only [map_sub, LinearMap.map_smulₛₗ, map_pow, map_natCast, sub_eq_zero] at k
  rw [← Submodule.smul_mem_iff_of_isUnit _ (un.pow c), ← k e]
  exact Submodule.image_span_subset_span O s ⟨G, m, rfl⟩

theorem exists_linear_homologyMap (Y : ArtinAllFields.OperatorCalculus.Cx R) (j) : ∃ H : (Y ⟶ Y) →ₗ[R] Module.End R (Y.homology j), ∀ f, H f = (HomologicalComplex.homologyMap f j).hom :=
  ⟨⟨⟨fun f => (HomologicalComplex.homologyMap f j).hom, by simp⟩, by simp [homologyMap_smul₇]⟩, fun _ => rfl⟩

variable [Fact p.Prime] [IsCNL B] [Module.Finite B Z] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}

theorem exists_semilinear_frame_op (𝔣 : Frame W n S) {𝔫 : Sh.Num D.K} (τ : 𝔣.Tower 𝔫) (g : 𝕋 (OO W) D.K n →+* R) :
    ∃ L : 𝔣.Ops 𝔫 →ₛₗ[g.comp 𝔣.x] 𝔣.cx τ g ⟶ 𝔣.cx τ g, ∀ T, L T = 𝔣.op τ g T := by
  have := exists_semilinear_op (D := 𝔫) S (g.comp 𝔣.x) ⊥ ((𝔫.sharp 𝔣.y.st).obj τ)
  delta Frame.op Frame.cx
  exact this

variable (𝔱 S b) in
theorem exists_onTop (g : 𝕋 (OO W) D.K n →+* R) : ∃ O : (𝔱.fr n S).Ops 𝔱.𝔫 →ₛₗ[g.comp (𝔱.fr n S).x]
    Module.End R (((𝔱.fr n S).cx (𝔱.crit n b S) g).homology (Sh.top (n + 1) 𝔱.𝔫.K)), ⇑O = onTop b g := by
  obtain ⟨L, hL⟩ := exists_semilinear_frame_op (𝔱.fr n S) (𝔱.crit n b S) g
  obtain ⟨H, hH⟩ := exists_linear_homologyMap ((𝔱.fr n S).cx (𝔱.crit n b S) g) (Sh.top (n + 1) 𝔱.𝔫.K)
  exact ⟨H.comp L, funext fun T => by rw [LinearMap.comp_apply, hL, hH, onTop]⟩

variable (dp : S.IsDeep)
include dp

variable (𝔱 n b) in
theorem exists_mod (t : Test) (j : ℤ) : ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module (OO (𝔱.fr n S).Λ) Z) (_ : Module.Finite (OO (𝔱.fr n S).Λ) Z)
    (Ψ : (𝔱.fr n S).Ops 𝔱.𝔫 →ₛₗ[Sh.lim (𝔱.fr n S).Λ] Z), IsCont (OO (𝔱.fr n S).Λ) Ψ ∧ Reads Ψ ∧ ∀ (R : Type) [CommRing R] (g : 𝕋 (OO W) D.K n →+* R), IsUnit (p : R) →
      ∀ T, Ψ T = 0 → HomologicalComplex.homologyMap ((𝔱.fr n S).op (t.tower n b S 𝔱) g T) j = 0 := by
  obtain ⟨st, k, fin⟩ := AdicMatrixCoefficients.steady 𝔱 n b dp t
  generalize t.tower n b S 𝔱 = τ at *
  obtain ⟨Z, _, _, _, Ψ, c, co, rd, z⟩ := exists_read fin (InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp) st (lim_ae _) lim_local (lim_surj _) j
  refine ⟨Z, inferInstance, inferInstance, inferInstance, Ψ, co, rd, fun R _ g un T h => ?_⟩
  obtain ⟨e, ca⟩ : ∃ e : (ArtinAllFields.OperatorCalculus.tens (g.comp (𝔱.fr n S).ι)).cx.obj ((𝔱.𝔫.cx S (Sh.lim (𝔱.fr n S).Λ) ⊥).obj ((𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj τ)) ≅ (𝔱.fr n S).cx τ g,
      Sh.Carries e.hom (fun T => (ArtinAllFields.OperatorCalculus.tens (g.comp (𝔱.fr n S).ι)).cx.map ((𝔱.𝔫.op (Sh.lim (𝔱.fr n S).Λ) ⊥ T).app _)) ((𝔱.fr n S).op τ g) :=
    InductionComplexes.point _ _ _ _ (g.comp (𝔱.fr n S).ι) _ (by rw [Frame.x, RingHom.comp_assoc])
  exact homologyMap_eq_zero_of_rankAt_zero₂ _ e (ca T) (z T h) (by rw [map_pow, map_natCast, Nat.cast_pow]; exact (un.pow _).pow _)

theorem has_cont {g : 𝕋 (OO W) D.K n →+* B} [IsLocalHom g] {val} (h : (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) g val) :
    ∃ Ψ : (𝔱.fr n S).Ops 𝔱.𝔫 →ₛₗ[g.comp (𝔱.fr n S).x] B, IsCont B Ψ ∧ ∀ T, Ψ T = val T := by
  have ok := InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp
  have fin : 𝔱.𝔫.IsFin (𝔱.fr n S).y.st 1 ((𝔱.fr n S).ord 𝔱.𝔫) := .ord
  obtain ⟨v, hv⟩ := h.2
  obtain ⟨Φ, form, e⟩ := vec_form v
  obtain ⟨c, Ψ, co, eq⟩ := IsForm.cont fin ok (AdicMatrixCoefficients.steady_ord _ ok) (InductionComplexes.frame_ae (𝔱.fr n S) g) (fun a m => by
    rw [Ideal.mem_comap, Frame.x, RingHom.comp_assoc, RingHom.comp_assoc, RingHom.comp_apply, RingHom.comp_apply]
    exact map_nonunit g _ (map_nonunit (𝔱.fr n S).ι _ (lim_local m))) form
  exact ⟨Ψ, co, fun T => by rw [eq, Nat.cast_one, one_pow, one_smul]; exact (e _).trans (hv T)⟩

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {κ : 𝔷.Kind} (l : 𝔷.X κ ⊔ S ≤ T)
include l

theorem isDist {x : StageRingProduct (TruncatedStageRing (𝔱.fr n S).Λ) →+* B} {Ψ : (𝔱.fr n S).Ops 𝔱.𝔫 →ₛₗ[x] Z} (h : IsCont B Ψ) : CancellationLemmas₂.IsDist B fun U g k => Ψ (𝔷.op n S (κ, ⟨T, U, g, k⟩)) := by
  have ok := InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp
  refine ⟨fun U g e => ?_, fun U V s g k m => ?_⟩
  · obtain ⟨m, h⟩ := h.mem e
    obtain ⟨N, f⟩ := AdicMatrixCoefficients.farMod ok l U m e
    exact (eventually_lt_atBot (-N : ℤ)).mono fun k lt => h _ (f g (fun _ => k) fun _ => by omega)
  · rw [← map_sum]
    exact h.congr ((AdicMatrixCoefficients.op_sum ok l U V s g k m).mono fun i e => by rw [e, Finset.sum_apply])

theorem times_eq {Z : Type} [AddCommGroup Z] [Module (OO (𝔱.fr n S).Λ) Z] [Module.Finite (OO (𝔱.fr n S).Λ) Z] {Ψ : (𝔱.fr n S).Ops 𝔱.𝔫 →ₛₗ[Sh.lim (𝔱.fr n S).Λ] Z}
    (co : IsCont (OO (𝔱.fr n S).Λ) Ψ) (rd : Reads Ψ) {σ : Scal n S 𝔱} {m} {μ : Fin m → MC.𝔸 (OO (𝔱.fr n S).Λ) T.LevelClassGroup} {x : Fin m → Z} {θ : MC.𝔸 (OO (𝔱.fr n S).Λ) T.LevelClassGroup} {U}
    (hμ : ∀ g k, CancellationLemmas₂.comb μ x U g k = Ψ (𝔷.op n S (κ, ⟨T, U, g, k⟩))) (hθ : ∀ g k, MC.co θ U g k = Sh.lim _ fun i => σ.m i (𝔷.op 0 S (κ, ⟨T, U, g, k⟩) i)) {g k G}
    (h : σ.Times 𝔷 κ ⟨T, U, g, k⟩ G) : Ψ G = CancellationLemmas₂.comb (fun i => θ * μ i) x U g k := by
  have := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  have := σ.isLocal
  obtain ⟨Ψ₀, co₀, eq⟩ := has_cont dp σ.has
  simp only [Scal.Times, finsum_eq_sum_of_fintype] at h
  refine eq_of_mem (A := OO (𝔱.fr n S).Λ) fun e => ?_
  obtain ⟨r, sm⟩ := co₀ e
  simp only [eq] at sm
  obtain ⟨N, far⟩ := AdicMatrixCoefficients.farMod (InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr 0 S) dp) l U r e
  have a := co.series rd (fun (h : T.LevelClassGroup ⧸ U.toSubgroup) a i => σ.m i (𝔷.op 0 S (κ, ⟨T, U, g / h.out, k - a⟩) i)) (fun h a => 𝔷.op n S (κ, ⟨T, U, h.out, a⟩)) h e
    (fun r => (AdicMatrixCoefficients.farMod (InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp) l U r e).imp fun _ f h => f h.out)
    ⟨N + k.natAbs, fun h a lt => lim_small (sm _ (far (g / h.out) (fun i => k - a i) fun i => by have := lt i; omega))⟩
  obtain ⟨M, a, b⟩ := (a.and (CancellationLemmas₂.comb_lim U θ g k e μ x)).exists
  simp only [hμ, hθ] at b
  have := Submodule.sub_mem _ a b
  rwa [sub_sub_sub_cancel_right] at this

omit l in
theorem mem_span (σ : Scal n S 𝔱) {l} (ok : 𝔷.Ok true S l) (g : 𝕋 (OO W) D.K n →+* R) (un : IsUnit (p : R)) (𝒢 : Set ((𝔱.fr n S).Ops 𝔱.𝔫))
    (h : ∀ U a k, ∃ G ∈ 𝒢, σ.Times 𝔷 l.1 ⟨l.2.S, U, a, k⟩ G) : onTop b g (𝔷.op n S l) ∈ Submodule.span R (onTop b g '' 𝒢) := by
  obtain ⟨κ, T, U, a, k⟩ := l
  have l : 𝔷.X κ ⊔ S ≤ T := ok.le
  have := σ.isLocal
  obtain ⟨Z, _, _, _, Ψ, co, rd, z⟩ := exists_mod n b 𝔱 dp .crit (Sh.top (n + 1) 𝔱.𝔫.K)
  rw [show Test.crit.tower n b S 𝔱 = 𝔱.crit n b S by rw [Test.tower]] at z
  obtain ⟨Ψ₀, co₀, eq⟩ := has_cont dp σ.has
  obtain ⟨θ, hθ⟩ := (isDist dp l co₀).meas (p := p)
  simp only [eq] at hθ
  obtain ⟨m, μ, x, hμ⟩ := (isDist dp l co).comb (p := p)
  obtain ⟨N, hN, re, iff⟩ := CancellationLemmas₂.exists_sub dp ok
  obtain ⟨c, hc⟩ := CancellationLemmas₂.cancel (p := p) μ x hN (t := p) fun 𝔭 _ => CancellationLemmas₂.noDiv rfl (re rfl) σ.ker σ.has hθ 𝔭
  obtain ⟨O, hO⟩ := exists_onTop b S 𝔱 g
  rw [← hO]
  refine span_of_ker (lim_surj (𝔱.fr n S).Λ) (Ψ := Ψ) (c := c) (fun T e => by rw [hO, onTop, z R g un T e, ModuleCat.hom_zero]) un ?_
  rw [← hμ]
  refine CancellationLemmas₂.coefs_le (fun V a k _ => ?_) (hc _ (CancellationLemmas₂.mem_coefs ((iff U a k).1 ok) a k))
  obtain ⟨G, m, t⟩ := h V a k
  exact Submodule.subset_span ⟨G, m, times_eq dp l co rd (hμ V) (hθ V) t⟩

end ArtinAllFields.EF.Rat.CompressionRigidity.RigidityCancellation
