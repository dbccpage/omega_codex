import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.Defs
noncomputable section
namespace ArtinSoluble.X.PrincipalBernsteinBlock
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {𝔤 : Fam n v} {U : Subgroup (GL (Fin n) (Fv F v))}

section
variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X] {J U : Subgroup G} {τ : Representation ℂ G X}

theorem φJ_sum (x) (c : G ⧸ U →₀ ℂ) : φJ U τ x c = ∑ q ∈ c.support, c q • τ q.out x := rfl

theorem φJ_comp {τ : Representation ℂ (GL (Fin n) (Fv F v)) X} {J U x} (h : x ∈ fx τ U) (c d) : φJ U τ x (φJ J (CosetPermutationRep₂ U) d c) = φJ J τ (φJ U τ x d) c := by
  simp only [φJ_sum _ c, map_sum, map_smul, φJ_eq U h _ _ trivial]

theorem irred_of (h : τ.IsIrreducible) : Irred τ :=
  ⟨(Submodule.nontrivial_iff ℂ).1 (Subrepresentation.toSubmodule_injective (ρ := τ)).nontrivial,
    fun W k => (h.2 ⟨W, fun g _ m => k g _ m⟩).imp (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)⟩

theorem exists_twist [TopologicalSpace G] (γ : ℂ ≃+* ℂ) (s : Smooth τ) (i : Irred τ) : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y)
    (σ : Representation ℂ G Y) (T : Y ≃+ X), Smooth σ ∧ Irred σ ∧ (∀ a y, T (a • y) = γ a • T y) ∧ ∀ g y, T (σ g y) = τ g (T y) := by
  obtain ⟨Y, _, _, T, h⟩ : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (T : Y ≃+ X), ∀ a y, T (a • y) = γ a • T y :=
    ⟨X, _, .compHom X γ.toRingHom, .refl _, fun _ _ => rfl⟩
  have k : ∀ (a : ℂ) x, T.symm (a • x) = γ.symm a • T.symm x := fun a x => T.injective (by simp [h])
  refine ⟨Y, _, ‹_›, ⟨⟨fun g => ⟨⟨fun y => T.symm (τ g (T y)), by simp⟩, by simp [h, k]⟩, by ext; simp⟩, fun _ _ => by ext; simp⟩, T,
    fun y => by simpa [T.symm_apply_eq] using s (T y), ⟨have := i.1; T.toEquiv.nontrivial, fun W m => ?_⟩, h, by simp⟩
  obtain ⟨A, a⟩ : ∃ A : Submodule ℂ X, ∀ x, x ∈ A ↔ T.symm x ∈ W := ⟨W.comap (σ₁₂ := γ.symm.toRingHom) ⟨T.symm.toAddHom, k⟩, fun _ => .rfl⟩
  refine (i.2 A fun g x h => by simpa [a] using m g _ ((a x).1 h)).imp ?_ ?_ <;>
    exact fun e => SetLike.ext fun y => by simpa [a] using SetLike.ext_iff.1 e (T y)
end

variable (𝔤) in
def IsProj (c : _ ⧸ U →₀ ℂ) : Prop := ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ (GL (Fin n) (Fv F v)) X),
  Smooth τ → Irred τ → ∀ x ∈ fx τ U, φJ U τ x c = if InFam 𝔤 τ then x else 0

variable (ho : IsOpen (U : Set (GL (Fin n) (Fv F v))))
include ho

theorem exists_proj (sc : 𝔤.IsSupercuspidalFamily₂) : ∃ c, IsProj (U := U) 𝔤 c := by
  obtain ⟨ρ, T, hT⟩ := exists_irreducibleUnitaryCuspidal_equiv (sz_smooth 𝔤 0) (sz_irr 𝔤 0) (sz_cusp 𝔤 sc 0)
  obtain ⟨m, hm, le⟩ : ∃ m, 0 < m ∧ PrincipalCongruenceSubgroupGL v (Fin n) m ≤ U := (glD v (Fin n)).exists_J (ho.mem_nhds U.one_mem)
  have hp : IsSymmetricCentralElement (m0 𝔤) (Finsupp.single 0 1) := ⟨by simp, fun s _ x => by
    simp only [Finsupp.single_apply]; exact if_congr (s.surjective.injective_comp_right.eq_iff (a := (0 : Fin n → ℤ)) (b := x)) rfl rfl⟩
  obtain ⟨Z, eZ, H⟩ := (L0 𝔤).exists_z ρ (smooth_VJ _ (principalCongruenceSubgroupGL_open m)) hm (gen_VJ_fx_eq_top _) hp
  refine ⟨φJ _ (CosetPermutationRep₂ U) (δJ U) (Z (δJ _)), fun X _ _ τ hs hi x hx => ?_⟩
  have hx' : x ∈ fx τ (PrincipalCongruenceSubgroupGL v (Fin n) m) := fun g h => hx g (le h)
  have eφ := φJ_eq _ hx'
  have H := H _ _ _ hs hi eφ
  rw [φJ_comp hx, φJ_δ _ hx]
  split_ifs with q
  · obtain ⟨z, q⟩ := q
    obtain ⟨μ, L, h1, h2⟩ := (L0 𝔤).inS ρ (sz_smooth 𝔤 z) (sz_cusp 𝔤 sc z) (top_le_iff.1 ((typ_sz_eq_top hT z).ge.trans (typ_le_typF_cls ρ _))) hi q
    have := Submodule.Quotient.nontrivial_iff.2 h1
    have h3 := H.2 ⟨μ, L, fun e => top_ne_bot (h2.symm.trans e)⟩ μ L
    have e : EqOn (CosetPermutationRep₂ _) τ ⊤ (φJ _ τ x ∘ₗ Z - φJ _ τ x) := fun g x _ => by simp [eZ g x trivial, eφ g _ trivial]
    have h5 := (hi.2 _ (e.map inv_top le_rfl)).resolve_right fun e' => h1 (top_le_iff.1 (e'.ge.trans (by
      rintro _ ⟨x, -, rfl⟩; simpa [zb, centralOperator, JD.t_zero] using h3 x)))
    have h6 := h5.le ⟨δJ _, trivial, rfl⟩
    rwa [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, φJ_δ _ hx'] at h6
  refine H.1 (fun ⟨μ, L, i⟩ => q ?_) _
  obtain ⟨s, k⟩ : ∃ s : {s // Gd (m0 𝔤) (m0 𝔤) s}, typ (ρ.cls L.gm s) (L.normalisedJacquetModule τ) ≠ ⊥ := by by_contra! e; exact i (iSup_eq_bot.2 e)
  obtain ⟨κ, L', e⟩ := exists_typ_nJ_ne_bot_of_pull L s.2 (fun _ => rfl) k
  obtain ⟨W, _, _, σ, a, b, c, d⟩ := TT.all (L0 𝔤) L' 𝔤.β.surj (blk_eq (hb0 𝔤)) hi (L'.tt hs hi e)
  obtain ⟨z, S, e1, e2⟩ := exists_sz hT sc a b c
  exact ⟨z, ((cmp_eq _ (equivariant_normalizedTwist e1)).subquotient_of_injective (cmp_inj _ _ e2)).trans d⟩

variable (hc : IsCompact (U : Set (GL (Fin n) (Fv F v)))) {c d : _ ⧸ U →₀ ℂ} (h : IsProj 𝔤 c)
include hc h

theorem IsProj.unique (k : IsProj 𝔤 d) : d = c := by
  have : (localHaarGL n v).IsHaarMeasure := haarGL_haar
  have cc := hecke_cc _ ho hc (d - c) (((localHaarGL n v).real U : ℝ) : ℂ)⁻¹
  have z := (WhittakerFunctionals.sepAdm F n v (inIrrAdm v)).1 _ cc.1 cc.2 fun 𝒱 a f m => funext fun g => by
    have hs := rep_smooth a.1 a.2.2.1
    have hi := rep_irr a.1 a.2.1 a.2.2.2.1
    refine (hecke_int _ ho hc (localHaarGL n v) hs (d - c) ⟨f, m⟩ ((LinearMap.proj g : FnL n v →ₗ[ℂ] ℂ) ∘ₗ 𝒱.subtype)).trans ?_
    rw [map_sub, h _ _ hs hi _ (ej_mem_fx _ _ _), k _ _ hs hi _ (ej_mem_fx _ _ _), sub_self, map_zero]; rfl
  have n : (localHaarGL n v).real U ≠ 0 := (ENNReal.toReal_pos (ho.measure_ne_zero _ ⟨1, U.one_mem⟩) hc.measure_ne_top).ne'
  exact Finsupp.ext (QuotientGroup.mk_surjective.forall.2 fun g => by simpa [n, sub_eq_zero] using congrFun z g)

theorem IsProj.fixed : c ∈ fx (CosetPermutationRep₂ U) U := fun u m => h.unique ho hc fun X _ _ τ s i x k => by
  rw [φJ_eq U k _ _ trivial, h X τ s i x k]; split_ifs; exacts [k u m, map_zero _]

theorem IsProj.idem : φJ U (CosetPermutationRep₂ U) c c = c := h.unique ho hc fun X _ _ τ s i x k => by
  rw [φJ_comp k, h X τ s i x k]; split_ifs with m
  exacts [(h X τ s i x k).trans (if_pos m), by simp [φJ_sum]]

end ArtinSoluble.X.PrincipalBernsteinBlock
