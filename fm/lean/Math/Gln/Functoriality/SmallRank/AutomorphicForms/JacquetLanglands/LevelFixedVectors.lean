import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.HolomorphicFormsSubspace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.StrongApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR finiteRankTrace₃)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Fixes Iw)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.LevelFixedVectors₃
section glob
variable {F : Type} [Field F] [NumberField F] {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)}
theorem mem_productLevelSubgroup_iff {g : FiniteAdelicGL2 F} : g ∈ productLevelSubgroup K ↔ ∀ v, cp v g ∈ K v ⊓ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  simp only [productLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap]
theorem lev_off (hL : Lev K) {w : Pl F} (hw : w ∉ (eventually_cofinite.1 hL.2).toFinset) : K w = SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  by_contra h
  exact hw ((Set.Finite.mem_toFinset _).2 h)
theorem isOpen_productLevelSubgroup (hS : SimpleTraceFormula.AdelicGroupProperties) (hL : Lev K) : IsOpen (productLevelSubgroup K : Set (FiniteAdelicGL2 F)) := by
  have e : (productLevelSubgroup K : Set (FiniteAdelicGL2 F)) = (productLevelSubgroup (fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : Set (FiniteAdelicGL2 F)) ∩
      ⋂ w ∈ (eventually_cofinite.1 hL.2).toFinset, cp w ⁻¹' (K w : Set (GLv (Fin 2) w)) := by
    ext g
    simp only [SetLike.mem_coe, mem_productLevelSubgroup_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun h => ⟨fun v => ⟨(h v).2, (h v).2⟩, fun w _ => (h w).1⟩, fun h v => ⟨?_, (h.1 v).1⟩⟩
    by_cases hv : v ∈ (eventually_cofinite.1 hL.2).toFinset
    · exact h.2 v hv
    · rw [lev_off hL hv]; exact (h.1 v).1
  rw [e]
  exact UnitaryQuadraticExtension.isOpen_prod_integralGL2.inter (isOpen_biInter_finset fun w _ => (hL.1 w).1.preimage ((hS F 2).continuousLocalComponent w))
theorem K_cpt (hL : Lev K) (v : Pl F) : IsCompact (K v : Set (GLv (Fin 2) v)) :=
  SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (hL.1 v).1) (hL.1 v).2
theorem isCompact_productLevelSubgroup (hS : SimpleTraceFormula.AdelicGroupProperties) (hL : Lev K) : IsCompact (productLevelSubgroup K : Set (FiniteAdelicGL2 F)) := by
  have := (hS F 2).cptS ∅ (fun v => (K v : Set (GLv (Fin 2) v))) (K_cpt hL) (fun v _ => (hL.1 v).2)
  convert this using 1
  ext g
  simp only [SetLike.mem_coe, mem_productLevelSubgroup_iff, Set.mem_ofPred_eq]
  exact forall_congr' fun v => ⟨fun h => h.1, fun h => ⟨h, (hL.1 v).2 h⟩⟩
theorem biInv_prodK_tenS_of_forall {S : Finset (Pl F)} {f : ∀ w : Pl F, GLv (Fin 2) w → ℂ} (hf : ∀ w ∈ S, BiInv (K w) (f w)) :
    BiInv (productLevelSubgroup K) (tensorUnramifiedOutside S f) := fun k hk x => by
  have h := mem_productLevelSubgroup_iff.1 hk
  have e1 : ∏ w ∈ S, f w (cp w (k * x)) = ∏ w ∈ S, f w (cp w x) := Finset.prod_congr rfl fun w hw => by
    rw [map_mul]; exact (hf w hw (cp w k) (h w).1 _).1
  have e2 : ∏ w ∈ S, f w (cp w (x * k)) = ∏ w ∈ S, f w (cp w x) := Finset.prod_congr rfl fun w hw => by
    rw [map_mul]; exact (hf w hw (cp w k) (h w).1 _).2
  have e3 : (∀ w ∉ S, cp w (k * x) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ↔ ∀ w ∉ S, cp w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) :=
    forall₂_congr fun w _ => by rw [map_mul]; exact Subgroup.mul_mem_cancel_left _ (h w).2
  have e4 : (∀ w ∉ S, cp w (x * k) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ↔ ∀ w ∉ S, cp w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) :=
    forall₂_congr fun w _ => by rw [map_mul]; exact Subgroup.mul_mem_cancel_right _ (h w).2
  simp only [tensorUnramifiedOutside, e1, e2, e3, e4, and_self]
variable {V : Rp (FiniteAdelicGL2 F)}
theorem loc_sub {X : Submodule ℂ V.Y} (hX : IsStableSubmodule₁₀ V X) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (h : IsLocalComponentOfSubrep V X w ρ) :
    IsLocalComponentOfRep (sub V X hX) w ρ := by
  obtain ⟨hg, j, j0, hin, he⟩ := h
  refine ⟨hg, j.codRestrict X hin, fun z => j0 (LinearMap.ext fun y => ?_), fun g y => Subtype.ext (he g y)⟩
  exact congrArg X.subtype (LinearMap.congr_fun z y)
theorem locV_of_locR_sub {X : Submodule ℂ V.Y} (hX : IsStableSubmodule₁₀ V X) {w : Pl F} {σ ρ : Rp (GLv (Fin 2) w)}
    (h : IsLocalComponentOfRep (sub V X hX) w σ) (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ ρ) (hg : ρ.Good) : IsLocalComponentOfSubrep V X w ρ := by
  obtain ⟨-, j, j0, he⟩ := h
  obtain ⟨e, hq⟩ := e
  refine ⟨hg, X.subtype ∘ₗ j ∘ₗ (e.symm : ρ.Y →ₗ[ℂ] σ.Y), fun z => j0 (LinearMap.ext fun y => ?_),
    fun y => (j _).2, fun g y => ?_⟩
  · have := LinearMap.congr_fun z (e y)
    simpa using this
  · have h1 : e.symm (ρ.π g y) = σ.π g (e.symm y) := e.injective (by simp [hq])
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, he]
    rfl
theorem loc_map {X W : Submodule ℂ V.Y} (hW : IsStableSubmodule₁₀ V W) {φ : V.Y →ₗ[ℂ] V.Y} (hφ : ∀ g y, φ (V.π g y) = V.π g (φ y))
    (hin : ∀ y, φ y ∈ W) (hinj : ∀ y ∈ X, φ y = 0 → y = 0) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (h : IsLocalComponentOfSubrep V X w ρ) :
    IsLocalComponentOfRep (sub V W hW) w ρ := by
  obtain ⟨hg, j, j0, hX, he⟩ := h
  refine ⟨hg, (φ ∘ₗ j).codRestrict W fun y => hin _, fun z => j0 (LinearMap.ext fun y => ?_), fun g y => Subtype.ext ?_⟩
  · exact hinj _ (hX y) (congrArg W.subtype (LinearMap.congr_fun z y))
  · change φ (j (ρ.π g y)) = V.π (localToFiniteAdelicGL2 w g) (φ (j y))
    rw [he, hφ]
theorem fix_vec (hF : FlG) (hL : Lev K) {τ : Rp (FiniteAdelicGL2 F)} (hg : τ.Good) (ha : SymplecticTransfer.Admis τ.π)
    {ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)} (hl : ∀ w, IsLocalComponentOfRep τ w (ρ w)) (hfix : ∀ w, Fixes (ρ w) (K w)) :
    ∃ x : τ.Y, x ≠ 0 ∧ ∀ k ∈ productLevelSubgroup K, τ.π k x = x := by
  have hsph : ∀ w ∉ (eventually_cofinite.1 hL.2).toFinset, (ρ w).Sph := fun w hw => by
    have h := hfix w
    rw [lev_off hL hw] at h
    exact h
  obtain ⟨T, -, nz, rng, eqv⟩ := ((hF F τ hg ha).2.2 ρ hl).1 _ hsph
  choose y y0 hy using hfix
  let yy : ∀ w : (eventually_cofinite.1 hL.2).toFinset, (ρ w.1).Y := fun w => y w.1
  have hx0 : T yy ≠ 0 := nz yy fun w => y0 w.1
  have hmem : ∀ k ∈ IntegralLevelAwayFrom (eventually_cofinite.1 hL.2).toFinset, τ.π k (T yy) = T yy :=
    (rng _).1 ⟨PiTensorProduct.tprod ℂ yy, by simp⟩
  have hloc : ∀ w (hw : w ∈ (eventually_cofinite.1 hL.2).toFinset), ∀ g ∈ K w, τ.π (localToFiniteAdelicGL2 w g) (T yy) = T yy := fun w hw g hg => by
    rw [← eqv yy ⟨w, hw⟩ g]
    congr 1
    rw [show (ρ w).π g (yy ⟨w, hw⟩) = yy ⟨w, hw⟩ from hy w g hg, Function.update_eq_self]
  refine ⟨T yy, hx0, ?_⟩
  have ind : ∀ s : Finset (Pl F), s ⊆ (eventually_cofinite.1 hL.2).toFinset → ∀ k ∈ productLevelSubgroup K,
      (∀ w ∈ (eventually_cofinite.1 hL.2).toFinset, w ∉ s → cp w k = 1) → τ.π k (T yy) = T yy := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ k hk h
      refine hmem k (mem_productLevelSubgroup_iff.2 fun w => ⟨?_, (mem_productLevelSubgroup_iff.1 hk w).2⟩)
      by_cases hw : w ∈ (eventually_cofinite.1 hL.2).toFinset
      · rw [if_pos hw, h w hw (Finset.notMem_empty w)]; exact one_mem _
      · rw [if_neg hw]; trivial
    | insert w₀ s hw ih =>
      intro hs k hk h
      have hw₀ := hs (Finset.mem_insert_self _ _)
      have hk' := mem_productLevelSubgroup_iff.1 hk
      have c1 : ∀ w, w ≠ w₀ → cp w (k * (localToFiniteAdelicGL2 w₀ (cp w₀ k))⁻¹) = cp w k := fun w e => by
        rw [map_mul, map_inv, QuaternionStrongApproximation.localComponent_localEmbedding_eq_one e, inv_one, mul_one]
      have c2 : cp w₀ (k * (localToFiniteAdelicGL2 w₀ (cp w₀ k))⁻¹) = 1 := by
        rw [map_mul, map_inv, QuaternionStrongApproximation.localComponent_localEmbedding_self₂, mul_inv_cancel]
      have hk2 : k * (localToFiniteAdelicGL2 w₀ (cp w₀ k))⁻¹ ∈ productLevelSubgroup K := mem_productLevelSubgroup_iff.2 fun w => by
        by_cases e : w = w₀
        · rw [e, c2]; exact one_mem _
        · rw [c1 w e]; exact hk' w
      have h3 := ih (fun x hx => hs (Finset.mem_insert_of_mem hx)) _ hk2 fun w hwS hws => by
        by_cases e : w = w₀
        · rw [e, c2]
        · rw [c1 w e]; exact h w hwS fun hh => (Finset.mem_insert.1 hh).elim e hws
      have h4 : τ.π k = τ.π (k * (localToFiniteAdelicGL2 w₀ (cp w₀ k))⁻¹) * τ.π (localToFiniteAdelicGL2 w₀ (cp w₀ k)) := by
        rw [← map_mul, inv_mul_cancel_right]
      rw [h4, Module.End.mul_apply, hloc w₀ hw₀ _ (hk' w₀).1, h3]
  exact fun k hk => ind _ subset_rfl k hk fun w h h' => absurd h h'
end glob
end QuaternionJacquetLanglands.LevelFixedVectors₃
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR finiteRankTrace₃)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Fixes Iw)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.LevelFixedVectors₃
variable {F : Type} [Field F] [NumberField F]
structure Fam (V : Rp (FiniteAdelicGL2 F)) (P : Submodule ℂ V.Y) where
  T : Finset (Submodule ℂ V.Y)
  irr : ∀ W ∈ T, Irr V W
  ind : T.SupIndep id
  cov : P ≤ T.sup id
  C : Submodule ℂ V.Y
  stC : IsStableSubmodule₁₀ V C
  cmp : IsCompl (T.sup id) C
  σ : T → ∀ w : Pl F, Rp (GLv (Fin 2) w)
  loc : ∀ (W : T) w, IsLocalComponentOfRep (sub V W.1 (irr W.1 W.2).2.1) w (σ W w)
  ae : ∀ W : T, ∀ᶠ w in cofinite, (σ W w).Sph
variable {V : Rp (FiniteAdelicGL2 F)} {P : Submodule ℂ V.Y}
abbrev Fam.R (A : Fam V P) (W : A.T) : Rp (FiniteAdelicGL2 F) := sub V W.1 (A.irr W.1 W.2).2.1
theorem Fam.good (A : Fam V P) (hN : Nice V) (W : A.T) : (A.R W).Good := good_sub (A.irr W.1 W.2) hN.1
theorem Fam.adm (A : Fam V P) (hN : Nice V) (W : A.T) : SymplecticTransfer.Admis (A.R W).π := admis_sub _ hN.2.1
theorem fam_ex (hF : FlG) (hN : Nice V) (hP : FiniteDimensional ℂ P) : Nonempty (Fam V P) := by
  obtain ⟨T, hI, hi, hc⟩ := dec (fun W h => (hN.2.2 W h).1) P
  obtain ⟨C, hC, hcm⟩ := (hN.2.2 (T.sup id) (IsStableSubmodule₁₀.stable_finset_sup fun W h => (hI W h).2.1)).2
  have h : ∀ W : T, ∃ ρ : ∀ v : Pl F, Rp (GLv (Fin 2) v), (∀ v, IsLocalComponentOfRep (sub V W.1 (hI W.1 W.2).2.1) v (ρ v)) ∧
      ∀ᶠ v in cofinite, (ρ v).Sph := fun W =>
    (hF F _ (good_sub (hI W.1 W.2) hN.1) (admis_sub _ hN.2.1)).1
  choose σ hl ha using h
  exact ⟨⟨T, hI, hi, hc, C, hC, hcm, σ, hl, ha⟩⟩
theorem Fam.comp_good (A : Fam V P) (W : A.T) (w : Pl F) : (A.σ W w).Good := (A.loc W w).1
theorem Fam.comp_adm (A : Fam V P) (hF : FlG) (hN : Nice V) (W : A.T) (w : Pl F) : SymplecticTransfer.Admis (A.σ W w).π :=
  ((hF F _ (A.good hN W) (A.adm hN W)).2.1 w _ (A.loc W w)).1
theorem Fam.comp_iso (A : Fam V P) (hF : FlG) (hN : Nice V) (W : A.T) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)}
    (h : IsLocalComponentOfRep (A.R W) w ρ) : AutomorphicRepresentationsGL.IsIsomorphicRep (A.σ W w) ρ :=
  ((hF F _ (A.good hN W) (A.adm hN W)).2.1 w _ (A.loc W w)).2.2.1 ρ h
abbrev fr {u : Pl F} (σ : Rp (GLv (Fin 2) u)) : ℕ :=
  Module.finrank ℂ (Representation.invariants (σ.π.comp (Iw u 2).subtype))
theorem fr_zero {u : Pl F} {σ : Rp (GLv (Fin 2) u)} (h : ¬ Fixes σ (Iw u 2)) : fr σ = 0 := by
  have : Representation.invariants (σ.π.comp (Iw u 2).subtype) = ⊥ := eq_bot_iff.2 fun x hx => by
    by_contra z
    exact h ⟨x, z, fun k hk => hx ⟨k, hk⟩⟩
  rw [fr, this, finrank_bot]
theorem fr_pos {u : Pl F} {σ : Rp (GLv (Fin 2) u)} (ha : SymplecticTransfer.Admis σ.π) (ho : IsOpen (Iw u 2 : Set (GLv (Fin 2) u)))
    (h : Fixes σ (Iw u 2)) : 0 < fr σ := by
  obtain ⟨U, hU, hx⟩ := ha.2 _ ho
  have hle : Representation.invariants (σ.π.comp (Iw u 2).subtype) ≤ U := fun x h' =>
    hx x fun j hj => h' ⟨j, hj⟩
  have := Submodule.finiteDimensional_of_le hle
  obtain ⟨y, y0, hy⟩ := h
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨y, fun g => hy g.1 g.2⟩, fun z => y0 (congrArg Subtype.val z)⟩
variable {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)} {u : Pl F} {ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)}
def Fam.MatchesAwayFrom (A : Fam V P) (u : Pl F) (ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)) (W : A.T) : Prop :=
  ∀ w, w ≠ u → AutomorphicRepresentationsGL.IsIsomorphicRep (A.σ W w) (ρ w)
theorem Fam.cnt (A : Fam V (SymplecticTransfer.LB.fx V.π (productLevelSubgroup K))) (hF : FlG) (hN : Nice V) (hL : Lev K) (hKu : K u = Iw u 2)
    (hρ : ∀ w, w ≠ u → (ρ w).Good ∧ SymplecticTransfer.Admis (ρ w).π ∧ Fixes (ρ w) (K w)) :
    Cnt V u ρ (∑ W ∈ Finset.univ.filter (A.MatchesAwayFrom u ρ), fr (A.σ W u)) := by
  have ho : IsOpen (Iw u 2 : Set (GLv (Fin 2) u)) := hKu ▸ (hL.1 u).1
  let q : A.T → Prop := fun W => A.MatchesAwayFrom u ρ W ∧ Fixes (A.σ W u) (Iw u 2)
  have hsum : ∑ W ∈ Finset.univ.filter (A.MatchesAwayFrom u ρ), fr (A.σ W u) = ∑ i : {W // q W}, fr (A.σ i.1 u) := by
    rw [← Finset.sum_subtype (Finset.univ.filter q) (by simp) (fun W => fr (A.σ W u))]
    refine (Finset.sum_subset (fun W h => ?_) fun W h h' => fr_zero fun hf => h' ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact ⟨h, hf⟩
  refine ⟨{W // q W}, inferInstance, fun i => i.1.1, fun i => A.σ i.1 u, ?_, fun i => ⟨A.irr _ i.1.2, fun w hw =>
    locV_of_locR_sub _ (A.loc i.1 w) (i.2.1 w hw) (hρ w hw).1, locV_of_locR_sub _ (A.loc i.1 u) (repIso_refl _) (A.loc i.1 u).1, i.2.2⟩,
    fun X b hX hl hu hb => ?_, fun i => fr_pos (A.comp_adm hF hN i.1 u) ho i.2.2, hsum⟩
  · have h1 : iSupIndep fun W : A.T => W.1 := A.ind.independent
    exact h1.comp Subtype.val_injective
  · have hXs : IsStableSubmodule₁₀ V X := hX.2.1
    have hXi : Irr V X := hX
    obtain ⟨x, x0, hx⟩ := fix_vec hF hL (good_sub hXi hN.1) (admis_sub hXs hN.2.1)
      (ρ := Function.update ρ u b) (fun w => by
        by_cases e : w = u
        · subst e; rw [Function.update_self]; exact loc_sub hXs hu
        · rw [Function.update_of_ne e]; exact loc_sub hXs (hl w e)) (fun w => by
        by_cases e : w = u
        · subst e; rw [Function.update_self, hKu]; exact hb
        · rw [Function.update_of_ne e]; exact (hρ w e).2.2)
    have hfx : (x : V.Y) ∈ SymplecticTransfer.LB.fx V.π (productLevelSubgroup K) := fun k hk => congrArg Subtype.val (hx k hk)
    have hle := compl_le (T := A.T) (J := (Finset.univ.filter q).image Subtype.val)
      (fun W h => (A.irr W h).2.1) A.ind A.stC A.cmp hXi x.2 (fun z => x0 (Subtype.ext z)) (A.cov hfx)
      (fun W hW φ hφ hin hinj => by
        have hm : q ⟨W, hW⟩ := ⟨fun w hw => A.comp_iso hF hN ⟨W, hW⟩ (loc_map _ hφ hin hinj (hl w hw)),
          fixes_iso (repIso_symm₄ (A.comp_iso hF hN ⟨W, hW⟩ (loc_map _ hφ hin hinj hu))) hb⟩
        exact Finset.mem_image.2 ⟨⟨W, hW⟩, by simpa using hm, rfl⟩)
    refine hle.trans (Finset.sup_le fun W hW => ?_)
    obtain ⟨W', hW', rfl⟩ := Finset.mem_image.1 hW
    exact le_iSup (fun i : {W // q W} => i.1.1) ⟨W', by simpa using hW'⟩
end QuaternionJacquetLanglands.LevelFixedVectors₃
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR finiteRankTrace₃)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Fixes Iw)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.LevelFixedVectors₃
section dc
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {J : Subgroup G}
theorem biInvariant_doubleCoset_function (t : G) : BiInv J (doubleCosetIndicator₄ J t) := fun k hk x => by
  have e1 : (∃ a ∈ J, ∃ b ∈ J, k * x = a * t * b) ↔ ∃ a ∈ J, ∃ b ∈ J, x = a * t * b := by
    constructor
    · rintro ⟨a, ha, b, hb, e⟩
      exact ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, b, hb, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; group⟩
    · rintro ⟨a, ha, b, hb, e⟩
      exact ⟨k * a, mul_mem hk ha, b, hb, by rw [e]; group⟩
  have e2 : (∃ a ∈ J, ∃ b ∈ J, x * k = a * t * b) ↔ ∃ a ∈ J, ∃ b ∈ J, x = a * t * b := by
    constructor
    · rintro ⟨a, ha, b, hb, e⟩
      exact ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), by rw [← mul_assoc, ← e]; group⟩
    · rintro ⟨a, ha, b, hb, e⟩
      exact ⟨a, ha, b * k, mul_mem hb hk, by rw [e]; group⟩
  simp only [doubleCosetIndicator₄, e1, e2, and_self]
theorem locallyConstant_doubleCosetIndicator_of_open_compact (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (t : G) : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ J t) := by
  refine ⟨SimpleTraceFormula.SmoothConvolutionOperator.lc_of_right ho fun k hk x => (biInvariant_doubleCoset_function t k hk x).2, HasCompactSupport.intro
    ((hc.prod hc).image (f := fun q : G × G => q.1 * t * q.2) (by fun_prop)) fun x hx => if_neg ?_⟩
  rintro ⟨a, ha, b, hb, e⟩
  exact hx ⟨(a, b), ⟨ha, hb⟩, e.symm⟩
end dc
variable {F : Type} [Field F] [NumberField F] {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)}
theorem Fam.places {V : Rp (FiniteAdelicGL2 F)} {P : Submodule ℂ V.Y} (A : Fam V P) (u : Pl F) (ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)) :
    ∃ s : Finset (Pl F), (∀ (W : A.T) w, w ∉ s → (A.σ W w).Sph) ∧
      ∀ W : A.T, (∀ w ∈ s, w ≠ u → AutomorphicRepresentationsGL.IsIsomorphicRep (A.σ W w) (ρ w)) → A.MatchesAwayFrom u ρ W := by
  have h : ∀ W : A.T, ∃ w, A.MatchesAwayFrom u ρ W ∨ (w ≠ u ∧ ¬ AutomorphicRepresentationsGL.IsIsomorphicRep (A.σ W w) (ρ w)) := fun W => by
    by_cases hm : A.MatchesAwayFrom u ρ W
    · exact ⟨u, Or.inl hm⟩
    · simp only [Fam.MatchesAwayFrom] at hm
      push Not at hm
      obtain ⟨w, hw, hn⟩ := hm
      exact ⟨w, Or.inr ⟨hw, hn⟩⟩
  choose wt hwt using h
  refine ⟨Finset.univ.biUnion (fun W : A.T => (eventually_cofinite.1 (A.ae W)).toFinset) ∪ Finset.univ.image wt,
    fun W w hw => ?_, fun W hW => ?_⟩
  · by_contra hn
    exact hw (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨W, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hn⟩))
  · rcases hwt W with h | ⟨h1, h2⟩
    · exact h
    · exact absurd (hW _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) h1) h2
def TensorTestFunctionProperty (mf : Measure (FiniteAdelicGL2 F)) (ν : ∀ w : Pl F, Measure (GLv (Fin 2) w)) (S : Finset (Pl F)) (c : ℝ) : Prop :=
  ∀ f : ∀ w : Pl F, GLv (Fin 2) w → ℂ, (∀ w ∈ S, IsLocallyConstantCompactSupport₂ (f w)) → IsLocallyConstantCompactSupport₂ (tensorUnramifiedOutside S f) ∧
  ∀ (τ : Rp (FiniteAdelicGL2 F)) (ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)), τ.Good → SymplecticTransfer.Admis τ.π → (∀ w, IsLocalComponentOfRep τ w (ρ w)) →
    (∀ w ∉ S, (ρ w).Sph) → trR mf τ (tensorUnramifiedOutside S f) = c * ∏ w ∈ S, trR (ν w) (ρ w) (f w)
section tr
variable [LG (FiniteAdelicGL2 F)] {mf : Measure (FiniteAdelicGL2 F)} [IsTwoSidedHaarMeasure mf] {ν : ∀ w : Pl F, Measure (GLv (Fin 2) w)}
theorem Fam.tr {V : Rp (FiniteAdelicGL2 F)} (A : Fam V (SymplecticTransfer.LB.fx V.π (productLevelSubgroup K))) (hN : Nice V)
    (hfd : FiniteDimensional ℂ (SymplecticTransfer.LB.fx V.π (productLevelSubgroup K))) {S : Finset (Pl F)} (hS : ∀ (W : A.T) w, w ∉ S → (A.σ W w).Sph)
    {c : ℝ} (hc : TensorTestFunctionProperty mf ν S c) {f : ∀ w : Pl F, GLv (Fin 2) w → ℂ} (hf : ∀ w ∈ S, IsLocallyConstantCompactSupport₂ (f w) ∧ BiInv (K w) (f w)) :
    trR mf V (tensorUnramifiedOutside S f) = ∑ W : A.T, (c : ℂ) * ∏ w ∈ S, trR (ν w) (A.σ W w) (f w) := by
  have h := hc f fun w hw => (hf w hw).1
  rw [tr_dec (μ := mf) hN.1 hfd (fun W h => (A.irr W h).2.1) A.ind A.cov h.1 (biInv_prodK_tenS_of_forall fun w hw => (hf w hw).2)]
  exact Finset.sum_congr rfl fun W _ => h.2 _ _ (A.good hN W) (A.adm hN W) (A.loc W) (hS W)
end tr
end QuaternionJacquetLanglands.LevelFixedVectors₃
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR finiteRankTrace₃)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Fixes Iw)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.LevelFixedVectors₃
variable {F : Type} [Field F] [NumberField F] {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)}
theorem rel (hI : CharacterIndependenceAtLevel) (hS : SatakeTransformFacts) (hF : FlG) [LG (FiniteAdelicGL2 F)] {mf : Measure (FiniteAdelicGL2 F)} [IsTwoSidedHaarMeasure mf]
    [∀ w : Pl F, LG (GLv (Fin 2) w)] {ν : ∀ w : Pl F, Measure (GLv (Fin 2) w)} [∀ w, IsTwoSidedHaarMeasure (ν w)]
    {V₁ V₂ : Rp (FiniteAdelicGL2 F)} {ε : ℂ} {u v : Pl F} {p : GLv (Fin 2) v → ℂ} {ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)}
    (hN₁ : Nice V₁) (hN₂ : Nice V₂) (hf₁ : FiniteDimensional ℂ (SymplecticTransfer.LB.fx V₁.π (productLevelSubgroup K)))
    (hf₂ : FiniteDimensional ℂ (SymplecticTransfer.LB.fx V₂.π (productLevelSubgroup K))) (hμ : (ν v).IsHaarMeasure)
    (h1 : ν v (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) (huv : u ≠ v) (hL : Lev K) (hKu : K u = Iw u 2) (hKv : K v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2))
    (hp : IsSphericalTestFunction v p) (hρ : ∀ w, w ≠ u → (ρ w).Good ∧ SymplecticTransfer.Admis (ρ w).π ∧ Fixes (ρ w) (K w))
    (hop : opR (ν v) (ρ v) p ≠ 0) (hId : IwahoriTraceIdentity V₁ V₂ ε mf u v K (ν v) p)
    (A : Fam V₁ (SymplecticTransfer.LB.fx V₁.π (productLevelSubgroup K))) (B : Fam V₂ (SymplecticTransfer.LB.fx V₂.π (productLevelSubgroup K))) {S : Finset (Pl F)}
    (huS : u ∈ S) (hvS : v ∈ S) (hKS : ∀ w ∉ S, K w = SymplecticTransfer.IntegralGLSubgroup w (Fin 2))
    (hA : ∀ (W : A.T) w, w ∉ S → (A.σ W w).Sph) (hB : ∀ (W : B.T) w, w ∉ S → (B.σ W w).Sph)
    (hMA : ∀ W : A.T, (∀ w ∈ S, w ≠ u → AutomorphicRepresentationsGL.IsIsomorphicRep (A.σ W w) (ρ w)) → A.MatchesAwayFrom u ρ W)
    (hMB : ∀ W : B.T, (∀ w ∈ S, w ≠ u → AutomorphicRepresentationsGL.IsIsomorphicRep (B.σ W w) (ρ w)) → B.MatchesAwayFrom u ρ W)
    {c : ℝ} (c0 : 0 < c) (hc : TensorTestFunctionProperty mf ν S c) {m : ℕ} (hm : 0 < m) :
    ∑ W ∈ Finset.univ.filter (A.MatchesAwayFrom u ρ), trR (ν u) (A.σ W u) (doubleCosetIndicator₄ (Iw u 2) (SymplecticTransfer.tμ 2 u ![(m : ℤ), 0])) =
      ε * ∑ W ∈ Finset.univ.filter (B.MatchesAwayFrom u ρ), trR (ν u) (B.σ W u) (doubleCosetIndicator₄ (Iw u 2) (SymplecticTransfer.tμ 2 u ![(m : ℤ), 0])) := by
  have hvu : v ≠ u := huv.symm
  have hasCompactOpenSubgroupBasis_local : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GLv (Fin 2) v) := SimpleTraceFormula.lGrp_GLv
  have hSv := (hS F v (ν v) hμ h1).2 p hp
  have hlam : ∀ σ : Rp (GLv (Fin 2) v), σ.Good → SymplecticTransfer.Admis σ.π → _ :=
    fun σ hg ha => lam_ex (μ := ν v) hS hasCompactOpenSubgroupBasis_local hμ h1 hp σ hg ha
  let s : (A.T ⊕ B.T) → ∀ w : Pl F, Rp (GLv (Fin 2) w) := Sum.elim A.σ B.σ
  have sg : ∀ i w, (s i w).Good ∧ SymplecticTransfer.Admis (s i w).π := by
    rintro (W | W) w
    exacts [⟨A.comp_good W w, A.comp_adm hF hN₁ W w⟩, ⟨B.comp_good W w, B.comp_adm hF hN₂ W w⟩]
  choose l hl1 hl2 using fun i => hlam (s i v) (sg i v).1 (sg i v).2
  obtain ⟨L, hL1, -⟩ := hlam (ρ v) (hρ v hvu).1 (hρ v hvu).2.1
  have L0 : L ≠ 0 := lam_nz hasCompactOpenSubgroupBasis_local h1 hp (hρ v hvu).1.1 hL1 hop
  have hlL : ∀ i, (∀ w, w ≠ u → AutomorphicRepresentationsGL.IsIsomorphicRep (s i w) (ρ w)) → l i = L := fun i hi => by
    have hfx : Fixes (ρ v) (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) := hKv ▸ (hρ v hvu).2.2
    exact lam_iso (sg i v).1.1 (hρ v hvu).1.1 hp.1 (hi v hvu) (fixes_iso (repIso_symm₄ (hi v hvu)) hfx) (hl1 i) hL1
  let D := doubleCosetIndicator₄ (Iw u 2) (SymplecticTransfer.tμ 2 u ![(m : ℤ), 0])
  let a : (A.T ⊕ B.T) → ℂ := Sum.elim (fun _ => 1) (fun _ => -ε)
  let b : (A.T ⊕ B.T) → ℂ := fun i => a i * c * trR (ν u) (s i u) D * l i
  have hvT : v ∈ S.erase u := Finset.mem_erase.2 ⟨hvu, hvS⟩
  have hIo : IsOpen (Iw u 2 : Set (GLv (Fin 2) u)) := hKu ▸ (hL.1 u).1
  have hIc : IsCompact (Iw u 2 : Set (GLv (Fin 2) u)) := hKu ▸ K_cpt hL u
  have hsep := sep_places ν hI (fun _ => SimpleTraceFormula.lGrp_GLv) K (fun w => (hL.1 w).1) (K_cpt hL) (S.erase u) Finset.univ s ρ b
    (fun i _ w _ => sg i w) (fun w hw => hρ w (Finset.ne_of_mem_erase hw)) (by
    intro f hf
    let f' : ∀ w : Pl F, GLv (Fin 2) w → ℂ := Function.update (Function.update f v (cv (ν v) (f v) p)) u D
    have fu : f' u = D := Function.update_self _ _ _
    have fv : f' v = cv (ν v) (f v) p := by
      simp only [f']; rw [Function.update_of_ne hvu, Function.update_self]
    have fw : ∀ w, w ≠ u → w ≠ v → f' w = f w := fun w e e' => by
      simp only [f']; rw [Function.update_of_ne e, Function.update_of_ne e']
    have hfv : IsSphericalTestFunction v (f v) := by
      have := hf v hvT
      rw [hKv] at this
      exact this
    have hcond : ∀ w ∈ S, IsLocallyConstantCompactSupport₂ (f' w) ∧ BiInv (K w) (f' w) := fun w hw => by
      by_cases e : w = u
      · subst e
        rw [fu, hKu]
        exact ⟨locallyConstant_doubleCosetIndicator_of_open_compact hIo hIc _, biInvariant_doubleCoset_function _⟩
      · by_cases e' : w = v
        · subst e'
          rw [fv, hKv]
          exact (hSv.2.1 _ hfv).1
        · rw [fw w e e']; exact hf w (Finset.mem_erase.2 ⟨e, hw⟩)
    have hid := hId S f' (f v) m huS hvS hKS hcond hfv fv hm fu
    rw [A.tr hN₁ hf₁ hA hc hcond, B.tr hN₂ hf₂ hB hc hcond] at hid
    have split : ∀ i, ∏ w ∈ S, trR (ν w) (s i w) (f' w) =
        trR (ν u) (s i u) D * l i * ∏ w ∈ S.erase u, trR (ν w) (s i w) (f w) := fun i => by
      have e1 := Finset.mul_prod_erase S (fun w => trR (ν w) (s i w) (f' w)) huS
      have e2 := Finset.mul_prod_erase (S.erase u) (fun w => trR (ν w) (s i w) (f' w)) hvT
      have e3 := Finset.mul_prod_erase (S.erase u) (fun w => trR (ν w) (s i w) (f w)) hvT
      have e4 : ∏ w ∈ (S.erase u).erase v, trR (ν w) (s i w) (f' w) = ∏ w ∈ (S.erase u).erase v, trR (ν w) (s i w) (f w) :=
        Finset.prod_congr rfl fun w hw => by
          rw [fw w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw)]
      beta_reduce at e1 e2 e3
      rw [← e1, ← e2, ← e3, e4, fu, fv, hl2 i _ hfv]
      ring
    rw [Fintype.sum_sum_type]
    have hA' : ∑ W : A.T, b (Sum.inl W) * ∏ w ∈ S.erase u, trR (ν w) (s (Sum.inl W) w) (f w) =
        ∑ W : A.T, (c : ℂ) * ∏ w ∈ S, trR (ν w) (s (Sum.inl W) w) (f' w) := Finset.sum_congr rfl fun W _ => by
      rw [split (Sum.inl W)]
      simp only [b, a, Sum.elim_inl]
      ring
    have hB' : ∑ W : B.T, b (Sum.inr W) * ∏ w ∈ S.erase u, trR (ν w) (s (Sum.inr W) w) (f w) =
        -ε * ∑ W : B.T, (c : ℂ) * ∏ w ∈ S, trR (ν w) (s (Sum.inr W) w) (f' w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [split (Sum.inr W)]
      simp only [b, a, Sum.elim_inr]
      ring
    have hid' : ∑ W : A.T, (c : ℂ) * ∏ w ∈ S, trR (ν w) (s (Sum.inl W) w) (f' w) =
        ε * ∑ W : B.T, (c : ℂ) * ∏ w ∈ S, trR (ν w) (s (Sum.inr W) w) (f' w) := hid
    rw [hA', hB', hid']
    ring)
  have PA : ∀ W : A.T, (∀ w ∈ S.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (s (Sum.inl W) w) (ρ w)) ↔ A.MatchesAwayFrom u ρ W := fun W =>
    ⟨fun h => hMA W fun w hw e => h w (Finset.mem_erase.2 ⟨e, hw⟩), fun h w hw => h w (Finset.ne_of_mem_erase hw)⟩
  have PB : ∀ W : B.T, (∀ w ∈ S.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (s (Sum.inr W) w) (ρ w)) ↔ B.MatchesAwayFrom u ρ W := fun W =>
    ⟨fun h => hMB W fun w hw e => h w (Finset.mem_erase.2 ⟨e, hw⟩), fun h w hw => h w (Finset.ne_of_mem_erase hw)⟩
  rw [Finset.sum_filter, Fintype.sum_sum_type] at hsep
  have hA2 : (∑ W : A.T, if ∀ w ∈ S.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (s (Sum.inl W) w) (ρ w) then b (Sum.inl W) else 0) =
      c * L * ∑ W ∈ Finset.univ.filter (A.MatchesAwayFrom u ρ), trR (ν u) (A.σ W u) D := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases h : A.MatchesAwayFrom u ρ W
    · rw [if_pos ((PA W).2 h), if_pos h]
      have := hlL (Sum.inl W) h
      simp only [b, a, s, Sum.elim_inl] at this ⊢
      rw [this]
      ring
    · rw [if_neg (fun h' => h ((PA W).1 h')), if_neg h, mul_zero]
  have hB2 : (∑ W : B.T, if ∀ w ∈ S.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (s (Sum.inr W) w) (ρ w) then b (Sum.inr W) else 0) =
      -ε * (c * L * ∑ W ∈ Finset.univ.filter (B.MatchesAwayFrom u ρ), trR (ν u) (B.σ W u) D) := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases h : B.MatchesAwayFrom u ρ W
    · rw [if_pos ((PB W).2 h), if_pos h]
      have := hlL (Sum.inr W) h
      simp only [b, a, s, Sum.elim_inr] at this ⊢
      rw [this]
      ring
    · rw [if_neg (fun h' => h ((PB W).1 h')), if_neg h, mul_zero, mul_zero]
  have hsep' : (∑ W : A.T, if ∀ w ∈ S.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (s (Sum.inl W) w) (ρ w) then b (Sum.inl W) else 0) +
      (∑ W : B.T, if ∀ w ∈ S.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (s (Sum.inr W) w) (ρ w) then b (Sum.inr W) else 0) = 0 := hsep
  rw [hA2, hB2] at hsep'
  have hcL : (c : ℂ) * L ≠ 0 := mul_ne_zero (by exact_mod_cast c0.ne') L0
  have h0 : (c : ℂ) * L * ((∑ W ∈ Finset.univ.filter (A.MatchesAwayFrom u ρ), trR (ν u) (A.σ W u) D) -
      ε * ∑ W ∈ Finset.univ.filter (B.MatchesAwayFrom u ρ), trR (ν u) (B.σ W u) D) = 0 := by
    linear_combination hsep'
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hcL
  · exact sub_eq_zero.1 h
theorem psum {ι : Type} (s : Finset ι) (M : ι → Multiset ℂ) (m : ℕ) :
    ((∑ i ∈ s, M i).map (· ^ m)).sum = ∑ i ∈ s, ((M i).map (· ^ m)).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
theorem fd_of {V : Rp (FiniteAdelicGL2 F)} (hN : Nice V) (ho : IsOpen (productLevelSubgroup K : Set (FiniteAdelicGL2 F))) :
    FiniteDimensional ℂ (SymplecticTransfer.LB.fx V.π (productLevelSubgroup K)) := by
  obtain ⟨U, hU, hx⟩ := hN.2.1.2 _ ho
  exact Submodule.finiteDimensional_of_le (S₂ := U) fun x h => hx x h
end QuaternionJacquetLanglands.LevelFixedVectors₃
namespace QuaternionJacquetLanglands
open LevelFixedVectors₃ in
theorem key_proof (hI : CharacterIndependenceAtLevel) (hT : TensorFunctionTrace) (hF : FlG) (hS : SatakeTransformFacts) (hTr : SimpleTraceFormula.IwahoriDoubleCosetTrace) (hC : SimpleTraceFormula.WeylConeCharacterIndependence) (hSo : SimpleTraceFormula.AdelicGroupProperties) : KeyProposition := by
  intro F _ _ V₁ V₂ ε mf u v K μ p ρ hN₁ hN₂ hmf hμ h1 huv hL hKu hKv hp hρ hop hId
  have soft := hSo F 2
  have : LG (FiniteAdelicGL2 F) := soft.lgF
  have : IsTwoSidedHaarMeasure mf := soft.uhF mf hmf
  have : ∀ w : Pl F, LG (GLv (Fin 2) w) := soft.hasCompactOpenSubgroupBasis_local
  obtain ⟨ν, hν, hνv⟩ : ∃ ν : ∀ w : Pl F, Measure (GLv (Fin 2) w), (∀ w, (ν w).IsHaarMeasure) ∧ ν v = μ := by
    refine ⟨Function.update (fun w => Measure.haar) v μ, fun w => ?_, Function.update_self _ _ _⟩
    by_cases e : w = v
    · subst e; rw [Function.update_self]; exact hμ
    · rw [Function.update_of_ne e]; infer_instance
  subst hνv
  have : ∀ w, IsTwoSidedHaarMeasure (ν w) := fun w => soft.localHaarTwoSided w _ (hν w)
  have ho := isOpen_productLevelSubgroup hSo hL
  have hf₁ := fd_of hN₁ ho
  have hf₂ := fd_of hN₂ ho
  obtain ⟨A⟩ := fam_ex hF hN₁ hf₁
  obtain ⟨B⟩ := fam_ex hF hN₂ hf₂
  obtain ⟨sA, hA1, hA2⟩ := A.places u ρ
  obtain ⟨sB, hB1, hB2⟩ := B.places u ρ
  obtain ⟨S, hS0⟩ : ∃ S, S = ({u, v} : Finset (Pl F)) ∪ (eventually_cofinite.1 hL.2).toFinset ∪ sA ∪ sB := ⟨_, rfl⟩
  have huS : u ∈ S := by simp [hS0]
  have hvS : v ∈ S := by simp [hS0]
  have hKS : ∀ w ∉ S, K w = SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun w hw => lev_off hL fun h => hw (by
    rw [hS0]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hsA : sA ⊆ S := fun w h => by
    rw [hS0]; exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hsB : sB ⊆ S := fun w h => by rw [hS0]; exact Finset.mem_union_right _ h
  obtain ⟨c, c0, hc⟩ := hT F mf ν S hmf hν
  have hIo : IsOpen (Iw u 2 : Set (GLv (Fin 2) u)) := hKu ▸ (hL.1 u).1
  have hIc : IsCompact (Iw u 2 : Set (GLv (Fin 2) u)) := hKu ▸ K_cpt hL u
  choose MA a1 a2 a3 using fun W : A.T => tr_u u (ν u) hTr (A.σ W u) (A.comp_good W u)
  choose MB b1 b2 b3 using fun W : B.T => tr_u u (ν u) hTr (B.σ W u) (B.comp_good W u)
  have key := pow_cancel hC (∑ W ∈ Finset.univ.filter (A.MatchesAwayFrom u ρ), MA W) (∑ W ∈ Finset.univ.filter (B.MatchesAwayFrom u ρ), MB W)
    (fun x hx => by
      obtain ⟨W, -, h⟩ := Multiset.mem_sum.1 hx
      exact a1 W x h) (fun x hx => by
      obtain ⟨W, -, h⟩ := Multiset.mem_sum.1 hx
      exact b1 W x h) ε (fun m hm => by
      have r := rel hI hS hF hN₁ hN₂ hf₁ hf₂ (hν v) h1 huv hL hKu hKv hp hρ hop hId A B huS hvS hKS
        (fun W w hw => hA1 W w fun h => hw (hsA h)) (fun W w hw => hB1 W w fun h => hw (hsB h))
        (fun W h => hA2 W fun w hw e => h w (hsA hw) e) (fun W h => hB2 W fun w hw e => h w (hsB hw) e) c0 hc hm
      rw [Finset.sum_congr rfl fun W _ => a3 W m hm, Finset.sum_congr rfl fun W _ => b3 W m hm,
        ← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm] at r
      rw [psum, psum]
      exact mul_left_cancel₀ (Dm_ne_zero_of_isOpen_isCompact_Iw u (ν u) hIo hIc m) r)
  refine ⟨_, _, A.cnt hF hN₁ hL hKu hρ, B.cnt hF hN₂ hL hKu hρ, ?_⟩
  rw [Multiset.card_sum, Multiset.card_sum] at key
  simpa only [a2, b2] using key
end QuaternionJacquetLanglands
end
end
