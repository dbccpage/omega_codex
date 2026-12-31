import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Parabolic.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Degree.Devissage
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.CellAnnihilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.Dilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.RationalRadical
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

namespace UnipotentRadicalQuotient
open Function ArtinAllFields.Cx.FlagStrata ArtinAllFields.Cx.Lc ArtinAllFields.Ch.DifferentialGrading ArtinAllFields.Ch.Sys

section top
variable {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} [Group P]

theorem mem_down {Z : Set G} (h : ∀ a ∈ Z, ∀ b ∈ H, a * b ∈ Z) (a : G) :
    (↑a : G ⧸ H) ∈ (QuotientGroup.mk '' Z : Set (G ⧸ H)) ↔ a ∈ Z :=
  ⟨fun ⟨b, m, e⟩ => by simpa using h b m _ (QuotientGroup.eq.1 e), fun m => ⟨a, m, rfl⟩⟩

theorem closed_down {Z : Set G} (c : IsClosed Z) (h : ∀ a ∈ Z, ∀ b ∈ H, a * b ∈ Z) :
    IsClosed (QuotientGroup.mk '' Z : Set (G ⧸ H)) :=
  (QuotientGroup.isQuotientMap_mk _).isClosed_preimage.1 ((congrArg IsClosed (Set.ext (mem_down h))).mpr c)

theorem stab_range (ν : P →* G) (a : G) (k : P) : IsLeftStableCosetSet (Set.range fun x => (↑(a * ν x) : G ⧸ H)) (a * ν k * a⁻¹) := fun b =>
  ⟨fun ⟨x, e⟩ => ⟨k * x, QuotientGroup.eq.2 (by simpa [mul_assoc] using QuotientGroup.eq.1 e)⟩,
    fun ⟨x, e⟩ => ⟨k⁻¹ * x, QuotientGroup.eq.2 (by simpa [mul_assoc] using QuotientGroup.eq.1 e)⟩⟩

end top

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem kills_of_equiv {R Γ Γ' I I' A A' : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    {Φ : Sys R Γ I A} {Ψ : Sys R Γ' I' A'} (E : Φ.Ch ≃ₗ[R] Ψ.Ch) (hE : IsHom 0 E) {T : Φ.Ch →ₗ[R] Φ.Ch} {T' : Ψ.Ch →ₗ[R] Ψ.Ch}
    (sq : E ∘ₗ T = T' ∘ₗ E.toLinearMap) {c : R} (h : ∀ x, d x = 0 → ∃ y, d y = T' x - c • x) : KillsBy Φ T c 1 := fun x hx => by
  obtain ⟨y, e⟩ := h (E x) (by rw [hE.comm, hx, map_zero])
  refine ⟨E.symm y, E.injective ?_⟩
  rw [← hE.comm, E.apply_symm_apply, e, pow_one, LinearMap.sub_apply, map_sub, show E (T x) = T' (E x) from congr($sq x)]
  simp

theorem act_conj {F : CoordSubspace K N} {𝔣 : Set (CoordSubspace K N)} (z : par F) (hz : z.1 ∈ fixAll F) (γ : rad F) (i : VxI F 𝔣) :
    (⟨z.1, hz⟩ : fixAll F) • γ • i = (haveI := rad_normal F; MulAut.conjNormal z γ) • (⟨z.1, hz⟩ : fixAll F) • i :=
  Subtype.ext (show z.1 • γ.1.1 • i.1 = (z.1 * γ.1.1 * z.1⁻¹) • z.1 • i.1 by simp [mul_smul])

set_option maxHeartbeats 1000000 in
theorem radical_pow_factorial_annihilates (X : Side p K) (B : Blk N M K) (fin : B.V.Finite) (le : B.V ⊆ wild p K) {m n₀ : ℕ} (hm : m ≠ 0)
    {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ)
    {W₀ : Type} [AddCommGroup W₀] [Module R W₀] (hp : ∀ w : W₀, p • w = 0)
    {A₁ A : Set (Pos K)} {I₀ : Pos K} {k : ℕ} (hd : UnipotentRadicalHypotheses X B S A₁ A I₀ k) {u : Kˣ} (hu : IsSUnit (S \ B.V) (princ u))
    (hζ : ∀ (T : Fin N → Set (Pl K)), ∀ κ ∈ lvl B.V 1,
      ∃ h : (blockLeviEmbedding B fin κ)⁻¹ * X.nat (diag fun i => part (T i) (princ u ^ n₀)) * blockLeviEmbedding B fin κ ∈ stabAt X B fin S (lvl B.V m),
        ∃ t : R, (((chiAt X B fin S R δ (lvl B.V m) ⟨_, h⟩)⁻¹ : Rˣ) : R) =
        (∏ i, (δ i (part {v | (v ∈ S ∧ v ∈ T i) ∧ ¬ B.Has v i} (princ u)) : R)) ^ n₀ + p * t)
    {z : par (EndAndLeviPositions.stp N K k)} (hz : z.1 ∈ fixAll (EndAndLeviPositions.stp N K k))
    (iz : IsBlockScalarElement k (u ^ (n₀ * (p ^ nodupWordCount (Module.finrank ℚ (Matrix (Fin N) (Fin N) K))).factorial)) z.1)
    {𝔣 : Set (CoordSubspace K N)} {Z₀ : Set (GA K N)} (ad : Adm X S B A₁ k 𝔣 Z₀) {𝒮 : Submodule R (GA K N → W₀)}
    (h𝒮 : ∀ f, f ∈ 𝒮 ↔ Ind.IsInd (chiAt X B fin S R δ (lvl B.V m)) f)
    (x : (csW (VxI (EndAndLeviPositions.stp N K k) 𝔣)
          (vanishingSectionsValued R (QuotientGroup.mk '' Z₀ : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m)))
            (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k)) 𝒮)
          (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype))).Ch) (hx : d x = 0) :
    ∃ y, d y = (csW (VxI (EndAndLeviPositions.stp N K k) 𝔣)
          (vanishingSectionsValued R (QuotientGroup.mk '' Z₀ : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m)))
            (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k)) 𝒮)
          (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype))).map
        (csW (VxI (EndAndLeviPositions.stp N K k) 𝔣)
          (vanishingSectionsValued R (QuotientGroup.mk '' Z₀ : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m)))
            (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k)) 𝒮)
          (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype)))
        ((⟨z.1, hz⟩ : fixAll (EndAndLeviPositions.stp N K k)) • ·) (fun f b => f ((X.emb z.1)⁻¹ * b)) x -
      (chi S δ B I₀ u ^ (n₀ * (p ^ nodupWordCount (Module.finrank ℚ (Matrix (Fin N) (Fin N) K))).factorial)) • x := by
  have leS : B.V ⊆ S := le.trans hδ.lev.wild
  have := isClosed_stabAt X B fin S (isCompactOpenSubgroupAt_lvl (M := M) B.V hm)
  have := rad_normal (EndAndLeviPositions.stp N K k)
  have := sigmaCompact (K := K) (N := N)
  have rA {A} (sA : X.IsSupp S A) (jA : B.Inv X A) : ∀ a ∈ allowSet X A (EndAndLeviPositions.stp N K k),
      ∀ b ∈ stabAt X B fin S (lvl B.V m), a * b ∈ allowSet X A (EndAndLeviPositions.stp N K k) :=
    fun a ha b hb => StratumShapiroLemma.allows_stab fin sA jA hb.1 ha
  have r₀ : ∀ a ∈ Z₀, ∀ b ∈ stabAt X B fin S (lvl B.V m), a * b ∈ Z₀ := fun a ha b hb => ad.right a ha b hb.1
  have cA {A} (sA : X.IsSupp S A) (jA : B.Inv X A) := closed_down (X.isClosed_allows hδ.lev.finite sA (EndAndLeviPositions.stp N K k)) (rA sA jA)
  have F : FrameW (chiAt X B fin S R δ (lvl B.V m)) (fun n => cong n.factorial K N)
      (QuotientGroup.mk '' Z₀) (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k)) 𝒮 :=
    ⟨BorelIwasawa.tower, lc_chiAt X B fin S hδ _, h𝒮, closed_down ad.cl r₀, cA hd.supp hd.inv⟩
  have t₀ {γ : GeneralLinearOver K N} (h : γ ∈ fixAll (EndAndLeviPositions.stp N K k)) :
      IsLeftStableCosetSet (QuotientGroup.mk '' Z₀ : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m))) (X.emb γ) := fun a => by
    rw [mem_down r₀, mem_down r₀]
    exact ⟨fun m => by simpa using ad.left γ⁻¹ (inv_mem h) _ m, ad.left γ h a⟩
  have t {γ : GeneralLinearOver K N} (h : γ ∈ fixAll (EndAndLeviPositions.stp N K k)) :
      IsLeftStableCosetSet (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k) : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m))) (X.emb γ) := fun a => by
    rw [mem_down (rA hd.supp hd.inv), mem_down (rA hd.supp hd.inv)]
    have := StratumShapiroLemma.allows_move (X := X) A γ (EndAndLeviPositions.stp N K k) ((X.emb γ)⁻¹ * a)
    rw [h _ (.inl le_rfl), mul_inv_cancel_left] at this
    exact this.symm
  have free (γ : rad (EndAndLeviPositions.stp N K k)) (i : VxI (EndAndLeviPositions.stp N K k) 𝔣) (h : γ • i = i) : γ = 1 :=
    Subtype.ext (Subtype.ext ((X.valid_sys (S := S) (U := cong p K N) (π := (⊤ : Submodule R (GA K N → W₀))) (A := A)).free
      γ.1.1 i.1 (congrArg Subtype.val h)))
  have str : (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k) \ QuotientGroup.mk '' allowSet X A₁ (EndAndLeviPositions.stp N K k) :
      Set (GA K N ⧸ stabAt X B fin S (lvl B.V m))) = stratumCosets X A₁ A k _ := by
    refine Set.ext (QuotientGroup.forall_mk.2 fun a => ?_)
    rw [Set.mem_diff, mem_down (rA hd.supp hd.inv), mem_down (rA hd.supp₁ hd.inv₁), stratumCosets, mem_down]
    · rfl
    · exact fun a ha b hb => ⟨rA hd.supp hd.inv a ha.1 b hb, fun n => ha.2 (by simpa using rA hd.supp₁ hd.inv₁ _ n _ (inv_mem hb))⟩
  have sub : (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k) \ QuotientGroup.mk '' Z₀ :
      Set (GA K N ⧸ stabAt X B fin S (lvl B.V m))) ⊆ stratumCosets X A₁ A k _ :=
    str ▸ Set.diff_subset_diff_right (Set.image_mono ad.le)
  have hq (z : par (EndAndLeviPositions.stp N K k)) (γ : rad (EndAndLeviPositions.stp N K k)) :
      (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype)) (MulAut.conjNormal z γ) =
      X.emb z.1 * (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype)) γ * (X.emb z.1)⁻¹ := by
    simp
  have s₀ : Stable (QuotientGroup.mk '' Z₀ : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m)))
      (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype)) :=
    fun γ => t₀ (StrataDevissage.rad_fixAll γ)
  have s : Stable (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k) : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m)))
      (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype)) :=
    fun γ => t (StrataDevissage.rad_fixAll γ)
  by_cases ne : (stratumCosets X A₁ A k (stabAt X B fin S (lvl B.V m))).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at ne
    exact kills_cut F free s₀ s (A := (∅ : Set Unit)) (fun _ => ∅) (by simpa [ne] using sub) (by simp) (by simp) (by simp)
      (t₀ hz) (t hz) (by simp) (act_conj z hz) (hq z) _ (by simp) x hx
  obtain ⟨T, hT⟩ : ∃ T : Fin N → Set (Pl K), ∀ v i, v ∈ T i ↔ if v ∈ S then i.1 ∈ I₀ v else i.1 < k :=
    ⟨fun i => {v | if v ∈ S then i.1 ∈ I₀ v else i.1 < k}, fun _ _ => .rfl⟩
  obtain ⟨e, he, hF⟩ := FlagStrata.exists_proj (EndAndLeviPositions.stp N K k)
  obtain ⟨b, adb, cov, op, disj⟩ := orbits X B fin hδ le hd.supp₁ hd.supp hd.inv₁ hd.inv hd.sub hd.key hd.mem hd.kpos hd.klt
    hd.shape hT he hF m hm ne
  obtain ⟨κ, conj, dense, hlev⟩ := exists_kappa p he hF (prj_sq T) adb
  have : SigmaCompactSpace (parab (prj_sq T)) := (isClosed_parab _).sigmaCompactSpace
  replace conj (g : GA K M) (γ : par (EndAndLeviPositions.stp N K k)) :
      X.emb γ.1 = X.nat b * blockLeviEmbedding B fin g * nuK X B fin T g (κ γ) * (X.nat b * blockLeviEmbedding B fin g)⁻¹ :=
    (congrArg X.nat (conj γ)).trans (by simp [nuK, mul_assoc])
  have tO (g : GA K M) (γ : par (EndAndLeviPositions.stp N K k)) (h : γ.1 ∈ fixAll (EndAndLeviPositions.stp N K k)) :
      IsLeftStableCosetSet (orb X B fin T b g (stabAt X B fin S (lvl B.V m)) ∩
        (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k) \ QuotientGroup.mk '' Z₀)) (X.emb γ.1) := fun a =>
    and_congr (by rw [conj g γ]; exact stab_range _ _ _ a) ((t h a).and (t₀ h a).not)
  have op' : ∀ g ∈ lvl (M := M) B.V 1, ∃ V, IsOpen V ∧ orb X B fin T b g (stabAt X B fin S (lvl B.V m)) ∩
      (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k) \ QuotientGroup.mk '' Z₀) =
      V ∩ (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k) \ QuotientGroup.mk '' Z₀) := fun g hg => by
    obtain ⟨V, o, e⟩ := op g hg
    exact ⟨V, o, by rw [e, Set.inter_assoc, Set.inter_eq_right.2 sub]⟩
  refine kills_cut F free s₀ s (A := {g : GA K M | g ∈ lvl (M := M) B.V 1}) (fun g => orb X B fin T b g (stabAt X B fin S (lvl B.V m)) ∩
      (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k) \ QuotientGroup.mk '' Z₀)) (fun o ho => ?_) op'
    (fun g _ γ => tO g γ.1 (StrataDevissage.rad_fixAll γ))
    (fun g hg g' hg' => (disj g hg g' hg').imp (congrArg (· ∩ _)) (Disjoint.mono Set.inter_subset_left Set.inter_subset_left))
    (t₀ hz) (t hz) (fun g _ => tO g z hz) (act_conj z hz) (hq z) _ (fun g hg c cy => ?_) x hx
  · obtain ⟨g, hg, h⟩ := Set.mem_iUnion₂.1 (cov.le (sub ho))
    exact Set.mem_iUnion₂.2 ⟨g, hg, h, ho⟩
  clear x hx
  obtain ⟨z₁, i₁⟩ := exists_z (N := N) k (u ^ n₀)
  have h₁ := blockScalarElement_mem_fixAll i₁
  have ez : z.1 = z₁.1 ^ (p ^ nodupWordCount (Module.finrank ℚ (Matrix (Fin N) (Fin N) K))).factorial := blockScalarElement_pow i₁ (by rwa [← pow_mul])
  have F' := frame_piece F (op' g hg)
  have p₀ (γ : par (EndAndLeviPositions.stp N K k)) (h : γ.1 ∈ fixAll (EndAndLeviPositions.stp N K k)) := stab_piece (t₀ h) (t h) (tO g γ h)
  have lz := hlev _ z₁ (blockScalarElement_mulVec k _ _ i₁).1 (blockScalarElement_mulVec k _ _ i₁).2
  have lz' : (lev (prj_sq T) (κ z₁)).1.1 = (princ u ^ n₀).1 • prj T + 1 - prj T := by rw [← map_pow]; exact lz
  have eζ : nuK X B fin T g (lev (prj_sq T) (κ z₁)) =
      (blockLeviEmbedding B fin g)⁻¹ * X.nat (diag fun i => part (T i) (princ u ^ n₀)) * blockLeviEmbedding B fin g := by
    rw [show (diag fun i => part (T i) (princ u ^ n₀)) = (lev _ (κ z₁)).1 from Units.ext (.trans (Matrix.ext fun i j => by
      by_cases e : i = j <;> simp [-Units.val_pow_eq_pow_val, -map_pow, val_diag, prj, e, val_part']; ring) lz'.symm)]
    simp [nuK]
  have un : IsSUnit (S \ B.V) (princ u ^ n₀) := fun v n => by
    have := hu v n
    rw [ArtinSoluble.Z.K.Ad.val_eq] at this ⊢
    rw [Units.val_pow_eq_pow_val, map_pow, map_pow, this, one_pow]
  obtain ⟨ea, adic, -⟩ := exists_adic (p := p) (blockCoordinatePlaces X S B T) (cell' X S B T) (fun _ => .rfl) rfl X.totallyComplex
  have := adic.group; have := adic.t2; have := adic.compact; have := adic.countable
  have lc : IsLocallyClosed (orb X B fin T b g (stabAt X B fin S (lvl B.V m))) := by
    obtain ⟨V, o, e⟩ := op g hg
    rw [e, ← str]
    exact o.isLocallyClosed.inter ((cA hd.supp hd.inv).isLocallyClosed.inter (cA hd.supp₁ hd.inv₁).isOpen_compl.isLocallyClosed)
  letI := radComm (EndAndLeviPositions.stp N K k)
  replace hζ := hζ T g hg
  rw [← eζ] at hζ
  obtain ⟨mζ, r, hr⟩ := hζ
  have ht (x) (h : lev (prj_sq T) x = 1) : toCell' X S B T (lev (prj_sq T) (κ z₁) * x * (lev (prj_sq T) (κ z₁))⁻¹) =
      dil X B S T (princ u ^ n₀) (toCell' X S B T x) := by
    obtain ⟨m, rfl⟩ := exists_unipotent_of_levi_eq_one _ h; rw [conj_unipotent _ lz', toCell_smul', dil_apply]
  have cj (γ : rad (EndAndLeviPositions.stp N K k)) : X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype) γ =
      X.nat b * blockLeviEmbedding B fin g * nuK X B fin T g (κ.comp (rad (EndAndLeviPositions.stp N K k)).subtype γ) * (X.nat b * blockLeviEmbedding B fin g)⁻¹ := by
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]; exact conj g γ.1
  have k₁ := kills_cell (p := p) (κ := κ.comp (rad (EndAndLeviPositions.stp N K k)).subtype) (a := X.nat b * blockLeviEmbedding B fin g)
    (ι := X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype))
    (isPar' X B fin hδ le hδ.lev T m hm g hg) F' free rad_torsionFree rad_rk (by exact fun γ => p₀ γ.1 (StrataDevissage.rad_fixAll γ)) s
    cj lc (by exact fun o ho => by_contra fun n => ho.2 (.inr ⟨ho.1, fun h => n h.1⟩)) dense hp (conj g z₁) rfl
  have k₂ := k₁ (lev_comm _ lz') (dil X B S T (princ u ^ n₀)) (map_dil X B S T un) ht mζ
  have k₃ := k₂ (MulAction.toPerm (⟨z₁.1, h₁⟩ : fixAll (EndAndLeviPositions.stp N K k))) (MulAut.conjNormal z₁) (act_conj z₁ h₁) (fun γ => by simp)
  obtain ⟨y, hy⟩ := k₃ (p₀ z₁ h₁) (t h₁) c cy
  clear k₁ k₂ k₃
  refine ⟨y, hy.trans (congrArg₂ (· - ·) ?_ ?_)⟩
  · refine LinearMap.congr_fun (map_pow_eq (isMap_tr F' (p₀ z₁ h₁) (t h₁) (act_conj z₁ h₁) (hq z₁))
      (isMap_tr F' (p₀ z hz) (t hz) (act_conj z hz) (hq z)) _ ?_ ?_).symm c
    · rw [smul_iterate]
      exact congrArg (fun (γ : fixAll (EndAndLeviPositions.stp N K k)) (i : VxI (EndAndLeviPositions.stp N K k) 𝔣) => γ • i) (Subtype.ext (by rw [Subgroup.coe_pow]; exact ez))
    · rw [ez, map_pow]
      generalize (p ^ nodupWordCount (Module.finrank ℚ (Matrix (Fin N) (Fin N) K))).factorial = j
      induction j with
      | zero => simp; rfl
      | succ j ih => rw [iterate_succ', ← ih]; funext f b; simp [pow_succ', mul_assoc]
  · have e₂ (i : Fin N) : {v | (v ∈ S ∧ v ∈ T i) ∧ ¬ B.Has v i} = {v ∈ S | i.1 ∈ I₀ v ∧ ¬ B.Has v i} :=
      Set.ext fun v => by by_cases h : v ∈ S <;> simp [hT, h]
    simp only [e₂] at hr
    rw [Units.val_pow_eq_pow_val, hr, pow_mul]
    obtain ⟨w, hw⟩ := (Dvd.intro r rfl : (p : R) ∣ p * r).trans (by
      simpa using sub_dvd_pow_sub_pow (chi S δ B I₀ u ^ n₀ + p * r) (chi S δ B I₀ u ^ n₀)
        (p ^ nodupWordCount (Module.finrank ℚ (Matrix (Fin N) (Fin N) K))).factorial)
    exact smul_congr (p := p) (fun f => funext fun a => hp _) (t := w) (eq_add_of_sub_eq' hw) c

end UnipotentRadicalQuotient

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem unip_triv (X : Side p K) (B : Blk N M K) (le : B.V ⊆ wild p K) {m : ℕ} (hm : m ≠ 0) :
    ∃ n > 0, ∃ e : ℕ, ∀ (R : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] (S : Set (Pl K))
      (δ : Fin N → (Af K)ˣ →* Rˣ), IsChar p S δ →
      ∀ (W₀ : Type) [AddCommGroup W₀] [Module R W₀], (∀ w : W₀, p • w = 0) →
      ∀ (A₁ A : Set (Pos K)) (I₀ : Pos K) (k : ℕ), UnipotentRadicalHypotheses X B S A₁ A I₀ k →
      ∀ u : Kˣ, IsSUnit (S \ B.V) (princ u) → ∀ z : par (EndAndLeviPositions.stp N K k), IsBlockScalarElement k (u ^ n) (z : GeneralLinearOver K N) →
        UnipotentOnCycles X B S δ A₁ A I₀ k u n e z ((compactInductionFunctor R B.V (lvl B.V m)).obj (Rep.trivial R (lvl B.V m) W₀)) := by
  obtain ⟨n₀, h₀, hζ⟩ := UnipotentRadicalQuotient.zeta X B hm
  refine ⟨n₀ * (p ^ nodupWordCount (Module.finrank ℚ (Matrix (Fin N) (Fin N) K))).factorial, Nat.mul_pos h₀ (Nat.factorial_pos _),
    2 ^ (N + 1) * 1, fun R _ _ _ S δ hδ W₀ _ _ hp A₁ A I₀ k hd u hu z iz => ?_⟩
  have leS : B.V ⊆ S := le.trans hδ.lev.wild
  have fin : B.V.Finite := hδ.lev.finite.subset leS
  have hz := UnipotentRadicalQuotient.blockScalarElement_mem_fixAll iz
  refine dev X B le hδ (isSmoothRep_ind _ _) hd.supp₁ hd.supp hd.inv₁ hd.inv hd.sub hd.key hd.mem hd.kpos hd.klt hd.shape z hz _ 1
    fun 𝔣 Z₀ ad => ?_
  obtain ⟨E, hE, sq⟩ := leaf X B fin hδ le hd.supp₁ hd.supp hd.inv₁ hd.inv hd.sub hd.key hd.kpos hd.klt m hm W₀ ad
  refine UnipotentRadicalQuotient.kills_of_equiv E hE (sq z hz) (UnipotentRadicalQuotient.radical_pow_factorial_annihilates X B fin le hm hδ hp hd hu
    (fun T => hζ fin R S δ leS hδ.lev T _ hu) hz iz ad fun f => ?_)
  exact Set.ext_iff.1 (ev_one X B fin hδ le (isCompactOpenSubgroupAt_lvl B.V hm) W₀).image_eq f

end ArtinAllFieldsProofs.StrataBlockAnnihilation
