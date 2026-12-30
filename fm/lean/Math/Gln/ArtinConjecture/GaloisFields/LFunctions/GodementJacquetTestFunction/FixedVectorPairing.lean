import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox

def SmoothF : Prop := ∀ (x : LF) (n : ℕ) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ), B ≠ 0 →
  (∀ g a b, B (σ.π g a) (τ.π g b) = B a b) → ∀ J : Subgroup (x.G n), IsOpen (J : Set (x.G n)) →
  ∀ Λ : σ.V →ₗ[ℂ] ℂ, ∃ b : τ.V, ∀ v, (∀ j ∈ J, σ.π j v = v) → B v b = Λ v

theorem irred {x : LF} {n : ℕ} (σ : Irr x n) : SymplecticTransfer.Irred σ.π := by
  have := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (bot_ne_top : (⊥ : Subrepresentation σ.π) ≠ ⊤) (SetLike.ext fun v => by
      rw [Subsingleton.elim v 0]; exact ⟨fun _ => (⊤ : Subrepresentation σ.π).toSubmodule.zero_mem,
        fun _ => (⊥ : Subrepresentation σ.π).toSubmodule.zero_mem⟩)
  · let S : Subrepresentation σ.π := ⟨W, fun g _ hv => hW g _ hv⟩
    rcases eq_bot_or_eq_top S with h | h
    · left; ext v; exact ⟨fun hv => by
        have : v ∈ S := hv
        rw [h] at this; exact this, fun hv => by
        have : v ∈ (⊥ : Subrepresentation σ.π) := hv
        rw [← h] at this; exact this⟩
    · right; ext v; exact ⟨fun _ => trivial, fun _ => by
        have : v ∈ (⊤ : Subrepresentation σ.π) := trivial
        rw [← h] at this; exact this⟩

theorem smoothF : SmoothF := by
  intro x n σ τ B hB hinv J hJ Λ
  obtain ⟨Wd, hfd, hW⟩ := (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v σ.π σ.smooth (irred σ)).2 J hJ
  let S : Submodule ℂ σ.V :=
    { carrier := {v | ∀ j ∈ J, σ.π j v = v}
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun j _ => map_zero _
      smul_mem' := fun c v hv j hj => by simp [hv j hj] }
  have : FiniteDimensional ℂ S :=
    Submodule.finiteDimensional_of_le (show S ≤ Wd from fun v hv => hW v hv)
  have hker : ∀ v : σ.V, (∀ b, B v b = 0) → v = 0 := by
    let K : Submodule ℂ σ.V := LinearMap.ker B
    have hK : ∀ g, ∀ v ∈ K, σ.π g v ∈ K := fun g v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      ext b
      have := hinv g v (τ.π g⁻¹ b)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at this
      rw [this, hv]; rfl
    rcases (irred σ).2 K hK with h | h
    · intro v hv
      have : v ∈ K := LinearMap.mem_ker.2 (LinearMap.ext hv)
      rw [h] at this; exact this
    · exact absurd (LinearMap.ext fun v => by
        have : v ∈ K := h ▸ Submodule.mem_top
        exact LinearMap.mem_ker.1 this) hB
  let T : τ.V →ₗ[ℂ] Module.Dual ℂ S := (LinearMap.domRestrict' S).comp B.flip
  have hT : LinearMap.range T = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    set s := (Module.evalEquiv ℂ S).symm f
    have hs : ∀ b, B s b = 0 := fun b => by
      have h1 : f (T b) = 0 := by
        have : f (T b) ∈ (LinearMap.range T).map f := Submodule.mem_map_of_mem (LinearMap.mem_range_self T b)
        rw [hf] at this; exact this
      rw [← Module.apply_evalEquiv_symm_apply ℂ S (T b) f] at h1
      exact h1
    have : s = 0 := Subtype.ext (hker _ hs)
    apply hf0
    have : f = Module.evalEquiv ℂ S s := by simp [s]
    rw [this, ‹s = 0›, map_zero]
  obtain ⟨b, hb⟩ : Λ.domRestrict S ∈ LinearMap.range T := hT ▸ Submodule.mem_top
  refine ⟨b, fun v hv => ?_⟩
  have := LinearMap.congr_fun hb ⟨v, hv⟩
  exact this

theorem avg {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (J : Subgroup G) (hJ : IsCompact (J : Set G)) (v : V)
    (hv : IsOpen {g | ρ g v = v}) : ∃ (k : ℕ) (r : Fin k → G), 0 < k ∧ (∀ i, r i ∈ J) ∧
      ∀ j ∈ J, ρ j (∑ i, ρ (r i) v) = ∑ i, ρ (r i) v := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  let H : Subgroup J :=
    { carrier := {j | ρ (j : G) v = v}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, map_mul, Module.End.mul_apply] at *; rw [hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  have hH : IsOpen (H : Set J) := hv.preimage continuous_subtype_val
  have : Finite (J ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  let _ : Fintype (J ⧸ H) := Fintype.ofFinite _
  let e := Fintype.equivFin (J ⧸ H)
  refine ⟨Fintype.card (J ⧸ H), fun i => ((e.symm i).out : G), Fintype.card_pos, fun i => (e.symm i).out.2, ?_⟩
  intro j hj
  have hs : ∀ f : (J ⧸ H) → V, ∑ i, f (e.symm i) = ∑ q, f q := fun f => e.symm.sum_comp f
  rw [hs (fun q => ρ (q.out : G) v), map_sum]
  let jj : J := ⟨j, hj⟩
  have key : ∀ q : J ⧸ H, ρ j (ρ (q.out : G) v) = ρ (((jj • q).out : J) : G) v := by
    intro q
    have h1 : ((jj • q).out)⁻¹ * (jj * q.out) ∈ H := by
      rw [← QuotientGroup.eq]
      simp only [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have h2 : ρ ((((jj • q).out)⁻¹ * (jj * q.out) : J) : G) v = v := h1
    rw [← Module.End.mul_apply, ← map_mul]
    calc ρ (j * (q.out : G)) v = ρ (((jj • q).out : J) : G) (ρ ((((jj • q).out)⁻¹ * (jj * q.out) : J) : G) v) := by
          rw [← Module.End.mul_apply, ← map_mul]; congr 2; simp [jj]
      _ = _ := by rw [h2]
  simp_rw [key]
  exact Fintype.sum_equiv (MulAction.toPerm jj) _ _ (fun q => rfl)

theorem smoothF' {x : LF} {n : ℕ} (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (hB : B ≠ 0)
    (hinv : ∀ g a b, B (σ.π g a) (τ.π g b) = B a b) (J : Subgroup (x.G n)) (hJ : IsOpen (J : Set (x.G n)))
    (hc : IsCompact (J : Set (x.G n))) (Λ : σ.V →ₗ[ℂ] ℂ) :
    ∃ b : τ.V, (∀ j ∈ J, τ.π j b = b) ∧ ∀ v, (∀ j ∈ J, σ.π j v = v) → B v b = Λ v := by
  obtain ⟨b0, hb0⟩ := smoothF x n σ τ B hB hinv J hJ Λ
  obtain ⟨k, r, hk, hr, hfix⟩ := avg τ.π J hc b0 (τ.smooth b0)
  refine ⟨(k : ℂ)⁻¹ • ∑ i, τ.π (r i) b0, fun j hj => by rw [map_smul, hfix j hj], fun v hv => ?_⟩
  have e : ∀ i, B v (τ.π (r i) b0) = B v b0 := fun i => by
    have := hinv (r i) (σ.π (r i)⁻¹ v) b0
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      hv _ (J.inv_mem (hr i))] at this
    exact this
  rw [map_smul, map_sum, Finset.sum_congr rfl fun i _ => e i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_mul,
    hb0 v hv]

theorem agree {x : LF} {n : ℕ} (σ : Irr x n) (J : Subgroup (x.G n)) (hc : IsCompact (J : Set (x.G n)))
    (Λ ℓ : σ.V →ₗ[ℂ] ℂ) (hℓ : ∀ j ∈ J, ∀ v, ℓ (σ.π j v) = ℓ v) (hΛ : ∀ v, (∀ j ∈ J, σ.π j v = v) → ℓ v = Λ v)
    (w : σ.V) (hw : ∀ j ∈ J, Λ (σ.π j w) = Λ w) : ℓ w = Λ w := by
  obtain ⟨k, r, hk, hr, hfix⟩ := avg σ.π J hc w (σ.smooth w)
  have h := hΛ _ hfix
  rw [map_sum, map_sum, Finset.sum_congr rfl fun i _ => hℓ _ (hr i) w,
    Finset.sum_congr rfl fun i _ => hw _ (hr i), Finset.sum_const, Finset.sum_const] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact smul_right_injective ℂ (show k ≠ 0 by omega) h

def Unfold : Prop := ∀ (x : LF) (n : ℕ) (σ : Irr x n) (μ : Measure (x.G n)) (D : Ms x), 2 ≤ n → μ.IsHaarMeasure →
  ∀ W ∈ σ.Wh D.ψ, ∃ (J : Subgroup (x.G n)) (φ : Fn x n) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (c : ℂ),
    IsOpen (J : Set (x.G n)) ∧ IsCompact (J : Set (x.G n)) ∧ IsSchwartzVanishingIf false φ ∧
    (∀ g : x.G n, φ g.val ≠ 0 → ∀ j ∈ J, Λ (σ.π (j * g) a) = Λ (σ.π g a)) ∧
    Far (fun s => c * godementJacquetZeta₂ μ φ (fun g => Λ (σ.π g a)) s) (RankinSelbergIntegralLowerRank D 0 W fun _ : x.G 1 => 1)

theorem jpssInGodementJacquetSpan_of_unfold (hU : Unfold) : ArtinGalois.Z.JPSSInGodementJacquetSpan := by
  unfold ArtinGalois.Z.JPSSInGodementJacquetSpan ArtinGalois.Z.AllL
  intro L x n σ τ B μ Φ _ _ hμ hB hinv _ h2 D W hW
  obtain ⟨J, φ, Λ, a, c, hJ, hc, hφ, hL, r, hr⟩ := hU x n σ μ D h2 hμ W hW
  obtain ⟨b, hbJ, hb⟩ := smoothF' σ τ B hB hinv J hJ hc Λ
  refine ⟨c • godementJacquetZeta₂ μ φ (fun g => B (σ.π g a) b), ?_, r, fun s hs => ?_⟩
  · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_, ⟨a, b, φ, hφ, rfl⟩, rfl⟩)
  · rw [← hr s hs]
    show c * godementJacquetZeta₂ μ φ (fun g => B (σ.π g a) b) s = c * godementJacquetZeta₂ μ φ (fun g => Λ (σ.π g a)) s
    congr 1
    unfold godementJacquetZeta₂
    congr 1
    funext g
    by_cases h0 : φ g.val = 0
    · simp [h0]
    · congr 2
      refine agree σ J hc Λ (B.flip b) (fun j hj v => ?_) (fun v hv => hb v hv) _ (fun j hj => ?_)
      · show B (σ.π j v) b = B v b
        conv_lhs => rw [← hbJ j hj]
        exact hinv j v b
      · rw [← Module.End.mul_apply, ← map_mul]; exact hL g h0 j hj

end ArtinGaloisProofs.GodementJacquetBox
