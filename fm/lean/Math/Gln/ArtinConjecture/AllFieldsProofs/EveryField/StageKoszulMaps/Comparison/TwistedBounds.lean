import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.Assembly
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedBound
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.TwistedModule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFieldsProofs.FineGroupModule ArtinAllFieldsProofs.StepFrameModP
variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [NeZero q] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)

omit [Fact p.Prime] [NeZero q] in
theorem isClassFn_map {R R₂ : Type} [CommRing R] [CommRing R₂] {S : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} (cl : IsClassFn S χ) (f : R →+* R₂) :
    IsClassFn S ((Units.map (f : R →* R₂)).comp χ) :=
  ⟨by rw [MonoidHom.coe_comp]; exact cl.smooth.comp _, fun x u => by simp [cl.princ x u], fun x u h => by simp [cl.unram x u h]⟩

theorem comparisonHyp_modp_and_exactAbove_twisted (pos : n ≠ 0) (s : ℕ) : ∃ Bd : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (S : Set (Pl K))
    (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K)
    (𝔟 : Ideal R), IsChar p S δ → IsClassFn S χ → S.ncard ≤ s → IsBasis S u 0 τ ψ → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 → ∀ ι : Type,
    (∀ a : GA K n, (part Sᶜ a, (1 : Unit), (1 : R ⧸ 𝔟)) ∈ bB X 𝔫 S δ 𝔟 χ) ∧
    (∀ b ∈ bB X 𝔫 S δ 𝔟 χ, ∃ g t, (⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩ : Blk (n + 1) M K).IsTri X (levi (part S b.1, 1)) g t ∧
      g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q) ∧
    FrameConstruction.Modp (hB X 𝔫 S δ 𝔟 χ ι) u 0 τ ψ ∧ ExactAbove (hB X 𝔫 S δ 𝔟 χ ι).low.Ch Bd ∧ ∃ b, ExactAbove ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true}).Ch b := by
  obtain ⟨Bd, hBd⟩ := exists_bound_low_tw X 𝔫 s
  refine ⟨Bd, fun R _ _ _ S δ χ u τ ψ 𝔟 hδ cl hs ba ne hp ι => ?_⟩
  haveI := isSt_quot (p := p) ne
  have ch : ((p : ℕ) : R ⧸ 𝔟) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔟)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  have cl₂ := isClassFn_map cl (Ideal.Quotient.mk 𝔟)
  have sm : ∀ i, IsLocallyConstant ((Fin.init δ) i ∘ part S) := fun i => hδ.smooth i.castSucc
  have e := twisted_module_eq_piZero X 𝔫 𝔟 (Fin.init δ) χ cl.smooth hδ.nil sm (F := ι →₀ R ⧸ 𝔟)
  have low := hBd (R ⧸ 𝔟) (ι →₀ R ⧸ 𝔟) S S (wB X 𝔫 S (Fin.init δ) 𝔟) ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp χ)
    ch hδ.lev hδ.lev le_rfl hs cl₂
  obtain ⟨b, control⟩ := exists_bound_high_tw X 𝔫 pos (R ⧸ 𝔟) (ι →₀ R ⧸ 𝔟) S S (wB X 𝔫 S (Fin.init δ) 𝔟)
    ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp χ) ch hδ.lev hδ.lev le_rfl cl₂
  have df := deforms_tw X 𝔫 (R ⧸ 𝔟) (ι →₀ R ⧸ 𝔟) ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp χ) cl₂ hδ.lev hδ.lev le_rfl
    (wB_mul_of_mem_fine X 𝔫 (Fin.init δ) 𝔟) (exists_nhds_wB_eq_one X 𝔫 (Fin.init δ) 𝔟 hδ.nil sm) q
  have df' := deforms_ext_tw X 𝔫 (R ⧸ 𝔟) (ι →₀ R ⧸ 𝔟) ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp χ) cl₂ hδ.lev hδ.lev le_rfl
    (wB_mul_of_mem_fine X 𝔫 (Fin.init δ) 𝔟) (exists_nhds_wB_eq_one X 𝔫 (Fin.init δ) 𝔟 hδ.nil sm) q
  rw [e] at low control df df'
  have nil : IsNilpotent ((p : ℕ) : R ⧸ 𝔟) := ⟨1, by simp [ch]⟩
  refine ⟨fun a => ⟨compl_mem_fine X 𝔫 a, ?_⟩, fun b hb => tri_of_fine X 𝔫 (q_dvd X 𝔫 ba) hb.1,
    ⟨admissible_trivial_character _ pos hδ.lev nil, ch, ba, df, df'⟩, low, b, control⟩
  rw [twistedWeight_part_compl X 𝔫 (Fin.init δ) 𝔟 χ a]
  rfl


theorem bridge_from (pos : n ≠ 0) (s : ℕ)
    (hP : ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (S : Set (Pl K))
      (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R),
      IsChar p S δ → S.ncard ≤ s → IsBasis S u 0 τ ψ → IsClassFn S χ →
      (∃ e, δ (.last n) ^ p ^ e = 1 ∧ χ ^ p ^ e = 1) → δ (.last n) (part S (princ (u 0))) = 1 → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 → (∀ a, (δ (.last n) (part S a) : R) - χ (part S a) ∈ 𝔟) →
      ∃ φ : ∀ V, Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E,
        (∀ V, IsKos (deg K * n : ℕ) (fun a : Fin r => (δ (.last n) (part S (princ (u a.succ))) : R) - 1) (φ V)) ∧
        (∀ V V' (f : V ⟶ V') J i j y, φ V' J i j ((((highChainRestrictionKernel X S B δ).map f).f i).hom y) = (((lowChainFunctor X S B (Fin.init δ)).map f).f j).hom (φ V J i j y)) ∧
        ∀ V, 𝔫.IsBasic S V → ∀ ι κ' E, Pieces X 𝔫 κ S δ χ τ 𝔟 ι V (φ V) κ' E) :
    ∃ Bd : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (S : Set (Pl K))
    (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R),
    IsChar p S δ → S.ncard ≤ s → IsBasis S u 0 τ ψ → IsClassFn S χ →
    (∃ e, δ (.last n) ^ p ^ e = 1 ∧ χ ^ p ^ e = 1) → δ (.last n) (part S (princ (u 0))) = 1 → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 → (∀ a, (δ (.last n) (part S a) : R) - χ (part S a) ∈ 𝔟) →
    ∃ φ : ∀ V, Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E,
      (∀ V, IsKos (deg K * n : ℕ) (fun a : Fin r => (δ (.last n) (part S (princ (u a.succ))) : R) - 1) (φ V)) ∧
      (∀ V V' (f : V ⟶ V') J i j y, φ V' J i j ((((highChainRestrictionKernel X S B δ).map f).f i).hom y) = (((lowChainFunctor X S B (Fin.init δ)).map f).f j).hom (φ V J i j y)) ∧
      ∀ V, 𝔫.IsBasic S V → Nonempty (Br X R κ S δ χ u τ ψ 𝔟 Bd V (φ V)) := by
  obtain ⟨Bd, hf⟩ := comparisonHyp_modp_and_exactAbove_twisted (r := r) (q := q) X 𝔫 pos s
  refine ⟨Bd, fun R _ _ _ κ S δ χ u τ ψ 𝔟 hδ hs ba cl hpow h0 ne hp hχ => ?_⟩
  obtain ⟨φ, kos, nat, pc⟩ := hP R κ S δ χ u τ ψ 𝔟 hδ hs ba cl hpow h0 ne hp hχ
  exact ⟨φ, kos, nat, fun V hV => nonempty_koszulComparisonData X 𝔫 κ pos hδ cl (fun ι => hf R S δ χ u τ ψ 𝔟 hδ cl hs ba ne hp ι) hV (φ V) (pc V hV)⟩


theorem bridge_fromE (pos : n ≠ 0) (s : ℕ)
    (hP : ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (S : Set (Pl K))
      (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R),
      IsChar p S δ → S.ncard ≤ s → IsBasis S u 0 τ ψ → IsClassFn S χ →
      (∃ e, δ (.last n) ^ p ^ e = 1 ∧ χ ^ p ^ e = 1) → δ (.last n) (part S (princ (u 0))) = 1 → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 → (∀ a, (δ (.last n) (part S a) : R) - χ (part S a) ∈ 𝔟) →
      ∃ φ : ∀ V, Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E,
        (∀ V, IsKos (deg K * n : ℕ) (fun a : Fin r => (δ (.last n) (part S (princ (u a.succ))) : R) - 1) (φ V)) ∧
        (∀ V V' (f : V ⟶ V') J i j y, φ V' J i j ((((highChainRestrictionKernel X S B δ).map f).f i).hom y) = (((lowChainFunctor X S B (Fin.init δ)).map f).f j).hom (φ V J i j y)) ∧
        ∀ V, 𝔫.IsBasic S V → ∀ ι (κ' : X.KroneckerData (R ⧸ 𝔟)), IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ' → Nonempty (V ≅ 𝔫.basic R S (ι →₀ R)) →
          PiecesE X 𝔫 κ S δ χ τ 𝔟 ι V (φ V) κ') :
    ∃ Bd : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (S : Set (Pl K))
    (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R),
    IsChar p S δ → S.ncard ≤ s → IsBasis S u 0 τ ψ → IsClassFn S χ →
    (∃ e, δ (.last n) ^ p ^ e = 1 ∧ χ ^ p ^ e = 1) → δ (.last n) (part S (princ (u 0))) = 1 → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 → (∀ a, (δ (.last n) (part S a) : R) - χ (part S a) ∈ 𝔟) →
    ∃ φ : ∀ V, Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E,
      (∀ V, IsKos (deg K * n : ℕ) (fun a : Fin r => (δ (.last n) (part S (princ (u a.succ))) : R) - 1) (φ V)) ∧
      (∀ V V' (f : V ⟶ V') J i j y, φ V' J i j ((((highChainRestrictionKernel X S B δ).map f).f i).hom y) = (((lowChainFunctor X S B (Fin.init δ)).map f).f j).hom (φ V J i j y)) ∧
      ∀ V, 𝔫.IsBasic S V → Nonempty (Br X R κ S δ χ u τ ψ 𝔟 Bd V (φ V)) := by
  obtain ⟨Bd, hf⟩ := comparisonHyp_modp_and_exactAbove_twisted (r := r) (q := q) X 𝔫 pos s
  refine ⟨Bd, fun R _ _ _ κ S δ χ u τ ψ 𝔟 hδ hs ba cl hpow h0 ne hp hχ => ?_⟩
  obtain ⟨φ, kos, nat, pc⟩ := hP R κ S δ χ u τ ψ 𝔟 hδ hs ba cl hpow h0 ne hp hχ
  exact ⟨φ, kos, nat, fun V hV => of_piecesE X 𝔫 κ pos hδ (fun ι => hf R S δ χ u τ ψ 𝔟 hδ cl hs ba ne hp ι) hV (φ V) (pc V hV)⟩

end ArtinAllFieldsProofs.StageKoszulMapReduction
