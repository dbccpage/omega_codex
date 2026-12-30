import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.FineSet
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta
variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [NeZero q]

omit [Fact p.Prime] [NeZero q] in
theorem isSt_quot {R : Type} [CommRing R] [st : IsSt p R] {𝔟 : Ideal R} (h : 𝔟 ≠ ⊤) : IsSt p (R ⧸ 𝔟) where
  isLocal := by
    have := Ideal.Quotient.nontrivial_iff.2 h
    have := st.isLocal
    exact IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  artinian := by have := st.artinian; infer_instance
  nil := by simpa using st.nil.map (Ideal.Quotient.mk 𝔟)

theorem admissible_trivial_character {R W : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
    (π : Submodule R (GA K n → W)) (pos : n ≠ 0) (lev : IsLev p S) (nil : IsNilpotent (p : R)) :
    (⟨W, π, ∅, ∅⟩ : Hyp n R X S).Ok 1 :=
  ⟨⟨lev, nil, fun _ => IsLocallyConstant.const 1⟩, pos, ⟨by simp, by simp⟩, .inr rfl⟩

theorem exists_quotient_kernels {R : Type} [CommRing R] [Algebra ℤ_[p] R] [st : IsSt p R] {X : Side p K} (κ : X.KroneckerData R) (𝔟 : Ideal R) :
    ∃ κ' : X.KroneckerData (R ⧸ 𝔟), IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ' :=
  FrameConstruction.exists_isKroneckerKernelImage κ st.nil _

variable (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)

theorem hyp_facts (pos : n ≠ 0) (s : ℕ) : ∃ Bd : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (S : Set (Pl K))
    (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R) (ι : Type) (w : GA K n → (R ⧸ 𝔟)ˣ),
    q ∣ 𝔫.Q → IsLev p S → S.ncard ≤ s → IsBasis S u 0 τ ψ → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 →
    (∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, w (a * b) = w a * w b) → (∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) →
    (∀ a, w (part Sᶜ a) = 1) →
    let 𝔅 : Set (GA K n × Unit × (R ⧸ 𝔟)) := {b | b.1 ∈ 𝔫.fine X S ∧ b.2.2 = w b.1}
    let H : Hyp n (R ⧸ 𝔟) X S := ⟨ι →₀ R ⧸ 𝔟, indSub 𝔅 (.trivial (R ⧸ 𝔟) Unit (ι →₀ R ⧸ 𝔟)), ∅, ∅⟩
    (∀ a : GA K n, (part Sᶜ a, (1 : Unit), (1 : R ⧸ 𝔟)) ∈ 𝔅) ∧
    (∀ b ∈ 𝔅, ∃ g t, (succBlk B).IsTri X (levi (part S b.1, 1)) g t ∧ g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q) ∧
    FrameConstruction.Modp H u 0 τ ψ ∧ ExactAbove H.low.Ch Bd ∧ ∃ b, ExactAbove (H.high 1 {true}).Ch b := by
  obtain ⟨Bd, hBd⟩ := 𝔫.exists_hyp X pos s
  refine ⟨Bd, fun R _ _ _ S u τ ψ 𝔟 ι w hq lev hs ba ne hp mul loc one => ?_⟩
  have := isSt_quot (p := p) ne
  have ch : ((p : ℕ) : R ⧸ 𝔟) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔟)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  obtain ⟨π, hπ, -, hl, hc, hd⟩ := hBd (R ⧸ 𝔟) (ι →₀ R ⧸ 𝔟) S S w 1 ch lev lev le_rfl hs ⟨.const _, fun _ _ => rfl, fun _ _ _ => rfl⟩ mul loc
  obtain rfl := hπ rfl rfl
  obtain ⟨e, he⟩ := ba.pow
  have nil : IsNilpotent ((p : ℕ) : R ⧸ 𝔟) := ⟨1, by simp [ch]⟩
  refine ⟨fun a => ⟨compl_mem_fine X 𝔫 a, by simp [one a]⟩, fun b hb => tri_of_fine X 𝔫 hq hb.1, ⟨admissible_trivial_character _ pos lev nil, ch, ba, (hd q e he).1, (hd q e he).2⟩, hl, hc⟩

end ArtinAllFieldsProofs.StageKoszulMapReduction
