import Gln.ArtinConjecture.AllFields.EveryField.Companions.OneRelationVolume
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.CramerRegularPairs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.EmbeddingIndex
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.RegularPairs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.CorestrictionRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Characters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

def taut (χ : F.G →* Rˣ) (g : u.K.fixingSubgroup) : Iwasawa (𝕆 R) 𝒯.G :=
  atU (RingHom.id _) (locTw 𝒯.π (cpt (.ofChar χ) u) g () ())

def tw [IsLocalHom (baseCoefficientHom j)] {δ : 𝒯.G →* (𝕆 R)ˣ} (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) :
    𝒯.E.𝔸 (CompletedUnramifiedIntegers p u.K) →+* 𝒯.E.𝔸 (𝕆 R) := (𝒯.E.twist δ hh).comp (𝒯.E.spec (baseCoefficientHom j))

theorem far_det_row {χ : F.G →* Rˣ} {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g)))
    [IsLocalHom (baseCoefficientHom j)] (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) :
    ∃ (d : (Option (Emb p u.K) → u.K.fixingSubgroup) → Iwasawa (𝕆 R) 𝒯.G) (r : Unit ⊕ Option (Emb p u.K) → Iwasawa (𝕆 R) 𝒯.G)
      (w : u.K.fixingSubgroup → Unit ⊕ Option (Emb p u.K) → Iwasawa (𝕆 R) 𝒯.G) (e : Iwasawa (𝕆 R) 𝒯.G), IsUnit e ∧
      (∀ g, d g = (Matrix.fromRows (.of fun _ : Unit => r) (.of fun i => w (g i))).det) ∧
      (∀ n, ∃ (g : Option (Emb p u.K) → u.K.fixingSubgroup) (a : Iwasawa (𝕆 R) 𝒯.G), r n = a * d g) ∧
      (∃ Y, r ⬝ᵥ Y = 0 ∧ ∀ g, w g ⬝ᵥ Y = taut (𝒯 := 𝒯) χ g - 1) ∧
      (∀ z : contCocycles (Iwasawa R 𝒯.G) (locTw 𝒯.π (cpt (.ofChar χ) u)).lin ∅, ∃ Y, r ⬝ᵥ Y = 0 ∧
        ∀ g, w g ⬝ᵥ Y = atU (RingHom.id _) ((z : _ → _ → Iwasawa R 𝒯.G) g ())) ∧
      (∀ g, ∃ a, r ⬝ᵥ a = taut (𝒯 := 𝒯) χ g - algebraMap (𝕆 R) _ (padicIntHom p (𝕆 R) ↑(fixingCyclotomicCharacter g))) ∧
      ∀ g, ArtinSoluble.C.Gal.app (algebraMap _ (Edge.𝔸 (𝕆 R) 𝒯.E) ∘ d)
          (Option.elim' (.single g 1) fun σ => (H.c σ).mapRange (tw (j := j) hh) (map_zero _)) = algebraMap _ _ (e * (taut (𝒯 := 𝒯) χ g - 1)) :=
  have : IsCNL (CompletedUnramifiedIntegers p u.K) := {}
  ArtinAllFields.EF.Companions₂.OneRelationVolume.det_row hδ (baseCoefficientHom j) hh H

theorem exists_ne_one_ℓ : ∃ x : 𝒯.G, x ≠ 1 ∧ 𝒯.E.ℓ x = 1 := by
  refine ⟨𝒯.π (art u.K (Blk.BlockBundleRank.P u.K)), fun h => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := ArtinSoluble.L.Purity₂.WreathDefect.exists_gal (K := u.K) (fun z => ((Blk.BlockBundleRank.ord z : ℤ) : ℤ_[p])) fun a b => by simp [Blk.BlockBundleRank.ord_mul]
    have h1 := (hφ (Blk.BlockBundleRank.P u.K)).symm.trans ((onUnits_apply _ _).trans (𝒯.ker _ h φ))
    simp [Blk.BlockBundleRank.ord_P, Module.finrank_pos.ne'] at h1
  · have hc : fixingCyclotomicCharacter (art u.K (Blk.BlockBundleRank.P u.K)) = 1 := Units.ext <| Subtype.ext <| by
      refine (cyclotomicCharacter_artinMap _).trans ?_
      rw [Blk.BlockBundleRank.P_val, ← map_natCast (algebraMap ℚ_[p] u.K), Algebra.norm_algebraMap]
      simp [zpow_neg, (Fact.out : p.Prime).ne_zero]
    apply Multiplicative.toAdd.injective
    simpa [𝒯.d_π, hc] using (𝒯.ℓ_eq (𝒯.π (art u.K (Blk.BlockBundleRank.P u.K)))).symm

theorem exists_directions : ∃ g : Fin 2 → 𝒯.G, IsFreeFamily p g ∧ 𝒯.E.ℓ (g 0) ≠ 1 := by
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) 𝒯.G
  let b := fun i => e.symm (Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p])))
  obtain ⟨i, hi⟩ : ∃ i, 𝒯.E.ℓ (b i) ≠ 1 := by
    by_contra! h
    have h' := DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := 𝒯.E.ℓ.comp (e.symm : _ →ₜ* 𝒯.G)) (f' := 1) h) (e 𝒯.E.γ)
    simp [𝒯.E.ℓ_γ] at h'
  obtain ⟨k, hk⟩ : ∃ k, k ≠ i := by
    by_contra! h
    obtain ⟨x, hx, hl⟩ := exists_ne_one_ℓ (𝒯 := 𝒯)
    have hd1 : ∀ g, 𝒯.d g = 1 ↔ 𝒯.E.ℓ g = 1 := fun g => by
      rw [← Multiplicative.toAdd.injective.eq_iff, ← Multiplicative.toAdd.injective.eq_iff, ← 𝒯.ℓ_eq]; simp
    let q : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
      ⟨MonoidHom.mk' (fun y => .ofAdd (y.toAdd i * (𝒯.d (b i)).toAdd)) fun y z => Multiplicative.toAdd.injective (by simp [add_mul]),
        IsFiniteZpModule.continuous (p := p) _⟩
    let dc : 𝒯.G →ₜ* Multiplicative ℤ_[p] := ⟨𝒯.d, IsFiniteZpModule.continuous (p := p) _⟩
    have hq : dc.comp (e.symm : _ →ₜ* 𝒯.G) = q := IsFiniteZpModule.pi_ext fun l => by
      obtain rfl := h l
      refine Multiplicative.toAdd.injective ?_
      show (𝒯.d (b l)).toAdd = (Pi.single l (1 : ℤ_[p]) : Fin n → ℤ_[p]) l * (𝒯.d (b l)).toAdd
      simp
    have h0 : (e x).toAdd i * (𝒯.d (b i)).toAdd = 0 := by
      have h3 : (𝒯.d (e.symm (e x))).toAdd = (e x).toAdd i * (𝒯.d (b i)).toAdd := congrArg Multiplicative.toAdd (DFunLike.congr_fun hq (e x))
      rw [← h3, e.symm_apply_apply, (hd1 x).2 hl, toAdd_one]
    refine hx (e.injective (Multiplicative.toAdd.injective (funext fun l => ?_)))
    obtain rfl := h l
    rcases mul_eq_zero.1 h0 with h0 | h0
    · simpa using h0
    · exact absurd ((hd1 _).1 (Multiplicative.toAdd.injective h0)) hi
  refine ⟨![b i, b k], IsFreeFamily.of_hom ⟨MonoidHom.mk' (fun x => .ofAdd ![(e x).toAdd i, (e x).toAdd k]) ?_, ?_⟩ ?_, by simpa [b] using hi⟩
  · intro x y; simp only [map_mul]; refine Multiplicative.toAdd.injective ?_; ext l; fin_cases l <;> rfl
  · exact IsFiniteZpModule.continuous (p := p) _
  · intro l; refine Multiplicative.toAdd.injective ?_; ext m
    show (![(e (![b i, b k] l)).toAdd i, (e (![b i, b k] l)).toAdd k] : Fin 2 → ℤ_[p]) m = (Pi.single l 1 : Fin 2 → ℤ_[p]) m
    fin_cases l <;> fin_cases m <;> simp [b, hk, hk.symm]

theorem far_det_pair {χ : F.G →* Rˣ} {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) :
    ∃ g₁ g₂ : u.K.fixingSubgroup, RegPair (taut (𝒯 := 𝒯) χ g₁ - 1) (taut (𝒯 := 𝒯) χ g₂ - 1) ∧
      IsUnit (algebraMap _ (Edge.𝔸 (𝕆 R) 𝒯.E) (taut (𝒯 := 𝒯) χ g₁ - 1)) ∧
      RegPair (taut (𝒯 := 𝒯) χ g₁ - algebraMap (𝕆 R) _ (padicIntHom p (𝕆 R) ↑(fixingCyclotomicCharacter g₁))) (taut (𝒯 := 𝒯) χ g₂ - algebraMap (𝕆 R) _ (padicIntHom p (𝕆 R) ↑(fixingCyclotomicCharacter g₂))) ∧
      IsUnit (algebraMap _ (Edge.𝔸 (𝕆 R) 𝒯.E) (taut (𝒯 := 𝒯) χ g₁ - algebraMap (𝕆 R) _ (padicIntHom p (𝕆 R) ↑(fixingCyclotomicCharacter g₁)))) := by
  obtain ⟨g, hg, hl⟩ := exists_directions (𝒯 := 𝒯)
  choose s hs using fun i => 𝒯.onto (g i)
  let m := maximalIdeal (𝕆 R)
  have hp1 : IsUnit ((p - 1 : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, PadicInt.coe_natCast]
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_self_sub_right (Fact.out : p.Prime).one_le).2 (Nat.coprime_one_right _))
  let mulu : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] :=
    ⟨MonoidHom.mk' (fun a => .ofAdd ((hp1.unit⁻¹ : ℤ_[p]ˣ).1 * a.toAdd)) fun a b => Multiplicative.toAdd.injective (by simp [mul_add]), IsFiniteZpModule.continuous (p := p) _⟩
  have hf : IsFreeFamily p fun i => g i ^ (p - 1) := fun i => by
    obtain ⟨π', h1, h0⟩ := hg i
    refine ⟨mulu.comp π', ?_, fun l hl => ?_⟩
    · refine Multiplicative.toAdd.injective ?_
      show (hp1.unit⁻¹ : ℤ_[p]ˣ).1 * (π' (g i ^ (p - 1))).toAdd = 1
      simp [h1]
    · refine Multiplicative.toAdd.injective ?_
      show (hp1.unit⁻¹ : ℤ_[p]ˣ).1 * (π' (g l ^ (p - 1))).toAdd = 0
      simp [h0 l hl]
  have hc : ∀ g, padicIntHom p (𝕆 R) ↑(fixingCyclotomicCharacter (g ^ (p - 1) : u.K.fixingSubgroup)) - 1 ∈ m := fun g => by
    have : (↑(fixingCyclotomicCharacter (g ^ (p - 1))) : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, map_pow, Units.val_pow_eq_pow_val, map_pow, sub_eq_zero]
      exact ZMod.pow_card_sub_one_eq_one ((Units.isUnit (fixingCyclotomicCharacter g)).map PadicInt.toZMod).ne_zero
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    have := congrArg (padicIntHom p (𝕆 R)) ha
    rw [map_sub, map_one, map_mul, map_natCast] at this
    rw [this]; exact Ideal.mul_mem_right _ _ (PComplete.mem_maximalIdeal p _)
  have hcu : ∀ i, IsUnit (padicIntHom p (𝕆 R) ↑(fixingCyclotomicCharacter (s i ^ (p - 1)))) := fun i => (Units.isUnit _).map _
  have hT : ∀ g : u.K.fixingSubgroup, taut (𝒯 := 𝒯) χ g = algebraMap (𝕆 R) _ (δ (𝒯.π g) : 𝕆 R) * Iwasawa.of (𝕆 R) (𝒯.π g) := fun g => by
    rw [hδ]; simp [taut, locTw, MatRep.twist_apply, cpt, MatRep.pull, MatRep.ofChar]; exact mul_comm _ _
  have hπ : ∀ i, 𝒯.π (s i ^ (p - 1)) = g i ^ (p - 1) := fun i => by simp [hs]
  have hl' : 𝒯.E.ℓ (g 0 ^ (p - 1)) ≠ 1 := by
    have hne : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    rw [map_pow, Ne, ← Multiplicative.toAdd.injective.eq_iff, toAdd_pow, toAdd_one, nsmul_eq_mul, mul_eq_zero, not_or]
    exact ⟨Nat.cast_ne_zero.2 hne, fun h => hl (Multiplicative.toAdd.injective h)⟩
  have hU : ∀ a b : 𝕆 R, a - 1 ∈ m → b - 1 ∈ m →
      IsUnit (algebraMap _ (Edge.𝔸 (𝕆 R) 𝒯.E) (algebraMap (𝕆 R) _ a * Iwasawa.of (𝕆 R) (g 0 ^ (p - 1)) - algebraMap (𝕆 R) _ b)) := fun a b ha hb => by
    refine Edge.isUnit_of_sub_mem (E := 𝒯.E) (d := g 0 ^ (p - 1)) (𝒯.top ▸ Subgroup.mem_top _) hl' ?_
    have e : algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) a * Iwasawa.of (𝕆 R) (g 0 ^ (p - 1)) - algebraMap (𝕆 R) _ b - (Iwasawa.of (𝕆 R) (g 0 ^ (p - 1)) - 1) =
        algebraMap (𝕆 R) _ (a - 1) * Iwasawa.of (𝕆 R) (g 0 ^ (p - 1)) - algebraMap (𝕆 R) _ (b - 1) := by simp only [map_sub, map_one]; ring
    rw [e]
    exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))) (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hb))
  have hP : ∀ a b : Fin 2 → 𝕆 R, (∀ i, a i - 1 ∈ m) → (∀ i, b i - 1 ∈ m) →
      RegPair (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) (a 0) * Iwasawa.of (𝕆 R) (g 0 ^ (p - 1)) - algebraMap (𝕆 R) _ (b 0))
        (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) (a 1) * Iwasawa.of (𝕆 R) (g 1 ^ (p - 1)) - algebraMap (𝕆 R) _ (b 1)) := fun a b ha hb => by
    have hu : ∀ i, IsUnit (b i) := fun i => by
      by_contra h
      exact (maximalIdeal.isMaximal (𝕆 R)).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem ((mem_maximalIdeal _).2 h) (hb i)))
    have key := regPair_free hf (fun i => ((hu i).unit⁻¹ : (𝕆 R)ˣ).1 * a i) (fun i => by
        have : ((hu i).unit⁻¹ : (𝕆 R)ˣ).1 * a i - 1 = ((hu i).unit⁻¹ : (𝕆 R)ˣ).1 * ((a i - 1) - (b i - 1)) := by
          rw [mul_sub, mul_sub, mul_sub, IsUnit.val_inv_mul]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ (sub_mem (ha i) (hb i)))
      (Units.map (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)).toMonoidHom (hu 0).unit) (Units.map (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)).toMonoidHom (hu 1).unit)
    simpa [mul_sub, ← mul_assoc, ← map_mul] using key
  refine ⟨s 0 ^ (p - 1), s 1 ^ (p - 1), ?_, ?_, ?_, ?_⟩
  · rw [hT, hT, hπ, hπ]; simpa using hP (fun i => δ (g i ^ (p - 1))) 1 (fun i => hh _) (fun i => by simp)
  · rw [hT, hπ]; simpa using hU (δ (g 0 ^ (p - 1))) 1 (hh _) (by simp)
  · rw [hT, hT, hπ, hπ]; exact hP (fun i => δ (g i ^ (p - 1))) (fun i => padicIntHom p (𝕆 R) ↑(fixingCyclotomicCharacter (s i ^ (p - 1)))) (fun i => hh _) fun i => hc _
  · rw [hT, hπ]; exact hU _ _ (hh _) (hc _)

theorem far_det_cramer {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    (lh : IsLocalHom (baseCoefficientHom j)) (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (es : Half u × Unit ≃ cmType u.K !t)
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G))
    (cyc : ∀ i v, (fs i).val (fun g => ((locTw 𝒯.π (cpt (.ofChar χ) u)) g).map (atU (RingHom.id _)) *ᵥ v - v) = 0)
    (z : Fin (2 * hu u) → contCocycles (Iwasawa R 𝒯.G) (locTw 𝒯.π (cpt (.ofChar χ) u)).lin ∅) :
    ∃ x e : Iwasawa (𝕆 R) 𝒯.G, IsUnit e ∧
      (Matrix.of fun l k => ∑ g ∈ (H.c (hsIdx t es l)).support,
          𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (hsIdx t es l) g)) *
            algebraMap (Iwasawa (𝕆 R) 𝒯.G) (Edge.𝔸 (𝕆 R) 𝒯.E) (atU (RingHom.id _) ((z k : _ → _ → Iwasawa R 𝒯.G) g ()))).det =
        algebraMap (Iwasawa (𝕆 R) 𝒯.G) (Edge.𝔸 (𝕆 R) 𝒯.E) (e * x) ∧
      ∃ β, (Matrix.of fun i k => (fs i).on (atU (RingHom.id _)) (locTw 𝒯.π (cpt (.ofChar χ) u)) (z k)).det = x * β := by
  have := lh
  obtain ⟨d, r, w, e, he, hd, hr, ⟨Y₀, hY₀, hw₀⟩, hz, hspan, happ⟩ := far_det_row (j := j) hδ hh H
  obtain ⟨g₁, g₂, pT, uT, pM, uM⟩ := far_det_pair (𝒯 := 𝒯) hδ hh
  obtain ⟨a₁, ha₁⟩ := hspan g₁
  obtain ⟨a₂, ha₂⟩ := hspan g₂
  choose Y hY hw using hz
  let eI := Equiv.ofBijective _ (hsIdx_bij (u := u) (t := t) es)
  let YY : Option (Emb p u.K) → Unit ⊕ Option (Emb p u.K) → Iwasawa (𝕆 R) 𝒯.G := fun o => o.elim Y₀ fun σ => Y (z (eI.symm σ))
  let f : Emb p u.K → u.K.fixingSubgroup →₀ Iwasawa (𝕆 R) 𝒯.G := fun σ => (fs (eI.symm σ)).mapDomain Prod.fst
  have hfv : ∀ σ (y : u.K.fixingSubgroup → Iwasawa (𝕆 R) 𝒯.G), ArtinSoluble.C.Gal.val (f σ) y = (fs (eI.symm σ)).val fun g _ => y g := fun σ y => by
    simp only [f, ArtinSoluble.C.Gal.val, Form.val]; exact Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_mul _ _ _
  let c := fun σ => (H.c σ).mapRange (tw (j := j) hh) (map_zero _)
  have hc0 : ∀ σ, ArtinSoluble.C.Gal.val (c σ) (fun g => algebraMap _ (Edge.𝔸 (𝕆 R) 𝒯.E) (w g ⬝ᵥ YY none)) = 0 := fun σ => by
    refine Finset.sum_eq_zero fun g hg => ?_
    have hg' := H.comm σ g (Finsupp.support_mapRange hg)
    have h1 : 𝒯.π g = 1 := Abelianization.commutator_subset_ker 𝒯.π.toMonoidHom hg'
    have h2 : χ (B.loc F.K u.emb g) = 1 := Abelianization.commutator_subset_ker (χ.comp (B.loc F.K u.emb).toMonoidHom) hg'
    simp [YY, hw₀, taut, locTw, MatRep.twist_apply, cpt, MatRep.pull, MatRep.ofChar, h1, h2]
  obtain ⟨x, β, hP, hF⟩ := cramer_core hd hr YY (fun b => by rcases b with _ | σ; exacts [hY₀, hY _]) f
    (fun σ => by
      rw [hfv, ← cyc (eI.symm σ) fun _ => 1]; congr 1; funext g i
      show w g ⬝ᵥ Y₀ = _
      rw [hw₀]; simp [taut, Matrix.mulVec, dotProduct])
    (algebraMap _ (Edge.𝔸 (𝕆 R) 𝒯.E)) c hc0 (e := e) (fun g => by rw [show w g ⬝ᵥ YY none = taut (𝒯 := 𝒯) χ g - 1 from hw₀ g]; exact happ g)
    (g₁ := g₁) (g₂ := g₂) (by simp only [YY, Option.elim, hw₀]; exact pT) (by simp only [YY, Option.elim, hw₀]; exact uT)
    (a₁ := a₁) (a₂ := a₂) (by rw [ha₁, ha₂]; exact pM) (by rw [ha₁]; exact uM)
  refine ⟨x, e, he, ?_, β, ?_⟩
  · rw [← hP, ← Matrix.det_submatrix_equiv_self eI]
    congr 1; ext l k
    simp only [Matrix.submatrix_apply, Matrix.of_apply, YY, Option.elim, hw, Equiv.symm_apply_apply, c, ArtinSoluble.C.Gal.val]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    rfl
  · rw [← hF, ← Matrix.det_submatrix_equiv_self eI]
    congr 1; ext l k
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hfv, YY, Option.elim, hw, Equiv.symm_apply_apply, Form.on]
    rfl


end ArtinAllFieldsProofs.RankOneLaplace
