import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Units.NormKernel
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {a b : S.H} {w : Place p}

theorem full_mono (hS : S.Full) (h : S.DeepLE T) : T.Full :=
  UnitsAndCharacters.full_mono hS h

theorem eq_zero_of_van (hS : S.HasSplitArtinAndInjectiveUnits) {η : F.G → ZMod p} (hη : η ∈ S.homs (ZMod p)) (h : ∀ w ∈ S, Van η w) : η = 0 :=
  UnitsAndCharacters.art_surjective_iff_homs_eq_zero.1 (UnitsAndCharacters.surjective_art_of_hypU hS) η hη h

theorem hypU_of_full (hS : S.Full) : S.HasSplitArtinAndInjectiveUnits :=
  UnitsAndCharacters.hypU hS

theorem exists_root (hS : S.Full) : ∃ s ∈ S.U, orderOf s = F.q ∧ (∀ a ∈ S.U, IsOfFinOrder a → a ∈ Subgroup.zpowers s) ∧ S.kummerClass s = F.σ ∧
    (∀ v : S.primes, ¬ v.1.place.IsDeep F.G → orderOf (S.proj v s) = F.q) ∧
    ∀ v : S.primes, F.IsWitness v.1.place → CommGroup.torsion v.1.H = Subgroup.zpowers (S.proj v s) :=
  UnitsAndCharacters.exists_root hS

open Classical in
theorem finrank_homs (hS : S.Full) :
    Module.finrank ℤ_[p] (S.homs ℤ_[p]) = F.d + {v ∈ S.primes | v.place.IsDeep F.G}.card + 1 :=
  UnitsAndCharacters.finrank_homs hS

theorem le_finrank_homs (hS : S.Full) : 2 * F.d + 2 ≤ Module.finrank ℤ_[p] (S.homs ℤ_[p]) ∧ 2 ≤ F.d :=
  ⟨by have := UnitsAndCharacters.d_lt_card hS; rw [UnitsAndCharacters.finrank_homs hS]; omega, UnitsAndCharacters.two_le_d F⟩

theorem exists_hom {V : Set (Place p)} (hV : IsStable F.G V) (hd : ∀ w ∈ V, w ∈ S ∧ w.IsDeep F.G)
    (h1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ V, Van η w) → ∃ c : ZMod p, η = c • F.σ) (f : S.H →* Multiplicative ℤ_[p]) :
    ∃ η ∈ S.homs ℤ_[p], ∀ w ∈ S, w ∉ V → ∀ g : F.G, ↑g ∈ w.D → η g = (f (S.loc w g)).toAdd :=
  UnitsAndCharacters.exists_hom hV hd h1 f

theorem exists_lift (hS : S.Full) {ψ : F.G → ZMod p} (hψ : ψ ∈ S.homs (ZMod p))
    (h : ∀ w ∈ S, ¬ w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D → IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → ψ g = 0) :
    ∃ η ∈ S.homs ℤ_[p], bar η = ψ :=
  UnitsAndCharacters.exists_lift hS hψ h

theorem exists_pair_hom {q q' : Marked p} (hq : IsNew S q) (hq' : IsNew (S.add q.w) q') {h : F.G} (hh : h ∈ ⁅F.ε.ker, F.ε.ker⁆)
    (hφ : (q.φ * h)⁻¹ * q'.φ ∈ ramKer F.G S.set) :
    ∃ η ∈ ((S.add q.w).add q'.w).homs ℤ_[p], (∀ w ∈ S, Van η w) ∧ (∀ g : F.G, ↑g = q.τ → η g = 1) ∧ ∀ g : F.G, ↑g = q'.τ → η g = -1 :=
  UnitsAndCharacters.exists_pair_hom hq hq' hh hφ

theorem isKummer_kummerClass_of_hypU (hS : S.HasSplitArtinAndInjectiveUnits) (ha : a ∈ S.U) : S.IsKummer a (S.kummerClass a) :=
  UnitsAndCharacters.isKummer_kummerClass (UnitsAndCharacters.surjective_art_of_hypU hS) ha
theorem kummerClass_eq_of_isKummer_of_hypU (hS : S.HasSplitArtinAndInjectiveUnits) (ha : a ∈ S.U) {η : F.G → ZMod p} (h : S.IsKummer a η) : S.kummerClass a = η :=
  UnitsAndCharacters.kummerClass_eq_of_isKummer (UnitsAndCharacters.surjective_art_of_hypU hS) h
theorem kummerClass_mul_of_hypU (hS : S.HasSplitArtinAndInjectiveUnits) (ha : a ∈ S.U) (hb : b ∈ S.U) : S.kummerClass (a * b) = S.kummerClass a + S.kummerClass b :=
  UnitsAndCharacters.kummerClass_mul (UnitsAndCharacters.surjective_art_of_hypU hS) ha hb
theorem kummerClass_surjective_of_hypU (hS : S.HasSplitArtinAndInjectiveUnits) {η : F.G → ZMod p} (hη : η ∈ S.homs (ZMod p)) : ∃ a ∈ S.U, S.kummerClass a = η :=
  UnitsAndCharacters.kummerClass_surjective (UnitsAndCharacters.surjective_art_of_hypU hS) hη
theorem kummerClass_eq_zero_iff_of_hypU (hS : S.HasSplitArtinAndInjectiveUnits) (ha : a ∈ S.U) : S.kummerClass a = 0 ↔ ∃ b ∈ S.U, b ^ p = a :=
  UnitsAndCharacters.kummerClass_eq_zero_iff (UnitsAndCharacters.surjective_art_of_hypU hS) ha

variable (E) in
theorem exists_sign_reciprocity_cup_kummerClass : ∃ c : (ZMod p)ˣ, ∀ (F : Fld E) (S : F.Lev), S.HasSplitArtinAndInjectiveUnits → ∀ a ∈ S.U, ∀ (χ : S.H →* Multiplicative (ZMod p)) (v : S.primes)
    (w : Place p), F.prime w = v → (χ (S.part {v} a)).toAdd = c * cup w (fun g : F.G => (χ (S.loc w g)).toAdd) (S.kummerClass a) :=
  ⟨-1, fun _ _ hS _ ha χ v w e => (UnitsAndCharacters.character_part_eq_neg_cup_kummerClass (UnitsAndCharacters.surjective_art_of_hypU hS) ha χ v w e).trans (neg_one_mul _).symm⟩

theorem van_kummerClass_iff_of_hypU (hS : S.HasSplitArtinAndInjectiveUnits) (ha : a ∈ S.U) (v : S.primes) : Van (S.kummerClass a) v.1.place ↔ ∃ x, x ^ p = S.proj v a :=
  UnitsAndCharacters.van_kummerClass_iff_exists_pow_eq (UnitsAndCharacters.surjective_art_of_hypU hS) ha v

theorem exists_unit_level (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) (ha : a ∈ S.U) :
    ∃ b ∈ T.U, T.mapH S le_rfl b = a ∧ T.kummerClass b = S.kummerClass a ∧
      ∀ v : T.primes, v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} b = T.loc v.1.place τ :=
  UnitsAndCharacters.exists_unit_level (UnitsAndCharacters.surjective_art_of_hypU hS) (UnitsAndCharacters.surjective_art_of_hypU hT) h ha

theorem exists_unit_norm (h : F' ≤ F) (hS' : (S.above h).HasSplitArtinAndInjectiveUnits) {n : ℕ} {ψ : F.G → ZMod (p ^ n)} (hψ : ψ ∈ S.homs _)
    (hk : ∀ g : F.G, ↑g ∈ F'.G ↔ ψ g = 0) {x : (S.above h).H} (hx : (S.above h).mapH S h x ∈ S.U) :
    ∃ a ∈ (S.above h).U, (S.above h).mapH S h a = (S.above h).mapH S h x :=
  UnitsAndCharacters.exists_unit_norm h (UnitsAndCharacters.surjective_art_of_hypU hS') hψ hk hx

end ArtinAllFields.BaseChange₃
