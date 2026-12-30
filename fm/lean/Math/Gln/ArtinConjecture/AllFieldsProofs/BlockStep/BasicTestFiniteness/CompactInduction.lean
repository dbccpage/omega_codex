import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.TrivialModule
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.ParabolicStage
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BasicTestFiniteness
open ArtinAllFields ArtinAllFields.EF
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx

section iso
variable {p n M : ℕ} {K : Type} [Field K] [NumberField K] (S : Set (Pl K)) {B : Blk n M K} (𝔫 : NeatLevel p B)
  (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F]

abbrev blockCompactIndTrivial : Rep.{0} R (GA K M) := (compactInductionFunctor R B.V 𝔫.𝕂).obj (.trivial R 𝔫.𝕂 F)

variable {R F} in
theorem mem_blockCompactIndTrivial {f : GA K M → F} :
    f ∈ indSub {b : GA K M × 𝔫.𝕂 × R | part B.V b.1 = b.2.1 ∧ b.2.2 = 1} (Rep.trivial R 𝔫.𝕂 F) ↔
      (∀ g k, part B.V k ∈ 𝔫.𝕂 → f (g * k) = f g) ∧ (∀ᶠ x in nhds 1, ∀ g, f (x * g) = f g) ∧
        ∃ C, IsCompact C ∧ ∀ g, (∀ k, part B.V k ∈ 𝔫.𝕂 → g * k ∉ C) → f g = 0 := by
  refine and_congr ⟨fun h g k hk => ?_, fun h b hb g => ?_⟩ (and_congr Iff.rfl (exists_congr fun C => and_congr Iff.rfl
    (forall_congr' fun g => imp_congr ⟨fun h k hk => h (k, ⟨part B.V k, hk⟩, 1) ⟨rfl, rfl⟩, fun h b hb => h b.1 (hb.1 ▸ b.2.1.2)⟩ Iff.rfl)))
  · simpa using h (k, ⟨part B.V k, hk⟩, 1) ⟨rfl, rfl⟩ g
  · rw [hb.2, one_smul]
    simpa using h g b.1 (hb.1 ▸ b.2.1.2)

variable {R F} in
theorem mem_triv {f : GroupTimesTorus n M K → F} :
    f ∈ indSub {b : GroupTimesTorus n M K × Unit × R | (cut S B b.1).1 ∈ 𝔫.𝕂 ∧ b.2.2 = 1} (Rep.trivial R Unit F) ↔
      (∀ g k, part B.V k.1 ∈ 𝔫.𝕂 → f (g * k) = f g) ∧ (∀ᶠ x in nhds 1, ∀ g, f (x * g) = f g) ∧
        ∃ C, IsCompact C ∧ ∀ g, (∀ k, part B.V k.1 ∈ 𝔫.𝕂 → g * k ∉ C) → f g = 0 := by
  refine and_congr ⟨fun h g k hk => ?_, fun h b hb g => ?_⟩ (and_congr Iff.rfl (exists_congr fun C => and_congr Iff.rfl
    (forall_congr' fun g => imp_congr ⟨fun h k hk => h (k, (), 1) ⟨hk, rfl⟩, fun h b hb => h b.1 hb.1⟩ Iff.rfl)))
  · simpa using h (k, (), 1) ⟨hk, rfl⟩ g
  · rw [hb.2, one_smul]
    simpa using h g b.1 hb.1
end iso

section iso2
variable {p n M : ℕ} {K : Type} [Field K] [NumberField K] (S : Set (Pl K)) {B : Blk n M K} (𝔫 : NeatLevel p B)
  (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F]

def trivLin : (triv S 𝔫 R F).V ≃ₗ[R] (blockCompactIndTrivial 𝔫 R F).V where
  toFun f := ⟨fun g => f.1 (g, 1), by
    obtain ⟨a, c, C, k, e⟩ := (mem_triv S 𝔫).1 f.2
    refine (mem_blockCompactIndTrivial 𝔫).2 ⟨fun g k' hk => ?_, ?_, Prod.fst '' C, k.image continuous_fst, fun g hg => e (g, 1) fun k' hk' m => hg k'.1 hk' ⟨_, m, rfl⟩⟩
    · simpa using a (g, 1) (k', 1) hk
    · have t : Filter.Tendsto (fun x : GA K M => ((x, 1) : GroupTimesTorus n M K)) (nhds 1) (nhds 1) :=
        (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
      exact (t.eventually c).mono fun x h g => by simpa using h (g, 1)⟩
  invFun f := ⟨fun a => f.1 a.1, by
    obtain ⟨a, c, C, k, e⟩ := (mem_blockCompactIndTrivial 𝔫).1 f.2
    refine (mem_triv S 𝔫).2 ⟨fun g k' hk => a g.1 k'.1 hk, ((continuous_fst.tendsto' _ _ rfl).eventually c).mono fun x h g => h g.1,
      C ×ˢ {1}, k.prod isCompact_singleton, fun g hg => e g.1 fun k' hk' m => hg (k', g.2⁻¹) hk' ?_⟩
    exact Set.mk_mem_prod m (by simp)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun a => by
    obtain ⟨h, -⟩ := (mem_triv S 𝔫).1 f.2
    have e : a * (1, a.2⁻¹) = (a.1, 1) := Prod.ext (mul_one _) (mul_inv_cancel _)
    simpa [e] using h a (1, a.2⁻¹) (by simp))
  right_inv _ := rfl

def trivIso : triv S 𝔫 R F ≅ (infl n).obj (blockCompactIndTrivial 𝔫 R F) :=
  Rep.mkIso (Representation.Equiv.mk (trivLin S 𝔫 R F) fun g => LinearMap.ext fun f => Subtype.ext (funext fun h => by
    obtain ⟨a, -⟩ := (mem_triv S 𝔫).1 f.2
    have e : g⁻¹ * (h, 1) * (1, g.2) = (g.1⁻¹ * h, 1) := Prod.ext (by simp) (by simp)
    have := a (g⁻¹ * (h, 1)) (1, g.2) (by simp)
    rw [e] at this
    simpa [trivLin] using this.symm))
end iso2

section chains
variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (S : Set (Pl K)) (B : Blk n M K)
  {R : Type} [CommRing R] [Algebra ℤ_[p] R] (δ : Fin n → (Af K)ˣ →* Rˣ)

omit [Fact p.Prime] in
theorem indSub_infl {𝔅 : Set (GA K n × GroupTimesTorus n M K × R)} {𝔅' : Set (GA K n × GA K M × R)} (h : 𝔅' = (fun b => (b.1, b.2.1.1, b.2.2)) '' 𝔅)
    (V : Rep.{0} R (GA K M)) : indSub 𝔅 ((infl n).obj V) = indSub 𝔅' V := by
  subst h
  ext f
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [Set.forall_mem_image]
  rfl

theorem parRel_eq_image : parRel X S δ B = (fun b => (b.1, b.2.1.1, b.2.2)) '' torRel X S δ B id := by
  ext b
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨t, ht, -⟩ := id h
    exact ⟨(b.1, (b.2.1, t), b.2.2), ⟨h, t, ht, rfl⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact hc.1

def lowInfl (V : Rep.{0} R (GA K M)) : (lowChainFunctor X S B δ).obj ((infl n).obj V) ≅ (chains X S (parRel X S δ B) ∅).obj V :=
  eqToIso (congrArg (fun π => functionChainComplex X S π ∅) (indSub_infl (parRel_eq_image X S B δ) V))
end chains

section rank
variable {A A' : Type} [CommRing A] [CommRing A']

theorem rankAt_smul_of_iso (x : A →+* A') {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (e : Y ≅ Y') (a : A) {j : ℤ} {r : ℕ}
    (h : ArtinAllFields.OperatorCalculus.RankAt x (a • 𝟙 Y') j r) : ArtinAllFields.OperatorCalculus.RankAt x (a • 𝟙 Y) j r := by
  have k : a • 𝟙 Y = e.hom ≫ (a • 𝟙 Y') ≫ e.inv := by simp
  rw [k]
  exact (h.postcomp e.inv).precomp e.hom
end rank

theorem par_finite {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W]
    [Algebra ℤ_[p] W] [IsCoef p W] (C : Ctx F W) {𝔯 : Rings p W} {k : Type} [Field k] (f : 𝔯.Λ →+* k)
    {B : Blk n M C.D.K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯.R) C.S} (ok : y.Ok)
    (nb : y.Numbered) (disc : f (𝔯.x y.disc) ≠ 0) :
    ∃ d : StageRingProduct 𝔯.R, f (𝔯.x d) ≠ 0 ∧ ∃ r : ℤ → ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ j, ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (Ideal.span {(p : 𝔯.R i.1)}))
      (d i • 𝟙 ((chains C.D.X (C.D.lev C.S i.2) (parRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ y i) B) ∅).obj
        (blockCompactIndTrivial 𝔫 (𝔯.R i.1) (𝔯.R i.1)))) j (r j) := by
  obtain ⟨c, r, h⟩ := par_stage C.D (R := 𝔯.R) ok nb 𝔫.wild 𝔫.co
  refine ⟨y.disc ^ c, by rw [map_pow, map_pow]; exact pow_ne_zero _ disc, r, h.mono fun i hi j => ?_⟩
  have k := (hi j).of_ker (y := Ideal.Quotient.mk (Ideal.span {(p : 𝔯.R i.1)}))
    (fun a ha => by rw [show a = 0 from ha, map_zero]) (fun a ha => ha.map _)
  rw [Pi.pow_apply]
  exact k


theorem compactInd_finite {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W]
    [Algebra ℤ_[p] W] [IsCoef p W] (C : Ctx F W) {𝔯 : Rings p W} {k : Type} [Field k] (f : 𝔯.Λ →+* k)
    {B : Blk n M C.D.K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯.R) C.S} (ok : y.Ok)
    (nb : y.Numbered) (disc : f (𝔯.x y.disc) ≠ 0) :
    ∃ d : StageRingProduct 𝔯.R, f (𝔯.x d) ≠ 0 ∧ ∃ r : ℤ → ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ j, ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (Ideal.span {(p : 𝔯.R i.1)}))
      (d i • 𝟙 ((lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ y i)).obj (triv (C.D.lev C.S i.2) 𝔫 (𝔯.R i.1) (𝔯.R i.1)))) j (r j) :=
  by
    obtain ⟨d, hd, r, hr⟩ := par_finite C f 𝔫 pos ch ok nb disc
    refine ⟨d, hd, r, hr.mono fun i hi j => rankAt_smul_of_iso _ ?_ _ (hi j)⟩
    exact (lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ y i)).mapIso (trivIso _ 𝔫 _ _) ≪≫ lowInfl _ _ _ _ _

end ArtinAllFieldsProofs.BasicTestFiniteness
