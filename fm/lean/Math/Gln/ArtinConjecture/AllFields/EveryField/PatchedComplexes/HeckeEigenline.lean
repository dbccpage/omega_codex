import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory Filter
open Pat (OO)

theorem Vec.IsProj.val_words {R : Type} {M : Type*} [CommRing R] [Mul M] {Y : ArtinAllFields.OperatorCalculus.Cx R} {j} {c : Vec Y j} {op : M → (Y ⟶ Y)} {e : M →₀ R}
    (h : c.IsProj (Finsupp.linearCombination R op e)) (mul : ∀ a b, op (a * b) = op b ≫ op a) (μ : M → R) (d : Vec Y j) {val : M → R}
    (hd : ∀ T, d.val (op T) = val T) (eg : ∀ w ∈ e.support, ∀ T, val (T * w) = μ w * val T ∧ val (w * T) = μ w * val T) (T) :
    (∑ w ∈ e.support, e w * μ w) ^ 2 * val T = c.ℓ d.v * d.ℓ c.v * c.val (op T) := by
  obtain ⟨L, hL⟩ : ∃ L : (Y ⟶ Y) →ₗ[R] R, ⇑L = d.val := ⟨⟨⟨d.val, fun _ _ => d.ℓ.map_add _ _⟩, fun _ _ => d.ℓ.map_smul _ _⟩, rfl⟩
  trans L (Finsupp.linearCombination R op e ≫ op T ≫ Finsupp.linearCombination R op e)
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp, map_sum, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Preadditive.comp_sum, Preadditive.comp_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Linear.comp_smul, Linear.smul_comp, map_smul, smul_eq_mul, ← mul]
    rw [hL, hd, (eg a ha _).1, (eg b hb _).2]; ring
  generalize Finsupp.linearCombination R op e = P at h
  have a := InductionComplexes.proj_pair h (InductionComplexes.cyc d (P ≫ op T)) d.cocyc
  have b := InductionComplexes.proj_pair h d.cyc (InductionComplexes.cocyc c (op T))
  simp only [hL, Vec.val, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at a b ⊢
  rw [a, b]; ring

variable {p n : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K}

theorem Frame.CutsOutRankOneEigenmodule.eq_of_words {R : Type} [CommRing R] {g : 𝕋 (OO W) D.K n →+* R} {τ : 𝔣.Tower 𝔫} {e val val'} (on : 𝔣.CutsOutRankOneEigenmodule τ g e val)
    (w : ∀ T ∈ e.support, T ∈ Submonoid.closure {T : 𝔣.Ops 𝔫 | ∃ v ∉ S.primes, v.place.IsFixed ∧ ∃ i, T = 𝔫.hecke _ S _ v i}) (h : 𝔣.Has τ g val') : val' = val := by
  have eg : ∀ w ∈ e.support, ∃ μ, ∀ val : 𝔣.Ops 𝔫 → R, 𝔣.Eigen g val → ∀ T, val (T * w) = μ * val T ∧ val (w * T) = μ * val T := fun T m => by
    replace m := w T m
    induction m using Submonoid.closure_induction with
    | mem _ m => obtain ⟨v, hv, -, i, rfl⟩ := m; exact ⟨_, fun _ h => h ⟨v, fun w => hv (S.mem_primes.2 (S.isLevel.2 w))⟩ hv i⟩
    | one => exact ⟨1, by simp⟩
    | mul _ _ _ _ a b =>
      obtain ⟨x, a⟩ := a
      obtain ⟨y, b⟩ := b
      exact ⟨x * y, fun v h T => ⟨by rw [← mul_assoc, (b v h _).1, (a v h _).1]; ring, by rw [mul_assoc, (a v h _).2, (b v h _).2, mul_assoc]⟩⟩
  choose! μ eg using eg
  obtain ⟨e1, c, pr, hc⟩ := on
  obtain ⟨e2, d, hd⟩ := h
  obtain ⟨f, hf⟩ := 𝔣.exists_opHom τ g
  have mul (a b) : 𝔣.op τ g (a * b) = 𝔣.op τ g b ≫ 𝔣.op τ g a := by rw [← hf]; exact f.map_mul a b
  have one : 𝔣.op τ g 1 = 𝟙 _ := by rw [← hf]; exact f.map_one
  have vo {Y : ArtinAllFields.OperatorCalculus.Cx R} {j} (c : Vec Y j) : c.val (𝟙 Y) = 1 := c.one
  have a := Vec.IsProj.val_words (M := 𝔣.Ops 𝔫) (op := 𝔣.op τ g) (e := e) pr mul μ c hc (fun w m => eg w m _ e1) 1
  have b := Vec.IsProj.val_words (M := 𝔣.Ops 𝔫) (op := 𝔣.op τ g) (e := e) pr mul μ d hd fun w m => eg w m _ e2
  have b1 := b 1
  simp only [← hc, ← hd, one, vo, c.one, mul_one] at a b1
  exact funext fun T => by simpa only [← b1, a, one_mul, hc] using b T

theorem _root_.ArtinAllFields.EF.MC.Simple.isLine {J} (a : MC.Simple 𝔣 𝔫 J) : 𝔣.IsLine 𝔫 J := by
  have := a.prime
  obtain ⟨e, val, on, w⟩ := a.on (k := FractionRing (𝕋 (OO W) D.K n ⧸ J)) (g := gen J)
    ((RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)).trans Ideal.mk_ker)
  refine ⟨this, a.char, e, fun T m => (Submonoid.closure_le (S := (𝔣.polys (𝔫 := 𝔫) ∅).toSubmonoid)).2 ?_ (w T m), ?_⟩
  · exact fun T ⟨v, _, _, h⟩ => Subring.subset_closure (.inr (.inl ⟨v, h⟩))
  · rwa [show 𝔣.theta J = val from on.eq_of_words w (Classical.epsilon_spec ⟨_, on.has⟩)]

open LocalAtP in
theorem IsBase.isLine (ord : Ordinary) (fin : ∃ f : ArtinSoluble.Z.K.Witt p →+* W, f.Finite) {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔭 X} (y : IsBase A 𝔶) (h : IsPBase 0 A 𝔭 X) (hX : DistinguishedWildPrimes D ⊆ X) (l : Lifts 𝔶 𝔭) (b : ℕ) :
    ∀ᶠ S in high A, ∀ (𝔣 : Frame W n S) 𝔫, 𝔣.IsLine 𝔫 (hecke ((blk D b).locus 𝔶 S)) := by
  first | have k := MC.simple_sheet ⟨ord⟩ (fin := fin) y h hX l b | have k := MC.simple_sheet ⟨ord⟩ y h hX l b
  filter_upwards [k, y.eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _)] with S s U 𝔣 𝔫
  have := (U.nice (U.at_of_std (𝔠 := blk D b) (b := b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩)).prime
  exact (s.2 𝔣 𝔫 _ s.1 (Ideal.comap_isPrime _ _)).isLine

theorem _root_.ArtinAllFields.EF.LocalAtP.Bases.Under.isLine {B : LocalAtP.Bases (OO W) A} {𝔜 : Chain (OO W) A} (h : B.Under 𝔜) (ord : Ordinary) (fin : ∃ f : ArtinSoluble.Z.K.Witt p →+* W, f.Finite) (a n b : ℕ) :
    ∀ᶠ S in high A, ∀ (𝔣 : Frame W n S) 𝔫, 𝔣.IsLine 𝔫 (hecke ((blk D b).locus (𝔜.pt a n) S)) :=
  (𝔜.base a n).isLine ord fin (B.isBase a n) (fun _ => .inl) (h a n) b
end ArtinAllFields.EF.RankInduction₂
