import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.PrimitiveMeasure
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.GaloisGlobalCharacters
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

theorem ZetaOperatorFamily.isLetter (dp : S.IsDeep) {l : 𝔷.Kind × MC.ThetaCoefficientIndex D.K} (h : 𝔷.X l.1 ⊔ S ≤ l.2.S) : (𝔱.fr n S).IsLetter (𝔷.op n S l) := RankOneLetters.isLetter_of n (RankOneLetters.isStageLetterOperator_op 𝔷 n h)

variable (dp : S.IsDeep) (hS : S.Large)
include dp hS
seal Frame.cx Frame.op

theorem rank_one {k : Type} [Field k] [CharZero k] {g : 𝕋 (OO W) D.K 0 →+* k} (ker : Test.ideal W 0 0 S .ord ≤ RingHom.ker g) {j}
    (h : (𝔱.fr 0 S).Occurs ((𝔱.fr 0 S).ord 𝔱.𝔫) g j) : hecke (Cond.all (OO W) 0 {} S) ≤ RingHom.ker g ∧
      ∀ val (𝔞 : LevelAlphabet 𝔱 S), (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) g val → 𝔞.Only g (val ∘ 𝔞.op 0) := by
  obtain ⟨ρ⟩ := RankOneLetters.nonempty_root (𝔱.fr 0 S) dp
  have k : rel₀ (OO W) 0 S ⊔ .span {(uT (OO W) D.K 0).w} ≤ RingHom.ker g := ker
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem] at k
  refine ⟨(ρ.all_iff dp hS.toFull g).2 ⟨k.1, k.2, ρ.isGlob dp hS.toFull h⟩, fun val 𝔞 h M φ e m l => ?_⟩
  obtain ⟨j, N, π, top, s⟩ := m.2
  exact ρ.only dp hS.toFull h φ e top (Z := 𝔞.op 0 l) (M.ρ l) (fun v => s (.inr (v, 1))) (s (.inl l))

variable (𝔱) in
theorem has_one {R : Type} [CommRing R] {g : 𝕋 (OO W) D.K 0 →+* R} (ker : hecke (Cond.all (OO W) 0 {} S) ≤ RingHom.ker g) :
    ∃! val, (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) g val := by
  obtain ⟨ρ⟩ := RankOneLetters.nonempty_root (𝔱.fr 0 S) dp
  exact existsUnique_of_exists_of_unique (ρ.exists_has dp hS.toFull (fun j => (RankOneLetters.nonempty_katzPoint 𝔱.𝔫 _ (Sh.isSt_st (MC.LValueAlgebra.p_Λ _) j).nil).some)
    ((ρ.all_iff dp hS.toFull g).1 ker).2.2) fun _ _ => ρ.unique dp hS.toFull

theorem ZetaOperatorFamily.reg_katz (l : S.DeepLE T) (h : T.zeta ∉ Ideal.span {(p : T.Λ)} ⊔ tors ℤ_[p] T.LevelClassGroup) (s) : 𝔷.Reg S (none, s) T ⊥ := by
  intro B _ _ _ _ g val μ ν _ _ has e z U a k _
  have : ArtinSoluble.PComplete p B := .of_mem (maximalIdeal B) (MC.LValueAlgebra.small (𝔱.fr 0 S) g).1
  exact RankOneLetters.co_zero.2 ((RankOneLetters.primitive_katz 𝔷 dp hS.toFull l has (RankOneLetters.primitive_of h) e).mem_nonZeroDivisors.1 ν (RankOneLetters.co_zero.1 fun U a k => z U a k bot_le)) U a k

variable (𝔷) in
open Classical in
theorem ZetaOperatorFamily.op₀_katz (l : S.DeepLE T) (U : OpenSubgroup T.LevelClassGroup) (g : T.LevelClassGroup) (n) : ∃ la, 𝔱.𝔫.Approx (Sh.lim (𝔱.fr n S).Λ) (fun h : T.LevelClassGroup => if h / g ∈ U then 1 else 0) la ∧
    ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, 𝔷.op₀ n S ⟨T, U, g, 0⟩ none i = 𝔱.𝔫.katz (n + 1) S (𝔱.𝔫.kr 𝔷.𝒪) T la i := by
  refine ⟨_, ?_, RankOneLetters.op_katz 𝔷 n S T U g 0⟩
  simpa only [true_and, QuotientGroup.eq_iff_div_mem, OpenSubgroup.mem_toSubgroup] using RankOneLetters.approx_ind 𝔱.𝔫 (x := Sh.lim (𝔱.fr n S).Λ) (by exact Sh.isLim_lim _) U g

variable (𝔷) in
theorem ZetaOperatorFamily.hasKatz (l : S.DeepLE T) (h : T.zeta ∉ Ideal.span {(p : T.Λ)} ⊔ tors ℤ_[p] T.LevelClassGroup) (r) : (𝔷.zetaAlphabet r S).HasKatz 𝔷.𝒪 T := fun U g =>
  have le : 𝔷.X (none, false) ⊔ S ≤ T := sup_le (fun _ h => T.isLevel.pPlaces_subset h) l.le
  ⟨⟨((none, false), ⟨T, U, g, 0⟩), le, fun _ => ⟨⊥, .head _, bot_le, reg_katz dp hS l h _⟩, fun _ => isLetter dp le⟩, 𝔷.op₀_katz dp hS l U g⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃
