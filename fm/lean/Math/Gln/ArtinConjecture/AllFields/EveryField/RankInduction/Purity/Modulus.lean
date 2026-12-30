import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Cancellation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.PolynomialRelations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.LevelDescent
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.AdmissibleModulus
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)}

theorem ModulusChange.deepLE_sup (dp : S.IsDeep) (T : D.K.Lev) : T.DeepLE (T ⊔ S) := ⟨le_sup_left, fun w m n => (dp w (Or.resolve_left m n)).resolve_left fun h => n (T.isLevel.2 h)⟩

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱}

open MC ArtinSoluble.CA ArtinSoluble.Iwasawa in
theorem ZetaOperatorFamily.reach_reg (dp : S.IsDeep) (hS : S.Large) {κ : 𝔷.Kind} (l : (𝔷.X κ).DeepLE T) : ∃ T', ModulusChange.Reach T T' ∧ S ≤ T' ∧ 𝔷.Reg S κ T' ⊥ := by
  have d := ModulusChange.deepLE_sup dp T
  obtain ⟨_ | j, s⟩ := κ
  · obtain ⟨V, a, c⟩ := ModulusChange.reach_both (S' := S) d ⟨le_sup_right, fun w m n => l.deep w (Or.resolve_right m n) fun h => n (S.isLevel.2 h)⟩
    exact ⟨V, a, c.deepLE.le, ZetaOperatorFamily.reg_katz dp hS c.deepLE (c.zeta hS) s⟩
  obtain ⟨_, _, _⟩ := MC.exists_wittExtensionIntegers_witt (p := p)
  have : Algebra ℤ_[p] (ArtinSoluble.L.Op.Witt p) := (padicIntHom p _).toAlgebra
  obtain ⟨V, a, c⟩ := ModulusChange.reach_both d (.refl _)
  obtain ⟨V', e, pr⟩ := ModulusChange.reach_Xi (𝔷.𝔬 j) (ArtinSoluble.L.Op.Witt p) (l.le.trans a.deepLE.le)
  have le := c.deepLE.le.trans e.deepLE.le
  exact ⟨V', .trans a e, le_sup_right.trans le, ZetaOperatorFamily.reg_curve dp hS ((sup_le_sup_right l.le S).trans le) pr s⟩

theorem ZetaOperatorFamily.exists_reg (dp : S.IsDeep) (hS : S.Large) {κ : 𝔷.Kind} (l : (𝔷.X κ ⊔ S).DeepLE T) : ∃ T', T.DeepLE T' ∧ 𝔷.Reg S κ T' ⊥ :=
  (ZetaOperatorFamily.reach_reg dp hS ((ModulusChange.deepLE_sup dp _).trans l)).imp fun _ h => ⟨h.1.deepLE, h.2.2⟩

theorem ZetaOperatorFamily.not_bad (l : S ≤ T) (R : Ready 𝔱 A 𝔶 S) (R' : Ready 𝔱 A 𝔶 T) (hb : b + 2 * D.b ≤ n) (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke ((blk D b).locus 𝔶 S)))
    (N : Nice ((blk D b).locus 𝔶 S) 𝔭 𝔶) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔭) (h : 𝔱.NotBad n b S (𝔷.free n S) 𝔶 𝔭) : ¬ (𝔷.zetaAlphabet true T).Bad 𝔶 b 𝔭 := fun bad => by
  have dS := TowerConstituents.deep R; have dT := TowerConstituents.deep R'
  have hx (n) (a : (𝔷.zetaAlphabet true T).L) : (𝔱.fr n S).IsLetter (𝔷.op n S a.1) := ZetaOperatorFamily.isLetter dS ((sup_le_sup_left l _).trans a.2.le)
  have dn := ModulusChange.down (𝔷.zetaAlphabet true T) hx l dS dT hb fun a => ModulusChange.push_op l a.2.le
  have c := ModulusChange.Down.con (o := false) (b := b) (dn .comp) dS hb ((TowerConstituents.fixed_le (R.unob.nice_all (TowerConstituents.at_blk R b) N).ge).trans LevelAlphabet.centre_P.ge) bad
  rw [ModulusChange.Down.P_eq (dn .ord) l R R' (TowerConstituents.rel₀_le.trans (Ideal.comap_mono (TowerConstituents.nice R).ge)) (TowerConstituents.nice_sheet R N)] at c
  refine ModulusChange.not_bad R _ line N ch (ModulusChange.notBad_of dS line N.prime ch h ?_) c
  rintro K am mem _ ⟨⟨κ, V, U, g, k⟩, ⟨d, -⟩, rfl⟩
  obtain ⟨V', re, le, reg⟩ := ZetaOperatorFamily.reach_reg (κ := κ) (T := V) dT R'.large ((ModulusChange.deepLE_sup dS _).trans d)
  replace d : 𝔷.X κ ⊔ S ≤ V := d.le
  clear c dn bad h
  induction re using Relation.ReflTransGen.head_induction_on with
  | refl =>
    replace le := sup_le (le_sup_left.trans d) le
    exact mem _ ⟨⟨(κ, ⟨V', U, g, k⟩), le, fun _ => ⟨⊥, .head _, bot_le, reg⟩, fun _ => ZetaOperatorFamily.isLetter dT le⟩, rfl⟩
  | head s _ ih =>
    obtain ⟨e, w, nw, ins, inf⟩ := s
    exact am.step dS d e nw ins inf (fun U g => ih U g (d.trans e.le)) U g

end ArtinAllFields.EF.RankInduction₂.Purity₃
