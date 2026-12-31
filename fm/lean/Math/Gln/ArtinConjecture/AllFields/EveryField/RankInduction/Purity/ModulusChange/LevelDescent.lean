import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FrameVariables
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.KoszulLevelChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.LevelChange
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)}

open Polynomial in
theorem ModulusChange.rev_out {R : Type} [CommRing R] (P : Dat D.K n R) (v) {i} (o : i = 0 ∨ n + 1 < i) : P.rev v i = if i = 0 then 1 else 0 := by
  nontriviality R
  have q : (P.Q v).IsMonicOfDegree (n + 1) := NumberedRoots.monic_qOf (P.a v)
  have m : ((P.Q v).comp (.X - 1)).IsMonicOfDegree (n + 1) := by simpa using q.comp one_ne_zero (isMonicOfDegree_X_sub_one (1 : R))
  rw [Dat.rev, coeff_reflect]
  obtain rfl | o := o
  · rw [if_pos rfl, revAt_zero]; exact ((isMonicOfDegree_iff ..).1 m).2
  · rw [if_neg (by omega), revAt_eq_self_of_lt o]; exact coeff_eq_zero_of_natDegree_lt (m.1.trans_lt o)

theorem ModulusChange.hecke_out {R : Type} [CommRing R] (𝔣 : Frame W n S) {𝔫 : Sh.Num D.K} (τ : 𝔣.Tower 𝔫) (g : _ →+* R) {v : TamePrime D.K} {i} (m : v.1 ∉ S.primes) (o : i = 0 ∨ n + 1 < i) :
    End.of (𝔣.op τ g (𝔫.hecke _ S _ v.1 i)) = g ((uT _ _ n).rev v i) • 1 := by
  obtain ⟨ρ, e⟩ := 𝔣.exists_opHom τ g
  have : End.of (𝔣.op τ g (𝔫.hecke _ S _ v.1 i)) = ρ (if i = 0 then 1 else 0) := by
    rw [e, Frame.op, Sh.Num.op, Sh.patchOp_congr _ _ (g.comp 𝔣.x) _ _ _ _ (ThetaCoefficients.isAE_comp_lim (g.comp 𝔣.ι)) (PurityFamilies.hecke_ae (𝔣 := 𝔣) (𝔫 := 𝔫) m o)]; rfl
  rw [this, ModulusChange.rev_out _ v o]
  split_ifs
  · rw [ρ.map_one, g.map_one, one_smul]
  · rw [ρ.map_zero, g.map_zero, zero_smul]

theorem ModulusChange.down (𝔟 : LevelAlphabet 𝔱 T) {x : ∀ n, 𝔟.L → (𝔱.fr n S).Ops 𝔱.𝔫} (hx : ∀ n l, (𝔱.fr n S).IsLetter (x n l)) (le : S ≤ T) (dS : S.IsDeep) (dT : T.IsDeep) (hb : b + 2 * D.b ≤ n)
    (h : ∀ l, ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, ∀ φ : Sh.TruncatedStageRing (𝔱.fr n T).Λ i.1 →ₐ[W] Sh.TruncatedStageRing (𝔱.fr n S).Λ i.1, ((𝔟.op n l i).push φ.toRingHom _ - x n l i).Null) (t : Test) :
    ModulusChange.Down 𝔟 hx (t.tower n b S 𝔱) (t.tower n b T 𝔱) := fun k _ _ g ker B _ _ ρ => by
  have ψ (i : StageIndex₂) := (PurityFamilies.nonempty_down (𝔱.fr n S) (𝔱.fr n T) i.1).some
  have ex (l) : ∃ X, PurityFamilies.Restr (𝔱.fr n S) _ X (𝔟.op n l) ∧ ∀ᶠ i in Pat.StageUltrafilter₃, (X i - x n l i).Null := ⟨_, PurityFamilies.restr_push _ _ le (𝔟.letter n l).const ψ, (h l).mono fun i k => k (ψ i)⟩
  choose X res nul using ex
  have C := PurityFamilies.cones 𝔱 (b := b) (Nat.succ_le_succ hb) t le dS dT ker (NeZero.ne (p : k)).isUnit (Sum.elim X fun a : HIx T => 𝔱.𝔫.hecke _ S _ a.1.1.1 a.2) (𝔟.ops n)
    (Sum.rec res fun a => PurityFamilies.restr_hecke _ _ le a.1.2 a.2)
  generalize t.tower n b S 𝔱 = τ, t.tower n b T 𝔱 = τ' at C
  refine ModulusChange.cones_down C ?_
  clear C
  rintro (l | ⟨⟨v, m⟩, i⟩)
  · refine .inl ⟨.inl (.inl l), .inl l, ?_, rfl, rfl⟩
    show ArtinAllFields.OperatorCalculus.Htpy ((𝔱.fr n S).op τ g (X l)) ((𝔱.fr n S).op τ g (x n l))
    apply Sh.patchOp_htpy; exacts [ThetaCoefficients.isAE_comp_lim (g.comp (𝔱.fr n S).ι), nul l]
  obtain new | new := em' (v.1 ∈ T.primes); · exact .inl ⟨.inl (.inr (⟨v, new⟩, i)), .inr (⟨v, new⟩, i), ⟨.refl _⟩, rfl, rfl⟩
  refine .inr ⟨g ((uT _ _ n).rev v i), rfl, ?_⟩
  by_cases o : i = 0 ∨ n + 1 < i; · exact .inl (ModulusChange.hecke_out _ τ g m o)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (o ∘ .inl)
  refine .inr ⟨.inr (⟨⟨⟨v.1, new⟩, v.2⟩, m⟩, ⟨i, by omega⟩), (-1) ^ (i + 1), pow_ne_zero _ (neg_ne_zero.2 one_ne_zero), ?_, rfl⟩
  rw [Sum.elim_inr, g.map_mul, g.map_pow, g.map_neg, g.map_one]; rfl

end ArtinAllFields.EF.RankInduction₂.Purity₃
