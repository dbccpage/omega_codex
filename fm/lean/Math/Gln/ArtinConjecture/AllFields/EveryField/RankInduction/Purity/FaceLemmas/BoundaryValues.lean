import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.LetterRule
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.CentralCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Defs
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.LetterRule
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open CategoryTheory IsLocalRing Gal Filter MC
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n b c c' a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' r : Bool} {f : OO ν.Λ →+* k}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱}

variable (𝔷) in
theorem exists_units' (dp : S.IsDeep) (hS : S.Large) (a a' b w) : ∃ u : Bool → 𝔷.Units (a + 1 + a') S, (∀ s, IsConstantTimesMeasure a a' (u s)) ∧
    (∀ κ, ∃ c : ℤ_[p], (u true κ).1 = algebraMap (OO (𝔱.fr (a + 1 + a') S).Λ) _ (ultraLimitHom _ fun _ => algebraMap ℤ_[p] _ c) * (u false κ).1) ∧
    ∀ s, ZetaOperatorFamily.KatzConst (u s) ∧ ∀ (t : Test) (k : Type) [Field k] [CharZero k] (g : 𝕋 (OO W) D.K _ →+* k),
      t.ideal W (a + 1 + a') ((bif w then 0 else a + 1) + b) S ≤ RingHom.ker g →
      ∀ (ν : NumberedSplittingAlgebra (𝔱.fr (a + 1 + a') S)) (f : OO ν.Λ →+* k) (ω : NumberedSubdatum ν 0 a w) (ω' : NumberedSubdatum ν (a + 1) a' (!w)) {Y op 𝒵 Y' op' 𝒵'},
      ω.IsFac f b (bif w then t else .ord) Y op 𝒵 → ω'.IsFac f b (bif w then .ord else t) Y' op' 𝒵' →
      ∃ υ : StageUnits 𝔷 (a + 1 + a') S, υ.Near (u s) (g.comp (𝔱.fr _ S).ι) ∧ ∀ l : 𝔷.Kind × ThetaCoefficientIndex D.K, 𝔷.X l.1 ⊔ S ≤ l.2.S → ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃,
        Sh.Oper.HasBdLoc (n := a + 1) (n' := a' + 1) s (𝒵 i) (𝒵' i) (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) (𝔷.op (a + 1 + a') S l) i)
          (atTop.map (υ.ser ω ω' l i)) := by
  choose h nm using LetterRule.rule S 𝔷 (𝔱.fr (a + 1 + a') S).r a a'
  choose χ₀ χ dv c₀ H using fun κ c a₁ w => haveI := (h κ).cpt; exists_cen 𝔱 dp hS (a + 1 + a') c a₁ b w (h κ).Z.subtype continuous_subtype_val (h κ).wi
  choose u eu using fun s κ => LetterRule.exists_lift (𝔱.fr (a + 1 + a') S) (fun i => algebraMap _ W ((h κ).u s i).1 * ((h κ).c i).1)
    (fun _ => ((Units.isUnit _).map _).mul (Units.isUnit _)) ((h κ).μ (χ₀ κ 0 a w) (χ₀ κ (a + 1) a' (!w)))
  refine ⟨u, fun s j d => ?_, fun κ => ?_, fun s => ⟨fun d => ⟨_, (eu ..).trans (by rw [(h _).one rfl, Units.val_one, map_one, mul_one])⟩, ?_⟩⟩
  · obtain ⟨⟨v, ev⟩, o⟩ := nm (some j, d) j rfl
    obtain ⟨c, e⟩ := LetterRule.exists_limit (W := W) (𝔱.fr (a + 1 + a') S).r ((h (some j, d)).u s)
    refine ⟨c.map (padicIntHom p _).toMonoidHom * v, _, (eu ..).trans (congrArg (· * _) (congrArg _ ?_)), fun C _ _ _ _ g _ f _ ω₁ ω₂ wi sm P =>
      o _ _ (c₀ _ _ _ _) (c₀ _ _ _ _) C g f ω₁ ω₂ wi sm ?_⟩
    · simp only [ev, Function.comp_def, Units.val_mul, map_mul, ← MvPowerSeries.algebraMap_apply]
      exact ((ultraLimitHom _).map_mul _ _).trans (congrArg (· * _) (e.trans (congrArg (LetterRule.diag _) 
        (LetterRule.padic_ext ((algebraMap (ArtinSoluble.L.Op.Witt p) _).comp (padicIntHom p _)) c.1))))
    · have z {x y} (d : .X (𝔱.fr (a + 1 + a') S).w ∣ x - y) : g x = g y := by simpa [P.1, sub_eq_zero] using map_dvd g d
      exact ⟨fun x => (z (dv _ _ _ _ x)).trans (P.2.1 _), fun x => (z (dv _ _ _ _ x)).trans (P.2.2 _)⟩
  · obtain ⟨c, e⟩ := LetterRule.exists_limit (W := W) (𝔱.fr (a + 1 + a') S).r fun i => (h κ).u true i / (h κ).u false i
    refine ⟨c.1, ?_⟩
    rw [eu, eu, ← e, ← mul_assoc, ← map_mul, ← map_mul]
    refine congrArg (· * _) (congrArg _ (congrArg _ (funext fun i => ?_)))
    simp only [Pi.mul_apply, Function.comp_apply, MvPowerSeries.algebraMap_apply, ← map_mul]
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, div_mul_cancel]
  intro t k _ _ g le ν f ω ω' Y op 𝒵 Y' op' 𝒵' fa fa'
  choose c₁ e₁ m₁ using fun κ => H κ 0 a w (bif w then t else .ord)
  choose c₂ e₂ m₂ using fun κ => H κ (a + 1) a' (!w) (bif w then .ord else t)
  refine ⟨⟨fun κ => ((h κ).μ (χ κ 0 a w (bif w then t else .ord)) (χ κ (a + 1) a' (!w) (bif w then .ord else t))).1,
    fun κ i => algebraMap _ W ((h κ).u s i).1 * ((h κ).c i).1⟩, fun κ l => ?_,
    fun ⟨κ, l⟩ le => (h κ).loc ω ω' (c₁ κ) (c₂ κ) (m₁ κ k ν f ω fa) (m₂ κ k ν f ω' fa') rfl rfl le⟩
  rw [eu, LetterRule.co_lift, map_mul]
  exact (congrArg _ ((h κ).near ((g.comp (𝔱.fr _ S).ι).comp (LetterRule.diag _)) (c₀ κ _ _ _) (c₀ κ _ _ _) (c₁ κ) (c₂ κ) (e₁ κ k g (by rintro rfl; exact le))
    (e₂ κ k g (by cases w; exacts [fun _ => le, nofun])) l.S l.U l.g l.k)).trans (((g.comp (𝔱.fr _ S).ι).comp (ultraLimitHom _)).map_mul _ _).symm

variable (𝔷) in
theorem exists_units (dp : S.IsDeep) (hS : S.Large) (a a' b w) : ∃ u : Bool → 𝔷.Units (a + 1 + a') S,
    (∀ κ, ∃ c : ℤ_[p], (u true κ).1 = algebraMap (OO (𝔱.fr (a + 1 + a') S).Λ) _ (ultraLimitHom _ fun _ => algebraMap ℤ_[p] _ c) * (u false κ).1) ∧
    ∀ s, ZetaOperatorFamily.KatzConst (u s) ∧ ∀ (t : Test) (k : Type) [Field k] [CharZero k] (g : 𝕋 (OO W) D.K _ →+* k),
      t.ideal W (a + 1 + a') ((bif w then 0 else a + 1) + b) S ≤ RingHom.ker g →
      ∀ (ν : NumberedSplittingAlgebra (𝔱.fr (a + 1 + a') S)) (f : OO ν.Λ →+* k) (ω : NumberedSubdatum ν 0 a w) (ω' : NumberedSubdatum ν (a + 1) a' (!w)) {Y op 𝒵 Y' op' 𝒵'},
      ω.IsFac f b (bif w then t else .ord) Y op 𝒵 → ω'.IsFac f b (bif w then .ord else t) Y' op' 𝒵' →
      ∃ υ : StageUnits 𝔷 (a + 1 + a') S, υ.Near (u s) (g.comp (𝔱.fr _ S).ι) ∧ ∀ l : 𝔷.Kind × ThetaCoefficientIndex D.K, 𝔷.X l.1 ⊔ S ≤ l.2.S → ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃,
        Sh.Oper.HasBdLoc (n := a + 1) (n' := a' + 1) s (𝒵 i) (𝒵' i) (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) (𝔷.op (a + 1 + a') S l) i)
          (atTop.map (υ.ser ω ω' l i)) := (exists_units' 𝔷 dp hS a a' b w).imp fun _ => And.right

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
