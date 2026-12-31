import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FaceRule
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.LetterRule
open IsLocalRing Filter MC
open Gal (wildLev)
open ArtinSoluble (NatHyperfilter)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af part wild)
open Sh (TruncatedStageRing Oper)
open ArtinAllFields.EF.Op.BoundaryOperators (IsAdicContinuousChar win rest)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] {D : Setting p} {S T : D.K.Lev} {𝔱 : ComplexChoices W D} (𝔷 : ZetaOperatorFamily 𝔱)

variable (S) in
def lets₀ : Option 𝔷.J → Lets W 𝔱.𝔫 S
  | none => fun _ _ T U i => EF.Op.BoundaryOperators.katz _ _ (𝔱.𝔫.lev T i.2) (Th.cls _ U i.2) (𝔱.𝔫.kr 𝔷.𝒪 i.2) (algebraMap 𝔷.W₀ _)
  | some j => fun r N T U i x => (Th.idelicThetaOperator (𝔷.𝔬 j) (Th.Im p (TruncatedStageRing (WittPowerSeries W r) i.1)) N (𝔱.𝔫.lev S i.2) (𝔱.𝔫.lev T i.2) (Th.cls _ U i.2 · = x.1) (LaurentRing₃.coeff x.2)).push (Th.Im.ι p _) _

variable (S) in
def lets (κ : 𝔷.Kind) : Lets W 𝔱.𝔫 S := bif κ.2 then fun r N _ U i x => (lets₀ S 𝔷 κ.1 r N U i x).flip else lets₀ S 𝔷 κ.1

variable (S) in
theorem rule (r a a') (κ : 𝔷.Kind) : ∃ h : Rule (lets S 𝔷 κ) (𝔷.X κ) (κ.1 = none) false r a a', ∀ j, κ.1 = some j → h.Of' (𝔷.𝔬 j) κ.2 := by
  have th (j a a') : ∃ h : Rule (lets₀ S 𝔷 (some j)) (𝔷.𝔬 j).X (some j = none) true r a a', h.IsRuleOfOperator (𝔷.𝔬 j) := rule_theta _ nofun
  have kz (a a') : Nonempty (Rule (lets₀ S 𝔷 none) (𝔷.X κ) (κ.1 = none) true r a a') := rule_katz _
  obtain ⟨_ | j, _ | _⟩ := κ
  exacts [⟨(kz _ _).some.std, nofun⟩, ⟨(kz _ _).some.flip.choose, nofun⟩, (th j a a').elim fun h o => ⟨h.std, by rintro _ ⟨⟩; exact o⟩, 
    (th j a' a).elim fun h o => h.flip.elim fun k e => ⟨k, by rintro _ ⟨⟩; exact e _ o⟩]

variable (S) in
theorem op_eq (κ) (U : OpenSubgroup T.LevelClassGroup) (n g) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ k, 𝔷.op n S (κ, ⟨T, U, g, k⟩) i = lets S 𝔷 κ _ n U i (g, k) := by
  obtain ⟨c, t, e⟩ : ∃ c, ThetaCoefficientIndex.Terms ⟨T, U, g, 0⟩ c ∧ ∀ k, ZetaOperatorFamily.terms ⟨T, U, g, k⟩ = fun m => { c m with k := k } :=
    ⟨_, Classical.epsilon_spec (ThetaCoefficientIndex.exists_terms (Th.fixedField 𝔱.𝔫) _), fun _ => rfl⟩
  refine (ev_snd ((Th.lev_stages (𝔫 := 𝔱.𝔫) t.stages).and (Th.cls_terms (𝔫 := 𝔱.𝔫) t))).mono fun i h k => ?_
  have this (j) : 𝔷.op₀ n S ⟨T, U, g, k⟩ j i = lets₀ S 𝔷 j _ n U i (g, k) := by
    obtain _ | j := j <;> rw [ZetaOperatorFamily.op₀, e]
    · exact congrArg (Sh.Oper.zeta _ _ _ _) (funext fun a => @if_congr _ _ _ (_) (_) _ _ _ _ (and_congr .rfl (h.2 a)) rfl rfl)
    · exact congrArg₂ (fun M P => (Th.idelicThetaOperator (𝔷.𝔬 j) (Th.Im p (TruncatedStageRing (𝔱.fr n S).Λ i.1)) n (𝔱.𝔫.lev S i.2) M P (LaurentRing₃.coeff k)).push (Th.Im.ι p _) (𝔱.𝔫.lev S i.2)) h.1 (funext fun a => propext (h.2 a))
  obtain ⟨j, _ | _⟩ := κ
  exacts [this j, congrArg Sh.Oper.flip (this j)]

theorem exists_limit (r) (v : StageIndex₂ → ℤ_[p]ˣ) : ∃ c : ℤ_[p]ˣ, (ultraLimitHom (WittPowerSeries W r) fun i => algebraMap _ _ (v i).1) = ultraLimitHom _ fun _ => algebraMap ℤ_[p] _ c.1 := by
  refine ⟨(StageUltrafilter₃.map v).lim, sub_eq_zero.1 ((map_sub _ _ _).symm.trans (ArtinAllFields.EF.Sh.Tot.ultralimit_eq_zero_iff₂.2 fun n => ?_))⟩
  have t : Tendsto (fun i => (v i).1) StageUltrafilter₃ _ := (Units.continuous_val.tendsto _).comp (f := v) (StageUltrafilter₃.map v).le_nhds_lim
  refine (t.eventually (Metric.closedBall_mem_nhds _ (zpow_pos (mod_cast (Fact.out : p.Prime).pos : (0 : ℝ) < p) (-n)))).mono fun i h => ?_
  obtain ⟨x, e⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (mem_closedBall_iff_norm.1 h))
  rw [Pi.sub_apply, ← map_sub, e, map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (I := maximalIdeal (WittPowerSeries W r)) (x := p) (fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)) _)

variable {n : ℕ} (𝔣 : Frame W n S)

def diag : 𝔣.Λ →+* OO 𝔣.Λ := (ultraLimitHom _).comp (Pi.constRingHom _ _)
instance : IsLocalHom (diag 𝔣) := ⟨fun x u => by_contra fun h => (pow_one (maximalIdeal (OO 𝔣.Λ))).le
  (ArtinSoluble.UltraRing.mk_mem_pow.2 (.of_forall fun _ => ArtinSoluble.UltraRing.mk_mem_pow.2 (.of_forall fun _ => (pow_one (maximalIdeal 𝔣.Λ)).ge h))) u⟩

theorem exists_lift (c : StageIndex₂ → W) (un : ∀ i, IsUnit (c i)) (μ : (𝔸 𝔣.Λ (wildLev D.K).H)ˣ) : ∃ u : (𝔸 (OO 𝔣.Λ) (wildLev D.K).H)ˣ,
    u.1 = algebraMap (OO 𝔣.Λ) _ (ultraLimitHom _ (MvPowerSeries.C ∘ c)) * measureRingMap (diag 𝔣) μ.1 :=
  (((Pi.isUnit_iff.2 fun i => (un i).map MvPowerSeries.C).map (ultraLimitHom 𝔣.Λ)).map _).mul (μ.isUnit.map _)

theorem co_lift {A B : Type} [CommRing A] [CommRing B] [ArtinSoluble.CA.IsCNL A] [ArtinSoluble.CA.IsCNL B] (f : A →+* B) [IsLocalHom f] (r μ U g k) :
    co (glob S T (algebraMap B _ r * measureRingMap f μ)) U g k = r * f (co (glob S T μ) U g k) := by
  rw [map_mul, show glob S T (algebraMap B _ r) = algebraMap B _ r from AlgHom.commutes _ (algebraMap B (𝕆 B) r), EF.Op.BoundaryOperators.co_const, ← Th.coeff_measureRingMap_eq_map,
    show glob S T (measureRingMap f μ) = measureRingMap f (glob S T μ) from open ArtinSoluble ArtinSoluble.CA Iwasawa in push_mapCoeff ..]

variable {𝔷} {a a' c c' : ℕ} {w w' : Bool} {ν : NumberedSplittingAlgebra (𝔱.fr (a + 1 + a') S)}

theorem st_const (ω : NumberedSubdatum ν c n w) (j) (x : W) : ω.st j (algebraMap _ _ x) = (ν.st j).toRingHom (algebraMap _ _ x) :=
  (ω.st_eq j (algebraMap W _ x)).trans (.trans (congrArg _ ((ω.φ.commutes x).trans (IsScalarTower.algebraMap_apply W (𝔱.fr (a + 1 + a') S).Λ _ x)))
    ((ν.st j).commutes (algebraMap W _ x)).symm)

theorem Rule.loc {κ P} (h : Rule (lets S 𝔷 κ) (𝔷.X κ) P false (𝔱.fr (a + 1 + a') S).r a a') (ω : NumberedSubdatum ν c a w) (ω' : NumberedSubdatum ν c' a' w') {χ₁ χ₂ : h.Z →* (𝔱.fr (a + 1 + a') S).Λˣ}
    (c₁ : IsAdicContinuousChar χ₁) (c₂ : IsAdicContinuousChar χ₂) {𝒵 𝒵' : 𝔱.𝔫.CentralCharacters (TruncatedStageRing ν.Λ)} (m₁ : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ z : h.Z, (z.1, algebraMap _ (TruncatedStageRing ν.Λ i.1) (χ₁ z).1) ∈ 𝒵 i)
    (m₂ : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ z : h.Z, (z.1, algebraMap _ (TruncatedStageRing ν.Λ i.1) (χ₂ z).1) ∈ 𝒵' i) {υ : StageUnits 𝔷 (a + 1 + a') S} {s} (eμ : υ.μ κ = (h.μ χ₁ χ₂).1)
    (ec : υ.c κ = fun i => algebraMap _ W (h.u s i).1 * (h.c i).1) {l : ThetaCoefficientIndex D.K} (le : 𝔷.X κ ⊔ S ≤ l.S) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
    Sh.Oper.HasBdLoc (n := a + 1) (n' := a' + 1) s (𝒵 i) (𝒵' i) (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) (𝔷.op (a + 1 + a') S (κ, l)) i)
      (atTop.map (υ.ser ω ω' (κ, l) i)) := by
  have fin := Set.finite_range fun q : l.S.LevelClassGroup ⧸ l.U.toSubgroup => q.out
  have all (n) := (fin.insert 1).eventually_all.2 fun g _ => op_eq S 𝔷 κ l.U n g
  filter_upwards [h.bd s l.U le c₁ c₂, m₁, m₂, all a, all a', op_eq S 𝔷 κ l.U (a + 1 + a') l.g] with i H m₁ m₂ e₁ e₂ e
  simp only [← (ν.st i.1).commutes] at m₁ m₂
  have H := EF.Op.BoundaryOperators.hasBdLoc (H _ _ _ _ _ _ (st_const ω _) (st_const ω' _) m₁ m₂ (l.g, l.k)) (fun N => fin.toFinset ×ˢ Finset.Icc (-N : ℤ) N) (fun x => (x.1, x.2)) (fun N => by
    simp only [win, Finset.coe_product, Set.Finite.coe_toFinset]
    exact Set.BijOn.prodMap (f₁ := QuotientGroup.mk (s := l.U.toSubgroup)) (f₂ := id) ⟨fun _ _ => trivial, by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; simp, fun q _ => ⟨_, ⟨q, rfl⟩, q.out_eq⟩⟩ (Set.bijOn_id _)) 1
  rw [← e] at H
  refine (congrArg (fun f => Sh.Oper.HasBdLoc (n := a + 1) (n' := a' + 1) s (𝒵 i) (𝒵' i) _ (atTop.map f)) (funext fun N => ?_)).mp H
  have mem (j) : ((StageUnits.pairs l N).getD j 1).1.1 ∈ insert 1 (Set.range fun q : l.S.LevelClassGroup ⧸ l.U.toSubgroup => q.out) ∧
      ((StageUnits.pairs l N).getD j 1).2.1 ∈ insert 1 (Set.range fun q : l.S.LevelClassGroup ⧸ l.U.toSubgroup => q.out) := by
    obtain lt | ge := lt_or_ge j (StageUnits.pairs l N).length
    · rw [List.getD_eq_getElem _ _ lt]
      refine (Finset.mem_product.1 (Finset.mem_toList.1 (List.getElem_mem lt))).imp ?_ ?_ <;> exact fun m => .inr (fin.mem_toFinset.1 (Finset.mem_product.1 m).1)
    · rw [List.getD_eq_default _ _ ge]; exact ⟨.inl rfl, .inl rfl⟩
  refine Prod.ext rfl (Prod.ext (funext fun j => congrArg₂ (fun (r : TruncatedStageRing ν.Λ i.1) Z => r • Sh.Oper.push Z (ω.st i.1) (𝔱.𝔫.lev S i.2))
    (((ν.st i.1).commutes _).trans (congrArg _ ?_)) (e₁ _ (mem j).1 _).symm) (funext fun j => congrArg (Sh.Oper.push · _ _) (e₂ _ (mem j).2 _).symm))
  simp only [StageUnits.val, eμ, ec, co, QuotientGroup.out_eq']; rfl

def _root_.ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.IsConstantTimesMeasure (a a' : ℕ) (u : 𝔷.Units n S) : Prop := ∀ j d, ∃ (v : (Witt p)ˣ) (μ : 𝔸 (𝔱.fr n S).Λ (wildLev D.K).H),
  (u (some j, d)).1 = algebraMap _ _ (diag (𝔱.fr n S) (algebraMap _ _ v.1)) * measureRingMap (diag (𝔱.fr n S)) μ ∧ IsUnitOf (𝔷.𝔬 j) a a' μ d fun _ _ g ω₁ ω₂ =>
    g (.X (𝔱.fr n S).w) = 0 ∧ (∀ z, g (∏ i : Fin (a + 1), ((𝔱.fr n S).y.δ (sh 0 i) (𝔱.𝔫.toH S z)).1) = ω₁ z) ∧
      ∀ z, g (∏ i : Fin (a' + 1), ((𝔱.fr n S).y.δ (sh (a + 1) i) (𝔱.𝔫.toH S z)).1) = ω₂ z

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.LetterRule
