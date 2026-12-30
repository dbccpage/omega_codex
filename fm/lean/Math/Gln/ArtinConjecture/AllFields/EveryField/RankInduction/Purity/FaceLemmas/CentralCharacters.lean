import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.CentralUnits
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.UniversalComplex
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open CategoryTheory IsLocalRing Gal Filter MC
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n b c c' a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' r : Bool} {f : OO ν.Λ →+* k}
open An.CentralUnits (sc)
namespace CentralCharacters₂

scoped instance (𝔣 : Frame W n S) : ArtinSoluble.PComplete p 𝔣.Λ := .of_mem (maximalIdeal _) fun h =>
  ArtinSoluble.PComplete.mem_maximalIdeal p W (by simpa using h.map MvPowerSeries.constantCoeff)

theorem comp_eq {A B : Type} [CommRing A] [CommRing B] {g : B →+* k} {φ : A →+* B} {x y} (h : g (φ x) = g (φ y)) : g.comp φ x = g.comp φ y := h

theorem eq_of_stages {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (hp : ¬ IsUnit (p : A)) (g : A →+* k) {x y}
    (h : ∀ (R : Type) [CommRing R] [Sh.IsSt p R] (φ : A →+* R), Function.Surjective φ → (∀ a b, g a = g b → φ a = φ b) → φ x = φ y) : g x = g y := by
  obtain ⟨B, _, q, s, e⟩ : ∃ (B : Type) (_ : CommRing B) (q : A →+* B), Function.Surjective q ∧ ∀ a b, q a = q b ↔ g a = g b :=
    ⟨g.range, inferInstance, _, g.rangeRestrict_surjective, fun _ _ => Subtype.ext_iff⟩
  have : Nontrivial B := ⟨q 0, q 1, mt (e 0 1).1 (by simp)⟩
  have := IsLocalRing.of_surjective' q s
  have := IsLocalHom.of_surjective q s
  have := isNoetherianRing_of_surjective _ _ q s
  have st := Sh.isSt_st (p := p) (A := B) (by rwa [← map_natCast q, isUnit_map_iff])
  exact (e x y).1 <| sub_eq_zero.1 <| ((maximalIdeal B).iInf_pow_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top').le <| Ideal.mem_iInf.2 fun j =>
    Ideal.pow_le_pow_right j.le_succ <| Ideal.Quotient.eq.1 <|
      h (Sh.TruncatedStageRing B j) ((algebraMap B _).comp q) (Ideal.Quotient.mk_surjective.comp s) fun a b z => congrArg (algebraMap B (Sh.TruncatedStageRing B j)) ((e a b).2 z)

variable (𝔱 n S) in
def cw (T : Set (ArtinAllFields.Cx.Pl 𝔱.𝔫.K)) (c a : ℕ) : (ArtinAllFields.Cx.Af 𝔱.𝔫.K)ˣ →* (𝔱.fr n S).Λˣ :=
  (𝔱.𝔫.X.wt T fun i : Fin (a + 1) => ((𝔱.fr n S).y.δ (sh c i)).comp (𝔱.𝔫.toH S)).comp (Pi.constMonoidHom _ _)

variable (𝔱) in
def bl (z : (𝔱.fr n S).Λ) := sc 𝔱.𝔫.X 𝔱.V.toPlaces 𝔱.V.𝒱 𝔱.V.k (InductionComplexes.two_lt D) (fun u => (algebraMap W _).comp (𝔱.j u)) z

variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] {T : Set (ArtinAllFields.Cx.Pl 𝔱.𝔫.K)} {x : (ArtinAllFields.Cx.Af 𝔱.𝔫.K)ˣ}

theorem map_centralCharacter_eq_weight (nil : IsNilpotent (p : R)) (φ : (𝔱.fr n S).Λ →+* R) (le : T ⊆ ArtinAllFields.Cx.wild p _) (δ : Fin (a + 1) → S.H →* Rˣ)
    (e : ∀ i x, φ ((𝔱.fr n S).y.δ (sh c i) (𝔱.𝔫.toH S x)).1 = (δ i (𝔱.𝔫.toH S x)).1) (m x) :
    Units.map φ.toMonoidHom (cw n S 𝔱 T c a x) = 𝔱.𝔫.X.wt T (fun i => 𝔱.𝔫.chr (δ i) m) fun _ => x :=
  An.CentralUnits.map_wt _ nil φ (fun i x => (Units.ext (e i _)).trans (An.BlockExistence.chr_wild (δ := δ i) (m := m) (h := by rw [ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 le]) ..).symm) _

variable (𝔱 n S) in
def smooth : Subgroup ((ArtinAllFields.Cx.Af 𝔱.𝔫.K)ˣ →* (𝔱.fr n S).Λˣ) where
  carrier := {χ | ∀ j, IsLocallyConstant fun x => Units.map (algebraMap _ (Sh.TruncatedStageRing (𝔱.fr n S).Λ j)).toMonoidHom (χ x)}
  one_mem' _ := .const (Units.map _ 1)
  mul_mem' a b j := by simp only [MonoidHom.mul_apply, map_mul]; exact (a j).mul (b j)
  inv_mem' a j := by simp only [MonoidHom.inv_apply, map_inv]; exact (a j).inv

theorem cw_mem_smooth (dp : S.IsDeep) (le : T ⊆ ArtinAllFields.Cx.wild p _) : cw n S 𝔱 T c a ∈ smooth n S 𝔱 := fun j => by
  obtain ⟨lev, nil, sm⟩ := 𝔱.𝔫.isChar (InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp) (j, 0)
  have := (ArtinAllFields.Cx.BorelIwasawa.wt_smooth 𝔱.𝔫.X (δ := fun i : Fin (a + 1) => 𝔱.𝔫.stageCharacter₂ (𝔱.fr n S).y.st (j, 0) (sh c i)) ⟨lev, nil, fun _ => sm _⟩).comp_continuous
    (continuous_pi fun _ => ArtinAllFields.Cx.Lc.continuous_part (B := ArtinAllFields.Cx.Af 𝔱.𝔫.K) T)
  refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr this
  rw [map_centralCharacter_eq_weight nil _ le (fun i => ((𝔱.fr n S).y.st.at_ (j, 0)).δ (sh c i)) (fun _ _ => rfl) 0]
  simp only [Function.comp_apply, ArtinAllFields.Cx.BorelIwasawa.wt_apply, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (le.trans lev.2)]; rfl

theorem blockCharacter_mem_smooth (dp : S.IsDeep) (z) : bl 𝔱 z ∈ smooth n S 𝔱 := fun j => by
  have nil := ((InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp).ring j).nil
  have := ArtinSoluble.PComplete.of_isNilpotent nil
  simp only [bl, An.CentralUnits.map_sc]
  exact An.CentralUnits.smooth_sc _ _ 𝔱.V.𝒱 _ _ _ _ nil

theorem blockCharacter_congr (g : (𝔱.fr n S).Λ →+* k) {z z'} (e : g z = g z') (x) : g (bl 𝔱 z x).1 = g (bl 𝔱 z' x).1 :=
  eq_of_stages (ArtinSoluble.PComplete.mem_maximalIdeal p _) g fun R _ st φ _ h => congrArg Units.val (a₁ := Units.map φ.toMonoidHom _) (a₂ := Units.map φ.toMonoidHom _) <| by
    have := ArtinSoluble.PComplete.of_isNilpotent st.nil
    simp only [bl, An.CentralUnits.map_sc, h _ _ e]

theorem bl_weight_variable_eq_bl_zero {g : 𝕋 (OO W) D.K n →+* k} (h : .span {(uT (OO W) D.K n).w} ≤ RingHom.ker g) (x) :
    (g.comp (𝔱.fr n S).x).comp (algebraMap (𝔱.fr n S).Λ _) (bl 𝔱 (.X (𝔱.fr n S).w : (𝔱.fr n S).Λ) x).1 =
      (g.comp (𝔱.fr n S).x).comp (algebraMap (𝔱.fr n S).Λ _) (bl 𝔱 (0 : (𝔱.fr n S).Λ) x).1 := by
  have z := InductionComplexes.w_zero (g := g) (𝔱.fr n S) (RingHom.mem_ker.1 (h (Ideal.mem_span_singleton_self _)))
  apply blockCharacter_congr
  exact comp_eq z

theorem centralCharacter_eq_blockCharacter_zero (dp : S.IsDeep) (hb : b + D.N ≤ n + 1) {g : 𝕋 (OO W) D.K n →+* k} (ker : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g)
    (no : ∀ u, ‖(An.CentralUnits.ζ 𝔱.𝔫.X 𝔱.V.toPlaces u x).val‖ = 1) : (g.comp (𝔱.fr n S).x).comp (algebraMap _ _) (cw n S 𝔱 𝔱.V.set b (2 * D.b) x).1 =
      (g.comp (𝔱.fr n S).x).comp (algebraMap _ _) (bl 𝔱 (0 : (𝔱.fr n S).Λ) x).1 :=
  eq_of_stages (ArtinSoluble.PComplete.mem_maximalIdeal p _) _ fun R _ st φ su h => congrArg Units.val (a₁ := Units.map φ.toMonoidHom _) (a₂ := Units.map φ.toMonoidHom _) <| by
    have := ArtinSoluble.PComplete.of_isNilpotent st.nil
    have : IsLocalRing R := by cases st; assumption
    have := IsLocalHom.of_surjective φ su
    have := InductionComplexes.isScal_ultra (p := p) W
    have : IsScal p (OO W) := InductionComplexes.isScal_ultra (ArtinSoluble.UltraRing W)
    let _ := (φ.comp (algebraMap ℤ_[p] _)).toAlgebra
    let δ (i : Fin D.N) := (Units.map φ.toMonoidHom).comp ((𝔱.fr n S).y.δ (sh b i))
    let ψ := Units.map (algebraMap ℤ_[p] R).toMonoidHom
    let z (u i) (γ : D.K.G) : Rˣ := δ i (S.loc (𝔱.V.idx u).1.1.place γ) ^ cond (𝔱.V.s u) (1 : ℤ) (-1) * ψ (D.K.ε γ ^ (-D.h i))
    rw [bl, An.CentralUnits.map_sc, map_centralCharacter_eq_weight st.nil φ 𝔱.V.set_le δ (fun _ _ => rfl) 0, φ.map_zero]
    refine An.CentralUnits.sc_ord _ _ _ _ _ _ (𝔱.V.isOrd dp _ δ (fun i a u => (𝔱.fr n S).small.δ (sh b i) a (.of_map φ _ (by rwa [map_sub, map_one])))
      (fun u i => z u i (frob (𝔱.V.idx u).1.1)) (fun u i γ => ⟨fun m => ?_, congrArg fun γ => (z u i γ).1⟩) 0) no
    have e : δ i (S.loc (𝔱.V.idx u).1.1.place γ.1) = ψ (D.K.ε γ.1 ^ (cond (𝔱.V.s u) 1 (-1) * D.h i)) := 
      Units.ext (h _ _ (comp_eq (InductionComplexes.weights 𝔱 hb (𝔱.fr n S) ker u i γ m)) :)
    refine congrArg Units.val (a₁ := z u i γ.1) (a₂ := 1) ?_
    simp only [z, e]
    cases 𝔱.V.s u <;> simp

theorem algebraMap_delta_sh_eq (ω : NumberedSubdatum ν c a w) (i : StageIndex₂) (m x) :
    algebraMap _ (Sh.TruncatedStageRing ν.Λ i.1) ((𝔱.fr n S).y.δ (sh c m) (𝔱.𝔫.toH S x)).1 = ((ω.y.st.at_ i).δ m (𝔱.𝔫.toH S x)).1 := by
  change _ = algebraMap ν.Λ _ (ω.y.δ m _).1
  rw [← ArtinAllFields.EF.Sh.HomotopyMultiplicities.part_wild_lim_eq_wildPartLimit, ω.δ, ν.same.δ]; rfl

theorem map_cw_eq_wt_chrs (ω : NumberedSubdatum ν c a w) (i : StageIndex₂) (wi : ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔱.𝔫.K)ᶜ x = 1) :
    Units.map (algebraMap _ (Sh.TruncatedStageRing ν.Λ i.1)).toMonoidHom (cw n S 𝔱 (ArtinAllFields.Cx.wild p _) c a x) = 𝔱.𝔫.X.wt (𝔱.𝔫.lev S i.2) (𝔱.𝔫.stageCharacter₂ ω.y.st i) fun _ => x := by
  rw [map_centralCharacter_eq_weight (ω.ok.ring _).nil _ subset_rfl _ (algebraMap_delta_sh_eq ω i) i.2, ← ArtinAllFields.Cx.part_mul_compl (ArtinAllFields.Cx.wild p 𝔱.𝔫.K) x, wi, mul_one]
  simp only [ArtinAllFields.Cx.BorelIwasawa.wt_apply, ArtinAllFields.Cx.part_part, Set.inter_self, Set.inter_eq_right.2 (𝔱.𝔫.isLev S i.2).2]; rfl

theorem centralWeight_mul_eq_prod_delta (wi : ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔱.𝔫.K)ᶜ x = 1) : ((cw n S 𝔱 (ArtinAllFields.Cx.wild p _) c a)⁻¹ x).1 * algebraMap ℤ_[p] _ (MC.cenWt 𝔱.𝔫 a x).1 =
    ∏ i : Fin (a + 1), ((𝔱.fr n S).y.δ (sh c i) (𝔱.𝔫.toH S x)).1 := by
  have e := ArtinAllFields.Cx.part_mul_compl (ArtinAllFields.Cx.wild p 𝔱.𝔫.K) x
  rw [wi, mul_one] at e
  have key {R : Type} [CommRing R] [Algebra ℤ_[p] R] (δ : Fin (a + 1) → _ →* Rˣ) : (𝔱.𝔫.X.wt (ArtinAllFields.Cx.wild p _) δ fun _ => x)⁻¹ *
      Units.map (algebraMap ℤ_[p] R).toMonoidHom (𝔱.𝔫.X.wt (ArtinAllFields.Cx.wild p _) 1 fun _ : Fin (a + 1) => x) = ∏ i, δ i x := by
    have ep (T) : Units.map (algebraMap ℤ_[p] R).toMonoidHom (ArtinAllFields.Cx.eps p T ℤ_[p] x) = ArtinAllFields.Cx.eps p T R x := rfl
    simp only [ArtinAllFields.Cx.BorelIwasawa.wt_apply, e, Pi.one_apply, MonoidHom.one_apply, one_mul, map_prod, map_inv, map_mul, map_pow, ep]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [inv_inv, mul_assoc (δ i x), mul_inv_cancel_right]
  exact (congrArg Units.val (key fun i => ((𝔱.fr n S).y.δ (sh c i)).comp (𝔱.𝔫.toH S))).trans (Units.coe_prod ..)

theorem dvd_blockCharacter_sub_zero (v : (𝔱.fr n S).Λ) (x) : v ∣ (bl 𝔱 v x).1 - (bl 𝔱 (0 : (𝔱.fr n S).Λ) x).1 := by
  have e {R : Type} [CommRing R] [ArtinSoluble.PComplete p R] (v : R) (u) (j : An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* R) (z) :
      Ideal.Quotient.mk (.span {v}) (An.CentralUnits.wp (𝔱.V.s u) j v (InductionComplexes.two_lt D) z) = Ideal.Quotient.mk _ 1 := letI := (Polynomial.eval₂RingHom j v).toAlgebra
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (dvd_trans (by simp [RingHom.algebraMap_toAlgebra]) (An.mul_X_dvd_wpow_sub_one (s := 𝔱.V.s u) (R := R) (InductionComplexes.two_lt D) z)))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  simp only [bl, An.CentralUnits.sc_val, map_prod, map_mul, e, An.CentralUnits.wp_zero]

theorem dvd_ratio {A G : Type} [CommRing A] [Group G] (O α β : G →* Aˣ) (x) {v : A} (c) (h : v ∣ (β x).1 - (α x).1) : v ∣ ((O * α / β) x).1 * c - (O x).1 * c :=
  h.trans ⟨-((O x).1 * c * (β x)⁻¹.1), by
    rw [MonoidHom.div_apply, MonoidHom.mul_apply, div_eq_mul_inv, Units.val_mul, Units.val_mul]; linear_combination (O x).1 * c * (β x).mul_inv⟩

end CentralCharacters₂

set_option maxHeartbeats 600000 in
open CentralCharacters₂ in
variable (𝔱) in
theorem exists_cen (dp : S.IsDeep) (hS : S.Large) (n c a b : ℕ) (w : Bool) {Z : Type} [CommGroup Z] [TopologicalSpace Z] [CompactSpace Z]
    (e : Z →* (ArtinAllFields.Cx.Af 𝔱.𝔫.K)ˣ) (cont : Continuous e) (wi : ∀ z, ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔱.𝔫.K)ᶜ (e z) = 1) :
    ∃ (χ₀ : Z →* (𝔱.fr n S).Λˣ) (χ : Test → Z →* (𝔱.fr n S).Λˣ),
      (∀ z, (.X (𝔱.fr n S).w : (𝔱.fr n S).Λ) ∣ (χ₀ z).1 * algebraMap ℤ_[p] _ (MC.cenWt 𝔱.𝔫 a (e z)).1 - ∏ i : Fin (a + 1), ((𝔱.fr n S).y.δ (sh c i) (𝔱.𝔫.toH S (e z))).1) ∧
      (∀ j, IsLocallyConstant fun z => algebraMap _ (Sh.TruncatedStageRing (𝔱.fr n S).Λ j) (χ₀ z).1) ∧
      ∀ t, (∀ j, IsLocallyConstant fun z => algebraMap _ (Sh.TruncatedStageRing (𝔱.fr n S).Λ j) (χ t z).1) ∧
      (∀ (k : Type) [Field k] [CharZero k] (g : 𝕋 (OO W) D.K n →+* k), (w → t.ideal W n (c + b) S ≤ RingHom.ker g) →
        ∀ z, g ((𝔱.fr n S).ι (ultraLimitHom _ fun _ => (χ₀ z).1)) = g ((𝔱.fr n S).ι (ultraLimitHom _ fun _ => (χ t z).1))) ∧
      ∀ (k : Type) [Field k] (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (f : OO ν.Λ →+* k) (ω : NumberedSubdatum ν c a w) {Y op 𝒵}, ω.IsFac f b t Y op 𝒵 → ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, ∀ z,
        (e z, algebraMap _ (Sh.TruncatedStageRing ν.Λ i.1) (χ t z).1) ∈ 𝒵 i := by
  let O := (cw n S 𝔱 (ArtinAllFields.Cx.wild p _) c a)⁻¹
  have mO : O ∈ smooth n S 𝔱 := Subgroup.inv_mem _ (cw_mem_smooth dp subset_rfl)
  have sm {χ} (m : χ ∈ smooth n S 𝔱) (j) : IsLocallyConstant fun z => algebraMap _ (Sh.TruncatedStageRing (𝔱.fr n S).Λ j) (χ.comp e z).1 := ((m j).comp_continuous cont).comp Units.val
  have no := An.CentralUnits.norm_ζ 𝔱.𝔫.X 𝔱.V.toPlaces e cont
  have ord {ν : NumberedSplittingAlgebra (𝔱.fr n S)} (ω : NumberedSubdatum ν c a w) (i : StageIndex₂) (z) : (e z, algebraMap _ (Sh.TruncatedStageRing ν.Λ i.1) (O (e z)).1) ∈ 𝔱.𝔫.ordinaryCentralChars ω.y.st i := by
    have := An.CentralUnits.hasCen_ord 𝔱.𝔫.X (S := 𝔱.𝔫.lev S i.2) (δ := 𝔱.𝔫.stageCharacter₂ ω.y.st i) (x := e z)
    rwa [← map_cw_eq_wt_chrs ω i (wi z)] at this
  obtain out | fit := em' (w ∧ c + b + D.N ≤ n + 1)
  · refine ⟨O.comp e, fun _ => O.comp e, fun z => by rw [MonoidHom.comp_apply, centralWeight_mul_eq_prod_delta (wi z), sub_self]; exact dvd_zero _,
      sm mO, fun t => ⟨sm mO, fun _ _ _ _ _ _ => rfl, fun k _ ν f ω _ _ _ h => ?_⟩⟩
    induction h with
    | ord => exact .of_forall (ord ω)
    | blk _ hw h => exact (out ⟨hw, by have := ω.le; omega⟩).elim
  let B := cw n S 𝔱 𝔱.V.set (c + b) (2 * D.b)
  let v : (𝔱.fr n S).Λ := .X (𝔱.fr n S).w
  refine ⟨(O * bl 𝔱 (0 : (𝔱.fr n S).Λ) / bl 𝔱 v).comp e, fun t => (if t = .ord then O else O * B / bl 𝔱 (if t = .crit then v else 0)).comp e,
    fun z => by rw [MonoidHom.comp_apply, ← centralWeight_mul_eq_prod_delta (wi z)]; exact dvd_ratio O _ _ _ _ (dvd_blockCharacter_sub_zero v (e z)),
    sm (Subgroup.div_mem _ (Subgroup.mul_mem _ mO (blockCharacter_mem_smooth dp _)) (blockCharacter_mem_smooth dp _)), fun t => ⟨sm ?_, fun k _ _ g ker z => ?_, fun k _ ν f ω _ _ _ h => .of_forall fun i z => ?_⟩⟩
  · split; exacts [mO, Subgroup.div_mem _ (Subgroup.mul_mem _ mO (cw_mem_smooth dp 𝔱.V.set_le)) (blockCharacter_mem_smooth dp _)]
  · have ker := ker fit.1
    have h₁ (h) := centralCharacter_eq_blockCharacter_zero (g := g) dp fit.2 h (no z)
    have h₂ (h) := bl_weight_variable_eq_bl_zero (𝔱 := 𝔱) (S := S) (g := g) h (e z)
    have E (y) : g ((𝔱.fr n S).ι (ultraLimitHom _ fun _ => y)) = (g.comp (𝔱.fr n S).x).comp (algebraMap (𝔱.fr n S).Λ _) y := by rw [RingHom.comp_apply, RingHom.comp_apply, InductionComplexes.x_const]
    rw [E, E]
    generalize (g.comp (𝔱.fr n S).x).comp (algebraMap (𝔱.fr n S).Λ _) = γ at h₁ h₂
    cases t <;> simp only [reduceCtorEq, if_true, if_false, MonoidHom.comp_apply, MonoidHom.div_apply, MonoidHom.mul_apply] <;>
      simp only [div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv]
    · rw [h₂ (le_sup_right.trans ker), mul_inv_cancel_right₀ ((Units.isUnit _).map γ).ne_zero]
    · rw [h₂ (le_sup_right.trans ker), h₁ (le_sup_left.trans ker)]
    · rw [h₁ ker]
  induction h with
  | ord => simp only [if_true]; exact ord ω i z
  | @blk t ne _ h =>
    have nil := (ω.ok.ring i.1).nil
    have := ArtinSoluble.PComplete.of_isNilpotent nil
    let φ := algebraMap (𝔱.fr n S).Λ (Sh.TruncatedStageRing ν.Λ i.1)
    let ξ := sc 𝔱.𝔫.X 𝔱.V.toPlaces 𝔱.V.𝒱 𝔱.V.k (InductionComplexes.two_lt D) (fun u => (algebraMap W _).comp (𝔱.j u)) (φ (if t = .crit then v else 0))
    have e₁ : Units.map φ.toMonoidHom (bl 𝔱 (if t = .crit then v else 0) (e z)) = ξ (e z) := by
      have : φ.comp (algebraMap W _) = algebraMap W _ := RingHom.ext fun x => congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1)) (IsScalarTower.algebraMap_apply W (𝔱.fr n S).Λ ν.Λ x).symm
      rw [bl, An.CentralUnits.map_sc]; simp only [← RingHom.comp_assoc, this, ξ]
    have e₂ : Units.map φ.toMonoidHom (B (e z)) = 𝔱.𝔫.X.wt 𝔱.V.set (fun m : Fin D.N => 𝔱.𝔫.stageCharacter₂ ω.y.st i ⟨b + m, by omega⟩) fun _ => e z :=
      map_centralCharacter_eq_weight nil φ 𝔱.V.set_le (fun m : Fin D.N => (ω.y.st.at_ i).δ ⟨b + m, by omega⟩) (fun m x => by rw [← algebraMap_delta_sh_eq]; simp only [sh, add_assoc, φ]) _ _
    have eq : (EF.Op.Bd.parChar 𝔱.𝔫.X (𝔱.𝔫.lev S i.2) (𝔱.𝔫.stageCharacter₂ ω.y.st i) (block 𝔱 h) ξ⁻¹ (e z))⁻¹ =
        Units.map φ.toMonoidHom ((O * B / bl 𝔱 (if t = .crit then v else 0)) (e z)) := by
      rw [block, An.CentralUnits.parChar_eq _ _ h (𝔱.V.set_le.trans (𝔱.𝔫.isLev S _).2), ← map_cw_eq_wt_chrs ω i (wi z), ← e₂]
      simp only [O, MonoidHom.div_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, map_div, map_mul, map_inv, e₁]
      simp only [div_eq_mul_inv, mul_inv, inv_inv, φ]
    simp only [if_neg ne]
    intro d
    have := An.CentralUnits.hasCen_ind _ (EF.Op.Bd.acts_par 𝔱.𝔫.X (𝔱.𝔫.isChar ω.ok i) cont wi (B := block 𝔱 h) (Set.finite_range _) (V := (ν.test (c + b) t i).X d) (ξ := ξ⁻¹)
      ((An.CentralUnits.smooth_sc _ _ 𝔱.V.𝒱 _ _ _ _ nil : IsLocallyConstant ξ).comp_continuous cont).inv fun z => by
        rw [MonoidHom.inv_apply, ← ξ.map_inv]
        cases t <;> simp only [ξ, reduceCtorEq, if_true, if_false, map_zero]
        exacts [(ne rfl).elim, An.CentralUnits.sc_comp _ _ _ _ _ _ nil (no z) _ _ d, An.CentralUnits.sc_crit _ _ _ _ _ _ _ nil (no z) _ _ d]) (𝔱.𝔫.isLev S i.2) (wi z)
    rwa [eq] at this

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
