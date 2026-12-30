import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.PairValue
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.Basic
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

section rigidAux
def rOf (χ₁ : Chars 𝒯.G C) : u.K.fixingSubgroup →ₜ* Matrix Unit Unit C := Crys.CrystallineNaturality.tws (χ₁.comp 𝒯.π) 1

def δOf (χ₁ : Chars 𝒯.G C) : u.Kˣ →ₜ* Cˣ := χ₁.comp (onUnits 𝒯.π)

theorem rOf_galK (χ₁ : Chars 𝒯.G C) (w : Blk.weil u.K) : rOf χ₁ (weilToGalois w) = Blk.ofChar (δOf χ₁) w := by
  ext a b
  simp [rOf, δOf, Blk.ofChar, Blk.onUnits_recip]
  rfl

variable (t) in
def wOf [IsLocalHom (baseCoefficientHom j)] {Fr : Blk.Frame u.K} {D : Blk.Bd Fr} (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (ι : 𝕆 R →+* C)
    (χ₁ : Chars 𝒯.G C) (σ : Emb p u.K) : u.K.fixingSubgroup → Unit → C :=
  fun g _ => ∑ l, 𝒯.E.val (ι.comp (baseCoefficientHom j)) (H.m σ l) χ₁ * L.ev (ι.comp (baseCoefficientHom j)) (H.z l g) χ₁

def φOf [IsLocalHom (baseCoefficientHom j)] {Fr : Blk.Frame u.K} {D : Blk.Bd Fr} (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (ι : 𝕆 R →+* C)
    (χ₁ : Chars 𝒯.G C) (σ : Emb p u.K) (z : u.K.fixingSubgroup → Unit → C) : C :=
  ∑ g ∈ (H.c σ).support, 𝒯.E.val (ι.comp (baseCoefficientHom j)) (H.c σ g) χ₁ * z g ()

theorem exists_character_comp_eq {ι : 𝕆 R →+* C} (hι : IsPoint ι) {δ : 𝒯.G →* (𝕆 R)ˣ} (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) :
    ∃ χ₀ : Chars 𝒯.G C, ∀ g, ι (δ g : 𝕆 R) = (χ₀ g : C) := by
  have : IsTopologicalGroup 𝒯.G := by have z : IsFiniteZpModule p 𝒯.G := inferInstance; cases z; infer_instance
  have c : Continuous (ι.toMonoidHom.comp ((Units.coeHom _).comp δ)) := continuous_of_continuousAt_one _ <| Metric.tendsto_nhds.2 fun ε pos => by
    obtain ⟨M, ρ, a, b, h⟩ := hι
    obtain ⟨k, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
    obtain ⟨U, m⟩ := Iwasawa.AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p (𝕆 R)) hh k
    filter_upwards [U.mem_nhds_one] with g i
    simpa [dist_eq_norm] using (h k _ (m g i)).trans_lt l
  exact ⟨⟨(Units.map ι.toMonoidHom).comp δ, Units.isEmbedding_val₀.continuous_iff.2 c⟩, fun _ => rfl⟩

theorem hs_val [IsLocalHom (baseCoefficientHom j)] {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (es : Half u × Unit ≃ cmType u.K !t) {χ₀ : Chars 𝒯.G C}
    (hχ₀ : ∀ g, ι (δ g : 𝕆 R) = (χ₀ g : C)) :
    ∀ᶠ χ' in 𝒯.E.near C, ∀ l z, (hsAt t (j := j) hh H es ι χ' l).val z = φOf (j := j) H ι (χ₀ * χ') (hsIdx t es l) z := by
  letI : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have key : ∀ σ, ∀ᶠ χ' in 𝒯.E.near C, ∀ g ∈ (H.c σ).support,
      𝒯.E.val ι (𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c σ g))) χ' = 𝒯.E.val (ι.comp (baseCoefficientHom j)) (H.c σ g) (χ₀ * χ') := by
    intro σ
    rw [Filter.eventually_all_finset]
    intro g _
    have o : (H.c σ g).IsOver := H.over_c σ g
    filter_upwards [Edge.val_twist (C := C) 𝒯.E pt.point δ hh χ₀ (fun g => by simp [hχ₀]) (Edge.isOver_map (baseCoefficientHom j) _ o),
      near_mul 𝒯.E χ₀ (Edge.val_spec (C := C) 𝒯.E pt.point (baseCoefficientHom j) o)] with χ' a b
    rw [a]; exact b
  filter_upwards [Filter.eventually_all.2 key] with χ' hk l z
  have e1 : hsAt t (j := j) hh H es ι χ' l = ∑ g ∈ (H.c (hsIdx t es l)).support,
      Finsupp.single (g, ()) (𝒯.E.val (ι.comp (baseCoefficientHom j)) (H.c (hsIdx t es l) g) (χ₀ * χ')) := by
    unfold hsAt; exact Finset.sum_congr rfl fun g hg => by rw [hk _ g hg]
  rw [e1, φOf, Form.val, ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.sum_single_index (zero_mul _)]

theorem w_point [IsLocalHom (baseCoefficientHom j)] {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) :
    ∀ᶠ χ₁ in 𝒯.E.near C, ∀ τ, wOf (j := j) H ι χ₁ τ ∈ Blk.cocycles (rOf χ₁) ∧
      Blk.ofGal (Blk.ofChar (δOf χ₁)) (wOf (j := j) H ι χ₁ τ) = D.h (δOf χ₁) τ := by
  letI : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have hp : IsPoint (ι.comp (baseCoefficientHom j)) := pt.point.comp (baseCoefficientHom j)
  have hj : ∀ a, (ι.comp (baseCoefficientHom j)) (CharacterCase.CharacterBoundary.unr u.K a) = algebraMap (PadicAlgCl p) C (a : PadicAlgCl p) := fun a => by
    rw [RingHom.comp_apply, pt.wi, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C]; rfl
  have hmul : ∀ l g g', H.z l (g * g') = H.z l g + Iwasawa.of _ (𝒯.π g) * H.z l g' := fun l g g' => by
    have := congrFun ((H.memCocycleFam l).mul g g') ()
    simpa [MatRep.tensor, CharacterCase.locUniv, MatRep.ofChar, Matrix.mulVec, dotProduct] using this
  have hcont : ∀ l, IsCont (Iwasawa (CompletedUnramifiedIntegers p u.K) 𝒯.G) fun g => H.z l g := fun l => (H.memCocycleFam l).cont.map (LinearMap.proj ())
  filter_upwards [H.val C (ι.comp (baseCoefficientHom j)) hp hj] with χ₁ hv τ
  refine ⟨⟨?_, fun g g' => ?_⟩, hv (δOf χ₁) (fun _ => rfl) τ⟩
  · refine continuous_pi fun _ => continuous_finsetSum _ fun l _ => continuous_const.mul ?_
    have := CohomologyPosition.BoundarySplittingRank.continuous_of (hp.isPoint_evHom χ₁) (hcont l)
    simpa [IsPoint.evHom_apply] using this
  · have e : ∀ x y : Iwasawa (CompletedUnramifiedIntegers p u.K) 𝒯.G, L.ev (ι.comp (baseCoefficientHom j)) (x + Iwasawa.of _ (𝒯.π g) * y) χ₁ =
        L.ev (ι.comp (baseCoefficientHom j)) x χ₁ + (χ₁ (𝒯.π g) : C) * L.ev (ι.comp (baseCoefficientHom j)) y χ₁ := fun x y => by
      rw [← hp.evHom_apply, map_add, map_mul, hp.evHom_apply, hp.evHom_apply, hp.evHom_apply, ev_of]
      simp
    have h1 : ((1 : u.K.fixingSubgroup →ₜ* Matrix Unit Unit C) g) = 1 := rfl
    funext i
    simp only [wOf, Pi.add_apply, rOf, Crys.CrystallineNaturality.twistedMatRep_apply, ContinuousMonoidHom.comp_toFun, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, hmul, e]
    rw [h1, Matrix.one_mulVec]
    simp only [wOf]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by first | ring | (simp; ring)

theorem dual_point [IsLocalHom (baseCoefficientHom j)] {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) :
    ∀ᶠ χ₁ in 𝒯.E.near C, ∀ σ τ, φOf (j := j) H ι χ₁ σ (wOf (j := j) H ι χ₁ τ) = if σ = τ then 1 else 0 := by
  letI : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have hp : IsPoint (ι.comp (baseCoefficientHom j)) := pt.point.comp (baseCoefficientHom j)
  refine Filter.eventually_all.2 fun σ => Filter.eventually_all.2 fun τ => ?_
  set s := (Finset.univ : Finset (Fin H.n)) ×ˢ (H.c σ).support with hs
  have flat : ∑ l, H.m τ l * ArtinSoluble.C.Gal.val (H.c σ) (algebraMap _ _ ∘ H.z l) =
      ∑ q ∈ s, H.m τ q.1 * (H.c σ q.2 * algebraMap _ (𝒯.E.𝔸 (CompletedUnramifiedIntegers p u.K)) (H.z q.1 q.2)) := by
    rw [hs, Finset.sum_product]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ArtinSoluble.C.Gal.val, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [smul_eq_mul]; rfl
  have ov : ∀ q ∈ s, (H.m τ q.1 * (H.c σ q.2 * algebraMap _ (𝒯.E.𝔸 (CompletedUnramifiedIntegers p u.K)) (H.z q.1 q.2))).IsOver :=
    fun q _ => (H.over_m τ q.1).mul ((H.over_c σ q.2).mul (Bdry.isOver_algebraMap _))
  have hm : ∀ᶠ χ in 𝒯.E.near C, ∀ q ∈ s, 𝒯.E.val (ι.comp (baseCoefficientHom j)) (H.m τ q.1 * (H.c σ q.2 * algebraMap _ (𝒯.E.𝔸 (CompletedUnramifiedIntegers p u.K)) (H.z q.1 q.2))) χ =
      𝒯.E.val (ι.comp (baseCoefficientHom j)) (H.m τ q.1) χ * (𝒯.E.val (ι.comp (baseCoefficientHom j)) (H.c σ q.2) χ *
        𝒯.E.val (ι.comp (baseCoefficientHom j)) (algebraMap _ (𝒯.E.𝔸 (CompletedUnramifiedIntegers p u.K)) (H.z q.1 q.2)) χ) := by
    rw [Filter.eventually_all_finset]
    intro q _
    filter_upwards [Edge.val_mul (C := C) 𝒯.E hp (H.over_m τ q.1) ((H.over_c σ q.2).mul (Bdry.isOver_algebraMap _)),
      Edge.val_mul (C := C) 𝒯.E hp (H.over_c σ q.2) (Bdry.isOver_algebraMap (H.z q.1 q.2))] with χ a b
    rw [a, b]
  filter_upwards [Edge.val_sum (C := C) 𝒯.E hp s ov, hm, Edge.val_algebraMap (C := C) 𝒯.E hp] with χ₁ hsum hm' hal
  have lhs : φOf (j := j) H ι χ₁ σ (wOf (j := j) H ι χ₁ τ) = 𝒯.E.val (ι.comp (baseCoefficientHom j))
      (∑ q ∈ s, H.m τ q.1 * (H.c σ q.2 * algebraMap _ (𝒯.E.𝔸 (CompletedUnramifiedIntegers p u.K)) (H.z q.1 q.2))) χ₁ := by
    rw [hsum, Finset.sum_congr rfl hm', hs, Finset.sum_product, Finset.sum_comm]
    simp only [φOf, wOf, Finset.mul_sum, hal]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun l _ => by ring
  rw [lhs, ← flat, H.dual σ τ]
  split_ifs
  · have := hal 1; rw [map_one] at this; rw [this]; exact (hp.evHom_apply χ₁ 1).symm.trans (map_one _)
  · have := hal 0; rw [map_zero] at this; rw [this]; exact (hp.evHom_apply χ₁ 0).symm.trans (map_zero _)

theorem φ_add [IsLocalHom (baseCoefficientHom j)] {ι : 𝕆 R →+* C} {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (χ₁ : Chars 𝒯.G C) (σ : Emb p u.K) (z z' : u.K.fixingSubgroup → Unit → C) :
    φOf (j := j) H ι χ₁ σ (z + z') = φOf (j := j) H ι χ₁ σ z + φOf (j := j) H ι χ₁ σ z' := by
  simp only [φOf, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem φ_sum {α : Type} [IsLocalHom (baseCoefficientHom j)] {ι : 𝕆 R →+* C} {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (χ₁ : Chars 𝒯.G C) (σ : Emb p u.K) (s : Finset α) (a : α → C)
    (z : α → u.K.fixingSubgroup → Unit → C) :
    φOf (j := j) H ι χ₁ σ (∑ τ ∈ s, a τ • z τ) = ∑ τ ∈ s, a τ * φOf (j := j) H ι χ₁ σ (z τ) := by
  simp only [φOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem φ_bd [IsLocalHom (baseCoefficientHom j)] {ι : 𝕆 R →+* C} {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (χ₁ : Chars 𝒯.G C) (σ : Emb p u.K) (v : Unit → C) :
    φOf (j := j) H ι χ₁ σ (Crys.CrystallineNaturality.bd (rOf χ₁) v) = 0 := by
  refine Finset.sum_eq_zero fun g hg => ?_
  have h1 : χ₁ (𝒯.π g) = 1 := by
    have := Abelianization.commutator_subset_ker ((χ₁.comp 𝒯.π).toMonoidHom) (H.comm σ g hg)
    simpa [MonoidHom.mem_ker] using this
  simp [Crys.CrystallineNaturality.bd_apply, rOf, h1]

end rigidAux

theorem far_rigid {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → Form u.K.fixingSubgroup Unit (𝒯.E.𝔸 (𝕆 R))} {β : 𝒯.E.𝔸 (𝕆 R)} {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) {V : MatRep u.K.fixingSubgroup Unit C} (o : IsOrd V (fun _ => k))
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g)))
    (lh : IsLocalHom (baseCoefficientHom j)) (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (es : Half u × Unit ≃ cmType u.K !t)
    (hc : ∀ i g, c i (g, ()) = 𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (es i) g)))
    {T' : F.Lev} (dl : S.DeepLE T') (r : TameUnramifiedRetraction 𝒯 X S T')
    {e : Chars 𝒯.G C → cmType u.K t × Unit → u.K.fixingSubgroup → Unit → C} (ee : IsExps (𝒯 := 𝒯) t m V Fr (fun _ => k) e) :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, ∀ δ' : u.Kˣ →ₜ* Cˣ, (∀ s, (δ' (recip s) : C) = y.2 (𝒯.π (weilToGalois s)) * V (weilToGalois s) () ()) →
      ∀ x, CharacterCase.Ratio D t δ' x →
        (∀ i a, (hsAt t (j := j) hh H es ι y.2 (mv i)).val (e y.2 (rig u t a, ())) = 0) ∧
        (Matrix.of fun i a => (hsAt t (j := j) hh H es ι y.2 (top i)).val (e y.2 (rig u t a, ()))).det = x := by
  obtain ⟨χ₀, hχ₀⟩ := exists_character_comp_eq pt.point hh
  have nr : Tendsto Prod.snd (𝒯.far 𝔈 t C m) (𝒯.E.near C) := Torus.far_near
  have nr₁ : Tendsto (fun y => χ₀ * y.2) (𝒯.far 𝔈 t C m) (𝒯.E.near C) := (near_mul 𝒯.E χ₀).comp nr
  have hyp : ∀ᶠ y in 𝒯.far 𝔈 t C m, y.2 ∈ 𝒯.hyp t C m := by
    unfold Torus.far; exact Filter.mem_inf_of_right (Filter.mem_principal.2 fun y h => h.2.1)
  filter_upwards [hyp, nr (hs_val (j := j) (t := t) pt hh H es hχ₀), nr₁ (w_point (j := j) pt H), nr₁ (dual_point (j := j) pt H)]
    with y hy hsv hw hdu δ' hδ' x ⟨Mx, hMdet, hM⟩
  set χ₁ := χ₀ * y.2 with hχ₁
  have hVχ : ∀ g, V g () () = (χ₀ (𝒯.π g) : C) := fun g => by rw [hV, restrictToBase, RingHom.comp_apply, ← hδ, hχ₀]
  have hδeq : δ' = δOf χ₁ := by
    ext a
    obtain ⟨s, rfl⟩ := Blk.recip_surjective a
    rw [hδ', hVχ]; simp [δOf, hχ₁, Blk.onUnits_recip, mul_comm]
  subst hδeq
  have hr : ∀ w, rOf χ₁ (weilToGalois w) = Blk.ofChar (δOf χ₁) w := rOf_galK χ₁
  have hcoc : ∀ a, e y.2 (rig u t a, ()) ∈ Blk.cocycles (rOf χ₁) := by
    intro a
    have := (ee.pos y.2 hy (rig u t a, ())).1
    convert this using 2
    funext g; ext i j'
    simp [rOf, hχ₁, hVχ, Matrix.smul_apply, mul_comm]
  have hcl : ∀ a, Blk.ofGal (Blk.ofChar (δOf χ₁)) (e y.2 (rig u t a, ())) = ∑ τ, Mx (rig u t a) τ • Blk.ofGal (Blk.ofChar (δOf χ₁)) (wOf (j := j) H ι χ₁ τ.1) := by
    intro a
    have := ee.diag y.2 hy (rig u t a, ()) (δOf χ₁) hδ'
    simp only [CharacterCase.cl] at this
    rw [this, hM]
    exact Finset.sum_congr rfl fun τ _ => by rw [(hw τ.1).2]
  have ofGal0 : Blk.ofGal (Blk.ofChar (δOf χ₁)) (0 : u.K.fixingSubgroup → Unit → C) = 0 := by
    simpa using Crys.CrystallineNaturality.ofGal_bd hr (0 : Unit → C)
  have lin : ∀ (a : Half u) (s : Finset (cmType u.K t)),
      Blk.ofGal (Blk.ofChar (δOf χ₁)) (∑ τ ∈ s, Mx (rig u t a) τ • wOf (j := j) H ι χ₁ τ.1) =
        ∑ τ ∈ s, Mx (rig u t a) τ • Blk.ofGal (Blk.ofChar (δOf χ₁)) (wOf (j := j) H ι χ₁ τ.1) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using ofGal0
    | insert τ s hτ ih =>
      rw [Finset.sum_insert hτ, Finset.sum_insert hτ, Blk.ofGal_add hr (Submodule.smul_mem _ _ (hw τ.1).1)
        (Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (hw τ.1).1), Blk.ofGal_smul hr (hw τ.1).1, ih]
  have hval : ∀ σ a, φOf (j := j) H ι χ₁ σ (e y.2 (rig u t a, ())) = ∑ τ : cmType u.K t, Mx (rig u t a) τ * (if σ = τ.1 then 1 else 0) := by
    intro σ a
    have mem : (∑ τ : cmType u.K t, Mx (rig u t a) τ • wOf (j := j) H ι χ₁ τ.1) ∈ Blk.cocycles (rOf χ₁) :=
      Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (hw τ.1).1
    have e1 : Blk.ofGal (Blk.ofChar (δOf χ₁)) (e y.2 (rig u t a, ())) =
        Blk.ofGal (Blk.ofChar (δOf χ₁)) (∑ τ : cmType u.K t, Mx (rig u t a) τ • wOf (j := j) H ι χ₁ τ.1) := by
      rw [hcl, lin]
    obtain ⟨v, hv⟩ := Crys.CrystallineNaturality.exists_bd hr (hcoc a) mem e1
    rw [hv, φ_add, φ_bd, add_zero, φ_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [hdu σ τ.1]
  have top_idx : ∀ i, hsIdx t es (top i) = (rig u t i : Emb p u.K) := fun i => by
    unfold hsIdx; rw [dif_pos (show ((top i : Fin (2 * hu u)) : ℕ) < hu u from i.2)]; rfl
  have mv_idx : ∀ i, hsIdx t es (mv i) = (es (i, ()) : Emb p u.K) := fun i => by
    unfold hsIdx; rw [dif_neg (show ¬ ((mv i : Fin (2 * hu u)) : ℕ) < hu u by simp only [mv]; omega)]
    congr 3; ext; simp only [mv]; omega
  refine ⟨fun i a => ?_, ?_⟩
  · rw [hsv, mv_idx, hval]
    refine Finset.sum_eq_zero fun τ _ => ?_
    have h1 := τ.2; have h2 := (es (i, ())).2
    have : (es (i, ()) : Emb p u.K) ≠ τ.1 := fun h => by
      rw [h] at h2; simp [cmType] at h1 h2; rw [h1] at h2; simp at h2
    simp [this]
  · rw [← hMdet]
    have : (Matrix.of fun i a => (hsAt t (j := j) hh H es ι y.2 (top i)).val (e y.2 (rig u t a, ()))) = (Mx.submatrix (rig u t) (rig u t)).transpose := by
      ext i a
      rw [Matrix.of_apply, hsv, top_idx, hval, Matrix.transpose_apply, Matrix.submatrix_apply]
      rw [Finset.sum_eq_single (rig u t i) (fun τ _ hτ => by rw [if_neg (fun h => hτ (Subtype.ext h.symm)), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
    rw [this, Matrix.det_transpose, Matrix.det_submatrix_equiv_self]

end ArtinAllFieldsProofs.RankOneLaplace
