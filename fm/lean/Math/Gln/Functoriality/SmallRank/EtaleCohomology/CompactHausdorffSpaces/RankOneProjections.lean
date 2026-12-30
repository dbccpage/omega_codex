import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace UniformisedCohomology
namespace RankOneProjectionSpace₂
variable (M : ℕ)
def ComplexUnitVectors : Set (Fin (M + 1) → ℂ) := {v | ∑ i, Complex.normSq (v i) = 1}
def projectionOntoLine (v : Fin (M + 1) → ℂ) : Fin (M + 1) → Fin (M + 1) → ℂ := fun i j => v i * star (v j)
def PrjSet : Set (Fin (M + 1) → Fin (M + 1) → ℂ) := projectionOntoLine M '' ComplexUnitVectors M
abbrev RankOneProjectionSpace : Type := PrjSet M

theorem sph_compact : IsCompact (ComplexUnitVectors M) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (continuous_finsetSum _ fun i _ =>
    Complex.continuous_normSq.comp (continuous_apply i)) continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : Fin (M + 1) → ℂ)) (r := 1)).subset fun v hv => ?_)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : Complex.normSq (v i) ≤ 1 := (hv : _ = _) ▸
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [norm_nonneg (v i), Complex.normSq_eq_norm_sq (v i)]

theorem prj_cont : Continuous (projectionOntoLine M) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_apply i).mul (continuous_apply j).star

instance : CompactSpace (RankOneProjectionSpace M) := isCompact_iff_compactSpace.1 ((sph_compact M).image (prj_cont M))
instance : CHaus (RankOneProjectionSpace M) := {}

def entry (i j : Fin (M + 1)) : C(RankOneProjectionSpace M, ℂ) :=
  ⟨fun P => P.1 i j, (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)⟩

variable {M}
theorem rankOne {P} (h : P ∈ PrjSet M) (i j k l : Fin (M + 1)) : P i j * P k l = P i l * P k j := by
  obtain ⟨v, -, rfl⟩ := h; simp only [projectionOntoLine]; ring

theorem herm {P} (h : P ∈ PrjSet M) (i j : Fin (M + 1)) : P j i = star (P i j) := by
  obtain ⟨v, -, rfl⟩ := h; simp only [projectionOntoLine, star_mul, star_star]

theorem trOne {P} (h : P ∈ PrjSet M) : ∑ i, P i i = 1 := by
  obtain ⟨v, hv, rfl⟩ := h
  simp only [projectionOntoLine, Complex.star_def, Complex.mul_conj]
  rw [← Complex.ofReal_sum, (hv : _ = _), Complex.ofReal_one]

theorem sum_one {v : Fin (M + 1) → ℂ} (hv : v ∈ ComplexUnitVectors M) : ∑ m, v m * star (v m) = 1 := by
  simp only [Complex.star_def, Complex.mul_conj]
  rw [← Complex.ofReal_sum, (hv : _ = _), Complex.ofReal_one]

theorem recon {P} (h : P ∈ PrjSet M) (j : Fin (M + 1)) (hj : P j j ≠ 0) (k l : Fin (M + 1)) :
    P k l = P k j / P j j * star (P l j / P j j) / ∑ m, P m j / P j j * star (P m j / P j j) := by
  obtain ⟨v, hv, rfl⟩ := h
  have h1 := sum_one hv
  simp only [projectionOntoLine] at hj ⊢
  have hc : v j ≠ 0 := left_ne_zero_of_mul hj
  have hc' : star (v j) ≠ 0 := right_ne_zero_of_mul hj
  have e : ∀ m, v m * star (v j) / (v j * star (v j)) = v m / v j := fun m => by field_simp
  simp only [e, star_div₀]
  have h2 : ∑ m, v m / v j * (star (v m) / star (v j)) = 1 / (v j * star (v j)) := by
    rw [← h1, Finset.sum_div]; congr 1; ext m; field_simp
  rw [h2]; field_simp

theorem exists_prj (j : Fin (M + 1)) (a : Fin (M + 1) → ℂ) (ha : a j = 1) :
    ∃ P ∈ PrjSet M, P j j ≠ 0 ∧ ∀ k, P k j / P j j = a k := by
  set s : ℝ := ∑ m, Complex.normSq (a m)
  have hs : 1 ≤ s := by
    have := Finset.single_le_sum (fun m _ => Complex.normSq_nonneg (a m)) (Finset.mem_univ j)
    rwa [ha, Complex.normSq_one] at this
  set c : ℂ := (Real.sqrt s : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith)).ne'
  have hcs : star c = c := Complex.conj_ofReal _
  have hn : Complex.normSq c = s := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith)]
  refine ⟨projectionOntoLine M fun m => a m / c, ⟨_, ?_, rfl⟩, ?_, fun k => ?_⟩
  · change ∑ m, Complex.normSq (a m / c) = 1
    simp only [Complex.normSq_div, hn, ← Finset.sum_div]
    exact div_self (by linarith)
  · simp only [projectionOntoLine, ha, star_div₀, hcs, star_one]
    field_simp
    exact one_div_ne_zero (pow_ne_zero 2 hc)
  · simp only [projectionOntoLine, ha, star_div₀, hcs, star_one]
    field_simp

def idxR : Fin ((M + 1) * (M + 1) * 2) ≃ (Fin (M + 1) × Fin (M + 1)) × Fin 2 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
def rCoord (P : RankOneProjectionSpace M) (q : (Fin (M + 1) × Fin (M + 1)) × Fin 2) : ℝ :=
  if q.2 = 0 then (P.1 q.1.1 q.1.2).re else (P.1 q.1.1 q.1.2).im

def realCoordinateEmbedding : C(RankOneProjectionSpace M, Fin ((M + 1) * (M + 1) * 2) → ℝ) :=
  ⟨fun P n => rCoord P (idxR n), continuous_pi fun n => by
      unfold rCoord
      split_ifs
      · exact Complex.continuous_re.comp (entry M _ _).continuous
      · exact Complex.continuous_im.comp (entry M _ _).continuous⟩

theorem emb_inj : Function.Injective (realCoordinateEmbedding (M := M)) := by
  intro P Q h
  apply Subtype.ext
  funext i j
  have h0 := congrFun h (idxR.symm ((i, j), 0))
  have h1 := congrFun h (idxR.symm ((i, j), 1))
  simp only [realCoordinateEmbedding, ContinuousMap.coe_mk, Equiv.apply_symm_apply, rCoord] at h0 h1
  exact Complex.ext (by simpa using h0) (by simpa using h1)

end RankOneProjectionSpace₂
end UniformisedCohomology
end
end
section
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCohomology
namespace CharacterSpaceFibres
variable {T : Type} [TopologicalSpace T] [CHaus T] {B : Type} [CommRing B] (α : C(T, ℂ) →+* B)

def chiSet : Set (B → ℂ) :=
  {g | g 1 = 1 ∧ (∀ x y, g (x * y) = g x * g y) ∧ (∀ x y, g (x + y) = g x + g y) ∧
    ∀ c : ℂ, g (α (algebraMap ℂ C(T, ℂ) c)) = c}

abbrev Chi : Type := chiSet α

variable {α}

def hom (χ : Chi α) : B →+* ℂ where
  toFun := χ.1
  map_one' := χ.2.1
  map_mul' := χ.2.2.1
  map_zero' := by
    have h := χ.2.2.2.1 0 0
    simpa using h
  map_add' := χ.2.2.2.1

theorem hom_apply (χ : Chi α) (b : B) : hom χ b = χ.1 b := rfl

def ofHom (ψ : B →+* ℂ) (h : ∀ c : ℂ, ψ (α (algebraMap ℂ C(T, ℂ) c)) = c) : Chi α :=
  ⟨ψ, map_one ψ, map_mul ψ, map_add ψ, h⟩

theorem hom_ofHom (ψ : B →+* ℂ) (h : ∀ c : ℂ, ψ (α (algebraMap ℂ C(T, ℂ) c)) = c) :
    hom (ofHom ψ h) = ψ := by
  ext b; rfl

theorem hom_injective : Function.Injective (hom (α := α)) := by
  intro χ χ' h
  apply Subtype.ext
  funext b
  exact DFunLike.congr_fun h b

theorem exists_pt (χ : Chi α) : ∃ t : T, ∀ a : C(T, ℂ), χ.1 (α a) = a t := by
  let A : C(T, ℂ) →ₐ[ℂ] ℂ :=
    { (hom χ).comp α with commutes' := fun c => χ.2.2.2.2 c }
  let c := WeakDual.CharacterSpace.equivAlgHom.symm A
  obtain ⟨t, ht⟩ := (WeakDual.CharacterSpace.continuousMapEval_bijective T ℂ).2 c
  refine ⟨t, fun a => ?_⟩
  have h := DFunLike.congr_fun ht a
  rw [WeakDual.CharacterSpace.continuousMapEval_apply_apply] at h
  rw [h]
  rfl

def pt (χ : Chi α) : T := (exists_pt χ).choose

theorem pt_spec (χ : Chi α) (a : C(T, ℂ)) : χ.1 (α a) = a (pt χ) := (exists_pt χ).choose_spec a

theorem eval_injective : Function.Injective fun (t : T) (a : C(T, ℂ)) => a t := by
  intro t t' h
  apply (WeakDual.CharacterSpace.continuousMapEval_bijective T ℂ).1
  ext a
  simpa [WeakDual.CharacterSpace.continuousMapEval_apply_apply] using congr_fun h a

theorem pt_continuous : Continuous (pt (α := α)) := by
  have hc : Continuous fun (t : T) (a : C(T, ℂ)) => a t :=
    continuous_pi fun a => a.continuous
  have hi := (hc.isClosedEmbedding eval_injective).isInducing
  rw [hi.continuous_iff]
  refine continuous_pi fun a => ?_
  have : (fun χ : Chi α => a (pt χ)) = fun χ => χ.1 (α a) := by
    funext χ; exact (pt_spec χ a).symm
  change Continuous fun χ : Chi α => a (pt χ)
  rw [this]
  exact (continuous_apply _).comp continuous_subtype_val

theorem isClosed_chiSet : IsClosed (chiSet α) := by
  have h1 : IsClosed {g : B → ℂ | g 1 = 1} := isClosed_eq (continuous_apply _) continuous_const
  have h2 : IsClosed {g : B → ℂ | ∀ x y, g (x * y) = g x * g y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))
  have h3 : IsClosed {g : B → ℂ | ∀ x y, g (x + y) = g x + g y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  have h4 : IsClosed {g : B → ℂ | ∀ c : ℂ, g (α (algebraMap ℂ C(T, ℂ) c)) = c} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_eq (continuous_apply _) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

def pointEvalRingHom₂ (t : T) : C(T, ℂ) →+* ℂ := (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom

theorem evalRingHom_apply₂ (t : T) (a : C(T, ℂ)) : pointEvalRingHom₂ t a = a t := rfl

theorem root_of (χ : Chi α) {b : B} {p : C(T, ℂ)[X]} (h0 : eval₂ α b p = 0) :
    (p.map (pointEvalRingHom₂ (pt χ))).IsRoot (χ.1 b) := by
  have h : (hom χ).comp α = pointEvalRingHom₂ (pt χ) := by
    ext a; exact pt_spec χ a
  have h2 := hom_eval₂ p α (hom χ) b
  rw [h0, map_zero, h] at h2
  rw [IsRoot, eval_map]
  exact h2.symm

theorem exists_bound (hα : α.IsIntegral) (b : B) : ∃ R : ℝ, ∀ χ : Chi α, ‖χ.1 b‖ ≤ R := by
  obtain ⟨p, hp, h0⟩ := hα b
  refine ⟨(Finset.sup (Finset.range p.natDegree) fun i => ‖p.coeff i‖₊) + 1, fun χ => ?_⟩
  have hq : (p.map (pointEvalRingHom₂ (pt χ))).Monic := hp.map _
  have h := (root_of χ h0).norm_lt_cauchyBound hq.ne_zero
  suffices h' : cauchyBound (p.map (pointEvalRingHom₂ (pt χ))) ≤
      (Finset.sup (Finset.range p.natDegree) fun i => ‖p.coeff i‖₊) + 1 by
    have h3 := h.le.trans h'
    rw [← NNReal.coe_le_coe, coe_nnnorm] at h3
    simpa using h3
  rw [cauchyBound, hq.leadingCoeff, hp.natDegree_map]
  simp only [nnnorm_one, div_one, add_le_add_iff_right, coeff_map]
  refine Finset.sup_mono_fun fun i _ => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem compact_chi (hα : α.IsIntegral) : CompactSpace (Chi α) := by
  choose R hR using exists_bound (α := α) hα
  have hc : IsCompact (Set.pi Set.univ fun b => Metric.closedBall (0 : ℂ) (R b)) :=
    isCompact_univ_pi fun b => isCompact_closedBall _ _
  refine isCompact_iff_compactSpace.1 (hc.of_isClosed_subset isClosed_chiSet ?_)
  intro g hg b _
  simpa using hR b ⟨g, hg⟩

theorem compactHausdorff_characterSpace (hα : α.IsIntegral) : CHaus (Chi α) :=
  { toCompactSpace := compact_chi hα }

def characterToPointMap : C(Chi α, T) := ⟨pt, pt_continuous⟩

def characterEvalHom₂ (α : C(T, ℂ) →+* B) : B →+* C(Chi α, ℂ) where
  toFun b := ⟨fun χ => χ.1 b, (continuous_apply b).comp continuous_subtype_val⟩
  map_one' := by ext χ; exact χ.2.1
  map_mul' x y := by ext χ; exact χ.2.2.1 x y
  map_zero' := by ext χ; exact map_zero (hom χ)
  map_add' x y := by ext χ; exact χ.2.2.2.1 x y

theorem characterEvalHom_comp : (characterEvalHom₂ α).comp α = (ContinuousMap.compRightAlgHom ℂ ℂ (characterToPointMap (α := α))).toRingHom := by
  ext a χ
  exact pt_spec χ a

theorem fibre_totallyDisconnected (hα : α.IsIntegral) (t : T) :
    TotallyDisconnectedSpace ((characterToPointMap (α := α)) ⁻¹' {t} : Set (Chi α)) := by
  refine ⟨fun S _ hS x hx y hy => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext b
  obtain ⟨p, hp, h0⟩ := hα b
  have hq : p.map (pointEvalRingHom₂ t) ≠ 0 := (hp.map _).ne_zero
  let A : Finset ℂ := (p.map (pointEvalRingHom₂ t)).roots.toFinset
  have hA : ∀ χ : ((characterToPointMap (α := α)) ⁻¹' {t} : Set (Chi α)), χ.1.1 b ∈ A := by
    intro χ
    have h := root_of χ.1 h0
    have ht : pt χ.1 = t := χ.2
    rw [ht] at h
    exact Multiset.mem_toFinset.2 ((mem_roots hq).2 h)
  let g : ((characterToPointMap (α := α)) ⁻¹' {t} : Set (Chi α)) → A := fun χ => ⟨χ.1.1 b, hA χ⟩
  have hg : Continuous g := Continuous.subtype_mk
    ((continuous_apply b).comp (continuous_subtype_val.comp continuous_subtype_val)) _
  have := hS.constant hg.continuousOn hx hy
  exact congrArg Subtype.val this

end CharacterSpaceFibres
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCohomology
namespace SpecMapFunctoriality
open CharacterSpaceFibres
variable {T : Type} [TopologicalSpace T] [CHaus T] {B : Type} [CommRing B]

theorem specMap_injective₈ {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : specMapOfRingHom₂ a = specMapOfRingHom₂ b) : a = b := by
  have := Spec.map_injective h
  exact CommRingCat.hom_ext_iff.1 this |> fun e => by simpa using e

theorem specMap_comp₁₄ {R S W : Type} [CommRing R] [CommRing S] [CommRing W] (a : R →+* S) (b : S →+* W) :
    specMapOfRingHom₂ b ≫ specMapOfRingHom₂ a = specMapOfRingHom₂ (b.comp a) := by
  unfold specMapOfRingHom₂
  rw [← Spec.map_comp]
  rfl

theorem exists_ringHom_specMap_eq {R S : Type} [CommRing R] [CommRing S] (g : Sp S ⟶ Sp R) :
    ∃ a : R →+* S, specMapOfRingHom₂ a = g :=
  ⟨(Spec.preimage g).hom, by unfold specMapOfRingHom₂; simp⟩

theorem evalPoint_comp_charEval {α : C(T, ℂ) →+* B} (χ : Chi α) : evalPoint χ ≫ specMapOfRingHom₂ (characterEvalHom₂ α) = specMapOfRingHom₂ (hom χ) := by
  unfold evalPoint
  rw [specMap_comp₁₄]
  rfl

theorem specMap_character_comp_eq_evalPoint {α : C(T, ℂ) →+* B} (χ : Chi α) : specMapOfRingHom₂ (hom χ) ≫ specMapOfRingHom₂ α = evalPoint (pt χ) := by
  rw [specMap_comp₁₄]
  unfold evalPoint
  congr 1
  ext a
  exact pt_spec χ a

theorem specMap_characterEval_comp {α : C(T, ℂ) →+* B} : specMapOfRingHom₂ (characterEvalHom₂ α) ≫ specMapOfRingHom₂ α = spc (characterToPointMap (α := α)) := by
  rw [specMap_comp₁₄, characterEvalHom_comp]
  rfl

theorem main {X Y : SmallScheme₂} {f : X ⟶ Sp ℂ} {ε : SpecContinuousFunctions T ⟶ X} {ν : Y ⟶ X} (h : IsAnalyticModel f ε)
    (q : Sp B ⟶ Y) (α : C(T, ℂ) →+* B) (hpb : IsPullback q (specMapOfRingHom₂ α) ν ε) (hα : α.IsIntegral) :
    ∃ (T' : Type) (_ : TopologicalSpace T') (_ : CHaus T')
      (ε' : SpecContinuousFunctions T' ⟶ Y) (φ : C(T', T)), IsAnalyticModel (ν ≫ f) ε' ∧ spc φ ≫ ε = ε' ≫ ν ∧
      ∀ t, TotallyDisconnectedSpace (φ ⁻¹' {t} : Set T') := by
  have hsq : spc (characterToPointMap (α := α)) ≫ ε = (specMapOfRingHom₂ (characterEvalHom₂ α) ≫ q) ≫ ν := by
    rw [Category.assoc, hpb.w, ← Category.assoc, specMap_characterEval_comp]
  have hev : ∀ χ : Chi α, evalPoint χ ≫ specMapOfRingHom₂ (characterEvalHom₂ α) ≫ q = specMapOfRingHom₂ (hom χ) ≫ q := fun χ => by
    rw [← Category.assoc, evalPoint_comp_charEval]
  refine ⟨Chi α, inferInstance, compactHausdorff_characterSpace hα, specMapOfRingHom₂ (characterEvalHom₂ α) ≫ q, characterToPointMap, ⟨?_, ?_, ?_⟩, hsq, fibre_totallyDisconnected hα⟩
  · rw [← Category.assoc, ← hsq, Category.assoc, h.ovr, spc_comp_stc]
  · intro χ χ' e
    rw [hev, hev] at e
    have ht : pt χ = pt χ' := by
      apply h.inj
      rw [← specMap_character_comp_eq_evalPoint, ← specMap_character_comp_eq_evalPoint, Category.assoc, Category.assoc, ← hpb.w,
        ← Category.assoc, ← Category.assoc (specMapOfRingHom₂ (hom χ')), e]
    have hu : specMapOfRingHom₂ (hom χ) = specMapOfRingHom₂ (hom χ') := by
      refine hpb.hom_ext e ?_
      rw [specMap_character_comp_eq_evalPoint, specMap_character_comp_eq_evalPoint, ht]
    exact hom_injective (specMap_injective₈ hu)
  · intro x
    obtain ⟨t, ht⟩ := h.surj ⟨x.1 ≫ ν, by rw [Category.assoc, x.2]⟩
    obtain ⟨ψ, hψ⟩ := exists_ringHom_specMap_eq (hpb.lift x.1 (evalPoint t) ht.symm)
    have h1 : specMapOfRingHom₂ ψ ≫ q = x.1 := by rw [hψ]; exact hpb.lift_fst _ _ _
    have h2 : ψ.comp α = pointEvalRingHom₂ t := by
      apply specMap_injective₈
      rw [← specMap_comp₁₄, hψ]
      exact hpb.lift_snd _ _ _
    have h3 : ∀ c : ℂ, ψ (α (algebraMap ℂ C(T, ℂ) c)) = c := fun c => by
      change (ψ.comp α) _ = c
      rw [h2]
      rfl
    refine ⟨ofHom ψ h3, ?_⟩
    rw [hev, hom_ofHom, h1]

end SpecMapFunctoriality

theorem stInt : StInt := by
  intro T _ _ X Y f ε ν _ h
  have hs : IsIntegralHom (pullback.snd ν ε) := inferInstance
  have : IsAffine (pullback ν ε) := isAffine_of_isAffineHom (pullback.snd ν ε)
  let e := (pullback ν ε).isoSpec
  obtain ⟨α, hα⟩ := SpecMapFunctoriality.exists_ringHom_specMap_eq (S := Γ(pullback ν ε, ⊤)) (e.inv ≫ pullback.snd ν ε)
  have hi : α.IsIntegral := by
    have : IsIntegralHom (specMapOfRingHom₂ α) := by rw [hα]; infer_instance
    exact (IsIntegralHom.SpecMap_iff).1 this
  refine SpecMapFunctoriality.main h (e.inv ≫ pullback.fst ν ε) α ?_ hi
  rw [hα]
  exact IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ e.symm rfl rfl
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization
noncomputable section
namespace UniformisedCohomology
namespace ProjectiveChartRing
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type) [CommRing R] (n : ℕ)
abbrev ProjectiveSpaceGrading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
abbrev ProjChartRing (i : Fin (n + 1)) := Away (ProjectiveSpaceGrading R n) (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
abbrev chart (i : Fin (n + 1)) := Proj.awayι (ProjectiveSpaceGrading R n) _ (ProjSpace.X_mem_one R n i) one_pos

theorem hom_ext {B : Type} [CommRing B] (i : Fin (n + 1)) (f g : ProjChartRing R n i →+* B)
    (hc : f.comp (algebraMap R _) = g.comp (algebraMap R _))
    (hr : ∀ k, f (ProjSpace.ratio R n i k) = g (ProjSpace.ratio R n i k)) : f = g := by
  let : Algebra R B := (f.comp (algebraMap R _)).toAlgebra
  let f' : ProjChartRing R n i →ₐ[R] B := { f with commutes' := fun r => rfl }
  let g' : ProjChartRing R n i →ₐ[R] B := { g with commutes' := fun r => (RingHom.congr_fun hc r).symm }
  have : f' = g' := AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio R n i)
    (by rintro _ ⟨k, rfl⟩; exact hr k)
  exact RingHom.ext fun x => AlgHom.congr_fun this x

theorem elem_eq (i j : Fin (n + 1)) :
    Away.isLocalizationElem (ProjSpace.X_mem_one R n i) (ProjSpace.X_mem_one R n j) =
      ProjSpace.ratio R n i j := by
  apply HomogeneousLocalization.val_injective
  simp [ProjSpace.ratio, Away.val_mk]

theorem awayMap_ratio (i j l : Fin (n + 1)) :
    awayMap (ProjectiveSpaceGrading R n) (ProjSpace.X_mem_one R n i) (mul_comm _ _ : (MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin (n + 1)) R) = MvPolynomial.X j * MvPolynomial.X i) (ProjSpace.ratio R n j l) *
    awayMap (ProjectiveSpaceGrading R n) (ProjSpace.X_mem_one R n j) rfl (ProjSpace.ratio R n i j) =
    awayMap (ProjectiveSpaceGrading R n) (ProjSpace.X_mem_one R n j) rfl (ProjSpace.ratio R n i l) := by
  apply HomogeneousLocalization.val_injective
  simp only [ProjSpace.ratio, awayMap_mk, HomogeneousLocalization.val_mul, Away.val_mk,
    Localization.mk_mul, pow_one]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩

theorem chart_eq {B : Type} [CommRing B] (a : Fin (n + 1) → B) (i j : Fin (n + 1))
    (hj : IsUnit (a j)) (ψi : ProjChartRing R n i →+* B) (ψj : ProjChartRing R n j →+* B)
    (hc : ψi.comp (algebraMap R _) = ψj.comp (algebraMap R _))
    (hψi : ∀ l, ψi (ProjSpace.ratio R n i l) * a i = a l)
    (hψj : ∀ l, ψj (ProjSpace.ratio R n j l) * a j = a l) :
    Spec.map (CommRingCat.ofHom ψi) ≫ chart R n i = Spec.map (CommRingCat.ofHom ψj) ≫ chart R n j := by
  let mi := awayMap (ProjectiveSpaceGrading R n) (ProjSpace.X_mem_one R n j) (rfl : (MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin (n + 1)) R) = _)
  let mj := awayMap (ProjectiveSpaceGrading R n) (ProjSpace.X_mem_one R n i) (mul_comm _ _ : (MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin (n + 1)) R) = MvPolynomial.X j * MvPolynomial.X i)
  let := mi.toAlgebra
  have hloc := Away.isLocalization_mul (ProjSpace.X_mem_one R n i) (ProjSpace.X_mem_one R n j)
    (rfl : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) = _) one_ne_zero
  rw [elem_eq] at hloc
  have hu : IsUnit (ψi (ProjSpace.ratio R n i j)) := by
    have := hψi j
    exact isUnit_of_mul_isUnit_left (this ▸ hj)
  let ψ : Away (ProjectiveSpaceGrading R n) (MvPolynomial.X i * MvPolynomial.X j) →+* B :=
    IsLocalization.Away.lift (ProjSpace.ratio R n i j) (g := ψi) hu
  have h1 : ψ.comp mi = ψi := IsLocalization.Away.lift_comp
    (S := Away (ProjectiveSpaceGrading R n) (MvPolynomial.X i * MvPolynomial.X j)) (x := ProjSpace.ratio R n i j) hu
  have h2 : ψ.comp mj = ψj := by
    refine hom_ext R n j _ _ ?_ fun l => ?_
    · rw [← hc, ← h1]
      ext r
      simp only [RingHom.comp_apply]
      congr 1
      exact (awayMap_fromZeroRingHom _ _ _ ((ProjSpace.grad0Equiv R n) r)).trans
        (awayMap_fromZeroRingHom _ _ _ _).symm
    · refine hj.mul_right_cancel ?_
      rw [hψj l, ← hψi l, ← h1, RingHom.comp_apply, RingHom.comp_apply, ← awayMap_ratio R n i j l,
        map_mul, ← RingHom.comp_apply ψ mi, h1, mul_assoc, hψi j]
  rw [← h1, ← h2, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc]
  congr 1
  simp only [chart, mi, mj, Proj.SpecMap_awayMap_awayι]

theorem ratio_ne_zero {K : Type} [Field K] (j j' : Fin (n + 1)) (χ : ProjChartRing R n j' →+* K)
    (h : (Spec.map (CommRingCat.ofHom χ) ≫ chart R n j') (IsLocalRing.closedPoint K) ∈
      Proj.basicOpen (ProjectiveSpaceGrading R n) (MvPolynomial.X j)) : χ (ProjSpace.ratio R n j' j) ≠ 0 := by
  have h' : (Spec.map (CommRingCat.ofHom χ)) (IsLocalRing.closedPoint K) ∈
      chart R n j' ⁻¹ᵁ Proj.basicOpen (ProjectiveSpaceGrading R n) (MvPolynomial.X j) := h
  rw [Proj.awayι_preimage_basicOpen (ProjectiveSpaceGrading R n) (ProjSpace.X_mem_one R n j') one_pos
    (ProjSpace.X_mem_one R n j) one_pos, elem_eq] at h'
  intro h0
  exact h' (by change χ _ ∈ IsLocalRing.maximalIdeal K; rw [h0]; exact zero_mem _)

theorem mem_chart {K : Type} [Field K] (j : Fin (n + 1)) (χ : ProjChartRing R n j →+* K) :
    (Spec.map (CommRingCat.ofHom χ) ≫ chart R n j) (IsLocalRing.closedPoint K) ∈
      Proj.basicOpen (ProjectiveSpaceGrading R n) (MvPolynomial.X j) := by
  rw [← Proj.opensRange_awayι _ _ (ProjSpace.X_mem_one R n j) one_pos]
  exact ⟨_, rfl⟩

theorem exists_chart {K : Type} [Field K] (j : Fin (n + 1)) (x : Spec (CommRingCat.of K) ⟶ Proj (ProjectiveSpaceGrading R n))
    (h : x (IsLocalRing.closedPoint K) ∈ Proj.basicOpen (ProjectiveSpaceGrading R n) (MvPolynomial.X j)) :
    ∃ χ : ProjChartRing R n j →+* K, Spec.map (CommRingCat.ofHom χ) ≫ chart R n j = x := by
  have hr : Set.range x ⊆ Set.range (chart R n j) := by
    rintro _ ⟨y, rfl⟩
    have : y = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    subst this
    have e := Proj.opensRange_awayι (ProjectiveSpaceGrading R n) _ (ProjSpace.X_mem_one R n j) one_pos
    rw [← e] at h
    exact h
  refine ⟨(Spec.preimage (IsOpenImmersion.lift (chart R n j) x hr)).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

end ProjectiveChartRing
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization
open scoped TensorProduct
noncomputable section
namespace UniformisedCohomology
namespace ProjectionChartCompatibility
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjectiveChartRing RankOneProjectionSpace₂
variable (M : ℕ)
abbrev FnRing : Type := C(RankOneProjectionSpace M, ℂ)
def diagonalEntry (j : Fin (M + 1)) : FnRing M := entry M j j

theorem span_diagonalEntry_eq_top : Ideal.span (Set.range (diagonalEntry M)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have : ∑ j, diagonalEntry M j = 1 := by
    ext P
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, diagonalEntry, entry, ContinuousMap.coe_mk,
      ContinuousMap.one_apply]
    exact trOne P.2
  rw [← this]
  exact Ideal.sum_mem _ fun j _ => Ideal.subset_span ⟨j, rfl⟩

def dCover : (SpecContinuousFunctions (RankOneProjectionSpace M)).OpenCover :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of (FnRing M)) (diagonalEntry M) (span_diagonalEntry_eq_top M)).openCover
abbrev DiagonalEntryLocalization (j : Fin (M + 1)) : Type := Localization.Away (diagonalEntry M j)

theorem ex_phi (j : Fin (M + 1)) : ∃ φ : ProjChartRing ℂ M j →ₐ[ℂ] DiagonalEntryLocalization M j, ∀ k, φ (ProjSpace.ratio ℂ M j k) =
    algebraMap (FnRing M) (DiagonalEntryLocalization M j) (entry M k j) * IsLocalization.Away.invSelf (diagonalEntry M j) :=
  ProjSpace.exists_algHom_away_apply_ratio_eq ℂ M j _ (IsLocalization.Away.mul_invSelf (diagonalEntry M j))
def diagonalChartMap (j : Fin (M + 1)) : ProjChartRing ℂ M j →ₐ[ℂ] DiagonalEntryLocalization M j := (ex_phi M j).choose
theorem phi_ratio (j k : Fin (M + 1)) : diagonalChartMap M j (ProjSpace.ratio ℂ M j k) =
    algebraMap (FnRing M) (DiagonalEntryLocalization M j) (entry M k j) * IsLocalization.Away.invSelf (diagonalEntry M j) := (ex_phi M j).choose_spec k
def diagOpenToProj (j : Fin (M + 1)) : Spec (CommRingCat.of (DiagonalEntryLocalization M j)) ⟶ Proj (ProjectiveSpaceGrading ℂ M) :=
  Spec.map (CommRingCat.ofHom (diagonalChartMap M j).toRingHom) ≫ chart ℂ M j

theorem cov_f (j : Fin (M + 1)) : (dCover M).f j = Spec.map (CommRingCat.ofHom (algebraMap (FnRing M) (DiagonalEntryLocalization M j))) := rfl

theorem ent_rk (i j k l : Fin (M + 1)) : entry M i j * entry M k l = entry M i l * entry M k j := by
  ext P; exact rankOne P.2 i j k l

theorem spec_map_comp_chart_eq {B : Type} [CommRing B] (i j : Fin (M + 1)) (fi : DiagonalEntryLocalization M i →+* B) (fj : DiagonalEntryLocalization M j →+* B)
    (h : ∀ x, fi (algebraMap (FnRing M) (DiagonalEntryLocalization M i) x) = fj (algebraMap (FnRing M) (DiagonalEntryLocalization M j) x)) :
    Spec.map (CommRingCat.ofHom (fi.comp (diagonalChartMap M i).toRingHom)) ≫ chart ℂ M i =
      Spec.map (CommRingCat.ofHom (fj.comp (diagonalChartMap M j).toRingHom)) ≫ chart ℂ M j := by
  let β : FnRing M →+* B := fi.comp (algebraMap (FnRing M) (DiagonalEntryLocalization M i))
  have hL (x : FnRing M) : fi (algebraMap (FnRing M) (DiagonalEntryLocalization M i) x) = β x := rfl
  have hR (x : FnRing M) : fj (algebraMap (FnRing M) (DiagonalEntryLocalization M j) x) = β x := (h x).symm
  have uL : fi (IsLocalization.Away.invSelf (diagonalEntry M i)) * β (diagonalEntry M i) = 1 := by
    rw [← hL, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have uR : fj (IsLocalization.Away.invSelf (diagonalEntry M j)) * β (diagonalEntry M j) = 1 := by
    rw [← hR, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hdi : IsUnit (β (diagonalEntry M i)) := ⟨⟨_, _, by rw [mul_comm]; exact uL, uL⟩, rfl⟩
  have hdj : IsUnit (β (diagonalEntry M j)) := ⟨⟨_, _, by rw [mul_comm]; exact uR, uR⟩, rfl⟩
  refine chart_eq ℂ M (fun l => β (entry M l i) * β (diagonalEntry M j)) i j ?_ _ _ ?_ (fun l => ?_) fun l => ?_
  · refine (isUnit_of_mul_isUnit_left (y := β (entry M i j)) ?_).mul hdj
    rw [← map_mul, ent_rk, map_mul]
    exact hdj.mul hdi
  · ext c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply ℂ (FnRing M) (DiagonalEntryLocalization M i), IsScalarTower.algebraMap_apply ℂ (FnRing M) (DiagonalEntryLocalization M j)]
    exact h _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, phi_ratio, map_mul, hL]
    rw [show entry M i i = diagonalEntry M i from rfl]
    linear_combination (β (entry M l i) * β (diagonalEntry M j)) * uL
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, phi_ratio, map_mul, hR]
    have e := congrArg β (ent_rk M l j j i)
    rw [map_mul, map_mul, show entry M j j = diagonalEntry M j from rfl] at e
    linear_combination (β (entry M l j) * β (entry M j i)) * uR + e

theorem compat (i j : Fin (M + 1)) :
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (FnRing M) (DiagonalEntryLocalization M i))))
      (Spec.map (CommRingCat.ofHom (algebraMap (FnRing M) (DiagonalEntryLocalization M j)))) ≫ diagOpenToProj M i = pullback.snd _ _ ≫ diagOpenToProj M j := by
  rw [← cancel_epi (pullbackSpecIso (FnRing M) (DiagonalEntryLocalization M i) (DiagonalEntryLocalization M j)).inv,
    pullbackSpecIso_inv_fst_assoc, pullbackSpecIso_inv_snd_assoc]
  simp only [diagOpenToProj, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact spec_map_comp_chart_eq M i j _ _ fun x => (Algebra.TensorProduct.includeLeft.commutes x).trans
    (Algebra.TensorProduct.includeRight.commutes x).symm

end ProjectionChartCompatibility
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization
noncomputable section
namespace UniformisedCohomology
namespace ProjectionToProjMap
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjectiveChartRing RankOneProjectionSpace₂ ProjectionChartCompatibility
variable (M : ℕ)
def epsP : SpecContinuousFunctions (RankOneProjectionSpace M) ⟶ Proj (ProjectiveSpaceGrading ℂ M) := (dCover M).glueMorphisms (diagOpenToProj M) (compat M)

theorem eps_f (j : Fin (M + 1)) : (dCover M).f j ≫ epsP M = diagOpenToProj M j := (dCover M).ι_glueMorphisms (diagOpenToProj M) (compat M) j

theorem diagOpenToProj_comp_structureMap (j : Fin (M + 1)) :
    diagOpenToProj M j ≫ ProjSpace.π ℂ M = Spec.map (CommRingCat.ofHom (algebraMap ℂ (DiagonalEntryLocalization M j))) := by
  rw [diagOpenToProj, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
  congr 1
  ext c
  exact (diagonalChartMap M j).commutes c

theorem cover_comp_structMap (j : Fin (M + 1)) :
    (dCover M).f j ≫ specStructureMap (RankOneProjectionSpace M) = Spec.map (CommRingCat.ofHom (algebraMap ℂ (DiagonalEntryLocalization M j))) := by
  change Spec.map (CommRingCat.ofHom (algebraMap (FnRing M) (DiagonalEntryLocalization M j))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ C(RankOneProjectionSpace M, ℂ))) = _
  rw [← Spec.map_comp]
  congr 1

theorem projection_over_structureMap : epsP M ≫ ProjSpace.π ℂ M = specStructureMap (RankOneProjectionSpace M) :=
  (dCover M).hom_ext _ _ fun (j : Fin (M + 1)) => by
    rw [← Category.assoc, eps_f]; exact (diagOpenToProj_comp_structureMap M j).trans (cover_comp_structMap M j).symm

def evAt (t : RankOneProjectionSpace M) := (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom
def diagonalLocalizationEval (t : RankOneProjectionSpace M) (j : Fin (M + 1)) (h : t.1 j j ≠ 0) : DiagonalEntryLocalization M j →+* ℂ :=
  IsLocalization.Away.lift (diagonalEntry M j) (g := evAt M t) (isUnit_iff_ne_zero.2 h)
def projectionChartPoint (t : RankOneProjectionSpace M) (j : Fin (M + 1)) (h : t.1 j j ≠ 0) : ProjChartRing ℂ M j →+* ℂ := (diagonalLocalizationEval M t j h).comp (diagonalChartMap M j).toRingHom

theorem evalPoint_eq (t : RankOneProjectionSpace M) (j : Fin (M + 1)) (h : t.1 j j ≠ 0) :
    evalPoint t = Spec.map (CommRingCat.ofHom (diagonalLocalizationEval M t j h)) ≫ (dCover M).f j := by
  change _ = Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap (FnRing M) (DiagonalEntryLocalization M j)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, diagonalLocalizationEval, IsLocalization.Away.lift_comp]
  rfl

theorem evalPoint_comp_eq_projectionChartPoint (t : RankOneProjectionSpace M) (j : Fin (M + 1)) (h : t.1 j j ≠ 0) :
    evalPoint t ≫ epsP M = Spec.map (CommRingCat.ofHom (projectionChartPoint M t j h)) ≫ chart ℂ M j := by
  rw [evalPoint_eq M t j h]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom (diagonalLocalizationEval M t j h)) ≫ ·) (eps_f M j)).trans ?_
  rw [diagOpenToProj, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem projectionChartPoint_ratio (t : RankOneProjectionSpace M) (j : Fin (M + 1)) (h : t.1 j j ≠ 0) (k : Fin (M + 1)) :
    projectionChartPoint M t j h (ProjSpace.ratio ℂ M j k) = t.1 k j / t.1 j j := by
  have e1 (x : FnRing M) : diagonalLocalizationEval M t j h (algebraMap (FnRing M) (DiagonalEntryLocalization M j) x) = x t := IsLocalization.Away.lift_eq _ _ x
  have e2 : t.1 j j * diagonalLocalizationEval M t j h (IsLocalization.Away.invSelf (diagonalEntry M j)) = 1 := by
    have := congrArg (diagonalLocalizationEval M t j h) (IsLocalization.Away.mul_invSelf (S := DiagonalEntryLocalization M j) (diagonalEntry M j))
    rwa [map_mul, map_one, e1] at this
  simp only [projectionChartPoint, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, phi_ratio, map_mul, e1]
  rw [div_eq_mul_inv, eq_inv_of_mul_eq_one_right e2]
  rfl

theorem projectionChartPoint_algebraMap (t : RankOneProjectionSpace M) (j : Fin (M + 1)) (h : t.1 j j ≠ 0) (c : ℂ) :
    projectionChartPoint M t j h (algebraMap ℂ _ c) = c := by
  simp only [projectionChartPoint, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  rw [IsScalarTower.algebraMap_apply ℂ (FnRing M) (DiagonalEntryLocalization M j), diagonalLocalizationEval, IsLocalization.Away.lift_eq]
  rfl

end ProjectionToProjMap
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization
noncomputable section
namespace UniformisedCohomology
namespace ProjectionPointBijection
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjectiveChartRing RankOneProjectionSpace₂ ProjectionChartCompatibility ProjectionToProjMap
variable (M : ℕ)

theorem ex_diag (t : RankOneProjectionSpace M) : ∃ j, t.1 j j ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have := trOne t.2
  simp [hc] at this

theorem eq_of_projectionChartPoint_eq {t t' : RankOneProjectionSpace M} {j : Fin (M + 1)} (h : t.1 j j ≠ 0) (h' : t'.1 j j ≠ 0)
    (e : projectionChartPoint M t j h = projectionChartPoint M t' j h') : t = t' := by
  apply Subtype.ext
  funext k l
  have hr : ∀ m, t.1 m j / t.1 j j = t'.1 m j / t'.1 j j := fun m => by rw [← projectionChartPoint_ratio M t j h, ← projectionChartPoint_ratio M t' j h', e]
  rw [recon t.2 j h k l, recon t'.2 j h' k l]
  simp only [hr]

theorem injPt (t t' : RankOneProjectionSpace M) (h : evalPoint t ≫ epsP M = evalPoint t' ≫ epsP M) : t = t' := by
  obtain ⟨j, hj⟩ := ex_diag M t
  obtain ⟨j', hj'⟩ := ex_diag M t'
  have h1 : t'.1 j j ≠ 0 := by
    have hm := mem_chart ℂ M j (projectionChartPoint M t j hj)
    rw [← evalPoint_comp_eq_projectionChartPoint M t j hj, h, evalPoint_comp_eq_projectionChartPoint M t' j' hj'] at hm
    have h2 := ratio_ne_zero ℂ M j j' _ hm
    rw [projectionChartPoint_ratio] at h2
    have h3 : t'.1 j j' ≠ 0 := (div_ne_zero_iff.1 h2).1
    intro h0
    have e := rankOne t'.2 j j' j' j
    rw [h0, zero_mul, herm t'.2 j j'] at e
    exact mul_ne_zero h3 (star_ne_zero.2 h3) e
  have e := (evalPoint_comp_eq_projectionChartPoint M t j hj).symm.trans (h.trans (evalPoint_comp_eq_projectionChartPoint M t' j h1))
  rw [cancel_mono] at e
  exact eq_of_projectionChartPoint_eq M hj h1 (congrArg CommRingCat.Hom.hom (Spec.map_injective e))

theorem surj (x : Pts (ProjSpace.π ℂ M)) : ∃ t, evalPoint t ≫ epsP M = x.1 := by
  have hx : x.1 (IsLocalRing.closedPoint ℂ) ∈ ⨆ j, Proj.basicOpen (ProjectiveSpaceGrading ℂ M) (MvPolynomial.X j) := by
    rw [Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X ℂ M)]
    trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  obtain ⟨ψ, hψ⟩ := exists_chart ℂ M j x.1 hj
  have hc : ψ.comp (algebraMap ℂ (ProjChartRing ℂ M j)) = RingHom.id ℂ := by
    have e := x.2
    rw [← hψ, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ← Spec.map_id] at e
    have := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
    simpa using this
  obtain ⟨P, hP, hPj, hPr⟩ := exists_prj j (fun k => ψ (ProjSpace.ratio ℂ M j k))
    (by simp [ProjSpace.ratio_self])
  refine ⟨⟨P, hP⟩, ?_⟩
  rw [evalPoint_comp_eq_projectionChartPoint M ⟨P, hP⟩ j hPj, ← hψ]
  congr 3
  refine hom_ext ℂ M (B := ℂ) j _ _ ?_ fun k => ?_
  · ext c
    rw [RingHom.comp_apply, projectionChartPoint_algebraMap]
    exact (RingHom.congr_fun hc c).symm
  · rw [projectionChartPoint_ratio]
    exact hPr k

end ProjectionPointBijection

theorem projectiveSpaceAnalytification_holds : ProjectiveSpaceAnalytification := fun M => ⟨RankOneProjectionSpace₂.RankOneProjectionSpace M, inferInstance, inferInstance, ProjectionToProjMap.epsP M,
  ⟨ProjectionToProjMap.projection_over_structureMap M, ProjectionPointBijection.injPt M, ProjectionPointBijection.surj M⟩, _, RankOneProjectionSpace₂.realCoordinateEmbedding, RankOneProjectionSpace₂.emb_inj⟩


end UniformisedCohomology
end
end
