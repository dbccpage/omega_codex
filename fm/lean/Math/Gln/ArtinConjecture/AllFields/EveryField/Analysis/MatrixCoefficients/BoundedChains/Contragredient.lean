import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.CharacterTwist
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.CoefficientMaps
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core.ContragredientTwist
open CategoryTheory Sh Ch _root_.ArtinAllFields.Cx Lc Function
open _root_.ArtinAllFields.EF.Op.TestVectors₂ (At IndOp)
open _root_.ArtinAllFields.EF.Op.DualOperator
open _root_.ArtinAllFields.EF.Op.BoundedChains (Bdd)
variable {p n M : ℕ} [Fact p.Prime] {K G R B : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] (X : Side p K) {𝔲 S : Set (Pl K)}
  {L L' : At (n + 1) G 𝔲} {J : Subgroup G} [CommRing R] [Algebra ℤ_[p] R] [Ring B] [Algebra R B] {σ σ' : G → B} {V V' : Rep.{0} R (GA K (n + 1))}

variable (n K) in
theorem exists_long : ∃ w : GA K (n + 1), ∀ g, dl rfl g = w * contra g * w⁻¹ := by
  have : (Fin.revPerm.toPEquiv.toMatrix : Mat K (n + 1) (n + 1)) * Fin.revPerm.toPEquiv.toMatrix = 1 := by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext1 i j; simp [Matrix.one_apply]
  refine ⟨⟨_, _, this, this⟩, fun g => Units.ext ?_⟩
  simp only [Units.val_mul, Units.inv_mk, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl

variable (n R) in
def sc : GA K (n + 1) →* R := ⟨⟨fun g => (eps p .univ R (X.cls g)).val ^ n, by simp⟩, by simp [mul_pow]⟩

theorem sc_eq (g) : (ep p K R (1 - (n + 1 : ℕ)) (X.cls g))⁻¹.val = sc n R X g := by simp [ep_apply_eq_eps_pow, sc]

theorem sc_inv {W : Type} [AddCommGroup W] [Module R W] (g) (v : W) : sc n R X g⁻¹ • sc n R X g • v = v := by rw [smul_smul, ← map_mul]; simp

theorem sc_inv' {W : Type} [AddCommGroup W] [Module R W] (g) (v : W) : sc n R X g • sc n R X g⁻¹ • v = v := by rw [smul_comm, sc_inv]

variable (V) in
def flρ : Representation R (GA K (n + 1)) V := ⟨⟨fun g => sc n R X g • V.ρ (dl rfl g), by simp⟩, fun _ _ => by simp only [map_mul, smul_mul_smul_comm]⟩

variable (V) in
abbrev fl : Rep.{0} R (GA K (n + 1)) := .of (flρ X V)

theorem flρ_apply (g v) : flρ X V g v = sc n R X g • V.ρ (dl rfl g) v := rfl

def contragredientTwistMap (φ : V ⟶ V') : fl X V ⟶ fl X V' :=
  Rep.ofHom ⟨φ.hom.toLinearMap, fun g => LinearMap.ext fun v => (map_smul φ.hom (sc n R X g) _).trans (congrArg (sc n R X g • ·) (Rep.hom_comm_apply φ _ v))⟩

theorem mem_ind (sm : IsSmoothRep V) {f} : f ∈ indSub (idRel (n + 1) R S) V ↔ ∀ g, V.ρ (part S g) (f g) = f 1 := by
  refine ⟨fun h g => by simpa using h.1 (g, part S g, 1) ⟨rfl, rfl⟩ 1, fun h => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, f = fun g => V.ρ (part S g⁻¹) v := ⟨f 1, funext fun g => by simp [← h g]⟩
  refine ⟨fun b m g => by simp [← m.1, m.2], ?_, {1}, isCompact_singleton, fun g k => (k (g⁻¹, part S g⁻¹, 1) ⟨rfl, rfl⟩ (by simp)).elim⟩
  have : Continuous fun g : GA K (n + 1) => (part S g)⁻¹ := (continuous_part S).inv
  exact ((this.tendsto' 1 1 (by simp)).eventually (sm v)).mono fun x e g => by simp [e]

theorem back {χ : (Af K)ˣ →* Rˣ} {W : Type} [AddCommGroup W] [Module R W] {π π' : Submodule R (GA K (n + 1) → W)} (t : IsCoeffTwist X S χ π π')
    (x : (X.sys (coef S (cong p K (n + 1)) π') ∅).Ch) : (X.sys (coef S (cong p K (n + 1)) π) ∅).map _ id (tf X χ) (Sys.map _ _ id (tf X χ⁻¹) x) = x :=
  map_twistFun_inv_map_twistFun (χ := χ⁻¹) X.valid_sys (t.symm.sys ∅) (t.sys ∅) x

theorem contra_part (g : GA K (n + 1)) : contra (part S g) = part S (contra g) := Units.ext <|
  show (idem S • g⁻¹.val + idem Sᶜ • 1).transpose = idem S • g⁻¹.val.transpose + idem Sᶜ • 1 by simp

variable (lev : IsLev p S) (nil : IsNilpotent (p : R))
include lev nil

theorem isSm_fl_of_isSm (sm : IsSmoothRep V) : IsSmoothRep (fl X V) := fun v => by
  filter_upwards [((continuous_groupDual (B := Af K) (rfl : n + 1 = _)).tendsto' 1 1 (map_one _)).eventually (sm v),
    near_one (X := X) (isClassFn_epsPow X lev nil (1 - (n + 1 : ℕ)))] with g a b
  refine (flρ_apply (V := V) X g v).trans ?_
  rw [a, ← sc_eq, b]; simp

theorem exists_equiv (sm : IsSmoothRep V) : ∃ E : SystemChains X S V ≃ₗ[R] SystemChains X S (fl X V), IsHom 0 E ∧ IsHom 0 E.symm ∧
    (∀ (T : Oper (n + 1) R X S) x, E (T.flip.ch (coefOf X S V) x) = T.ch (coefOf X S (fl X V)) (E x)) ∧ ∀ s, ∀ f ∈ (sysOf X S (idRel (n + 1) R S) V ∅).sub s,
      tf X (ep p K R (1 - (n + 1 : ℕ))) (fun a => f (dl rfl a)) ∈ (sysOf X S (idRel (n + 1) R S) (fl X V) ∅).sub (s.map (vx rfl)) ∧
      E (Sys.of _ s f) = Sys.of _ (s.map (vx rfl)) (tf X (ep p K R (1 - (n + 1 : ℕ))) fun a => f (dl rfl a)) := by
  have t : IsCoeffTwist X S (ep p K R (1 - (n + 1 : ℕ))) (fn rfl (indSub (idRel (n + 1) R S) V)) (indSub (idRel (n + 1) R S) (fl X V)) := by
    convert tw_tsub X _ (isClassFn_epsPow X lev nil _) using 1
    ext f
    rw [mem_tsub, mem_fn, mem_ind sm, mem_ind (isSm_fl_of_isSm X lev nil sm), (groupDual_surjective (B := Af K) (rfl : n + 1 = _)).forall]
    simp only [Units.smul_def, sc_eq]
    simp [flρ_apply, dl_part_comm]
  have e := sys_sys (S := S) (π := indSub (idRel (n + 1) R S) V) (supp_empty rfl X)
  let a : SystemChains X S V ≃ₗ[R] (X.sys (coef S (cong p K (n + 1)) (fn rfl (indSub (idRel (n + 1) R S) V))) ∅).Ch := ⟨D rfl _ _, D rfl _ _, D_D e, D_D (sys_symm e)⟩
  let b : (X.sys (coef S (cong p K (n + 1)) (fn rfl (indSub (idRel (n + 1) R S) V))) ∅).Ch ≃ₗ[R] SystemChains X S (fl X V) :=
    ⟨_, _, map_twistFun_inv_map_twistFun X.valid_sys (t.sys ∅) (t.symm.sys ∅), back X t⟩
  have a₁ : IsHom 0 a := isHom_D e X.valid_sys
  have a₂ : IsHom 0 a.symm := isHom_D (sys_symm e) X.valid_sys
  have b₁ : IsHom 0 b := (t.sys ∅).isHom X.valid_sys X.valid_sys
  have b₂ : IsHom 0 b.symm := (t.symm.sys ∅).isHom X.valid_sys X.valid_sys
  refine ⟨a.trans b, ⟨fun _ _ m => by simpa using b₁.deg (a₁.deg m), fun _ => by simp only [LinearEquiv.trans_apply, b₁.comm, a₁.comm]⟩,
    ⟨fun _ _ m => by simpa using a₂.deg (b₂.deg m), fun _ => by simp only [LinearEquiv.symm_trans_apply, b₂.comm, a₂.comm]⟩,
    fun T => T.flip_comm (coefOf X S V) _ (supp_empty rfl X) t, fun s f m => ?_⟩
  have k := mem_sub e m
  refine ⟨(t.mem _).2 k, (congrArg b (D_of e m)).trans (((t.sys ∅).map_of k).trans ?_)⟩
  rw [List.map_id]

variable {X} (hL : ∀ g, L.inc g = contra (L'.inc g)) (hσ : ∀ g, σ g = sc n R X (L'.inc g) • σ' g) {w : GA K (n + 1)} (hw : ∀ g, dl rfl g = w * contra g * w⁻¹)

abbrev contragredientTwistInd (I : EF.Op.TestVectors₂.Ind R L J σ) : EF.Op.TestVectors₂.Ind R L' J σ' where
  V := fl X I.V
  smooth := isSm_fl_of_isSm X lev nil I.smooth
  β := LinearMap.mulLeftRight R (I.V.ρ w, I.V.ρ w⁻¹) ∘ₗ I.β
  mul _ _ _ := by simp [I.mul]
  left j m v := by rw [← sc_inv (R := R) X (L'.inc j) (σ' j), ← hσ]; simp [flρ_apply, hw, I.left j m, ← hL]
  right j m v := by rw [← sc_inv (R := R) X (L'.inc j) (σ' j), ← hσ]; simp [flρ_apply, hw, I.right j m, ← hL]
  away g b v := by simp [flρ_apply, hw, contra_part, I.away]
  sum v := by
    have := ((I.V.ρ w).toAddMonoidHom.map_finsum_of_injective (I.V.ρ.apply_bijective w).1 _).symm.trans (congrArg (I.V.ρ w) (I.sum (I.V.ρ w⁻¹ v)))
    simpa [flρ_apply, hw, ← hL, sc_inv, sc_inv'] using this

theorem isHk_contragredientTwist {H : G → B} {I : EF.Op.TestVectors₂.Ind R L J σ} {T} (h : IsHeckeEndomorphism (fun g => sc n R X (L'.inc g) • H g) I T) : IsHeckeEndomorphism H (contragredientTwistInd lev nil hL hσ hw I) (contragredientTwistMap X T) := fun v => by
  refine (Rep.hom_comm_apply T w _).trans ((congrArg (I.V.ρ w) (h (I.V.ρ w⁻¹ v))).trans
    (((I.V.ρ w).toAddMonoidHom.map_finsum_of_injective (I.V.ρ.apply_bijective w).1 _).trans (finsum_congr fun q => ?_)))
  simp [flρ_apply, hw, ← hL]

include hL hσ

set_option maxHeartbeats 800000 in
theorem exists_pull (ε : ∀ u ∈ cong M K (n + 1), eps p .univ R (X.cls u) = 1) : ∃ P : IndOp R X S L' J σ' ∅ → IndOp R X S L J σ ∅,
    (∀ (c : R) (Z Z' : IndOp R X S L' J σ' ∅), P (fun I => c • Z I + Z' I) = fun I => c • P Z I + P Z' I) ∧ (∀ T, P (ofOp T) = ofOp T.flip) ∧ (∀ Z, Adm M Z → Adm M (P Z)) ∧
    (∀ Z, IsNullHomotopicOnBounded M Z → IsNullHomotopicOnBounded M (P Z)) ∧ ∀ Z Z' H, Hec M Z Z' H → Hec M (P Z) (P Z') fun g => sc n R X (L'.inc g) • H g := by
  obtain ⟨w, hw⟩ := exists_long n K
  choose E a b op mem of using fun I : EF.Op.TestVectors₂.Ind R L J σ => exists_equiv X lev nil I.smooth
  have bd (I) : Bdd X M _ ≤ (Bdd X M _).comap (E I).toLinearMap := Submodule.span_le.2 <| by
    rintro _ ⟨s, f, m, rfl, k⟩
    refine Submodule.subset_span ⟨_, _, mem I s f m, (of I s f m).symm, fun u c e => ?_⟩
    obtain ⟨k, l⟩ := k _ (dl_mem_cong rfl c) (by rw [← dl_part_comm, e])
    exact ⟨fun a => by simp only [twistFun_apply, ep_apply_eq_eps_pow, map_mul, k, ε u c, one_mul, one_zpow],
      List.forall_mem_map.2 fun j m => by simpa [dl_emb_comm] using dl_mem_cong rfl (l j m)⟩
  have sq (I I' : EF.Op.TestVectors₂.Ind R L J σ) (φ : I.V ⟶ I'.V) (x) : E I' (cm X S φ x) = cm X S (contragredientTwistMap X φ) (E I x) := by
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s f m =>
      have i := isMap_sysOf X S (idRel (n + 1) R S) φ (subset_refl ∅)
      rw [i.map_of m, of I s f m, (isMap_sysOf X S (idRel (n + 1) R S) (contragredientTwistMap X φ) (subset_refl ∅)).map_of (mem I s f m), List.map_id, List.map_id,
        of I' s _ (EF.Op.TestVectors₂.map_mem i m)]
      exact congrArg _ (funext fun _ => (φ.hom.toLinearMap.map_smul _ _).symm)
  obtain ⟨P, e⟩ : ∃ P : IndOp R X S L' J σ' ∅ → IndOp R X S L J σ ∅, ∀ Z I x, E I (P Z I x) = Z (contragredientTwistInd lev nil hL hσ hw I) (E I x) :=
    ⟨fun Z I => (E I).symm.toLinearMap ∘ₗ Z (contragredientTwistInd lev nil hL hσ hw I) ∘ₗ (E I).toLinearMap, fun Z I x => (E I).apply_symm_apply _⟩
  have nat {Z : IndOp R X S L' J σ' ∅} (h : Z.Nat) : (P Z).Nat := fun I I' φ k x => (E I').injective <| by
    rw [e, sq, sq, e]
    exact h (contragredientTwistInd lev nil hL hσ hw I) (contragredientTwistInd lev nil hL hσ hw I') _ (fun b v =>
      show φ.hom (I.V.ρ w (I.β b (I.V.ρ w⁻¹ v))) = I'.V.ρ w (I'.β b (I'.V.ρ w⁻¹ (φ.hom v))) by simp only [Rep.hom_comm_apply, k]) _
  have dg {Z : IndOp R X S L' J σ' ∅} {k I} (h : Deg k (Z (contragredientTwistInd lev nil hL hσ hw I))) : Deg k (P Z I) := fun _ x m => by
    simpa only [← e, LinearEquiv.symm_apply_apply, add_zero] using (b I).deg (h ((a I).deg m))
  refine ⟨P, fun c Z Z' => funext fun I => LinearMap.ext fun x => (E I).injective ?_, fun T => funext fun I => LinearMap.ext fun x => (E I).injective ?_,
    fun Z h => ⟨nat h.1, fun I => ⟨dg (h.2 _).1, fun x m => (E I).injective ?_⟩⟩, fun Z ⟨k, h⟩ => ⟨_, nat h.1, fun I => ⟨dg (h.2 _).1, fun x m => (E I).injective ?_⟩⟩,
    fun Z Z' H ⟨k, h⟩ => ⟨_, nat h.1, fun I => ⟨dg (h.2 _).1, fun T hk x m => (E I).injective ?_⟩⟩⟩ <;>
    simp only [LinearMap.add_apply, LinearMap.smul_apply, (E I).map_add, (E I).map_smul, map_sub (E I), e, sq, ← (a I).comm]
  · exact (op I T x).symm
  · exact (h.2 (contragredientTwistInd lev nil hL hσ hw I)).2 _ (bd I m)
  · exact (h.2 (contragredientTwistInd lev nil hL hσ hw I)).2 _ (bd I m)
  · exact (h.2 _).2 _ (isHk_contragredientTwist lev nil hL hσ hw hk) _ (bd I m)

end ArtinAllFields.EF.An.Core.ContragredientTwist
