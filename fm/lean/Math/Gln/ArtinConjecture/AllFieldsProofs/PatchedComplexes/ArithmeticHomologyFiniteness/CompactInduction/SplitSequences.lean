import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Pointwise
open CategoryTheory Limits Topology

namespace ArtinAllFieldsProofs.NeatLevelResolution.SplitSequenceChains
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.EF.Op.BlockPoles ArtinAllFields.Ch
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.EF.Op.BlockPoles ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {T : Set (Pl K)}

theorem off_mem (b : GA K N) : (part Tᶜ b, (1 : GA K N), (1 : R)) ∈ idRel N R T := ⟨by simp [part_part], rfl⟩

theorem val_eq {V : Rep.{0} R (GA K N)} (hV : IsAt T V) {h : GA K N → V} (m : h ∈ indSub (idRel N R T) V) (g : GA K N) :
    h g = V.ρ g⁻¹ (h 1) := by
  have e := m.1 (g, part T g, 1) ⟨rfl, rfl⟩ 1
  simp only [one_smul, one_mul, hV.2] at e
  rw [← e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

def tm {V U : Rep.{0} R (GA K N)} (hU : IsAt T U) (t : V →ₗ[R] U) : indSub (idRel N R T) V →ₗ[R] indSub (idRel N R T) U where
  toFun h := ⟨fun g => U.ρ g⁻¹ (t (h.1 1)), by
    refine ⟨fun b hb g => ?_, ?_, {1}, isCompact_singleton, fun g hg => absurd (hg (g⁻¹, part T g⁻¹, 1) ⟨rfl, rfl⟩) (by simp)⟩
    · obtain ⟨e1, e2⟩ := hb
      rw [← e1, e2, one_smul, hU.2, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
    · filter_upwards [hU.1 (t (h.1 1))] with x hx g
      rw [mul_inv_rev, map_mul, Module.End.mul_apply]
      congr 1
      conv_lhs => rw [← hx]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => by simp)
  map_smul' _ _ := Subtype.ext (funext fun _ => by simp)

theorem inducedMapOfLinear_apply {V U : Rep.{0} R (GA K N)} (hU : IsAt T U) (t : V →ₗ[R] U) (h : indSub (idRel N R T) V) (g : GA K N) :
    (tm hU t h).1 g = U.ρ g⁻¹ (t (h.1 1)) := rfl

theorem tm_id_eq_id {V : Rep.{0} R (GA K N)} (hV : IsAt T V) : tm hV (LinearMap.id : V →ₗ[R] V) = LinearMap.id :=
  LinearMap.ext fun h => Subtype.ext (funext fun g => (val_eq hV h.2 g).symm)

theorem inducedMapOfLinear_add {V U : Rep.{0} R (GA K N)} (hU : IsAt T U) (t t' : V →ₗ[R] U) : tm hU (t + t') = tm hU t + tm hU t' :=
  LinearMap.ext fun h => Subtype.ext (funext fun g => by simp [inducedMapOfLinear_apply])

def il {V U : Rep.{0} R (GA K N)} (φ : V ⟶ U) : indSub (idRel N R T) V →ₗ[R] indSub (idRel N R T) U := (indMap (idRel N R T) φ).toLinearMap

theorem inducedMapOfHom_apply {V U : Rep.{0} R (GA K N)} (φ : V ⟶ U) (h : indSub (idRel N R T) V) (g : GA K N) : (il φ h).1 g = φ.hom (h.1 g) := rfl

theorem il_comp_tm {V U U' : Rep.{0} R (GA K N)} (hU : IsAt T U) (hU' : IsAt T U') (t : V →ₗ[R] U) (φ : U ⟶ U') :
    il φ ∘ₗ tm hU t = tm hU' (φ.hom.toLinearMap ∘ₗ t) :=
  LinearMap.ext fun h => Subtype.ext (funext fun g => by simp [inducedMapOfHom_apply, inducedMapOfLinear_apply, Rep.hom_comm_apply])

theorem tm_comp_il {V V' U : Rep.{0} R (GA K N)} (hU : IsAt T U) (t : V' →ₗ[R] U) (φ : V ⟶ V') :
    tm hU t ∘ₗ il φ = tm hU (t ∘ₗ φ.hom.toLinearMap) :=
  LinearMap.ext fun h => Subtype.ext (funext fun g => by simp [inducedMapOfHom_apply, inducedMapOfLinear_apply])


variable (p T) in
abbrev InducedCoefficientSubmodule (V : Rep.{0} R (GA K N)) : Submodule R (GA K N → V) := coef T (cong p K N) (indSub (idRel N R T) V)

variable (p T) in
def ee (V : Rep.{0} R (GA K N)) : (GA K N ⧸ Tr.off T (cong p K N) →₀ indSub (idRel N R T) V) ≃ₗ[R] InducedCoefficientSubmodule p T V :=
  (ExactFreeChains.exists_lattices p V off_mem).choose

theorem cosetFinsuppEval_apply (V : Rep.{0} R (GA K N)) (z : GA K N ⧸ Tr.off T (cong p K N) →₀ indSub (idRel N R T) V) (a : GA K N) :
    (ee p T V z).1 a = (z a).1 a := (ExactFreeChains.exists_lattices p V off_mem).choose_spec z a

variable (p) in
def mc {V U : Rep.{0} R (GA K N)} (τ : indSub (idRel N R T) V →ₗ[R] indSub (idRel N R T) U) : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U :=
  (ee p T U).toLinearMap ∘ₗ Finsupp.mapRange.linearMap τ ∘ₗ (ee p T V).symm.toLinearMap

theorem mc_comp {V U W : Rep.{0} R (GA K N)} (τ : indSub (idRel N R T) V →ₗ[R] indSub (idRel N R T) U)
    (σ : indSub (idRel N R T) U →ₗ[R] indSub (idRel N R T) W) : mc p (σ ∘ₗ τ) = mc p σ ∘ₗ mc p τ := by
  ext F : 1
  simp only [mc, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  ext l : 1
  simp

theorem mc_id {V : Rep.{0} R (GA K N)} : mc p (LinearMap.id : indSub (idRel N R T) V →ₗ[R] _) = LinearMap.id := by
  ext F : 1
  simp [mc]

theorem mc_add {V U : Rep.{0} R (GA K N)} (τ σ : indSub (idRel N R T) V →ₗ[R] indSub (idRel N R T) U) :
    mc p (τ + σ) = mc p τ + mc p σ := by
  ext F : 1
  simp only [mc, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply, ← map_add]
  congr 1
  ext l : 1
  simp

variable (p T) in
def cl {V U : Rep.{0} R (GA K N)} (φ : V ⟶ U) : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U where
  toFun F := ⟨φ.hom ∘ F.1, by
    obtain ⟨a, b⟩ := ExactFreeChains.mem_coef_id.1 F.2
    exact ExactFreeChains.mem_coef_id.2 ⟨fun x y => by simp [← Rep.hom_comm_apply, a x y], b.comp φ.hom.toLinearMap⟩⟩
  map_add' _ _ := Subtype.ext (funext fun _ => by simp)
  map_smul' _ _ := Subtype.ext (funext fun _ => by simp)

theorem cl_apply {V U : Rep.{0} R (GA K N)} (φ : V ⟶ U) (F : InducedCoefficientSubmodule p T V) (a : GA K N) : (cl p T φ F).1 a = φ.hom (F.1 a) := rfl

theorem coefficientMap_inducedMapOfHom {V U : Rep.{0} R (GA K N)} (φ : V ⟶ U) : mc p (il (T := T) φ) = cl p T φ := by
  ext F a
  obtain ⟨z, rfl⟩ := (ee p T V).surjective F
  simp [mc, cosetFinsuppEval_apply, cl_apply, inducedMapOfHom_apply]


section ch

def tr (X : Side p K) {W : Type} (γ : GeneralLinearOver K N) (F : GA K N → W) : GA K N → W := fun a => F ((X.emb γ)⁻¹ * a)

theorem tr_mul (X : Side p K) {W : Type} (γ δ : GeneralLinearOver K N) (F : GA K N → W) : tr X (γ * δ) F = tr X γ (tr X δ F) := by
  funext a; simp [tr, mul_assoc]

theorem tr_one (X : Side p K) {W : Type} (F : GA K N → W) : tr X 1 F = F := by funext a; simp [tr]

theorem tr_inv_tr (X : Side p K) {W : Type} (γ : GeneralLinearOver K N) (F : GA K N → W) : tr X γ⁻¹ (tr X γ F) = F := by
  rw [← tr_mul, inv_mul_cancel, tr_one]

theorem tr_tr_inv (X : Side p K) {W : Type} (γ : GeneralLinearOver K N) (F : GA K N → W) : tr X γ (tr X γ⁻¹ F) = F := by
  rw [← tr_mul, mul_inv_cancel, tr_one]

theorem tr_mem (X : Side p K) {V : Rep.{0} R (GA K N)} (γ : GeneralLinearOver K N) {F : GA K N → V} (h : F ∈ InducedCoefficientSubmodule p T V) : tr X γ F ∈ InducedCoefficientSubmodule p T V :=
  BorelIwasawa.coef_left h _

theorem tr_add (X : Side p K) {W : Type} [AddCommGroup W] (γ : GeneralLinearOver K N) (F G : GA K N → W) : tr X γ (F + G) = tr X γ F + tr X γ G := rfl
theorem tr_smul (X : Side p K) {W : Type} [AddCommGroup W] [Module R W] (γ : GeneralLinearOver K N) (r : R) (F : GA K N → W) :
    tr X γ (r • F) = r • tr X γ F := rfl
theorem tr_zero (X : Side p K) {W : Type} [AddCommGroup W] (γ : GeneralLinearOver K N) : tr X γ (0 : GA K N → W) = 0 := rfl
theorem tr_comp (X : Side p K) {W W' : Type} (γ : GeneralLinearOver K N) (w : W → W') (F : GA K N → W) : tr X γ (w ∘ F) = w ∘ tr X γ F := rfl

theorem exists_frame (X : Side p K) : ∃ fr : List (SubspaceFlagVertex K N) → GeneralLinearOver K N, ∀ γ s, s ≠ [] → fr (s.map (γ • ·)) = fr s * γ⁻¹ := by
  obtain ⟨fr, h⟩ := (X.valid_sys (R := ℤ) (W := ℤ) (S := ∅) (U := cong p K N) (π := ⊤) (A := ∅)).exists_frame
  exact ⟨fr, fun γ s ne => h γ s ne⟩

def frm (X : Side p K) : List (SubspaceFlagVertex K N) → GeneralLinearOver K N := (exists_frame X).choose

theorem frm_map (X : Side p K) (γ : GeneralLinearOver K N) (s : List (SubspaceFlagVertex K N)) (ne : s ≠ []) : frm X (s.map (γ • ·)) = frm X s * γ⁻¹ :=
  (exists_frame X).choose_spec γ s ne

def ex {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (F : GA K N → V) : GA K N → U :=
  if h : F ∈ InducedCoefficientSubmodule p T V then (ℓ ⟨F, h⟩).1 else 0

theorem ex_of {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) {F : GA K N → V} (h : F ∈ InducedCoefficientSubmodule p T V) : ex ℓ F = (ℓ ⟨F, h⟩).1 := dif_pos h

theorem ex_mem {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (F : GA K N → V) : ex ℓ F ∈ InducedCoefficientSubmodule p T U := by
  unfold ex; split_ifs; exacts [(ℓ _).2, zero_mem _]

abbrev sy (X : Side p K) (T : Set (Pl K)) (A : Set (Pos K)) (V : Rep.{0} R (GA K N)) := sysOf X T (idRel N R T) V A

def eta (X : Side p K) (A : Set (Pos K)) {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (s : List (SubspaceFlagVertex K N))
    (F : GA K N → V) : (sy X T A U).Ch :=
  (sy X T A U).of s (tr X (frm X s)⁻¹ (ex ℓ (tr X (frm X s) F)))

end ch


section chl
variable (X : Side p K) (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ)

theorem ex_add {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) {F G : GA K N → V} (hF : F ∈ InducedCoefficientSubmodule p T V) (hG : G ∈ InducedCoefficientSubmodule p T V) :
    ex ℓ (F + G) = ex ℓ F + ex ℓ G := by
  rw [ex_of ℓ hF, ex_of ℓ hG, ex_of ℓ (add_mem hF hG)]
  exact congrArg Subtype.val ((congrArg ℓ (Subtype.ext rfl : (⟨F + G, add_mem hF hG⟩ : InducedCoefficientSubmodule p T V) = ⟨F, hF⟩ + ⟨G, hG⟩)).trans (map_add _ _ _))

theorem ex_smul {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (r : R) {F : GA K N → V} (hF : F ∈ InducedCoefficientSubmodule p T V) :
    ex ℓ (r • F) = r • ex ℓ F := by
  rw [ex_of ℓ hF, ex_of ℓ (Submodule.smul_mem _ r hF)]
  exact congrArg Subtype.val ((congrArg ℓ (Subtype.ext rfl : (⟨r • F, Submodule.smul_mem _ r hF⟩ : InducedCoefficientSubmodule p T V) = r • ⟨F, hF⟩)).trans (map_smul _ _ _))

theorem ex_zero {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) : ex ℓ 0 = 0 := by
  rw [ex_of ℓ (zero_mem _)]
  exact congrArg Subtype.val ((congrArg ℓ (Subtype.ext rfl : (⟨0, zero_mem _⟩ : InducedCoefficientSubmodule p T V) = 0)).trans (map_zero _))

theorem ex_comp {V U W : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (ℓ' : InducedCoefficientSubmodule p T U →ₗ[R] InducedCoefficientSubmodule p T W) {F : GA K N → V}
    (hF : F ∈ InducedCoefficientSubmodule p T V) : ex (ℓ' ∘ₗ ℓ) F = ex ℓ' (ex ℓ F) := by
  rw [ex_of _ hF, ex_of ℓ' (ex_mem ℓ F)]
  simp only [ex_of ℓ hF, LinearMap.comp_apply]

theorem ex_plus {V U : Rep.{0} R (GA K N)} (ℓ ℓ' : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) {F : GA K N → V} (hF : F ∈ InducedCoefficientSubmodule p T V) :
    ex (ℓ + ℓ') F = ex ℓ F + ex ℓ' F := by
  rw [ex_of _ hF, ex_of _ hF, ex_of _ hF]; rfl

theorem ex_id {V : Rep.{0} R (GA K N)} {F : GA K N → V} (hF : F ∈ InducedCoefficientSubmodule p T V) : ex (LinearMap.id : InducedCoefficientSubmodule p T V →ₗ[R] _) F = F := by
  rw [ex_of _ hF]; rfl


theorem eta_nil {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (a : GA K N → V) : eta X A ℓ [] a = 0 := Sys.of_nil

theorem eta_add {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (s : List (SubspaceFlagVertex K N)) {a b : GA K N → V}
    (ha : a ∈ InducedCoefficientSubmodule p T V) (hb : b ∈ InducedCoefficientSubmodule p T V) : eta X A ℓ s (a + b) = eta X A ℓ s a + eta X A ℓ s b := by
  have ha' := tr_mem X (frm X s) (T := T) ha
  have hb' := tr_mem X (frm X s) (T := T) hb
  unfold eta
  rw [tr_add, ex_add ℓ ha' hb', tr_add]
  exact ((sy X T A U).isCo_of.lin s).add _ (tr_mem X _ (ex_mem ℓ _)) _ (tr_mem X _ (ex_mem ℓ _))

theorem eta_smul {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (s : List (SubspaceFlagVertex K N)) (r : R) {a : GA K N → V}
    (ha : a ∈ InducedCoefficientSubmodule p T V) : eta X A ℓ s (r • a) = r • eta X A ℓ s a := by
  have ha' := tr_mem X (frm X s) (T := T) ha
  unfold eta
  rw [tr_smul, ex_smul ℓ r ha', tr_smul]
  exact ((sy X T A U).isCo_of.lin s).smul r _ (tr_mem X _ (ex_mem ℓ _))

include hA in
theorem eta_null {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (s : List (SubspaceFlagVertex K N)) {a : GA K N → V}
    (hn : a ∈ ArtinAllFields.Ch.vanish R V (X.alive A s)) : eta X A ℓ s a = 0 := by
  by_cases h : ∃ b, b ∈ X.alive A s
  · obtain ⟨b, hb⟩ := h
    have : a = 0 := funext fun y => ArtinAllFields.Ch.mem_vanish.1 hn y (ExactFreeChains.mem_alive_of_mem_alive X hA hb y)
    subst this
    unfold eta
    rw [tr_zero, ex_zero, tr_zero]
    exact Sys.of_zero
  · push_neg at h
    exact Sys.of_null (ArtinAllFields.Ch.mem_vanish.2 fun y hy => absurd hy (h y))

theorem eta_inv {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (γ : GeneralLinearOver K N) (s : List (SubspaceFlagVertex K N)) (a : GA K N → V) :
    eta X A ℓ (s.map (γ • ·)) (tr X γ a) = eta X A ℓ s a := by
  by_cases ne : s = []
  · subst ne; rw [List.map_nil, eta_nil, eta_nil]
  have hY : tr X (frm X s)⁻¹ (ex ℓ (tr X (frm X s) a)) ∈ InducedCoefficientSubmodule p T U := tr_mem X _ (ex_mem ℓ _)
  have h1 : tr X (frm X s)⁻¹ (ex ℓ (tr X (frm X s) a)) ∈ (sy X T A U).sub s := by simp only [Side.sys_sub]; exact hY
  have h2 : (sy X T A U).ρ γ (tr X (frm X s)⁻¹ (ex ℓ (tr X (frm X s) a))) ∈ (sy X T A U).sub (s.map ((sy X T A U).act γ)) := by
    simp only [Side.sys_sub]; exact tr_mem X γ hY
  have key := (sy X T A U).isCo_of.inv γ s _ h1 h2
  have hact : (sy X T A U).act γ = (γ • ·) := funext fun x => Side.sys_act X _ A γ x
  have hρ : (sy X T A U).ρ γ (tr X (frm X s)⁻¹ (ex ℓ (tr X (frm X s) a))) = tr X γ (tr X (frm X s)⁻¹ (ex ℓ (tr X (frm X s) a))) :=
    funext fun b => Side.sys_ρ X _ A γ _ b
  rw [hact, hρ] at key
  have e2 : tr X (frm X (s.map (γ • ·)))⁻¹ (ex ℓ (tr X (frm X (s.map (γ • ·))) (tr X γ a))) = tr X γ (tr X (frm X s)⁻¹ (ex ℓ (tr X (frm X s) a))) := by
    rw [frm_map X γ s ne, ← tr_mul, inv_mul_cancel_right, mul_inv_rev, inv_inv, tr_mul]
  unfold eta
  rw [e2]
  exact key

include hA in
theorem isCo_eta {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) : (sy X T A V).IsCo (eta X A ℓ) :=
  ⟨eta_nil X A ℓ, fun s => ⟨fun a ha b hb => eta_add X A ℓ s ha hb, fun r a ha => eta_smul X A ℓ s r ha⟩,
    fun s a _ hn => eta_null X A hA ℓ s hn, fun γ s a _ _ => eta_inv X A ℓ γ s a⟩

def coefficientChainMap {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) : (sy X T A V).Ch →ₗ[R] (sy X T A U).Ch :=
  (sy X T A V).desc (eta X A ℓ)

include hA in
theorem chainLinearMap_of {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (s : List (SubspaceFlagVertex K N)) {F : GA K N → V} (hF : F ∈ InducedCoefficientSubmodule p T V) :
    coefficientChainMap X A ℓ ((sy X T A V).of s F) = eta X A ℓ s F :=
  (isCo_eta X A hA ℓ).desc_of hF

include hA in
theorem coefficientChainMap_comp {V U W : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) (ℓ' : InducedCoefficientSubmodule p T U →ₗ[R] InducedCoefficientSubmodule p T W) :
    coefficientChainMap X A (ℓ' ∘ₗ ℓ) = coefficientChainMap X A ℓ' ∘ₗ coefficientChainMap X A ℓ :=
  Sys.hom_ext fun s _ F hF => by
    rw [LinearMap.comp_apply, chainLinearMap_of X A hA _ s hF, chainLinearMap_of X A hA _ s hF]
    simp only [eta]
    rw [chainLinearMap_of X A hA _ s (tr_mem X _ (ex_mem ℓ _))]
    simp only [eta]
    rw [tr_tr_inv, ex_comp ℓ ℓ' (tr_mem X _ hF)]

include hA in
theorem coefficientChainMap_id {V : Rep.{0} R (GA K N)} : coefficientChainMap X A (LinearMap.id : InducedCoefficientSubmodule p T V →ₗ[R] _) = LinearMap.id :=
  Sys.hom_ext fun s _ F hF => by
    rw [chainLinearMap_of X A hA _ s hF]
    simp only [eta, LinearMap.id_apply]
    rw [ex_id (tr_mem X _ hF), tr_inv_tr]

include hA in
theorem coefficientChainMap_add {V U : Rep.{0} R (GA K N)} (ℓ ℓ' : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) : coefficientChainMap X A (ℓ + ℓ') = coefficientChainMap X A ℓ + coefficientChainMap X A ℓ' :=
  Sys.hom_ext fun s _ F hF => by
    rw [LinearMap.add_apply, chainLinearMap_of X A hA _ s hF, chainLinearMap_of X A hA _ s hF, chainLinearMap_of X A hA _ s hF]
    simp only [eta]
    rw [ex_plus ℓ ℓ' (tr_mem X _ hF), tr_add]
    exact ((sy X T A U).isCo_of.lin s).add _ (tr_mem X _ (ex_mem ℓ _)) _ (tr_mem X _ (ex_mem ℓ' _))

include hA in
theorem map_eq {V U : Rep.{0} R (GA K N)} (φ : V ⟶ U) :
    (sy X T A V).map (sy X T A U) id (φ.hom ∘ ·) = coefficientChainMap X A (cl p T φ) :=
  Sys.hom_ext fun s _ F hF => by
    rw [(isMap_sysOf X T (idRel N R T) φ (le_refl A)).map_of hF, chainLinearMap_of X A hA _ s hF, List.map_id]
    simp only [eta]
    rw [ex_of _ (tr_mem X _ hF)]
    change _ = (sy X T A U).of s (tr X (frm X s)⁻¹ (φ.hom ∘ tr X (frm X s) F))
    rw [← tr_comp, tr_inv_tr]

include hA in
theorem coefficientChainMap_degree_zero {V U : Rep.{0} R (GA K N)} (ℓ : InducedCoefficientSubmodule p T V →ₗ[R] InducedCoefficientSubmodule p T U) : Deg 0 (coefficientChainMap X A ℓ) := fun n x hx => by
  rw [add_zero]
  exact Sys.mem_of_deg (coefficientChainMap X A ℓ) (fun s F hF l => by rw [chainLinearMap_of X A hA _ s hF]; exact Sys.of_mem l) hx

end chl


section split
variable (X : Side p K) (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ)
variable {U V W : Rep.{0} R (GA K N)} (hU : IsAt T U) (hV : IsAt T V) (f : U ⟶ V) (g : V ⟶ W) (r : V →ₗ[R] U) (s : W →ₗ[R] V)

include hV in
theorem coefficient_retraction_comp (hr : ∀ u, r (f.hom u) = u) : mc p (tm hU r) ∘ₗ cl p T f = LinearMap.id := by
  rw [← coefficientMap_inducedMapOfHom, ← mc_comp, tm_comp_il, show r ∘ₗ f.hom.toLinearMap = LinearMap.id from LinearMap.ext hr, tm_id_eq_id, mc_id]

theorem cl_comp_mc_tm_eq_id (hW : IsAt T W) (hs : ∀ w, g.hom (s w) = w) : cl p T g ∘ₗ mc p (tm hV s) = LinearMap.id := by
  rw [← coefficientMap_inducedMapOfHom, ← mc_comp, il_comp_tm hV hW, show g.hom.toLinearMap ∘ₗ s = LinearMap.id from LinearMap.ext hs, tm_id_eq_id, mc_id]

theorem coefficient_splitting_id (hid : ∀ v, f.hom (r v) + s (g.hom v) = v) :
    cl p T f ∘ₗ mc p (tm hU r) + mc p (tm hV s) ∘ₗ cl p T g = LinearMap.id := by
  rw [← coefficientMap_inducedMapOfHom, ← coefficientMap_inducedMapOfHom, ← mc_comp, ← mc_comp, il_comp_tm hU hV, tm_comp_il, ← mc_add, ← inducedMapOfLinear_add,
    show f.hom.toLinearMap ∘ₗ r + s ∘ₗ g.hom.toLinearMap = LinearMap.id from LinearMap.ext hid, tm_id_eq_id, mc_id]

end split


section se
variable (X : Side p K) (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ)
variable {U V W : Rep.{0} R (GA K N)} (hU : IsAt T U) (hV : IsAt T V) (hW : IsAt T W) (f : U ⟶ V) (g : V ⟶ W)
  (r : V →ₗ[R] U) (s : W →ₗ[R] V)

include hA hU hV hW in
theorem chains_shortExact (hr : ∀ u, r (f.hom u) = u) (hs : ∀ w, g.hom (s w) = w) (hid : ∀ v, f.hom (r v) + s (g.hom v) = v)
    (z : f ≫ g = 0) :
    (ShortComplex.mk ((chains X T (idRel N R T) A).map f) ((chains X T (idRel N R T) A).map g)
      (by rw [← Functor.map_comp, z, Functor.map_zero])).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_
  let dU := (X.valid_sys (S := T) (U := cong p K N) (π := indSub (idRel N R T) U) (A := A)).isDifferentialGraded₂
  let dV := (X.valid_sys (S := T) (U := cong p K N) (π := indSub (idRel N R T) V) (A := A)).isDifferentialGraded₂
  let dW := (X.valid_sys (S := T) (U := cong p K N) (π := indSub (idRel N R T) W) (A := A)).isDifferentialGraded₂
  have vf : ∀ x, dV.val i ((((chains X T (idRel N R T) A).map f).f i).hom x) = coefficientChainMap X A (cl p T f) (dU.val i x) := fun x =>
    (ExactFreeChains.val_chMap X f i x).trans (by rw [map_eq X A hA f])
  have vg : ∀ x, dW.val i ((((chains X T (idRel N R T) A).map g).f i).hom x) = coefficientChainMap X A (cl p T g) (dV.val i x) := fun x =>
    (ExactFreeChains.val_chMap X g i x).trans (by rw [map_eq X A hA g])
  let rr : (dV.cx.X i) ⟶ (dU.cx.X i) := ModuleCat.ofHom (dV.entry dU (coefficientChainMap X A (mc p (tm hU r))) i i)
  let ss : (dW.cx.X i) ⟶ (dV.cx.X i) := ModuleCat.ofHom (dW.entry dV (coefficientChainMap X A (mc p (tm hV s))) i i)
  have vr : ∀ x, dU.val i (rr.hom x) = coefficientChainMap X A (mc p (tm hU r)) (dV.val i x) := fun x =>
    dV.val_entry dU (coefficientChainMap_degree_zero X A hA _) (add_zero i) x
  have vs : ∀ x, dV.val i (ss.hom x) = coefficientChainMap X A (mc p (tm hV s)) (dW.val i x) := fun x =>
    dW.val_entry dV (coefficientChainMap_degree_zero X A hA _) (add_zero i) x
  refine ShortComplex.Splitting.shortExact
    { r := rr, s := ss, f_r := ?_, s_g := ?_, id := ?_ }
  · have k1 : ∀ y, coefficientChainMap X A (mc p (tm hU r)) (coefficientChainMap X A (cl p T f) y) = y := fun y => by
      rw [← LinearMap.comp_apply, ← coefficientChainMap_comp X A hA, coefficient_retraction_comp hU hV f r hr, coefficientChainMap_id X A hA, LinearMap.id_apply]
    ext x
    apply dU.val_injective
    exact (vr _).trans ((congrArg _ (vf x)).trans (k1 _))
  · have k2 : ∀ y, coefficientChainMap X A (cl p T g) (coefficientChainMap X A (mc p (tm hV s)) y) = y := fun y => by
      rw [← LinearMap.comp_apply, ← coefficientChainMap_comp X A hA, cl_comp_mc_tm_eq_id hV g s hW hs, coefficientChainMap_id X A hA, LinearMap.id_apply]
    ext x
    apply dW.val_injective
    exact (vg _).trans ((congrArg _ (vs x)).trans (k2 _))
  · have k3 : ∀ y, coefficientChainMap X A (cl p T f) (coefficientChainMap X A (mc p (tm hU r)) y) + coefficientChainMap X A (mc p (tm hV s)) (coefficientChainMap X A (cl p T g) y) = y := fun y => by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (coefficientChainMap X A (mc p (tm hV s))), ← coefficientChainMap_comp X A hA,
        ← coefficientChainMap_comp X A hA, ← LinearMap.add_apply, ← coefficientChainMap_add X A hA, coefficient_splitting_id hU hV f g r s hid, coefficientChainMap_id X A hA, LinearMap.id_apply]
    ext x
    apply dV.val_injective
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ((vf _).trans (congrArg _ (vr x))) ((vs _).trans (congrArg _ (vg x)))).trans (k3 _))

end se


end ArtinAllFieldsProofs.NeatLevelResolution.SplitSequenceChains

namespace ArtinAllFieldsProofs.NeatLevelResolution.InducedChainsRetract
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.EF.Op.BlockPoles
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.EF.Op.BlockPoles

variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R]
  {V : Rep.{0} R (GA K N)} {J : Subgroup (GA K N)} {P : GA K N ⧸ J.comap (part (wild p K)) → Module.End R V}

abbrev o : GA K N ⧸ J.comap (part (wild p K)) := ((1 : GA K N) : GA K N ⧸ J.comap (part (wild p K)))

theorem mem_comap (hI : IsInd p V J P) {j : GA K N} (h : j ∈ J) : j ∈ J.comap (part (wild p K)) := by
  rw [Subgroup.mem_comap, hI.co.at_ j h]; exact h

theorem smul_one (g : GA K N) : g • (o : GA K N ⧸ J.comap (part (wild p K))) = (g : GA K N ⧸ J.comap (part (wild p K))) := by
  rw [o, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

theorem comm (hI : IsInd p V J P) {j : GA K N} (h : j ∈ J) (v : V) : P o (V.ρ j v) = V.ρ j (P o v) := by
  have e := hI.eqv j o v
  rwa [smul_one, show ((j : GA K N) : GA K N ⧸ J.comap (part (wild p K))) = o from QuotientGroup.eq.2 (by simpa using (J.comap (part (wild p K))).inv_mem (mem_comap hI h))] at e

variable (P) in
def inducingRepresentation (hI : IsInd p V J P) : Representation R J (LinearMap.range (P o)) where
  toFun j := (V.ρ j).restrict fun m hm => by
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hm
    exact ⟨V.ρ j v, comm hI j.2 v⟩
  map_one' := LinearMap.ext fun m => Subtype.ext (by simp)
  map_mul' _ _ := LinearMap.ext fun m => Subtype.ext (by simp)

theorem inducingRepresentation_apply (hI : IsInd p V J P) (j : J) (m : LinearMap.range (P o)) : (inducingRepresentation P hI j m).1 = V.ρ j m.1 := rfl

variable (P) in
abbrev InducingRep (hI : IsInd p V J P) : Rep.{0} R J := Rep.of (inducingRepresentation P hI)

theorem isSm_Mr_of_isInd (hI : IsInd p V J P) : IsSmoothRep (InducingRep P hI) := fun m => by
  have t : Filter.Tendsto (Subtype.val : J → GA K N) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto' 1 1 rfl
  filter_upwards [t.eventually (hI.at_.1 m.1)] with j hj
  exact Subtype.ext hj

theorem finite_inducingRep (hI : IsInd p V J P) : Module.Finite R (InducingRep P hI) := Module.Finite.iff_fg.2 hI.fg

theorem support_finite (hI : IsInd p V J P) (v : V) : (Function.support fun q => P q v).Finite := by
  by_contra h
  have e := hI.sum v
  rw [finsum_of_infinite_support h] at e
  subst e
  exact h (by simp)

abbrev bJ : Set (GA K N × J × R) := {b | part (wild p K) b.1 = b.2.1 ∧ b.2.2 = 1}

def af (hI : IsInd p V J P) (v : V) : GA K N → InducingRep P hI := fun g => ⟨P o (V.ρ g⁻¹ v), LinearMap.mem_range_self _ _⟩

theorem inducedFunction_mem_indSub (hI : IsInd p V J P) (v : V) : af hI v ∈ indSub (bJ (p := p) (R := R) (J := J)) (InducingRep P hI) := by
  refine ⟨fun b hb g => ?_, ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := hb
    rw [e2, one_smul]
    apply Subtype.ext
    change V.ρ b.2.1 (P o (V.ρ (g * b.1)⁻¹ v)) = P o (V.ρ g⁻¹ v)
    rw [← comm hI b.2.1.2, ← e1, hI.at_.2]
    congr 1
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  · filter_upwards [hI.at_.1 v] with x hx g
    apply Subtype.ext
    change P o (V.ρ (x * g)⁻¹ v) = P o (V.ρ g⁻¹ v)
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]
    congr 2
    conv_lhs => rw [← hx]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · refine ⟨(fun q => Quotient.out q) '' (Function.support fun q => P q v), ((support_finite hI v).image _).isCompact, fun g hg => ?_⟩
    by_contra hne
    have hq : P (g : GA K N ⧸ J.comap (part (wild p K))) v ≠ 0 := by
      intro h0
      apply hne
      apply Subtype.ext
      change P o (V.ρ g⁻¹ v) = 0
      have e := hI.eqv g⁻¹ (g : GA K N ⧸ J.comap (part (wild p K))) v
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel] at e
      rw [e, h0, map_zero]
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul (J.comap (part (wild p K))) g
    exact hg ((h : GA K N), ⟨part (wild p K) h, h.2⟩, 1) ⟨rfl, rfl⟩ ⟨_, hq, eh⟩


def al (hI : IsInd p V J P) : V →ₗ[R] indSub (bJ (p := p) (R := R) (J := J)) (InducingRep P hI) where
  toFun v := ⟨af hI v, inducedFunction_mem_indSub hI v⟩
  map_add' _ _ := Subtype.ext (funext fun g => Subtype.ext (by simp [af]))
  map_smul' _ _ := Subtype.ext (funext fun g => Subtype.ext (by simp [af]))

theorem auxMap_apply_formula (hI : IsInd p V J P) (v : V) (g : GA K N) : ((al hI v).1 g).1 = P o (V.ρ g⁻¹ v) := rfl

theorem al_equivariant (hI : IsInd p V J P) (h : GA K N) (v : V) : al hI (V.ρ h v) = indRho bJ (InducingRep P hI) h (al hI v) :=
  Subtype.ext (funext fun x => Subtype.ext (by
    rw [indRho_apply, auxMap_apply_formula, auxMap_apply_formula, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]))

theorem finite_image {C : Set (GA K N)} (hI : IsInd p V J P) (hC : IsCompact C) :
    ((QuotientGroup.mk : GA K N → GA K N ⧸ J.comap (part (wild p K))) '' C).Finite := by
  have : DiscreteTopology (GA K N ⧸ J.comap (part (wild p K))) := QuotientGroup.discreteTopology hI.co.isOpen
  exact (hC.image continuous_quotient_mk').finite_of_discrete

def psi (hI : IsInd p V J P) (f : indSub (bJ (p := p) (R := R) (J := J)) (InducingRep P hI)) (g : GA K N) : V := V.ρ g (f.1 g).1

theorem psi_mul (hI : IsInd p V J P) (f : indSub (bJ (p := p) (R := R) (J := J)) (InducingRep P hI)) (g b : GA K N)
    (hb : b ∈ J.comap (part (wild p K))) : psi hI f (g * b) = psi hI f g := by
  have e := congrArg Subtype.val (f.2.1 (b, ⟨part (wild p K) b, hb⟩, 1) ⟨rfl, rfl⟩ g)
  rw [one_smul, inducingRepresentation_apply] at e
  unfold psi
  rw [map_mul, Module.End.mul_apply, ← hI.at_.2 b]
  exact congrArg _ e

theorem psi_out (hI : IsInd p V J P) (f : indSub (bJ (p := p) (R := R) (J := J)) (InducingRep P hI)) (g : GA K N) :
    psi hI f (Quotient.out (g : GA K N ⧸ J.comap (part (wild p K)))) = psi hI f g := by
  obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul (J.comap (part (wild p K))) g
  rw [eh, psi_mul hI f g h h.2]

theorem bsupp (hI : IsInd p V J P) (f : indSub (bJ (p := p) (R := R) (J := J)) (InducingRep P hI)) :
    (Function.support fun q : GA K N ⧸ J.comap (part (wild p K)) => psi hI f (Quotient.out q)).Finite := by
  obtain ⟨C, hC, e⟩ := f.2.2.2
  refine (finite_image hI hC).subset fun q hq => ?_
  by_contra hn
  apply hq
  have : (f.1 (Quotient.out q)) = 0 := e _ fun b hb hm => hn ⟨_, hm, by
    refine (QuotientGroup.eq.2 ?_).trans (QuotientGroup.out_eq' q)
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    refine (J.comap (part (wild p K))).inv_mem ?_
    rw [Subgroup.mem_comap, hb.1]; exact b.2.1.2⟩
  simp [psi, this]

def bl (hI : IsInd p V J P) : indSub (bJ (p := p) (R := R) (J := J)) (InducingRep P hI) →ₗ[R] V where
  toFun f := ∑ᶠ q : GA K N ⧸ J.comap (part (wild p K)), psi hI f (Quotient.out q)
  map_add' f f' := by
    rw [← finsum_add_distrib (bsupp hI f) (bsupp hI f')]
    exact finsum_congr fun q => by simp [psi]
  map_smul' r f := by
    rw [RingHom.id_apply, smul_finsum' r (bsupp hI f)]
    exact finsum_congr fun q => by simp [psi]

theorem bl_equivariant (hI : IsInd p V J P) (h : GA K N) (f : indSub (bJ (p := p) (R := R) (J := J)) (InducingRep P hI)) :
    bl hI (indRho bJ (InducingRep P hI) h f) = V.ρ h (bl hI f) := by
  change ∑ᶠ q : GA K N ⧸ J.comap (part (wild p K)), psi hI (indRho bJ (InducingRep P hI) h f) (Quotient.out q) =
    V.ρ h (∑ᶠ q : GA K N ⧸ J.comap (part (wild p K)), psi hI f (Quotient.out q))
  rw [map_finsum (V.ρ h) (bsupp hI f)]
  have key : ∀ q : GA K N ⧸ J.comap (part (wild p K)),
      psi hI (indRho bJ (InducingRep P hI) h f) (Quotient.out q) = V.ρ h (psi hI f (Quotient.out (h⁻¹ • q))) := fun q => by
    have e1 : h⁻¹ • q = ((h⁻¹ * Quotient.out q : GA K N) : GA K N ⧸ J.comap (part (wild p K))) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    rw [e1, psi_out]
    unfold psi
    rw [indRho_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  rw [finsum_congr key]
  exact finsum_comp_equiv (MulAction.toPerm h⁻¹ : Equiv.Perm (GA K N ⧸ J.comap (part (wild p K)))) (f := fun q => V.ρ h (psi hI f (Quotient.out q)))

theorem bl_al_eq_self (hI : IsInd p V J P) (v : V) : bl hI (al hI v) = v := by
  change ∑ᶠ q : GA K N ⧸ J.comap (part (wild p K)), psi hI (al hI v) (Quotient.out q) = v
  conv_rhs => rw [← hI.sum v]
  refine finsum_congr fun q => ?_
  unfold psi
  rw [auxMap_apply_formula, ← hI.eqv, smul_one, QuotientGroup.out_eq']
  congr 1
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem retract (hI : IsInd p V J P) : ∃ M : Rep.{0} R J, IsSmoothRep M ∧ Module.Finite R M ∧
    ∃ (a : V ⟶ (compactInductionFunctor R (wild p K) J).obj M) (b : (compactInductionFunctor R (wild p K) J).obj M ⟶ V), a ≫ b = 𝟙 V := by
  let a' : V →ₗ[R] (compactInductionFunctor R (wild p K) J).obj (InducingRep P hI) := al hI
  let b' : (compactInductionFunctor R (wild p K) J).obj (InducingRep P hI) →ₗ[R] V := bl hI
  refine ⟨InducingRep P hI, isSm_Mr_of_isInd hI, finite_inducingRep hI, lin _ _ a', lin _ _ b', ?_⟩
  have ha := lin_apply a' (al_equivariant hI)
  have hb := lin_apply b' (bl_equivariant hI)
  apply Rep.hom_ext
  ext v
  change (lin _ _ b').hom ((lin _ _ a').hom v) = v
  rw [ha, hb]
  exact bl_al_eq_self hI v


end ArtinAllFieldsProofs.NeatLevelResolution.InducedChainsRetract

namespace ArtinAllFieldsProofs.NeatLevelResolution.FiniteHomologyTwoOutOfThree

theorem fin_of_retract {k : Type} [Field k] {C : Type*} [Category C] (F : C ⥤ ArtinAllFields.OperatorCalculus.Cx k) {U V : C} (f : U ⟶ V) (g : V ⟶ U)
    (e : f ≫ g = 𝟙 U) (i : ℤ) (h : Module.Finite k ((F.obj V).homology i)) : Module.Finite k ((F.obj U).homology i) := by
  have c : HomologicalComplex.homologyMap (F.map f) i ≫ HomologicalComplex.homologyMap (F.map g) i = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← F.map_comp, e, F.map_id, HomologicalComplex.homologyMap_id]
  refine Module.Finite.of_surjective (HomologicalComplex.homologyMap (F.map g) i).hom fun y => ⟨(HomologicalComplex.homologyMap (F.map f) i).hom y, ?_⟩
  exact congr($(c).hom y)

theorem fin_mid {k : Type} [Field k] {S : ShortComplex (ArtinAllFields.OperatorCalculus.Cx k)} (se : S.ShortExact) (i : ℤ)
    (h1 : Module.Finite k (S.X₁.homology i)) (h3 : Module.Finite k (S.X₃.homology i)) : Module.Finite k (S.X₂.homology i) := by
  have ex := (se.homology_exact₂ i).moduleCat_range_eq_ker
  have : IsNoetherian k (S.X₁.homology i) := IsNoetherian.iff_fg.2 h1
  have : IsNoetherian k (S.X₃.homology i) := IsNoetherian.iff_fg.2 h3
  have := isNoetherian_of_range_eq_ker _ _ ex
  exact IsNoetherian.iff_fg.1 inferInstance

theorem fin_right {k : Type} [Field k] {S : ShortComplex (ArtinAllFields.OperatorCalculus.Cx k)} (se : S.ShortExact) (i : ℤ)
    (h1 : Module.Finite k (S.X₁.homology (i + 1))) (h2 : Module.Finite k (S.X₂.homology i)) : Module.Finite k (S.X₃.homology i) := by
  have ex := (se.homology_exact₃ i (i + 1) rfl).moduleCat_range_eq_ker
  have : IsNoetherian k (S.X₁.homology (i + 1)) := IsNoetherian.iff_fg.2 h1
  have : IsNoetherian k (S.X₂.homology i) := IsNoetherian.iff_fg.2 h2
  have := isNoetherian_of_range_eq_ker _ _ ex
  exact IsNoetherian.iff_fg.1 inferInstance


end ArtinAllFieldsProofs.NeatLevelResolution.FiniteHomologyTwoOutOfThree
