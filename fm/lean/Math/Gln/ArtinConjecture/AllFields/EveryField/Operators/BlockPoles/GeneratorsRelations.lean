import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.HaarMeasure
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr
namespace ArtinAllFields.EF.Op.BlockPoles
open CategoryTheory MonoidalCategory Ch _root_.ArtinAllFields.Cx Sh
open Topology
variable {p N : ℕ} [Fact p.Prime] {K R M : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup M] [Module R M] (X : Side p K)

variable (p N K R) in
structure TameModuleData where
  S : Set (Pl K)
  A : Set (Pos K)
  V : Rep.{0} R (GA K N)
  le : wild p K ⊆ S
  hA : A = ∅ ∨ A = .univ
  mod : IsMod (S \ wild p K) V

namespace TameModuleData
variable (t : TameModuleData p N K R) (V : Rep.{0} R (GA K N))

abbrev sys := sysOf X t.S (idRel N R t.S) (V ⊗ t.V) t.A
abbrev Lat : Type := GA K N ⧸ Tr.off t.S (cong p K N)
abbrev cf := coef t.S (cong p K N) (indSub (idRel N R t.S) V)

def sec : (t.Lat →₀ V) →ₗ[R] GA K N → V := .pi fun a => V.ρ a⁻¹ ∘ₗ Finsupp.lapply (a : t.Lat)
theorem sec_apply (z a) : t.sec V z a = V.ρ a⁻¹ (z a) := rfl

theorem sec_inj : Function.Injective (t.sec V) := fun z z' e => Finsupp.ext <| QuotientGroup.forall_mk.2 fun a => by
  simpa [sec_apply] using congr(V.ρ a ($e a))

theorem sec_act (g : GA K N) (z) :
    (fun a => t.sec V z (g⁻¹ * a)) = t.sec V ((z.equivMapDomain (MulAction.toPerm g)).mapRange (V.ρ g) (map_zero _)) := by ext; simp [sec_apply]

variable {V} {V' : Rep.{0} R (GA K N)}

theorem range_sec (h : IsAt t.S V) : LinearMap.range (t.sec V) = t.cf V := by
  obtain ⟨E, hE⟩ := ExactFreeChains.exists_lattices p V (ExactFreeChains.off_id (R := R) (N := N) (S := t.S))
  obtain ⟨e, he⟩ := ExactFreeChains.exists_id h
  rw [show t.sec V = (t.cf V).subtype ∘ₗ (Finsupp.mapRange.linearEquiv e ≪≫ₗ E).toLinearMap from
    LinearMap.ext fun z => funext fun a => ((hE _ a).trans (he (z a) a)).symm, LinearEquiv.range_comp, Submodule.range_subtype]

theorem ρ_tmul (g v w) : (V ⊗ t.V).ρ g (v ⊗ₜ w) = V.ρ g v ⊗ₜ t.V.ρ g w := rfl

variable (h : IsAt (wild p K) V) (h' : IsAt (wild p K) V')
include h

theorem isAt : IsAt t.S (V ⊗ t.V) := by
  have key {T} {V : Rep.{0} R (GA K N)} (h : ∀ g, V.ρ (part T g) = V.ρ g) (l : T ⊆ t.S) (g) : V.ρ (part t.S g) = V.ρ g := by
    rw [← h, part_part, Set.inter_eq_left.2 l, h]
  refine ⟨fun x => ?_, fun g => congrArg₂ TensorProduct.map (key h.2 t.le g) (key t.mod.at_ (fun _ => And.left) g)⟩
  induction x using TensorProduct.induction_on with
  | zero => exact .of_forall fun _ => map_zero _
  | tmul v w => filter_upwards [h.1 v, t.mod.smooth w] with g a b; rw [ρ_tmul, a, b]
  | add x y a b => filter_upwards [a, b] with g a b using (map_add _ _ _).trans (congrArg₂ _ a b)

theorem sec_mem (z) : t.sec (V ⊗ t.V) z ∈ t.cf _ := (t.range_sec (t.isAt h)).le ⟨z, rfl⟩

def ofL (s : List (SubspaceFlagVertex K N)) : (t.Lat →₀ (V ⊗ t.V :)) →ₗ[R] (t.sys X V).Ch where
  toFun z := Sys.of _ s (t.sec _ z)
  map_add' _ _ := by rw [map_add]; exact ((t.sys X V).isCo_of.lin s).add _ (t.sec_mem h _) _ (t.sec_mem h _)
  map_smul' _ _ := by rw [map_smul]; exact ((t.sys X V).isCo_of.lin s).smul _ _ (t.sec_mem h _)

def gn (s : List (SubspaceFlagVertex K N)) (q : t.Lat) : V →ₗ[R] t.V →ₗ[R] (t.sys X V).Ch := TensorProduct.curry (t.ofL X h s ∘ₗ Finsupp.lsingle q)

theorem generator_eq_of (s q v w) : t.gn X h s q v w = (t.sys X V).of s (t.sec (V ⊗ t.V) (.single q (v ⊗ₜ w))) := rfl

structure IsGen (η : List (SubspaceFlagVertex K N) → t.Lat → V →ₗ[R] t.V →ₗ[R] M) : Prop where
  nil : ∀ q v w, η [] q v w = 0
  dead : ∀ s, 1 ∉ X.alive t.A s → ∀ q v w, η s q v w = 0
  inv : ∀ (γ : GeneralLinearOver K N) s q v w, η (s.map (γ • ·)) (X.emb γ • q) (V.ρ (X.emb γ) v) (t.V.ρ (X.emb γ) w) = η s q v w

omit h in
theorem alive {s} {a : GA K N} (m : a ∈ X.alive t.A s) (b) : b ∈ X.alive t.A s := fun F sh =>
  (m F sh).imp_right (.imp_right (by rcases t.hA with e | e <;> simp [e]))

theorem isGen : t.IsGen X (t.gn X h) where
  nil _ _ _ := Sys.of_nil
  dead _ n _ _ _ := Sys.of_null (mem_vanish.2 fun _ m => (n (t.alive X m 1)).elim)
  inv γ s q v w := by
    have := (t.sys X V).isCo_of.inv γ s _ (t.sec_mem h (.single q (v ⊗ₜ w)))
    rw [show (t.sys X V).ρ γ (t.sec _ _) = _ from t.sec_act _ (X.emb γ) _, Finsupp.equivMapDomain_single, Finsupp.mapRange_single] at this
    exact this (t.sec_mem h _)

theorem d_generator (s q v w) : d (t.gn X h s q v w) = cob (t.gn X h · q v w) s := X.valid_sys.d_of (t.sec_mem h _)

@[elab_as_elim] theorem generator_induction₂ {P : (t.sys X V).Ch → Prop} (gen : ∀ s q v w, P (t.gn X h s q v w)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x := by
  have z : P 0 := by simpa using gen [] (1 : GA K N) 0 0
  refine Sys.Ch.ind (fun s f m => ?_) add x
  obtain ⟨y, rfl⟩ := (t.range_sec (t.isAt h)).ge m
  refine y.induction_linear (motive := fun y => P (t.ofL X h s y)) (by rwa [map_zero]) (fun _ _ => by rw [map_add]; apply add) fun q u => ?_
  let L : TensorProduct R V t.V →ₗ[R] _ := t.ofL X h s ∘ₗ Finsupp.lsingle q
  exact TensorProduct.induction_on (motive := fun u => P (L u)) u (by rwa [map_zero]) (gen s q) fun _ _ => by rw [map_add]; apply add

theorem exists_lift {η} (g : t.IsGen (V := V) (M := M) X η) : ∃ L : (t.sys X V).Ch →ₗ[R] M, ∀ s q v w, L (t.gn X h s q v w) = η s q v w := by
  obtain ⟨L, e⟩ : ∃ L : _ → (t.Lat →₀ (V ⊗ t.V :)) →ₗ[R] M, ∀ s q v w, L s (.single q (v ⊗ₜ w)) = η s q v w :=
    ⟨fun s => Finsupp.lsum R fun q => TensorProduct.lift (η s q), fun _ _ _ _ => Finsupp.lsum_single ..⟩
  have ext {L L' : (t.Lat →₀ (V ⊗ t.V :)) →ₗ[R] M} (h : ∀ q v w, L (.single q (v ⊗ₜ w)) = L' (.single q (v ⊗ₜ w))) : L = L' :=
    Finsupp.lhom_ext' fun q => TensorProduct.ext' (h q)
  have nil : L [] = 0 := ext fun _ _ _ => (e ..).trans (g.nil ..)
  obtain ⟨i, hi⟩ := (t.sec_inj (V ⊗ t.V)).hasLeftInverse
  have sub (s) : (t.sys X V).sub s = _ := (t.range_sec (t.isAt h)).symm
  suffices co : (t.sys X V).IsCo fun s f => L s (i f) from ⟨_, fun s q v w => (co.desc_of (t.sec_mem h _)).trans ((congrArg _ (hi _)).trans (e ..))⟩
  refine ⟨by simp [nil], fun s => ⟨?_, ?_⟩, fun s => ?_, fun γ s => ?_⟩ <;> rw [sub]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; simp only [← map_add, hi _]
  · rintro r _ ⟨x, rfl⟩; simp only [← map_smul, hi _]
  · intro f _ n
    by_cases a : 1 ∈ X.alive t.A s
    · rw [show f = 0 from funext fun b => mem_vanish.1 n b (t.alive X a b), ← (t.sec _).map_zero, hi, map_zero]
    · rw [show L s = 0 from ext fun _ _ _ => (e ..).trans (g.dead s a ..)]; rfl
  · rintro _ ⟨x, rfl⟩ -
    rw [show (t.sys X V).ρ γ (t.sec _ _) = _ from t.sec_act _ (X.emb γ) _, hi, hi]
    refine LinearMap.congr_fun (ext (L := L _ ∘ₗ Finsupp.mapRange.linearMap ((V ⊗ t.V).ρ (X.emb γ)) ∘ₗ
      (Finsupp.domLCongr (MulAction.toPerm (X.emb γ))).toLinearMap) fun q v w => ?_) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    exact (e ..).trans ((g.inv ..).trans (e ..).symm)

def mp (φ : V ⊗ t.V ⟶ V' ⊗ t.V) : (t.sys X V).Ch →ₗ[R] (t.sys X V').Ch := Sys.map _ _ id (φ.hom ∘ ·)

theorem map_generator (φ : V ⊗ t.V ⟶ V' ⊗ t.V) (s q) {v w v' w'} (e : φ.hom (v ⊗ₜ w) = v' ⊗ₜ w') : t.mp X φ (t.gn X h s q v w) = t.gn X h' s q v' w' := by
  rw [generator_eq_of, generator_eq_of, mp, (isMap_sysOf X _ _ φ le_rfl).map_of (t.sec_mem h _), List.map_id, ← e, ← Finsupp.mapRange_single (hf := map_zero φ.hom)]
  exact congrArg _ (funext fun a => Rep.hom_comm_apply φ _ _)

omit h in
theorem sec_fix {u} (wi : part (wild p K) u = u) {v} (e : V.ρ u v = v) (q w a) :
    t.sec (V ⊗ t.V) (.single q (v ⊗ₜ w)) (u * a) = t.sec (V ⊗ t.V) (.single q (v ⊗ₜ w)) a := by
  have one {T} (d : ∀ v ∈ T, v ∉ wild p K) : part T u = 1 := by rw [← wi, part_part, (Set.disjoint_left.2 d).inter_eq]; exact Lc.ga_ext (by simp)
  have hq : u • q = q := QuotientGroup.induction_on q fun b => QuotientGroup.eq.2 (by simp [Tr.mem_off, one (T := t.Sᶜ) fun _ => mt (t.le ·)])
  have := congrFun (t.sec_act (V ⊗ t.V) u (.single q (v ⊗ₜ w))) (u * a)
  rw [Finsupp.equivMapDomain_single, Finsupp.mapRange_single, inv_mul_cancel_left, ρ_tmul, e, ← t.mod.at_, one (T := t.S \ wild p K) fun _ => And.right, map_one, MulAction.toPerm_apply, hq] at this
  exact this.symm

end ArtinAllFields.EF.Op.BlockPoles.TameModuleData
