import Gln.GaussianModel.Cohomology.Classes.GradedModules
import Gln.GaussianModel.Cohomology.Classes.BaseChange.GroundRing

noncomputable section
open CategoryTheory Function

namespace GaussianCohomology
variable {S : Type} [Ring S]

def Conjugate {α : Type} (φ ψ : α → S) : Prop := ∀ s : Finset α, ∃ θ, IsUnit θ ∧ ∀ x ∈ s, θ * φ x = ψ x * θ

end GaussianCohomology

namespace RamanujanBound.Variety
open GaussianCohomology

variable {k K : Type} [Field k] [Field K] {X : Variety k} {Y : Variety K} {Λ Λ' N : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra K Λ']
  [Ring N] [Algebra k N]

namespace Rep

structure IsChange (f : Map Y X) (φ : Λ →+* Λ') (E : X.Rep Λ) (E' : Y.Rep Λ') (u : E → E') : Prop where
  changes : f.Changes φ
  smul (a : X.A) (m : E) : u (a • m) = f.ring a • u m
  mem {g : X.G} {m : E} : m ∈ E.deg g → u m ∈ E'.deg (f.deg g)
  induces : Induces φ u

structure IsMap (φ : Λ →ₐ[k] N) (E : X.Rep Λ) (E' : X.Rep N) (u : E.toMod ⟶ E'.toMod) : Prop where
  induces : Induces (M := E) (M' := E') (φ : Λ →+* N) u.hom

section
variable {f : Map Y X} {φ : Λ →+* Λ'} {E : X.Rep Λ} {E' : Y.Rep Λ'} {u : E → E'}

theorem IsChange.add (h : IsChange f φ E E' u) (m n : E) : u (m + n) = u m + u n := h.induces.add m n
theorem IsChange.act (h : IsChange f φ E E' u) (r : Λ) (m : E) : u (E.act r m) = E'.act (φ r) (u m) := h.induces.smul r m

@[simps] def IsChange.lin (h : IsChange f φ E E' u) : E →ₛₗ[f.ring] E' := ⟨⟨u, h.add⟩, h.smul⟩

def IsChange.part (h : IsChange f φ E E' u) (g : X.G) : E.Part g →ₛₗ[φ] E'.Part (f.deg g) :=
  ⟨⟨fun m => ⟨u m.1, h.mem m.2⟩, fun m n => Part.ext (h.add m.1 n.1)⟩, fun r m => Part.ext (h.act r m.1)⟩

@[simp] theorem IsChange.val_part (h : IsChange f φ E E' u) {g : X.G} (m : E.Part g) : (h.part g m).val = u m.val := rfl

theorem exists_change (c : f.Changes φ) (E : X.Rep Λ) : ∃ (E' : Y.Rep Λ') (u : E → E'), IsChange f φ E E' u := by
  have ⟨σ, h, e⟩ := c
  obtain ⟨P, _, _, _, _, j, hj⟩ : ∃ (P : Type) (_ : AddCommGroup P) (_ : Module Λ' P) (_ : Module K P) (_ : IsScalarTower K Λ' P) (j : E →ₛₗ[φ] P),
    Induces φ j := ⟨Induced φ E, inferInstance, inferInstance, inferInstance, inferInstance, _, (isInduced_of φ E).induces⟩
  obtain ⟨_, _, _, s⟩ : ∃ (_ : Module Y.A P) (_ : IsScalarTower K Y.A P) (_ : SMulCommClass Λ' Y.A P), ∀ (a : X.A) m, j (a • m) = f.ring a • j m := by
    have sc (a : k) (m : E) : j (a • m) = σ a • j m := by rw [← algebraMap_smul Λ, j.map_smulₛₗ, e, algebraMap_smul]
    choose ρ hρ using fun a : X.A => hj.exists_lift (fun m => j (a • m)) (by simp) (by simp [smul_comm a])
    let r : X.A →+* Module.End Λ' P :=
      .mk' ⟨⟨ρ, hj.hom_ext (by simp [hρ])⟩, fun _ _ => hj.hom_ext (by simp [hρ, mul_smul])⟩ fun _ _ => hj.hom_ext (by simp [hρ, add_smul])
    obtain ⟨w, hw⟩ := h.induces.exists_algHom r fun a => hj.hom_ext fun m => (hρ _ m).trans (by simp [sc])
    let i := Module.compHom P w.toRingHom
    exact ⟨i, .of_algebraMap_smul fun a x => congr($(w.commutes a) x), ⟨fun r b x => ((w b).map_smul r x).symm⟩,
      fun a m => (congr($(hw a) (j m)).trans (hρ a m)).symm⟩
  have := SMulCommClass.symm Λ' Y.A P
  let D (l : Y.G) : Submodule Λ' P := .span Λ' {x | ∃ g, ∃ m ∈ E.deg g, f.deg g = l ∧ j m = x}
  have mem {g m} (hm : m ∈ E.deg g) : j m ∈ D (f.deg g) := Submodule.subset_span ⟨g, m, hm, rfl, rfl⟩
  have int : DirectSum.IsInternal fun l => (D l).restrictScalars K := by
    refine isInternal_of_proj (Submodule.eq_top_iff'.2 fun x => ?_) (h.bijective.2.forall.2 fun g => ?_)
    · refine hj.induced.induction x (fun r => ?_) fun _ _ => add_mem
      exact E.induction (fun g m hm => Submodule.mem_iSup_of_mem (f.deg g) ((D _).smul_mem r (mem hm))) fun _ _ a b => by
        rw [map_add, smul_add]; exact add_mem a b
    · obtain ⟨p, hp⟩ := hj.exists_lift (fun m => j (E.proj g m)) (by simp) fun r m => (congrArg j (Mod.proj_hom (E.op r) g m)).trans (j.map_smulₛₗ r _)
      refine ⟨p, fun l x (hx : x ∈ D l) => show p x = _ from ?_⟩
      induction hx using Submodule.span_induction with
      | mem _ m => obtain ⟨a, m, hm, rfl, rfl⟩ := m; simp [hp, E.proj_eq_ite hm, h.bijective.1.eq_iff, apply_ite j]
      | zero => simp
      | add _ _ _ _ a b => rw [map_add, a, b, ite_add_zero]
      | smul _ _ _ a => simp [a]
  have mul {g l b x} (hb : b ∈ Y.deg g) (hx : x ∈ D l) : b • x ∈ D (g + l) := by
    obtain ⟨g, rfl⟩ := h.bijective.2 g
    refine h.deg_induction hb (fun a ha => ?_) (fun a b m => by rw [smul_assoc]; exact Submodule.smul_of_tower_mem _ a m)
      fun _ _ a b => by rw [add_smul]; exact add_mem a b
    refine (Submodule.span_le (p := (D _).comap (DistribSMul.toLinearMap Λ' P (f.ring a)))).2 ?_ hx
    rintro _ ⟨l, m, hm, rfl, rfl⟩
    simpa [s] using mem (E.smul_mem ha hm)
  exact ⟨⟨⟨P, _, int, mul⟩, Algebra.lsmul K Y.A P, fun r _ _ => (D _).smul_mem r⟩, j, c, s, mem, hj⟩

end

variable {φ : Λ →ₐ[k] N} {E : X.Rep Λ} {E' : X.Rep N} {u : E.toMod ⟶ E'.toMod}

theorem IsMap.change (h : IsMap φ E E' u) : IsChange (.id X) (φ : Λ →+* N) E E' u.hom := ⟨X.changes_id φ, u.hom.map_smul, u.map_mem, h.induces⟩
theorem IsMap.act (h : IsMap φ E E' u) (r : Λ) (m : E) : u (E.act r m) = E'.act (φ r) (u m) := h.induces.smul r m

def semiPart (φ : Λ →ₐ[k] N) (E : X.Rep Λ) (E' : X.Rep N) (u : E.toMod ⟶ E'.toMod) (act : ∀ r m, u (E.act r m) = E'.act (φ r) (u m)) (g : X.G) :
    E.Part g →ₛₗ[(φ : Λ →+* N)] E'.Part g :=
  ⟨⟨fun m => ⟨u m.1, u.map_mem m.2⟩, fun m n => Part.ext (map_add _ m.1 n.1)⟩, fun r m => Part.ext (act r m.1)⟩

@[simp] theorem val_semiPart (act) {g : X.G} (m : E.Part g) : (semiPart φ E E' u act g m).val = u m.val := rfl

abbrev IsMap.part (h : IsMap φ E E' u) (g : X.G) : E.Part g →ₛₗ[(φ : Λ →+* N)] E'.Part g := semiPart φ E E' u h.act g

variable (E) (φ : Λ →ₐ[k] N)

theorem exists_map : ∃ (E' : X.Rep N) (u : E.toMod ⟶ E'.toMod), IsMap φ E E' u :=
  let ⟨E', u, h⟩ := exists_change (X.changes_id φ) E
  ⟨E', ⟨⟨⟨u, h.add⟩, h.smul⟩, h.mem⟩, ⟨h.induces⟩⟩

@[irreducible] def map : X.Rep N := (E.exists_map φ).choose

theorem exists_toMap : ∃ u, IsMap φ E (E.map φ) u := by unfold map; exact (E.exists_map φ).choose_spec

@[irreducible] def toMap : E.toMod ⟶ (E.map φ).toMod := (E.exists_toMap φ).choose

theorem isMap : IsMap φ E (E.map φ) (E.toMap φ) := by unfold toMap; exact (E.exists_toMap φ).choose_spec

variable {V : X.G → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module k (V g)] [∀ g, Module Λ (V g)] [∀ g, IsScalarTower k Λ (V g)] (P : X.Parts V)
  (comm : ∀ (r : Λ) g h (a : X.deg g) (v : V h), P.act rfl a (r • v) = r • P.act rfl a v)

include comm in
omit [Algebra k Λ] [∀ g, IsScalarTower k Λ (V g)] in
theorem exists_actParts (r : Λ) : ∃ a : Module.End X.A P.Total, ∀ g v, a (P.of g v) = P.of g (r • v) :=
  ⟨_, fun _ => P.map_of P (fun g => DistribSMul.toAddMonoidHom (V g) r) fun g h a v => (comm r g h a v).symm⟩

def actParts : Λ →ₐ[k] Module.End X.A P.Total :=
  have e := fun r => (exists_actParts P comm r).choose_spec
  actOf (M := .ofParts P) (fun r => (exists_actParts P comm r).choose)
    (fun _ _ => P.induction (fun _ _ => by rw [e, e, e, add_smul, map_add]) fun _ _ a b => by simp only [map_add, a, b]; abel)
    (fun _ _ => P.induction (fun _ _ => by rw [e, e, e, mul_smul]) fun _ _ a b => by simp only [map_add, a, b])
    fun _ => P.induction (fun _ _ => (e ..).trans (by simp)) fun _ _ a b => by simp only [map_add, a, b, smul_add]

@[simp] theorem actParts_of (r : Λ) {g : X.G} (v : V g) : actParts P comm r (P.of g v) = P.of g (r • v) := (exists_actParts P comm r).choose_spec g v

abbrev ofParts : X.Rep Λ := ⟨.ofParts P, actParts P comm, by rintro r g _ ⟨v, rfl⟩; exact ⟨_, (actParts_of P comm r v).symm⟩⟩

def partsEquiv (g : X.G) : V g ≃ₗ[Λ] (ofParts P comm).Part g :=
  .ofBijective ⟨⟨fun v => ⟨P.of g v, v, rfl⟩, fun v w => Part.ext (map_add _ v w)⟩, fun r v => Part.ext (actParts_of P comm r v).symm⟩
    ⟨fun _ _ e => P.of_injective g (by exact congrArg Part.val e), fun ⟨_, v, e⟩ => ⟨v, Part.ext e⟩⟩

@[simp] theorem val_partsEquiv {g : X.G} (v : V g) : (partsEquiv P comm g v).val = P.of g v := rfl

end Rep
end RamanujanBound.Variety
