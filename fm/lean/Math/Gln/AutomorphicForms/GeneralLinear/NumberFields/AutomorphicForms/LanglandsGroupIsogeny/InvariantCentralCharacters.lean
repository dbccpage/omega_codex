import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.StableRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Centre
import Gln.GaussianModel.Corollaries.Basic

open Matrix Function
open ModelCorollaries.Statement (Rep)
open GaussianFoundations.Lie (IsLie)
open Subgroup (center)

noncomputable section
namespace GeneralLinearForms.Unique.RealP
open CentreP StableP
variable {G : Cpt} {d : ℕ}

abbrev D (G : Cpt) : Cpt := G.sub _ (closedD G)
theorem closedA : IsClosed ((IdentityComponentCentre₂ G ⊓ Der G : Subgroup G) : Set G) := ((closed0 G).inter (Set.isClosed_centralizer _)).inter (closedD G)

theorem perfect (h45 : St_centre) {L : Cpt} (f : D G →ₜ* L) (s : Surjective f) : Perfect L := by
  obtain ⟨-, -, -, -, c, p, -⟩ := h45.2 G
  have : ConnectedSpace (D G) := isConnected_iff_connectedSpace.1 c
  have : ConnectedSpace L := s.connectedSpace f.continuous
  refine ⟨this, top_le_iff.1 fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := s y
  have o (g : L) : g ∈ G0 L := (PreconnectedSpace.connectedComponent_eq_univ (1 : L)).ge trivial
  have := (D G).cpt
  obtain ⟨y, m, e⟩ := Subgroup.topologicalClosure_minimal (t := ((Der L).comap f.toMonoidHom).map (Der G).subtype) _
    (Subgroup.commutator_le.2 fun a ma b mb => ⟨⟨a, ma⟩ * ⟨b, mb⟩ * ⟨a, ma⟩⁻¹ * ⟨b, mb⟩⁻¹, by
      have := comm_mem L (o (f ⟨a, ma⟩)) (o (f ⟨b, mb⟩))
      rwa [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at this, rfl⟩)
    (((closedD L).preimage f.continuous).isCompact.image continuous_subtype_val).isClosed (p.ge x.2)
  exact Subtype.ext e ▸ m

theorem mem_cen (h1 : St_char) (x : D G) : x ∈ center (D G) ↔ x.1 ∈ IdentityComponentCentre₂ G := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun h => ⟨der_le G x.2, fun g m => ?_⟩, fun h g => Subtype.ext (h.2 g.1 (der_le G g.2))⟩
  obtain ⟨n, a, b⟩ := split G h1 m
  have e : n * x.1 = x.1 * n := congrArg Subtype.val (h ⟨n, a⟩)
  rw [← mul_inv_cancel_left n g, mul_assoc, ← b.2 _ (der_le G x.2), ← mul_assoc, e, mul_assoc]

def cj (N : Subgroup G) [N.Normal] (g : G) : N ≃ₜ* N :=
  ⟨MulAut.conjNormal g, ((IsTopologicalGroup.continuous_conj g).comp continuous_subtype_val).subtype_mk _,
    continuous_induced_rng.2 (by
      convert (IsTopologicalGroup.continuous_conj g⁻¹).comp (continuous_subtype_val (p := (· ∈ N))) using 1
      ext; simp)⟩

theorem tau (h1 : St_char) (h45 : St_centre) (h57 : St_stable) [(IdentityComponentCentre₂ G ⊓ Der G).Normal] (χ : CircleCharacters (IdentityComponentCentre₂ G ⊓ Der G)) (c : Continuous χ) :
    ∃ (d : ℕ) (τ : Rep (D G) d), IrrOn Set.univ τ ∧ (∀ a : ↥(IdentityComponentCentre₂ G ⊓ Der G), (τ ⟨a.1, a.2.2⟩).1 = (χ a : ℂ) • 1) ∧
      ∀ g, act g⁻¹ χ = χ → ∃ B, ∀ x, τ (cj _ g x) = B * τ x * B⁻¹ := by
  obtain ⟨e, π, k⟩ := small G _ (⟨χ, c⟩ : _ →ₜ* Circle)
  let Q := G.quot _ (isClosed_continuousHomKer π)
  have := Q.t2
  let q : G →ₜ* Q := proj _
  have : IsLie Q := .of_injective (desc _ π le_rfl).toMonoidHom (desc _ π le_rfl).continuous (QuotientGroup.kerLift_injective π.toMonoidHom)
  let N : Subgroup Q := (Der G).map q.toMonoidHom
  have : N.Normal := .map inferInstance _ QuotientGroup.mk_surjective
  let L := Q.sub N ((closedD G).isCompact.image q.continuous).isClosed
  have : IsLie L := .subgroup N
  let f : D G →ₜ* L := ⟨q.toMonoidHom.subgroupMap _, (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have s : Surjective f := q.toMonoidHom.subgroupMap_surjective _
  have : ConnectedSpace (D G) := (perfect h45 (.id _) surjective_id).1
  have ce := h45.1 _ _ f s
  have up (v : center L) : ∃ a : ↥(IdentityComponentCentre₂ G ⊓ Der G), q a = v.1.1 := by
    obtain ⟨x, m, e⟩ := ce.ge v.2
    exact ⟨⟨x.1, (mem_cen h1 x).1 m, x.2⟩, congrArg Subtype.val e⟩
  have := isCompact_iff_compactSpace.1 (closedA (G := G)).isCompact
  obtain ⟨ψ, hψ⟩ := factor (A := ↥(IdentityComponentCentre₂ G ⊓ Der G)) (q.comp (incl _)) ((incl N).comp (incl (center L))) ⟨χ, c⟩ (fun a h => k a ((QuotientGroup.eq_one_iff _).1 h)) up
  obtain ⟨d, ρ, r, st⟩ := h57 L ψ.toMonoidHom (perfect h45 f s) ψ.continuous
  refine ⟨d, ρ.comp f, irr_comp r.1 f s, fun a => ?_, fun g fx => ?_⟩
  · have m := ce.le ⟨⟨a.1, a.2.2⟩, (mem_cen h1 _).2 a.2.1, rfl⟩
    exact (r.2 ⟨_, m⟩).trans (congrArg (fun z : Circle => (z : ℂ) • (1 : Mat d)) (hψ a ⟨_, m⟩ rfl))
  · have := st (cj N (q g)) fun z z' e => by
      obtain ⟨a, ha⟩ := up z
      refine (hψ (MulAut.conjNormal g a) z' ?_).trans (.trans ?_ (hψ a z ha).symm)
      · show q (g * a * g⁻¹) = z'.1.1
        rw [e, map_mul, map_mul, map_inv, ha]; rfl
      · show χ _ = χ a
        simpa [act] using DFunLike.congr_fun fx a
    exact (h1 (D G)).2.2.2 d (ρ.comp f) ((ρ.comp f).comp (cj (Der G) g : _ →ₜ* _)) (funext fun x => (congrFun this (f x)).symm)

def sc (d : ℕ) : Circle →ₜ* unitaryGroup (Fin d) ℂ :=
  mkRep (.refl _) ⟨⟨fun z => (z : ℂ) • 1, by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩ (continuous_subtype_val.smul continuous_const) fun z => by
    show star ((z : ℂ) • (1 : Mat d)) = ((z⁻¹ : Circle) : ℂ) • 1
    rw [Circle.coe_inv_eq_conj, star_smul, star_one]; rfl
theorem sc_val (z) : (sc d z).1 = (z : ℂ) • 1 := rfl
theorem sc_comm (z B) : Commute (sc d z) B := Subtype.ext (by simp [sc_val])
theorem schur {K : Cpt} {τ : Rep K d} (i : IrrOn Set.univ τ) {B} (h : ∀ x, τ x = B * τ x * B⁻¹) : ∃ z, sc d z = B := by
  obtain ⟨c, e⟩ := i.2 B.1 fun x _ => congrArg Subtype.val (eq_mul_inv_iff_mul_eq.1 (h x)).symm
  exact ⟨⟨c, mem_sphere_zero_iff_norm.2 (unit i.1 e)⟩, Subtype.ext e.symm⟩
theorem comm_eq {M : Type} [Group M] {a b k k' : M} (h : Commute (k⁻¹ * a) b) (h' : Commute (k'⁻¹ * b) k) : a * b * a⁻¹ * b⁻¹ = k * k' * k⁻¹ * k'⁻¹ := by
  calc _ = k * (k⁻¹ * a * b * (k⁻¹ * a)⁻¹) * k⁻¹ * b⁻¹ := by group
    _ = k * k' * (k'⁻¹ * b * k * (k'⁻¹ * b)⁻¹)⁻¹ * k'⁻¹ := by rw [h.mul_inv_cancel]; group
    _ = _ := by rw [h'.mul_inv_cancel]

abbrev CompactUnitaryGroup (d : ℕ) : Cpt := @Cpt.mk (unitaryGroup (Fin d) ℂ) _ _ _ inferInstance _ (IsLie.secondCountable _)
variable (H : Subgroup G) (τ : Rep (D G) d)
def ext : Subgroup (G.prod (CompactUnitaryGroup d)) where
  carrier := {p | p.1 ∈ H ∧ ∀ x, τ (MulAut.conjNormal p.1 x) = p.2 * τ x * p.2⁻¹}
  one_mem' := ⟨H.one_mem, by simp⟩
  mul_mem' a b := ⟨H.mul_mem a.1 b.1, fun x => by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, MulAut.mul_apply, a.2, b.2]; group⟩
  inv_mem' {p} a := ⟨H.inv_mem a.1, fun x => by
    have := a.2 (MulAut.conjNormal p.1⁻¹ x)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
    rw [this, Prod.fst_inv, Prod.snd_inv]; group⟩
theorem closed_ext (o : IsOpen (H : Set G)) : IsClosed (ext H τ : Set (G.prod (CompactUnitaryGroup d))) := by
  refine ((H.isClosed_of_isOpen o).preimage continuous_fst).inter ?_
  show IsClosed {p : G × CompactUnitaryGroup d | ∀ x, τ (MulAut.conjNormal p.1 x) = p.2 * τ x * p.2⁻¹}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (τ.continuous.comp (((continuous_fst.mul continuous_const).mul continuous_fst.inv).subtype_mk _))
    ((continuous_snd.mul continuous_const).mul continuous_snd.inv)

end RealP
open RealP CentreP
theorem s_real (h1 : St_char) (h45 : St_centre) (h57 : St_stable) (h58 : St_tate) : St_real := by
  intro G _ H χ hb o c fx
  obtain ⟨d, τ, ir, t, st⟩ := tau h1 h45 h57 χ c
  have le : Der G ≤ H := (der_le G).trans (IsClopen.connectedComponent_subset ⟨H.isClosed_of_isOpen o, o⟩ H.one_mem)
  let C := (G.prod (CompactUnitaryGroup d)).sub _ (closed_ext H τ o)
  let f : C →ₜ* G := (ContinuousMonoidHom.fst _ _).comp (incl _)
  let i : Circle →ₜ* C := ⟨((MonoidHom.inr _ _).comp (sc d).toMonoidHom).codRestrict _ fun z => ⟨H.one_mem, fun x => by
    simpa using (sc_comm z (τ x)).mul_inv_cancel.symm⟩, (continuous_const.prodMk (sc d).continuous).subtype_mk _⟩
  let γ : D G →ₜ* C := ⟨((Der G).subtype.prod τ.toMonoidHom).codRestrict _ fun k => ⟨le k.2, fun x => by
    show τ (k * x * k⁻¹) = τ k * τ x * (τ k)⁻¹
    rw [map_mul, map_mul, map_inv]⟩, (continuous_subtype_val.prodMk τ.continuous).subtype_mk _⟩
  have ont (h : H) : ∃ p, f p = h := by
    obtain ⟨B, e⟩ := st h (fx _ (H.inv_mem h.2))
    exact ⟨⟨(h, B), h.2, e⟩, rfl⟩
  have sch (p : C) (m : f p ∈ IdentityComponentCentre₂ G) : ∃ z, sc d z = p.1.2 := schur ir fun x => .trans (congrArg τ (Subtype.ext
    (eq_mul_inv_iff_mul_eq.2 (m.2 x.1 (der_le G x.2))))) (p.2.2 x)
  have cm (p q : C) (m : f p ∈ IdentityComponentCentre₂ G) (e : Commute (f p) (f q)) : Commute p q := by
    obtain ⟨z, hz⟩ := sch p m
    exact Subtype.ext (Prod.ext e (show Commute p.1.2 q.1.2 from hz ▸ sc_comm z q.1.2))
  have k : componentMapKernel f = i.toMonoidHom.range := by
    refine le_antisymm (fun p m => ?_) (by rintro _ ⟨z, rfl⟩; rfl)
    obtain ⟨z, hz⟩ := sch p (mem_continuousHomKer_iff.1 m ▸ one_mem _)
    exact ⟨z, Subtype.ext (Prod.ext (mem_continuousHomKer_iff.1 m).symm hz)⟩
  have g0 (p : C) (m : p ∈ G0 C) : f p ∈ G0 G := f.continuous.image_connectedComponent_subset 1 ⟨p, m, rfl⟩
  have := (D G).cpt
  have := C.cpt
  have der : Der C ≤ γ.toMonoidHom.range := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a ma b mb => by
    obtain ⟨n, u, v⟩ := split G h1 (g0 a ma)
    obtain ⟨n', u', v'⟩ := split G h1 (g0 b mb)
    rw [commutatorElement_def, comm_eq (k := γ ⟨n, u⟩) (k' := γ ⟨n', u'⟩) (cm _ _ v (v.2 _ (g0 b mb)).symm) (cm _ _ v' (v'.2 _ (der_le G u)).symm),
      ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    exact ⟨_, rfl⟩) (isCompact_range γ.continuous).isClosed
  obtain ⟨ξ, hξ⟩ := h58 G C f i hb (by convert o; exact Set.ext fun g => ⟨by rintro ⟨p, rfl⟩; exact p.2.1, fun m => ont ⟨g, m⟩⟩) k
    (fun p m => Subgroup.mem_center_iff.2 fun q => (cm p q (mem_continuousHomKer_iff.1 m ▸ one_mem _) (mem_continuousHomKer_iff.1 m ▸ .one_left _)).symm) fun z m => by
      obtain ⟨x, e⟩ := der m
      obtain rfl : x = 1 := Subtype.ext (congrArg f e)
      rw [map_one] at e
      exact Circle.ext (StableP.smul_inj ir.1 ((congrArg (fun p : C => p.1.2.1) e).symm.trans (one_smul _ _).symm))
  let σ : Rep C d := ⟨MonoidHom.mk' (fun p => p.1.2 * sc d (ξ p)⁻¹) fun a b => by
    rw [map_mul, mul_inv, map_mul]
    exact (sc_comm _ b.1.2).symm.mul_mul_mul_comm a.1.2 _, (continuous_snd.comp continuous_subtype_val).mul ((sc d).continuous.comp ξ.continuous.inv)⟩
  obtain ⟨ρ, hρ⟩ := factor f (incl H) σ (fun p m => by
    obtain ⟨z, rfl⟩ := k.le m
    show sc d z * sc d (ξ (i z))⁻¹ = 1
    rw [hξ, map_inv, mul_inv_cancel]) ont
  have ex (x : D G) (h : H) (e : x.1 = h) : ρ h = τ x := by
    have : ξ (γ x) = 1 := Circle.ext (ChamberP.char_one (perfect h45 (.id _) surjective_id).2 (Circle.coeHom.comp (ξ.comp γ).toMonoidHom)
      (continuous_subtype_val.comp (ξ.comp γ).continuous) x)
    rw [hρ (γ x) h e]
    show τ x * sc d (ξ (γ x))⁻¹ = _
    rw [this, inv_one, map_one, mul_one]
  refine ⟨d, ρ, ⟨ir.1, fun M m => ir.2 M fun x _ => ?_⟩, fun a h e => ?_⟩
  · rw [← ex x ⟨x.1, le x.2⟩ rfl]; exact m _ (der_le G x.2)
  · rw [ex ⟨a.1, a.2.2⟩ h e.symm, t]

end GeneralLinearForms.Unique
