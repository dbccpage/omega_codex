import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.Kummer
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Matrix TrivSqZeroExt Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] {v : F.Prime}
  [CharP k p] {f f' : F.G → F.G → k} {ξ c : F.G → k} {x y : k}
open Tate

variable (k) in
def cst (η : F.G → ZMod p) (g : F.G) : k := ZMod.castHom dvd_rfl k (η g)
theorem cst_eq (η : F.G → ZMod p) : cst k η = fun g => ((η g).val : k) := funext fun _ => (ZMod.natCast_val _).symm
theorem cst_mem {η} (h : η ∈ S.homs (ZMod p)) : cst k η ∈ S.homs k :=
  ⟨fun g g' => by simp only [cst, h.1, _root_.map_add], fun g m => by simp [cst, h.2 g m]⟩
variable (A k) in
theorem cst_hom {η} (h : η ∈ S.homs (ZMod p)) : Mx.IsHom A (cst k η) (inertiaOff F.G S.set) := by rw [cst_eq]; exact Mx.isHom_val h

variable (A v) in
def Invt (f : F.G → F.G → k) (x : k) : Prop :=
  (IsTateTwistTwoCocycle A fun a b : Loc F.G v.place => f (toK a) (toK b)) ∧ localInvariantCoeff A (fun a b : Loc F.G v.place => f (toK a) (toK b)) = x
variable (A v) in
structure LHom (c : F.G → k) : Prop where
  mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, c (g * h) = c g + c h
  cont : IsCont A c

theorem LHom.of {J} (h : Mx.IsHom A ξ J) : LHom A v ξ := ⟨fun _ _ _ _ => h.mul _ _, h.cont⟩
theorem continuous_toK₃ : Continuous (toK : Loc F.G v.place → F.G) := continuous_subtype_val.subtype_mk _
theorem LHom.hom (h : LHom A v c) : Mx.IsHom A (Tate.loc v.place c) ∅ :=
  ⟨fun g g' => h.mul (toK g) g.2.1 (toK g') g'.2.1, h.cont.comp continuous_toK₃, by simp⟩
theorem Invt.add (h : Invt A v f x) (h' : Invt A v f' y) : Invt A v (fun g h => f g h + f' g h) (x + y) :=
  ⟨h.1.add h'.1, (h.1.localInvariant_add h'.1).trans (by rw [h.2, h'.2])⟩
theorem Invt.mul (h : Invt A v f x) (y : k) : Invt A v (fun g h => y * f g h) (y * x) :=
  ⟨h.1.map (.mulLeft A y), (h.1.localInvariant_map (.mulLeft A y)).trans (congrArg _ h.2)⟩
theorem Invt.eq (h : Invt A v f x) (f' : F.G → F.G → k) (e : ∀ g ∈ Dec v, ∀ h ∈ Dec v, f' g h = f g h) :
    localInvariantCoeff A (fun a b : Loc F.G v.place => f' (toK a) (toK b)) = x :=
  (congrArg _ (funext₂ fun a b => e (toK a) a.2.1 (toK b) b.2.1)).trans h.2
theorem Invt.unique (h : Invt A v f x) (h' : Invt A v f' y) (e : ∀ g ∈ Dec v, ∀ h ∈ Dec v, f g h = f' g h) : x = y := h.2.symm.trans (h'.eq f e)

variable (hp : (p : A) ∈ nonunits A)
include hp
theorem ep_smul_eq_self₃ {g} (hg : g ∈ F.G) (x : k) : ep A g • x = x := by
  have : PComplete p A := .of_mem (IsLocalRing.maximalIdeal A) hp
  obtain ⟨y, h⟩ := F.mu g hg
  simp [ep_eq_map_eps hp (padicIntHom p A), eq_add_of_sub_eq h, Algebra.smul_def]

theorem LHom.desc (h : LHom A v c) : ∃ χ : v.H →* Multiplicative k, ∀ g ∈ Dec v, c g = (χ (cl v.D .univ g)).toAdd :=
  (Mx.exists_desc hp (K := v.D) .univ h.hom.mul h.hom.cont (by simp [inertiaOff])).imp fun χ H g m => by
    have := H ⟨g, m, g.2⟩
    rwa [← cl_coe] at this

variable (v) in
theorem invt_cob (h : IsCont A c) : Invt A v (fun g h => c h - c (g * h) + c g) 0 := by
  have u : IsCont A (Tate.loc v.place c) := h.comp continuous_toK₃
  have e : (fun a b : Loc F.G v.place => c (toK b) - c (toK a * toK b) + c (toK a)) = d1 A (Tate.loc v.place c) :=
    funext₂ fun a b => by simp only [d1, ep_smul_eq_self₃ (F := F) hp a.2.2]; rfl
  rw [Invt, e]; exact ⟨.d1 hp u, localInvariant_coboundary hp u⟩

theorem invt_sym (a : LHom A v ξ) (b : LHom A v c) : Invt A v (fun g h => ξ g * c h) (Mx.sym A (Tate.loc v.place ξ) (Tate.loc v.place c)) :=
  ⟨⟨hp, (a.hom.cont.comp _root_.continuous_fst).mul (b.hom.cont.comp _root_.continuous_snd), fun g h l => by
    simp only [ep_smul_eq_self₃ (F := F) hp g.2.2, _root_.map_mul, a.mul (toK g) g.2.1 (toK h) h.2.1, b.mul (toK h) h.2.1 (toK l) l.2.1]; ring⟩,
    congrArg (localInvariantCoeff A) (funext₂ fun g h => by simp [cup, b.hom.mul, mul_comm])⟩

variable (hS : S.Full)
include hS
variable (k) in
theorem exists_invt_kummer_mul : ∃ x : k, x ≠ 0 ∧ ∀ a ∈ S.U, ∀ (v : S.primes) (c : F.G → k), LHom A v.1 c →
    Invt A v.1 (fun g h => cst k (S.kummerClass a) g * c h) (x * c (locRep S a v)) := by
  obtain ⟨x, u, H⟩ := Mx.neg_locRep_eq_mul_sym_kummer k (BaseChange₃.hypU_of_full hS) hp
  refine ⟨-x⁻¹, by simpa using u, fun a ha v c h => ?_⟩
  rw [neg_mul_comm, H a ha v c h.hom, inv_mul_cancel_left₀ u.ne_zero, ← cst_eq]
  exact invt_sym hp (.of (cst_hom A k (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full hS) ha).1)) h

theorem invt_sigma (hF : F.F1) (dp : S.IsDeep) (hv : v ∈ S.primes) (h : LHom A v c) :
    Invt A v (fun g h => cst k F.σ g * c h) 0 ↔ (Wild v → ∀ g ∈ Tors v, c g = 0) := by
  obtain ⟨x, ne, H⟩ := exists_invt_kummer_mul k hp hS
  obtain ⟨s, hs, o, -, e, -, wit⟩ := BaseChange₃.exists_root hS
  replace o : IsOfFinOrder s := orderOf_ne_zero_iff.1 fun h => F.cast_q_ne_zero (by simp [← o, h])
  obtain ⟨χ, hχ⟩ := h.desc hp
  replace H := e ▸ H s hs ⟨v, hv⟩ c h
  have m := Mx.locRep_mem s ⟨v, hv⟩
  have e := Mx.cl_locRep s ⟨v, hv⟩
  have e' := e ▸ hχ _ m
  refine ⟨fun z w g hg => ?_, fun z => ?_⟩
  · obtain ⟨j, hj⟩ := (wit ⟨v, hv⟩ (hF _ w)).le hg.2
    rw [hχ g hg.1, ← hj, map_zpow, toAdd_zpow, ← e', (mul_eq_zero_iff_left ne).1 (H.2.symm.trans z.2), smul_zero]
  obtain w | d := dp _ (S.mem_primes.1 hv)
  · rwa [z w _ ⟨m, e ▸ (S.proj ⟨v, hv⟩).toMonoidHom.isOfFinOrder o⟩, mul_zero] at H
  · rwa [e', BaseChange₃.UnitsAndCharacters.proj_deep (BaseChange₃.UnitsAndCharacters.torsion_U hS hs o) (v := ⟨v, hv⟩) d, _root_.map_one, toAdd_one, mul_zero] at H

end ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
