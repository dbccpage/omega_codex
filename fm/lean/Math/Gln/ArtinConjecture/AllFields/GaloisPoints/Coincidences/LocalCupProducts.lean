import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
noncomputable section
namespace ArtinAllFields.Gal.GaloisCoincidences
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {v : F.Prime}
  {A k : Type} [CommRing A] [Field k] [Algebra A k] {ρ : MatRep F.G Unit k} {ℓ ℓ' β γ u : F.G → k}

variable (A β γ v) in
def pr : k := pairAt A (fun g (_ : Unit) => β g) (fun g _ => γ g) v

variable (A v ℓ β) in
structure IsLoc : Prop where
  cont : IsCont A β
  mul : ∀ g ∈ Dec v, ∀ h, β (g * h) = β g + ℓ g * β h

variable (A S ρ ℓ ℓ') in
structure Opp : Prop where
  char : (p : k) = 0
  rep : ρ.IsRep A S.set
  eq : ∀ g, ρ g () () = ℓ g
  eq' : ∀ g, ρ.dual g () () = ℓ' g

theorem lin_unit {G : Type} [Group G] (ρ : MatRep G Unit k) (g x a) : ρ.lin g x a = ρ g () () * x () := by
  simp [Matrix.mulVec, dotProduct]

theorem isCoc (e : ∀ g, ρ g () () = ℓ g) (hm : ∀ g h, β (g * h) = β g + ℓ g * β h) (hc : IsCont A β)
    (hu : ∀ g ∈ inertiaOff F.G S.set, β g = 0) : (fun g _ => β g) ∈ ρ.cocycles A S.set :=
  ⟨fun g h => funext fun _ => by rw [Pi.add_apply, lin_unit, e, hm], .pi fun _ => hc, fun g h => funext fun _ => hu g h⟩

theorem IsLoc.isContCocycle_local (h : IsLoc v A ℓ β) (e : ∀ g, ρ g () () = ℓ g) :
    IsContCocycle A (ρ.loc v.place).lin ∅ (Tate.loc v.place fun g _ => β g) :=
  ⟨fun g g' => funext fun _ => by rw [Pi.add_apply, lin_unit, MatRep.pull_apply, e]; exact h.mul (Tate.toK g) g.2.1 (Tate.toK g'),
    .pi fun _ => h.cont.comp (continuous_subtype_val.subtype_mk _), by simp⟩

theorem IsLoc.smul (h : IsLoc v A ℓ β) (c : k) : IsLoc v A ℓ fun g => β g * c :=
  ⟨h.cont.mul (.const c), fun g a g' => by rw [h.mul g a]; ring⟩

theorem localProduct_congr (h : ∀ g ∈ Dec v, β g = u g) : pr v A β γ = pr v A u γ := by
  unfold pr pairAt; congr 1; ext g; exact h _ g.2.1

theorem Opp.symm (o : Opp S A ρ ℓ ℓ') : Opp S A ρ.dual ℓ' ℓ := ⟨o.char, o.rep.dual, o.eq', by simp [o.eq]⟩
theorem Opp.mul (o : Opp S A ρ ℓ ℓ') (g h) : ℓ (g * h) = ℓ g * ℓ h := by simp [← o.eq, Matrix.mul_apply]
theorem Opp.cobd (o : Opp S A ρ ℓ ℓ') : IsLoc v A ℓ fun g => ℓ g - 1 :=
  ⟨((o.rep.cont () ()).congr o.eq).sub (.const 1), fun g _ h => by rw [o.mul]; ring⟩

variable [IsCNL A]

theorem exists_zeros {H : Subgroup (𝔾 p)} (hH : IsClosed (H : Set (𝔾 p))) (hc : IsCont A β) (h1 : ℓ 1 = 1)
    (hm : ∀ g : F.G, ↑g ∈ H → ∀ h, β (g * h) = β g + ℓ g * β h) :
    ∃ Z : Subgroup (𝔾 p), IsClosed (Z : Set (𝔾 p)) ∧ ∀ g : F.G, ↑g ∈ Z ↔ ↑g ∈ H ∧ β g = 0 := by
  have b1 : β 1 = 0 := by simpa [h1] using hm 1 H.one_mem 1
  let Z : Subgroup F.G :=
    { carrier := {g | ↑g ∈ H ∧ β g = 0}
      one_mem' := ⟨H.one_mem, b1⟩
      mul_mem' := fun a c => ⟨H.mul_mem a.1 c.1, by simp [hm _ a.1, a.2, c.2]⟩
      inv_mem' := fun {g} a => ⟨H.inv_mem a.1, by simpa [b1, a.2] using (hm g⁻¹ (H.inv_mem a.1) g).symm⟩ }
  exact ⟨Z.map F.G.subtype, isClosed_map_subtype (K := F.K) ((hH.preimage continuous_subtype_val).inter hc.isClosed_zero),
    fun g => Subgroup.mem_map_iff_mem (f := F.G.subtype) Subtype.val_injective⟩

theorem unr_of_tau {Q : Set F.Prime} (hc : IsCont A β) (hl : ∀ g, ℓ g ≠ 0) (hT : ∀ g ∈ inertiaOff F.G T.set, β g = 0)
    (hm : ∀ g ∈ inertiaOff F.G (F.prime ⁻¹' Q), ∀ h, β (g * h) = β g + β h ∧ β (h * g) = β h + ℓ h * β g)
    (hτ : ∀ w ∈ T.primes, w ∉ Q → Deep w ∧ β (tau w) = 0) : ∀ g ∈ inertiaOff F.G (F.prime ⁻¹' Q), β g = 0 := by
  rintro g ⟨w, hw, hg⟩
  have mem (g : F.G) (h : ↑g ∈ (F.prime w).place.I) : g ∈ inertiaOff F.G (F.prime ⁻¹' Q) := ⟨_, by simpa using hw, h⟩
  let m : F.G := ⟨_, F.mover_mem w⟩
  have hI : ↑(m * g * m⁻¹) ∈ (F.prime w).place.I := F.mover_smul w ▸ Place.conj_mem_I_smul.2 hg
  have : β (m * g * m⁻¹) = 0 := by
    by_cases t : F.prime w ∈ T.primes
    · obtain ⟨d, e⟩ := hτ _ t hw
      obtain ⟨Z, c, H⟩ := exists_zeros (ℓ := 1) (F.prime w).place.isClosed_I hc rfl fun g a h => by simp [(hm g (mem g a) h).1]
      exact ((H _).1 (Place.IsTau.I_le (K := F.K) d.1 d.marked.isTau c ((H _).2 ⟨d.marked.isTau.1.1, e⟩) ⟨hI, Subtype.prop _⟩)).2
    · exact hT _ ⟨_, mt T.mem_primes.2 t, hI⟩
  simpa [this, (hm g ⟨w, hw, hg⟩ m).2, hl] using (hm _ (mem _ hI) m).1

namespace Opp
variable (o : Opp S A ρ ℓ ℓ')
include o

theorem tate : ρ.tate A = ρ.dual := MatRep.tate_eq_dual o.char F.mu
theorem isTate (v : F.Prime) : Tate.IsTate A (ρ.loc v.place) (ρ.dual.loc v.place) := o.tate ▸ o.rep.isTate _

theorem ext (d : Deep v) (a : IsLoc v A ℓ β) (c : IsLoc v A ℓ u) (hτ : β (tau v) = u (tau v)) (hφ : β (frob v) = u (frob v)) :
    ∀ g ∈ Dec v, β g = u g := fun g hg => by
  obtain ⟨Z, cl, H⟩ := exists_zeros (ℓ := ℓ) v.place.isClosed_D (a.cont.sub c.cont) (by simp [← o.eq]) fun g m h => by
    rw [a.mul g m, c.mul g m]; ring
  simp only [sub_eq_zero] at H
  exact ((H _).1 (d.marked.toIsOver.D_le (K := F.K) cl ((H _).2 ⟨tau_mem d.not_wild, hτ⟩) ((H _).2 ⟨frob_mem v, hφ⟩) ⟨hg, g.2⟩)).2

theorem flip (a : IsLoc v A ℓ β) (c : IsLoc v A ℓ' γ) : pr v A γ β = -pr v A β γ :=
  (o.isTate v).pair_flip (K := F.K) (a.isContCocycle_local o.eq) (c.isContCocycle_local o.eq')

theorem localProduct_mul_const (a : IsLoc v A ℓ u) (c : IsLoc v A ℓ' γ) {s : k} (h : ∀ g ∈ Dec v, β g = u g * s) : pr v A β γ = pr v A u γ * s :=
  (localProduct_congr h).trans ((o.isTate v).pair_map (K := F.K) (a.isContCocycle_local o.eq) (c.isContCocycle_local o.eq') (LinearMap.mulRight k s))

theorem localProduct_eq_zero_of_coboundary (c : IsLoc v A ℓ' γ) {s : k} (h : ∀ g ∈ Dec v, β g = (ℓ g - 1) * s) : pr v A β γ = 0 := by
  rw [localProduct_congr h, ← (o.isTate v).pair_cobd (K := F.K) (fun _ => s) (c.isContCocycle_local o.eq'), pr, pairAt]
  congr 1; ext g
  rw [cobd_apply, Pi.sub_apply, lin_unit, MatRep.pull_apply, o.eq]; exact sub_one_mul ..

theorem pr_eq_zero_of_tau_eq_mul_frob (d : Deep v) (a : IsLoc v A ℓ β) (c : IsLoc v A ℓ' γ) {s s' : k} (hβ : β (tau v) = s * β (frob v))
    (hγ : γ (tau v) = s' * γ (frob v)) (h : ℓ (frob v) = 1 → s = s' ∧ ∀ g ∈ Dec v, ℓ g = 1) : pr v A β γ = 0 := by
  by_cases e : ℓ (frob v) = 1
  · obtain ⟨rfl, H⟩ := h e
    by_cases z : γ (frob v) = 0
    · rw [o.symm.flip c a, o.symm.localProduct_eq_zero_of_coboundary a (o.symm.ext d c (o.symm.cobd.smul 0) (by simp [hγ, z]) (by simp [z])), neg_zero]
    have c' : IsLoc v A ℓ γ := ⟨c.cont, fun g m g' => by simp [c.mul g m, ← o.eq', o.eq, H g m, H _ (inv_mem m)]⟩
    have := (CharP.charP_iff_prime_eq_zero Fact.out).2 o.char
    rw [o.localProduct_mul_const c' c (o.ext d a (c'.smul (β (frob v) / γ (frob v))) (by rw [hβ, hγ]; field_simp) (by field_simp)),
      (Ring.eq_self_iff_eq_zero_of_char_ne_two (by rw [ringChar.eq k p]; exact F.odd)).1 (o.flip c' c).symm, zero_mul]
  · have e := sub_ne_zero.2 e
    have t := tau_mem d.not_wild
    have : β (tau v * frob v) = β (frob v * tau v) := congrArg β (Subtype.ext
      (Place.IsDeep.commute (K := F.K) d ⟨t, (tau v).2⟩ ⟨frob_mem v, (frob v).2⟩))
    rw [a.mul _ t, a.mul _ (frob_mem v)] at this
    exact o.localProduct_eq_zero_of_coboundary c (o.ext d a (o.cobd.smul (β (frob v) / (ℓ (frob v) - 1))) (by field_simp; linear_combination -this) (by field_simp))

theorem sum_localProduct_eq_zero (a : (fun g _ => β g) ∈ ρ.cocycles A S.set) (c : (fun g _ => γ g) ∈ ρ.dual.cocycles A S.set) :
    ∑ v ∈ S.primes, pr v A β γ = 0 := by
  rw [← Finset.sum_coe_sort]
  rw [← o.tate] at c
  exact Tate.sum_pair (K := F.K) (E.complex.mono F.le) S.isLevel (isReps S) o.rep a c

end Opp
end ArtinAllFields.Gal.GaloisCoincidences
