import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.LimitForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.RankOne
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.LimitFormBaseChange
open Purity₂ (Reach)
open Filter Topology
open ArtinSoluble.C.Zeta.LimitFieldCharacters (exists_fields ae_open)

namespace Lim
open Polynomial
open Z (ofRoots RootsPow IsFieldSeq)
variable {k A : Type} [NormedField k] [IsAlgClosed k] [CommRing A] [Nontrivial A] {f : ℕ}

variable {p : ℕ} [Fact p.Prime] {K L : LimitField p} {G G₁ : ℕ → Subgroup GQ}

variable {ϰ : Ch K} (h : Keeps ϰ f L.toSubgroup) (le : L ≤ K) {w : Place p} (hw : w ∈ pPlaces p)
include h hw

end Lim

variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {π π₁ : ℕ → Z.Form} {K L M : LimitField p} [B.Over K.toSubgroup]
  {S : Set (Place p)} {O : Coef p} {f : ℕ} (h : IsLim B W K π S O) (r : Reach K.toSubgroup L.toSubgroup)
include h r

theorem exists_up (N3 : 3 ≤ W.N) (gen : Generic B W K π 1) {w} (hw : w ∈ pPlaces p) (tot : ∀ g ∈ K, ∃ i ∈ w.I, i * g ∈ L) :
    ∃ π₁, IsUp π L.toSubgroup π₁ := by
  obtain ⟨G, hG⟩ := Lim.exists_seq L
  obtain ⟨v, g, mg, e⟩ := Z.exists_ofSeq_mem_prime L w
  obtain ⟨d, -, deg, -, -, q⟩ := gen v (by rw [← e]; exact (isLevel_pPlaces L.toSubgroup).stable g mg w hw)
  obtain ⟨n, t⟩ := h.toral
  have : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, ∃ i ∈ (v m).I, i * g ∈ G m := Z.los_eventually_forall fun s m => by
    obtain ⟨i, a, b⟩ := tot _ (K.toSubgroup.mul_mem (r.le (inv_mem mg)) ((h.field s).2 m))
    replace a := (Place.conj_mem_I_smul (g := g)).2 (inv_mem a)
    rw [e, Place.I_ofSeq] at a
    obtain ⟨t, x, y⟩ := exists_ofSeq_of_mem_limSub a L
    exact ((hG (t⁻¹ * s)).1 (by simpa [mul_assoc] using L.toSubgroup.mul_mem (L.toSubgroup.inv_mem y) (L.toSubgroup.mul_mem mg b))).mono fun m k => ⟨_, inv_mem (x m), k⟩
  refine Lim.choice hG ?_
  filter_upwards [h.basic, ae_open hG, Lim.reach r h.field hG, this, t, deg] with m a b c x y z
  exact exists_of_ram a b c x (y _) (by have := q.imp_right And.left; omega)

namespace IsUp
variable (u : IsUp π L.toSubgroup π₁)
include u

theorem exists_mid (le : L ≤ M) (r' : Reach K.toSubgroup M.toSubgroup) : ∃ π', IsUp π M.toSubgroup π' := by
  obtain ⟨G, hG⟩ := Lim.exists_seq M
  refine Lim.choice hG ?_
  filter_upwards [h.basic, u.bc, Lim.reach r h.field u.field, Z.IsFieldSeq.le hG u.field le, Lim.reach r' h.field hG] with m using LimitFormBaseChange.exists_mid

theorem isLim : IsLim B W L π₁ S O := by
  have k := h.basic.and (u.bc.and (Lim.reach r h.field u.field))
  obtain ⟨e, t⟩ := h.toral
  obtain ⟨ω, -, cc⟩ := h.cen_spec
  refine ⟨u.field, k.mono fun m ⟨a, b, c⟩ => isBasic a b c, h.level.mono r.le, fun v n => (h.unr v n).mp (k.mono fun m ⟨a, b, c⟩ => unr a b c), fun v n => ?_,
    ⟨e, t.mp (k.mono fun m ⟨a, b, c⟩ t v => toralAt a b c (t v))⟩, h.proP.imp fun N q => ?_⟩
  · filter_upwards [k, t, h.unr v n, h.rat v n] with m ⟨a, b, c⟩ t x using Lim.coeff_mem (LimitFormBaseChange.rootsPow a b c (t _) (.inl x)) (a.coeff_zero _)
  · filter_upwards [k, cc, q] with m ⟨a, b, c⟩ cc q ω' x g i j
    rw [LimitFieldTwists.cc_unique x (isCentralCharacter_baseChange₂ a b c cc) g i]; exact q _ cc g (b.le i) j

theorem cen_eq : cen B L π₁ = (cen B K π).res r.le := by
  have o : B.Over K.toSubgroup := ‹_›
  have : B.Over L.toSubgroup := ⟨r.le.trans o.1, r.le.trans o.2⟩
  obtain ⟨ω, l, cc⟩ := h.cen_spec
  refine (u.isLim h r).cen_eq (l.res r.le) ?_
  filter_upwards [h.basic, u.bc, Lim.reach r h.field u.field, cc] with m using isCentralCharacter_baseChange₂

variable (gen : Generic B W K π f) (k : Keeps (cen B K π) f L.toSubgroup)
include gen k

theorem rootsPow {v} (hv : Place.ofSeq p v ∈ pPlaces p) :
    ∀ᶠ m in NatHyperfilter, Z.RootsPow (Z.resDeg (π₁ m).G (v m) / Z.resDeg (π m).G (v m)) ((π m).H B.ι (v m)) ((π₁ m).H B.ι (v m)) := by
  obtain ⟨d, -, deg, -, -, q⟩ := gen v hv
  obtain ⟨e, t⟩ := h.toral
  suffices ∀ᶠ m in NatHyperfilter, d = W.N ∨ d + 1 = W.N ∧ ∃ ω, IsCC B (π m) ω ∧ ∃ i ∈ (π₁ m).G, i ∈ (v m).I ∧ ω i ≠ 1 by
    filter_upwards [h.basic, u.bc, Lim.reach r h.field u.field, t, deg, this] with m a b c t x y using LimitFormBaseChange.rootsPow a b c (t _) (.inr (x ▸ y))
  obtain q | ⟨q, g⟩ := q
  · exact .of_forall fun _ => .inl q
  obtain ⟨g, i, m, n⟩ := Lim.ram k hv g
  obtain ⟨ω, l, cc⟩ := h.cen_spec
  have fin := h.isFix_cen.fin
  rw [Place.I_ofSeq] at i
  obtain ⟨s, i, a, x, one : (cen B K π x).1 = 1, b : x.1 = _⟩ := exists_ofSeq_of_mem_limSub i (L ⊓ ⟨((Units.coeHom _).comp (cen B K π).toMonoidHom).ker.map K.toSubgroup.subtype,
    K.isOpen.isOpenMap_subtype_val _ ((LimitFieldTwists.lc fin).isOpen_fiber 1)⟩)
  replace a : ofSeq p s ∈ L.toSubgroup := by simpa using L.toSubgroup.mul_mem m a
  filter_upwards [cc, (u.field s).1 a, l.eventually_eq fin s (r.le a)] with m c y z
  refine .inr ⟨q, _, c, _, y, i m, ?_⟩
  rw [z, show (⟨_, r.le a⟩ : K.toSubgroup) = g * x from Subtype.ext (by simp [b])]
  simpa [one]

theorem generic : Generic B W L π₁ 1 := fun v hv => by
  obtain ⟨d, α, deg, t, ne, q⟩ := gen v hv
  obtain ⟨n, ⟨c, e⟩, pw⟩ : ∃ n, n ∣ f ∧ ∀ᶠ m in NatHyperfilter, n ≠ 0 ∧ Z.RootsPow n ((π m).H B.ι (v m)) ((π₁ m).H B.ι (v m)) ∧
      ((π m).H B.ι (v m)).coeff 0 = 1 ∧ ((π m).H B.ι (v m)).natDegree = d := by
    refine ⟨_, Lim.deg_dvd k r.le hv, ?_⟩
    filter_upwards [h.field.resDeg v, u.field.resDeg v, u.rootsPow h r gen k hv, u.bc, h.basic, deg] with m a b c x y z
    rw [← a, ← b]; exact ⟨x.deg_ne_zero _, c, y.coeff_zero _, z⟩
  refine ⟨d, (α · ^ n), pw.mono fun m ⟨a, b, c, e⟩ => (Lim.deg_eq b c a).trans e, ?_, fun i j x l y => ne x (l * c) ?_, q.imp_right (And.imp_right fun g => ?_)⟩
  · have := Lim.tendsto (a := Finset.univ.val.map fun j => (α j).1) pw.exists.choose_spec.1 (pw.mono fun _ => And.right)
    simp only [Z.ofRoots, Multiset.map_map] at this
    exact this t
  · simpa [e, pow_mul, zpow_mul, mul_pow] using congrArg (· ^ c) y
  · obtain ⟨g, i, m, n⟩ := Lim.ram k hv g
    exact ⟨⟨g, m⟩, i, by rwa [pow_one, u.cen_eq h r]⟩

end IsUp
end ArtinSoluble.L.Fam.LimitFormBaseChange
