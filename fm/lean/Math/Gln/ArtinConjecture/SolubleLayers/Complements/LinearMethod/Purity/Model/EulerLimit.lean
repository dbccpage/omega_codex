import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.LimitEulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaNorm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.BaseChangeRoots
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.LimitEulerPolynomials
open Fam Filter Ultra Polynomial
variable {p : ℕ} [Fact p.Prime] {O : Coef p} {H H' : ℕ → ℂ_[p][X]} {Q Q' : O.WW[X]} {N : ℕ} {F : Type} [Field F] {w : Place p}

variable {B : Base p} [IsIso B] {W : Basic} {L L' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup] {π π' : ℕ → Z.Form}
  {S : Set (Place p)} (h : IsLim B W L π S O) (hw : w ∉ S) {v : ℕ → QPlace} {ν : Ch L} {φ : L.toSubgroup} {a : O.WW}
include h hw

theorem exists_lim (hv : Place.ofSeq p v ∈ w.prime L) : ∃ Q : O.WW[X], Lim (fun m => (π m).H B.ι (v m)) Q := by
  obtain ⟨g, hg, e⟩ := hv
  have rat := h.rat v fun m => hw (by simpa [← e] using h.level.stable _ (inv_mem hg) _ m)
  have : ∀ i, ∃ a : O.WW, HasLim (fun m => ((π m).H B.ι (v m)).coeff i) a.1 := fun i => by
    obtain ⟨c, hc⟩ := (rat.mono fun m k => (⟨⟨_, Coef.Oc_le_Br (k i)⟩, rfl⟩ : ∃ c : O.Br, c.1 = ((π m).H B.ι (v m)).coeff i)).choice
    obtain ⟨z, hz⟩ := exists_hasLim (a := fun m => (c m).1) (.of_forall fun m => O.unramifiedCompositumRing_dvd_iff.1 (one_dvd (c m)))
    exact ⟨⟨z, O.mem_ultralimitRing.2 ⟨_, fun m => (c m).2, hz⟩⟩, hz.congr hc⟩
  choose a ha using this
  refine (exists_poly a W.N).imp fun Q e i => ?_
  rw [e]; split_ifs with k
  exacts [ha i, lim_zero (h.basic.mono fun m b => b.natDegree_le _) k]

theorem lim_twist (hv : Place.ofSeq p v ∈ w.prime L) (l : Lim (fun m => (π m).H B.ι (v m)) Q) {ν'} (n : IsLift B ν ν' 0) (u : Z.UnrOut S ν)
    (f : w.IsFrob L φ) (ha : O.WW.subtype a = algebraMap ℂ_[p] _ (ν φ)) (i) :
    HasLim (fun m => ((Fam.twist B (π m) (ν' m)).H B.ι (v m)).coeff i) (((Q.comp (C a * X)).map O.WW.subtype).coeff i) := by
  rw [Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, ha]
  exact NormRelations.lim_twist h (π₁ := π) n ((h.basic.and (n.alg _ h.field)).mono fun m k => ⟨rfl, isTwist_twist k.1.le_E k.2⟩) h.level hw u f hv
    (fun i => by rw [coeff_map]; exact l i) i

theorem lim_one (hv : Place.ofSeq p v ∈ w.prime L) (l : Lim (fun m => (π m).H B.ι (v m)) Q) {ν'} (n : IsLift B (1 : Ch L) ν' 0) (i) :
    HasLim (fun m => ((Fam.twist B (π m) (ν' m)).H B.ι (v m)).coeff i) ((Q.map O.WW.subtype).coeff i) := by
  obtain ⟨φ, f⟩ := w.exists_isFrob L
  have := lim_twist h hw hv l n (fun _ _ _ _ => rfl) (φ := ⟨φ, f.1⟩) f (a := 1) (map_one (algebraMap ℂ_[p] _)).symm i
  rwa [C_1, one_mul, comp_X] at this

theorem exists_euler : ∃ Q, h.forms.Euler 1 w Q := by
  obtain ⟨v, hv⟩ := Z.exists_ofSeq_mem_prime L w
  obtain ⟨ν', n⟩ := exists_isLift B (IsOfFinOrder.one (G := Ch L))
  exact (exists_lim h hw hv).imp fun Q l x (e : x = _) => e ▸ ⟨ν', v, n, hv, lim_one h hw hv l n⟩

variable (eu : h.forms.Euler 1 w Q)
include eu

theorem lim_of_euler (hv : Place.ofSeq p v ∈ w.prime L) : Lim (fun m => (π m).H B.ι (v m)) Q := fun i => by
  obtain ⟨ν', v', n, hv', k⟩ := eu _ rfl
  obtain ⟨Q', l⟩ := exists_lim h hw hv'
  obtain rfl : Q = Q' := Polynomial.map_injective O.WW.subtype Subtype.val_injective (Polynomial.ext fun i => (k i).unique (lim_one h hw hv' l n i))
  refine (l i).congr (((h.field.prime v' v).1 (by rwa [Place.prime_eq_of_mem hv'])).mono fun m ⟨g, hg, e⟩ => ?_)
  simp only [← e, Z.Form.H, Z.Form.place_smul₄ hg]

theorem euler_twist (fin : IsOfFinOrder ν) (u : Z.UnrOut S ν) (f : w.IsFrob L φ) (ha : a.1 = algebraMap ℂ_[p] _ (ν φ)) :
    h.forms.Euler ν w (Q.comp (C a * X)) := by
  rintro _ rfl
  obtain ⟨v, hv⟩ := Z.exists_ofSeq_mem_prime L w
  obtain ⟨ν', n⟩ := exists_isLift B fin
  exact ⟨ν', v, n, hv, lim_twist h hw hv (lim_of_euler h hw eu hv) n u f ha⟩

theorem roots (h' : IsLim B W L' π' S O) (eu' : h'.forms.Euler 1 w Q') (le : L' ≤ L) (ab : ⁅L.toSubgroup, L.toSubgroup⁆ ≤ L'.toSubgroup)
    (bc : ∀ᶠ m in NatHyperfilter, (π m).IsBC (π' m)) (ι : O.WW →+* F) :
    ∃ r, w.resDeg L' = w.resDeg L * r ∧ ∀ z, Q.eval₂ ι z = 0 → Q'.eval₂ ι (z ^ r) = 0 := by
  obtain ⟨v, g, hg, e⟩ := Z.exists_ofSeq_mem_prime L' w
  have ab' : ∀ᶠ m in NatHyperfilter, ∀ a ∈ (π m).G, ∀ b ∈ (π m).G, a * b * a⁻¹ * b⁻¹ ∈ (π' m).G := Z.los_eventually_forall fun a ha => Z.los_eventually_forall fun b hb =>
    (h'.field (a * b * a⁻¹ * b⁻¹)).1 (by
      simp only [_root_.map_mul, _root_.map_inv]; exact ab (Subgroup.commutator_mem_commutator ((h.field a).2 ha) ((h.field b).2 hb)))
  have k : ∀ᶠ m in NatHyperfilter, w.resDeg L' = w.resDeg L * (w.resDeg L' / w.resDeg L) ∧
      ∀ z, ((π m).H B.ι (v m)).eval z = 0 → ((π' m).H B.ι (v m)).eval (z ^ (w.resDeg L' / w.resDeg L)) = 0 := by
    filter_upwards [ab', bc, h.basic, h.field.resDeg v, h'.field.resDeg v] with m ab bc b d d'
    have cj {K : Subgroup (𝔾 p)} (k : g ∈ K) : (Place.ofSeq p v).resDeg K = w.resDeg K :=
      e ▸ Place.Aux.resDeg_conj fun x => by rw [mul_mem_cancel_right (inv_mem k), mul_mem_cancel_left k]
    obtain ⟨r, -, hr, k⟩ := Multivectors.Par.rootsUp_of_baseChange b.le_E bc ab (v m)
    rw [← d.trans (cj (le hg)), ← d'.trans (cj hg), hr, Nat.mul_div_cancel_left _ ((π m).resDeg_ne_zero _).bot_lt]
    exact ⟨rfl, k⟩
  exact ⟨_, k.exists.choose_spec.1, (lim_of_euler h hw eu ⟨g, le hg, e⟩).roots (lim_of_euler h' hw eu' ⟨g, hg, e⟩)
    (h.basic.mono fun m b => b.natDegree_le _) (h'.basic.mono fun m b => b.natDegree_le _) (h.basic.mono fun m b => b.coeff_zero _)
    (k.mono fun _ k => k.2) ι⟩

end ArtinSoluble.L.Purity₂.Mod.LimitEulerPolynomials
