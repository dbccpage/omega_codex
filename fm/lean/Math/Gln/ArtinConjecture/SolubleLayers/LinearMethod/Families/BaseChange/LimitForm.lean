import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.OneForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
namespace ArtinSoluble.L.Fam.LimitFormBaseChange
open Purity₂ (Reach)
open Filter Topology
open ArtinSoluble.C.Zeta.LimitFieldCharacters (exists_fields ae_open)

namespace Lim
open Polynomial
open Z (ofRoots RootsPow IsFieldSeq)
variable {k A : Type} [NormedField k] [IsAlgClosed k] [CommRing A] [Nontrivial A] {f : ℕ}

theorem exists_pow (f : ℕ) {P : A[X]} (h : P.coeff 0 = 1) : ∃ Q : A[X], ∀ j : A →+* k, ∃ a, P.map j = ofRoots a ∧ Q.map j = ofRoots (a.map (· ^ f)) := by
  have t : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (.inr (by simp [h]))
  have m : P.reverse.Monic := by rw [Monic, reverse_leadingCoeff, trailingCoeff, t, h]
  obtain ⟨n, M, rfl⟩ : ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) A), M.charpolyRev = P := by
    let b := AdjoinRoot.powerBasis' m
    refine ⟨_, Algebra.leftMulMatrix b.basis b.gen, ?_⟩
    rw [← Matrix.reverse_charpoly, charpoly_leftMulMatrix, eq_of_monic_of_dvd_of_natDegree_le m (minpoly.monic b.isIntegral_gen)
      (AdjoinRoot.mk_eq_zero.1 ((AdjoinRoot.aeval_eq _).symm.trans (minpoly.aeval A b.gen))) b.natDegree_minpoly.le, reverse, reverse_natDegree, t]
    exact reflect_reflect
  exact ⟨_, fun j => ⟨_, by simpa using Z.charpolyRev_pow j M 1, Z.charpolyRev_pow j M f⟩⟩

theorem coeff_mem {P Q : k[X]} (h : RootsPow f P Q) (c : P.coeff 0 = 1) {O : Subring k} (m : ∀ i, P.coeff i ∈ O) (i) : Q.coeff i ∈ O := by
  obtain ⟨P, rfl⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := O.subtype) P).2 fun i => ⟨⟨_, m i⟩, rfl⟩)
  obtain ⟨R, e⟩ := exists_pow (k := k) f (P := P) (by simpa using c)
  obtain ⟨a, x, y⟩ := e O.subtype
  rw [← Q.map_id, h k (.id k) a (by simpa), ← y]; simp

theorem deg_eq {P Q : k[X]} (h : RootsPow f P Q) (c : P.coeff 0 = 1) (f0 : f ≠ 0) : Q.natDegree = P.natDegree := by
  obtain ⟨a, rfl⟩ := Z.exists_ofRoots c
  have (a : Multiset k) := natDegree_multiset_prod _ (mt Multiset.prod_eq_zero (Z.ofRoots_ne_zero a))
  rw [← Q.map_id, h k (.id k) a (by simp), ofRoots, ofRoots, this, this]
  simp only [Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  have one {x : k} (n : x ≠ 0) : (1 - Polynomial.C x * X).natDegree = 1 := by compute_degree!
  by_cases n : x = 0
  exacts [by simp [n, f0], (one (pow_ne_zero f n)).trans (one n).symm]

theorem tendsto {P Q : ℕ → k[X]} {l : Filter ℕ} {d a} (f0 : f ≠ 0) (h : ∀ᶠ m in l, RootsPow f (P m) (Q m) ∧ (P m).coeff 0 = 1 ∧ (P m).natDegree = d)
    (t : ∀ i, Tendsto (fun m => (P m).coeff i) l (𝓝 ((ofRoots a).coeff i))) (i) : Tendsto (fun m => (Q m).coeff i) l (𝓝 ((ofRoots (a.map (· ^ f))).coeff i)) := by
  obtain ⟨n, n1, n2⟩ := exists_ge_ge d (ofRoots a).natDegree
  obtain ⟨R, e⟩ := exists_pow (k := k) (A := MvPolynomial ℕ k) f (P := 1 + ∑ i ∈ .range n, monomial (i + 1) (.X (i + 1))) (by simp)
  replace e (P : k[X]) (c : P.coeff 0 = 1) (le : P.natDegree ≤ n) : ∃ a, P = ofRoots a ∧ R.map (MvPolynomial.eval P.coeff) = ofRoots (a.map (· ^ f)) := by
    refine (e (MvPolynomial.eval P.coeff)).imp fun a => And.imp_left (Eq.trans ?_)
    ext (_ | i)
    · simp [c]
    by_cases q : i < n
    · simp [coeff_one, coeff_monomial, q]
    · simpa [coeff_one, coeff_monomial, q] using coeff_eq_zero_of_natDegree_lt (show P.natDegree < i + 1 by omega)
  obtain ⟨b, x, y⟩ := e (ofRoots a) (by simp [ofRoots, coeff_zero_multiset_prod]) n2
  rw [Z.ofRoots_pow_congr x f0, ← y, coeff_map]
  refine (((R.coeff i).continuous_eval.tendsto _).comp (tendsto_pi_nhds.2 t)).congr' (h.mono fun m ⟨h, c, q⟩ => ?_)
  obtain ⟨b, x, y⟩ := e _ c (q.trans_le n1)
  simpa using congrArg (coeff · i) (y.trans (h k (.id k) b (by simpa)).symm)

variable {p : ℕ} [Fact p.Prime] {K L : LimitField p} {G G₁ : ℕ → Subgroup GQ}

theorem exists_seq (L : LimitField p) : ∃ G, IsFieldSeq L.toSubgroup G := let ⟨_, _, h⟩ := exists_fields L; ⟨_, h⟩

theorem reach (r : Reach K.toSubgroup L.toSubgroup) (h : IsFieldSeq K.toSubgroup G) (h₁ : IsFieldSeq L.toSubgroup G₁) : ∀ᶠ m in NatHyperfilter, Reach (G m) (G₁ m) := by
  generalize e : L.toSubgroup = N at r
  induction r generalizing L G₁ with
  | refl => exact (h.unique (e ▸ h₁)).mono fun m e => e ▸ .refl
  | @tail M _ _ s ih =>
    subst e
    obtain ⟨M, rfl⟩ : ∃ M' : LimitField p, M'.toSubgroup = M := ⟨⟨M, Subgroup.isOpen_mono s.1 L.isOpen⟩, rfl⟩
    obtain ⟨H, k⟩ := exists_seq M
    have : ∀ᶠ m in NatHyperfilter, ∀ a ∈ H m, ∀ b ∈ H m, a * b * a⁻¹ * b⁻¹ ∈ G₁ m := Z.los_eventually_forall fun a x => Z.los_eventually_forall fun b y => (h₁ (a * b * a⁻¹ * b⁻¹)).1 (by
      simp only [map_mul, map_inv]; exact s.2 (Subgroup.commutator_mem_commutator ((k a).2 x) ((k b).2 y)))
    filter_upwards [ih k rfl, Z.IsFieldSeq.le k h₁ s.1, this] with m a b c using a.tail ⟨b, Subgroup.commutator_le.2 c⟩

theorem choice {π : ℕ → Z.Form} (h : IsFieldSeq L.toSubgroup G) (k : ∀ᶠ m in NatHyperfilter, ∃ π₁ : Z.Form, π₁.G = G m ∧ (π m).IsBC π₁) : ∃ π₁, IsUp π L.toSubgroup π₁ :=
  k.choice.imp fun _ k => ⟨fun s => (h s).trans (eventually_congr (k.mono fun m e => by rw [← e.1])), k.mono fun _ => And.right⟩

variable {ϰ : Ch K} (h : Keeps ϰ f L.toSubgroup) (le : L ≤ K) {w : Place p} (hw : w ∈ pPlaces p)
include h hw

theorem ram (k : ∃ g : K.toSubgroup, g.1 ∈ w.I ∧ ϰ g ^ f ≠ 1) : ∃ g : K.toSubgroup, g.1 ∈ w.I ∧ g.1 ∈ L ∧ ϰ g ≠ 1 := by
  obtain ⟨g, i, n⟩ := k
  obtain ⟨j, a, b, c⟩ := h w hw g (w.I_le_D i) g.2
  exact ⟨j * g ^ f, w.I.mul_mem a (pow_mem i f), c, by simpa [b]⟩

include le in
theorem deg_dvd : w.resDeg L / w.resDeg K ∣ f := by
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  obtain ⟨j, i, -, m⟩ := h w hw φ hφ.mem_D hφ.1
  obtain ⟨a, ha, e⟩ := Place.Aux.frob_pow hφ f
  rw [Nat.div_dvd_iff_dvd_mul (w.resDeg_dvd le) (w.resDeg_pos K), Place.Aux.resDeg_dvd_iff ha]
  exact ⟨_, m, by simpa [mul_assoc] using mul_mem e (Place.conj_mem_I (inv_mem (pow_mem hφ.mem_D f)) i)⟩

end Lim

namespace IsUp
end IsUp
end ArtinSoluble.L.Fam.LimitFormBaseChange
