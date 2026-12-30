import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.BaseChangeEulerPolynomial
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.Ramified
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Cut
open Filter Topology Polynomial Ultra Fam
open Z (ofRoots RootsPow)

variable {p : ℕ} [hp : Fact p.Prime] {K L : LimitField p} {w : Place p} {τ x : 𝔾 p}

variable {B : Base p} [IsIso B] {π π₁ : ℕ → Z.Form} {q : Marked p} {v : ℕ → QPlace} {t f : ℕ → GQ} {N : ℕ} {γ : ℕ → Fin N → GQ → ℂ_[p]}

theorem IsSumLim.up (h : IsSumLim B.ι K π q v t f γ) (hq : q.IsOver K) (gal : IsGaloisExt K.toSubgroup L) (hE : ∀ g ∈ L, toAbsoluteGalois p g ∈ B.E)
    (hG : Z.IsFieldSeq K.toSubgroup fun m => (π m).G) (hL : Z.IsFieldSeq L.toSubgroup fun m => (π₁ m).G) (bc : ∀ᶠ m in NatHyperfilter, (π m).IsBC (π₁ m))
    (sum : ∀ᶠ m in NatHyperfilter, (π₁ m).IsSumAt B.ι (v m) (γ m)) {n k : ℕ} (cl : ∀ w ∈ q.w.prime K, p ^ n ∣ L.toSubgroup.relIndex (w.I ⊓ K))
    (one : ∀ j, HasLim (fun m => γ m j (t m) ^ p ^ n) 1) (hk : q.φ ^ (q.w.resDeg L / q.w.resDeg K) * q.τ ^ k ∈ L) {u} (hu : Place.ofSeq p u ∈ q.w.prime K) :
    ∀ᶠ m in NatHyperfilter, (π₁ m).H B.ι (u m) = ∏ j, (1 - C (γ m j (f m) ^ (q.w.resDeg L / q.w.resDeg K) * γ m j (t m) ^ k) * X) := by
  have cj {a} (ha : a ∈ K.toSubgroup) (x) : a * x * a⁻¹ ∈ L.toSubgroup ↔ x ∈ L.toSubgroup :=
    ⟨fun k => by simpa [mul_assoc] using gal.conj_mem _ (inv_mem ha) _ k, gal.conj_mem a ha x⟩
  obtain ⟨a, ha, ea⟩ := h.prime
  obtain ⟨b, hb, eb⟩ := hu
  have mv : (Place.ofSeq p v).IsMoving := by rw [← ea]; simpa using hq.moving
  have np := mv.not_mem_pPlaces
  have tau := h.isTau hq
  have tau' := isTau_pow gal mv tau
  obtain ⟨e, he⟩ := cl _ h.prime
  rw [he, ← map_pow] at tau'
  have deg : (Place.ofSeq p v).resDeg L = (Place.ofSeq p v).resDeg K * (q.w.resDeg L / q.w.resDeg K) := by
    rw [← ea, Place.Aux.resDeg_conj (cj ha), Place.Aux.resDeg_conj (Place.Aux.conj_iff ha), Nat.mul_div_cancel' (q.w.resDeg_dvd gal.le)]
  generalize q.w.resDeg L / q.w.resDeg K = F at *
  have mem := (hL (f ^ F * t ^ k)).1 <| by
    obtain ⟨g, hg, et, ef⟩ := h.conj
    rw [map_mul, map_pow, map_pow, et, ef, conj_pow, conj_pow, conj_mul]; exact (cj hg _).2 hk
  have near (j) : ∀ᶠ m in NatHyperfilter, ‖γ m j (t m) ^ p ^ n - 1‖ < (p : ℝ)⁻¹ :=
    ((one j).sub .one).tendsto_norm.eventually_lt_const (by simp [hp.1.pos])
  have nr : ∀ᶠ m in NatHyperfilter, ∀ a ∈ (π m).G, ∀ g ∈ (π₁ m).G, a * g * a⁻¹ ∈ (π₁ m).G := Z.los_eventually_forall fun a x => Z.los_eventually_forall fun g y =>
    (hL (a * g * a⁻¹)).1 (by rw [map_mul, map_mul, map_inv]; exact (cj ((hG a).2 x) _).2 ((hL g).2 y))
  have le : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π₁ m).G, g ∈ B.E := Z.los_eventually_forall fun s k => (Z.toGQ_ofSeq_mem_iff_eventually _ s).1 (hE _ ((hL s).2 k))
  filter_upwards [h.sum, sum, bc, le, nr, mem, FamilyFunctionalEquation.char_ne np, FamilyFunctionalEquation.generates np hL tau', (hG t).1 tau.1.2, (hL _).1 tau'.1.2, eventually_all.2 near,
    hG.resDeg v, hL.resDeg v, (hG.prime v u).1 ⟨b * a⁻¹, mul_mem hb (inv_mem ha), by rw [← ea, mul_smul, inv_smul_smul, eb]⟩]
    with m ⟨I, fr, s₀, r, o⟩ s bc le nr mem ne gen tG tL near dG dL ⟨σ, hσ, eσ⟩
  have I' : t m ^ (p ^ n * e) ∈ (v m).I ⊓ (π₁ m).G := ⟨pow_mem I _, tL⟩
  have pw (j) {g} (h : g ∈ (v m).D ⊓ (π m).G) (i : ℕ) : γ m j (g ^ i) = γ m j g ^ i := by
    induction i with
    | zero => rw [pow_zero, pow_zero, (s₀.1 j).one]
    | succ i ih => rw [pow_succ, (s₀.1 j).mul _ (pow_mem h i) _ h, ih, pow_succ]
  have tD : t m ∈ (v m).D ⊓ (π m).G := ⟨(v m).I_le_D I, tG⟩
  have cg := ((Partner.locWell.2.2.2 _ _ σ (Aut.tc (B := B) le) (bc.isConj hσ fun g =>
    ⟨fun k => by simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using nr _ (inv_mem hσ) _ k, nr σ hσ g⟩)).2.2 (v m)).1
  rw [← eσ, Z.Form.H, cg, ← Z.Form.H, H_of_sum (f := f m ^ F * t m ^ k) le ⟨mem, by rw [dL, deg, ← dG]; exact hasDeg_pow fr.2 (pow_mem I k) F⟩ ne I' (gen ne I') rfl s
    fun j g a => o j g ⟨a.1, bc.le a.2⟩]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [if_pos, (s₀.1 j).mul _ (pow_mem (frob_mem fr) _) _ (pow_mem tD _), pw j tD, pw j (frob_mem fr)]
  rw [pw j tD, pow_mul, Pow.eq_one_of_pow (p := p) (NeZero.ne (p ^ r)) (near j) (by rw [pow_right_comm, o j _ ⟨I, tG⟩, one_pow]), one_pow]

end ArtinSoluble.L.Cut
