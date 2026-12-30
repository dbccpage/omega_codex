import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Rigidity
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity

namespace ArtinSoluble.R.Rigid

open IsLocalRing Topology Filter

variable {A I T : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
  {B : I → Type} [∀ i, CommRing (B i)] [∀ i, IsLocalRing (B i)] [TopologicalSpace T]

variable (B) in
def J (x : Finset I × ℕ) : Ideal (∀ i, B i) := ⨅ i ∈ x.1, (maximalIdeal (B i) ^ x.2).comap (Pi.evalRingHom B i)

theorem mem_J {x : Finset I × ℕ} {b : ∀ i, B i} : b ∈ J B x ↔ ∀ i ∈ x.1, b i ∈ maximalIdeal (B i) ^ x.2 := by
  simp [J]

theorem J_anti : Antitone (J B) := fun _ _ h _ hb =>
  mem_J.2 fun i hi => Ideal.pow_le_pow_right h.2 (mem_J.1 hb i (h.1 hi))

variable [∀ i, IsNoetherianRing (B i)]

theorem iInf_J : ⨅ x, J B x = ⊥ := by
  refine eq_bot_iff.2 fun b hb => funext fun i => ?_
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (B i)) Ideal.IsPrime.ne_top'
  exact this.le (Ideal.mem_iInf.2 fun m => mem_J.1 (Ideal.mem_iInf.1 hb ({i}, m)) i (by simp))

variable (f : ∀ i, A →+* B i) [∀ i, IsLocalHom (f i)]

theorem isCont_of_forall (hf : ∀ a, (∀ i, f i a = 0) → a = 0) {y : T → A}
    (h : ∀ i, IsCont (B i) fun t => f i (y t)) : IsCont A y := by
  classical
  refine isCont_self_iff.2 fun m t => ?_
  obtain ⟨x, hx⟩ := CA.chevalley (fun x => (J B x).comap (RingHom.pi f))
    (Antitone.directed_ge fun _ _ h => Ideal.comap_mono (J_anti h))
    (by rw [← Ideal.comap_iInf, iInf_J]; exact eq_bot_iff.2 fun a ha => hf a (congr_fun ha)) m
  filter_upwards [(eventually_all_finset x.1).2 fun i _ => isCont_self_iff.1 (h i) x.2 t] with t' ht
  exact hx (mem_J.2 fun i hi => by simpa using ht i hi)

theorem isClosed_exists {y : ∀ i, T → B i} (h : ∀ i, IsCont (B i) (y i)) : IsClosed {t | ∃ a, ∀ i, y i t = f i a} := by
  classical
  refine isClosed_of_closure_subset fun t ht => ?_
  obtain ⟨a, ha⟩ := CA.chevalley_closed (RingHom.pi f) (J B) J_anti.directed_ge iInf_J
    (fun x => ⟨x.2, fun a ha => mem_J.2 fun i _ => Ideal.le_comap_pow (f i) x.2 (by rwa [maximalIdeal_comap])⟩)
    (fun i => y i t) fun x => by
      obtain ⟨t', h1, a, ha⟩ := mem_closure_iff_nhds.1 ht _
        ((eventually_all_finset x.1).2 fun i _ => isCont_self_iff.1 (h i) x.2 t)
      exact ⟨a, mem_J.2 fun i hi => by simpa [ha] using neg_mem (h1 i hi)⟩
  exact ⟨a, fun i => (congr_fun ha i).symm⟩

theorem glue [IsDomain A] [IsIntegrallyClosed A] [∀ i, IsDomain (B i)] [∀ i, CharZero (B i)]
    (hf : ∀ a, (∀ i, f i a = 0) → a = 0) {G n Z : Type} [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n]
    [CommGroup Z] {ε : G →* Z} {c : G → G} (hc : Cyc ε c) (r : ∀ i, MatRep G n (B i)) (hr : ∀ i, (r i).Cont (B i))
    (hp : ∀ i g, (r i (c g)).trace = (r i g⁻¹).trace)
    (hd : ∀ g, ε g = 1 → g ∈ closure {g | ∃ a, ∀ i, (r i g).trace = f i a})
    (e : n × n → G) (he : ∀ k, ε (e k) = 1) (hΔ : ∀ i, ((Det.of (r i)).gram e).det ≠ 0) :
    ∃ ρ : Det G n A, ρ.Faithful ∧ ∀ i, ρ.map (f i) = .of (r i) := by
  let _ := (RingHom.pi f).toAlgebra
  let R : G →* Matrix n n (∀ i, B i) := Matrix.piRingEquiv.symm.toMonoidHom.comp (MonoidHom.pi r)
  have hR (i) : (Det.of R).map (Pi.evalRingHom B i) = .of (r i) := Det.map_of _ _
  have ht (g i) : (R g).trace i = (r i g).trace := Finset.sum_apply _ _ _
  have hi : Function.Injective (algebraMap A (∀ i, B i)) := (injective_iff_map_eq_zero _).2 fun a h => hf a (congr_fun h)
  have reg {b : ∀ i, B i} (h : ∀ i, b i ≠ 0) : IsLeftRegular b := fun x y e =>
    funext fun i => mul_left_cancel₀ (h i) (congr_fun e i)
  obtain ⟨ρ, h⟩ := descend hc hi (fun k => reg fun i => Nat.cast_add_one_ne_zero k) R
    (fun g => funext fun i => by rw [ht, ht, hp]) (fun g hg => by
      obtain ⟨a, ha⟩ := (isClosed_exists f (y := fun i g => (r i g).trace)
        fun i => IsCont.sum _ fun k _ => hr i k k).closure_subset (hd g hg)
      exact ⟨a, funext fun i => (ht g i).trans (ha i)⟩) e he
    (reg fun i => by have := hΔ i; rwa [← hR, Det.det_gram_map] at this)
  exact ⟨ρ, ⟨_, _, _, R, hi, h⟩, fun i => by rw [← hR, ← h, Det.map_map]; rfl⟩

theorem _root_.ArtinSoluble.IsCont.charpolyRev_coeff {A R n : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype n]
    [DecidableEq n] {M : T → Matrix n n R} (h : ∀ i j, IsCont A fun t => M t i j) (k : ℕ) :
    IsCont A fun t => (M t).charpolyRev.coeff k := by
  have (t : T) : (M t).charpolyRev = (1 + (Polynomial.X : Polynomial R) • (-M t).map Polynomial.C).det := by
    rw [Matrix.map_neg _ (map_neg _), smul_neg, ← sub_eq_add_neg]; rfl
  simp only [this, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  exact .sum _ fun s _ => .det fun i j => (h i j).neg

end ArtinSoluble.R.Rigid
