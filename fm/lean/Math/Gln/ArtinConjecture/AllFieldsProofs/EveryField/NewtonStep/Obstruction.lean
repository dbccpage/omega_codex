import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.ErrorQuotients
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.ExactComponents
set_option maxSynthPendingDepth 3
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonStepAlgebra
open ArtinSoluble ArtinSoluble.L DiscreteCohomology ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing Filter Topology
open ArtinAllFieldsProofs.NewtonLifting (MIn MatrixCongruent IsObstructionModIdeal red)
open ArtinAllFields.Gal.Framed (IsLocallyConstantOfLevel Sm₂)
variable {n : ℕ} {R : Type} [CommRing R] [CA.IsCNL R] {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

omit [CA.IsCNL R] in
theorem red_eq_iff {I : Ideal R} {a b : Mat n R} : red I a = red I b ↔ MatrixCongruent I a b := reduce_eq_iff_matrixCongruent

omit [CA.IsCNL R] in
theorem inv_cong {J : Ideal R} {b d : Mat n R} (hb : IsUnit b.det) (h : MatrixCongruent J (b * d) 1) : MatrixCongruent J b⁻¹ d := by
  have := MIn.mul_left (mcong_iff.1 h) b⁻¹
  rw [mul_sub, mul_one, ← mul_assoc, Matrix.nonsing_inv_mul _ hb, one_mul] at this
  rw [mcong_iff, ← neg_sub]
  exact MIn.neg this

theorem exists_obstruction₂ {u : R} {𝔟 I₀ : Ideal R} (inj : ∀ b ∈ 𝔟, u * b ∈ I₀ → b ∈ I₀) {m : ℕ} (hm : 4 ≤ m) {S T : F.Lev}
    (h₀ : I₀ ≤ maximalIdeal R) (hT : IsStable F.G T.set) (deepT : ∀ w : ↥(T.primes \ S.primes), ArtinAllFields.Gal.Deep w.1) {x ρ : F.G → Mat n R}
    (hx : IsEntrywiseAdicContinuous x) (res : ∀ g, MatrixCongruent (maximalIdeal R) (x g) 1) (inv : ∀ a, ∀ g ∈ inertiaOff F.G T.set, MatrixCongruent I₀ (x (a * g)) (x a))
    (mul : ∀ g h, MatrixCongruent (Ideal.span {u ^ m} * 𝔟 ⊔ I₀) (x (g * h)) (x g * x h))
    (hρ : ∀ g, MatrixCongruent (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) (x g) (ρ g)) {δ : F.G → R} (hδ : ∀ g h, δ (g * h) = δ g * δ h)
    (hdet : ∀ g, (x g).det = δ g) {c : S.primes → F.G → Mat n R}
    (cmul : ∀ (v : S.primes) (a b : F.G), ↑a ∈ v.1.place.D → ↑b ∈ v.1.place.D → c v (a * b) = c v a * c v b)
    (csm : ∀ (v : S.primes) (k : ℕ), SmoothOn v.1.place.D fun g => rd (maximalIdeal R ^ k) (c v g))
    (cdet : ∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → (c v g).det - δ g ∈ I₀)
    (cx : ∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → MatrixCongruent (Ideal.span {u ^ m} * 𝔟 ⊔ I₀) (x g) (c v g))
    {η : ↥(T.primes \ S.primes) → Fin (n + 1) → R}
    (chart : ∀ w, MatrixCongruent (Ideal.span {u ^ m} * 𝔟 ⊔ I₀) (x (tau w.1)) (1 + ∑ i, η w i • (x (frob w.1) - 1) ^ i.1)) :
    ∃ f U e, IsObstructionModIdeal S T 𝔟 (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) ρ f U e ∧
      (∀ g h, MIn I₀ (x g * x h - x (g * h) - u ^ m • f g h)) ∧
      (∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → MIn I₀ (x g - c v g - u ^ m • U v g)) ∧
      ∀ w, MIn I₀ (x (tau w.1) - (1 + ∑ i, η w i • (x (frob w.1) - 1) ^ i.1) - u ^ m • e w) := by
  set J := Ideal.span {u ^ 4} * 𝔟 ⊔ I₀ with hJ
  choose f hf ef using fun g h => exists_quot (a := x g * x h - x (g * h))
    (fun i j => by simpa using Ideal.neg_mem_iff _ |>.2 (mul g h i j))
  have exU : ∀ (v : S.primes) (g : F.G), ∃ U, MIn 𝔟 U ∧ (↑g ∈ v.1.place.D → MIn I₀ (x g - c v g - u ^ m • U)) := fun v g => by
    by_cases hg : (g : 𝔾 p) ∈ v.1.place.D
    · obtain ⟨U, a, b⟩ := exists_quot (a := x g - c v g) (cx v g hg)
      exact ⟨U, a, fun _ => b⟩
    · exact ⟨0, fun i j => by simp, fun h => (hg h).elim⟩
  choose U hU eU using exU
  choose e he ee using fun w => exists_quot (a := x (tau w.1) - (1 + ∑ i, η w i • (x (frob w.1) - 1) ^ i.1)) (mcong_iff.1 (chart w))
  obtain ⟨d, hd⟩ := exists_div (u := u) (𝔟 := 𝔟) (I₀ := I₀) inj m 4
  have key : ∀ (N : ℕ) {a a' b b' : Mat n R}, MIn 𝔟 b → MIn 𝔟 b' → MIn I₀ (a - u ^ m • b) → MIn I₀ (a' - u ^ m • b') →
      rd (I₀ ⊔ maximalIdeal R ^ (N + d)) a = rd (I₀ ⊔ maximalIdeal R ^ (N + d)) a' →
      red (J ⊔ Ring.jacobson R ^ N) b = red (J ⊔ Ring.jacobson R ^ N) b' := fun N a a' b b' hb hb' h h' E => by
    rw [red_eq_iff, jac]
    refine fun i j => hd N _ (sub_mem (hb i j) (hb' i j)) ?_
    have le : I₀ ⊔ maximalIdeal R ^ (N + d) ≤ Ideal.span {u ^ (m + 4)} * 𝔟 ⊔ I₀ ⊔ maximalIdeal R ^ (N + d) :=
      sup_le_sup_right le_sup_right _
    refine le ?_
    rw [show u ^ m * (b i j - b' i j) = (a i j - a' i j) - (a i j - u ^ m * b i j) + (a' i j - u ^ m * b' i j) by ring]
    exact add_mem (sub_mem (reduce_eq_iff_matrixCongruent.1 E i j) (Ideal.mem_sup_left (h i j))) (Ideal.mem_sup_left (h' i j))
  have cI : ∀ {b : Mat n R}, MIn 𝔟 b → MIn I₀ (u ^ m • b) → MIn J b := fun hb h => MIn.mono (cancel_mat inj m hb h) le_sup_right
  have le4 : Ideal.span {u ^ m} * 𝔟 ⊔ I₀ ≤ J := sup_le_sup_right
    (Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow u hm))) _
  have x1 : MatrixCongruent J (x 1) 1 := MIn.mono (one_of_idem (res 1) (by have := mul 1 1; rwa [mul_one] at this)) le4
  have ρinv : ∀ g : F.G, rd J (x g) * rd J (ρ g⁻¹) = 1 := fun g => by
    rw [← reduce_eq_iff_matrixCongruent.2 (hρ g⁻¹), ← map_mul, ← reduce_eq_iff_matrixCongruent.2 (MIn.mono (mul g g⁻¹) le4), mul_inv_cancel, reduce_eq_iff_matrixCongruent.2 x1, map_one]
  refine ⟨f, U, e, ⟨fun N => ?_, fun v N => ?_, hf, hU, he, fun g h l => ?_, fun v g hg h hh => ?_, fun w => ?_, fun g h => ?_,
    fun v g hg => ?_⟩, ef, eU, ee⟩
  · have s := sm_reduction_of_continuous hx inv (N + d)
    refine sm₂_of ((s.fst.comp₂ s.snd fun a b => (a, b)).comp₂ (s.mul hT) fun a b => (a, b)) fun a b a' b' E => ?_
    simp only [Prod.mk.injEq] at E
    refine key N (hf a b) (hf a' b') (ef a b) (ef a' b') ?_
    rw [map_sub, map_sub, map_mul, map_mul, E.1.1, E.1.2, E.2]
  · have s := (sm_reduction_of_continuous hx inv (N + d)).smoothOn v.1.place.D
    refine ((s.comp₂ (csm v (N + d)) fun a b => (a, b))).imp fun _ h a g ha hg hV => ?_
    have E := h a g ha hg hV
    simp only [Prod.mk.injEq] at E
    refine key N (hU v _) (hU v _) (eU v _ (v.1.place.D.mul_mem ha hg)) (eU v _ ha) ?_
    rw [map_sub, map_sub, E.1, reduce_eq_iff_matrixCongruent.2 (MIn.mono (reduce_eq_iff_matrixCongruent.1 E.2) le_sup_right)]
  · have h0 : MIn I₀ (u ^ m • (f (g * h) l + f g h * x l - (x g * f h l + f g (h * l)))) := by
      rw [show u ^ m • (f (g * h) l + f g h * x l - (x g * f h l + f g (h * l))) =
        -(x (g * h) * x l - x (g * h * l) - u ^ m • f (g * h) l) - (x g * x h - x (g * h) - u ^ m • f g h) * x l +
        (x g * (x h * x l - x (h * l) - u ^ m • f h l) + (x g * x (h * l) - x (g * (h * l)) - u ^ m • f g (h * l))) by
          rw [mul_assoc g h l]
          simp only [sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc (x g)]; abel]
      exact MIn.add (MIn.sub (MIn.neg (ef _ _)) (MIn.mul_right (ef _ _) _)) (MIn.add (MIn.mul_left (ef _ _) _) (ef _ _))
    have h1 := reduce_eq_zero_iff_entries_mem.2 (cI (MIn.sub (MIn.add (hf _ _) (MIn.mul_right (hf _ _) _)) (MIn.add (MIn.mul_left (hf _ _) _) (hf _ _))) h0)
    refine reduce_eq_iff_matrixCongruent.1 ?_
    simp only [map_add, map_sub, map_mul, ← reduce_eq_iff_matrixCongruent.2 (hρ _)] at h1 ⊢
    exact sub_eq_zero.1 h1
  · have hD : ((g * h : F.G) : 𝔾 p) ∈ v.1.place.D := v.1.place.D.mul_mem hg hh
    have h0 : MIn I₀ (u ^ m • (x g * U v h - U v (g * h) + U v g * x h - f g h - u ^ m • (U v g * U v h))) := by
      rw [show u ^ m • (x g * U v h - U v (g * h) + U v g * x h - f g h - u ^ m • (U v g * U v h)) =
        -(x g * (x h - c v h - u ^ m • U v h)) + (x (g * h) - c v (g * h) - u ^ m • U v (g * h))
          - (x g - c v g - u ^ m • U v g) * x h + (x g * x h - x (g * h) - u ^ m • f g h)
          + (x g - c v g) * (x h - c v h - u ^ m • U v h) + (x g - c v g - u ^ m • U v g) * (u ^ m • U v h) by
          rw [cmul v g h hg hh]
          simp only [sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]; abel]
      exact MIn.add (MIn.add (MIn.add (MIn.sub (MIn.add (MIn.neg (MIn.mul_left (eU v h hh) _)) (eU v _ hD))
        (MIn.mul_right (eU v g hg) _)) (ef g h)) (MIn.mul_left (eU v h hh) _)) (MIn.mul_right (eU v g hg) _)
    have hin : MIn 𝔟 (x g * U v h - U v (g * h) + U v g * x h - f g h - u ^ m • (U v g * U v h)) :=
      MIn.sub (MIn.sub (MIn.add (MIn.sub (MIn.mul_left (hU _ _) _) (hU _ _)) (MIn.mul_right (hU _ _) _)) (hf _ _)) (MIn.smul (MIn.mul_left (hU _ _) _) _)
    have h1 := reduce_eq_zero_iff_entries_mem.2 (cI hin h0)
    have sq : rd J (u ^ m • (U v g * U v h)) = 0 := reduce_eq_zero_iff_entries_mem.2 (MIn.mono (MIn.smul_span (MIn.mul_left (hU _ _) _)) (le_sup_left.trans le4))
    refine reduce_eq_iff_matrixCongruent.1 ?_
    simp only [map_add, map_sub, map_mul, ← reduce_eq_iff_matrixCongruent.2 (hρ _), sq, sub_zero] at h1 ⊢
    exact (sub_eq_zero.1 h1).symm
  · set P : Mat n R := 1 + ∑ i, η w i • (x (frob w.1) - 1) ^ i.1 with hP
    have cP : P * x (frob w.1) = x (frob w.1) * P := by
      have h : Commute (x (frob w.1) - 1) (x (frob w.1)) := (Commute.refl _).sub_left (Commute.one_left _)
      exact ((Commute.one_left _).add_left (Commute.sum_left _ _ _ fun i _ => (h.pow_left _).smul_left _)).eq
    have h0 : MIn I₀ (u ^ m • (f (tau w.1) (frob w.1) - f (frob w.1) (tau w.1) - (e w * x (frob w.1) - x (frob w.1) * e w))) := by
      rw [show u ^ m • (f (tau w.1) (frob w.1) - f (frob w.1) (tau w.1) - (e w * x (frob w.1) - x (frob w.1) * e w)) =
        -(x (tau w.1) * x (frob w.1) - x (tau w.1 * frob w.1) - u ^ m • f (tau w.1) (frob w.1)) +
        (x (frob w.1) * x (tau w.1) - x (frob w.1 * tau w.1) - u ^ m • f (frob w.1) (tau w.1)) +
        (x (tau w.1) - P - u ^ m • e w) * x (frob w.1) - x (frob w.1) * (x (tau w.1) - P - u ^ m • e w) by
          simp only [Framed.tau_comm (deepT w), sub_mul, mul_sub, cP, smul_sub, smul_mul_assoc, mul_smul_comm]; abel]
      exact MIn.sub (MIn.add (MIn.add (MIn.neg (ef _ _)) (ef _ _)) (MIn.mul_right (ee w) _)) (MIn.mul_left (ee w) _)
    have h1 := reduce_eq_zero_iff_entries_mem.2 (cI (MIn.sub (MIn.sub (hf _ _) (hf _ _)) (MIn.sub (MIn.mul_right (he w) _) (MIn.mul_left (he w) _))) h0)
    refine reduce_eq_iff_matrixCongruent.1 ?_
    simp only [map_sub, map_mul, ← reduce_eq_iff_matrixCongruent.2 (hρ _)] at h1 ⊢
    exact sub_eq_zero.1 h1
  · have hu := isUnit_det (res (g * h))
    have ic : MatrixCongruent J (x (g * h))⁻¹ (ρ (g * h)⁻¹) := inv_cong hu (reduce_eq_iff_matrixCongruent.1 (by rw [map_mul, map_one, ρinv]))
    have t := trace_mem inj m (hf g h) hu (ef g h) (by rw [Matrix.det_mul, hdet, hdet, hdet, hδ, sub_self]; exact I₀.zero_mem)
    have := MCong.trace (reduce_eq_iff_matrixCongruent.1 (show rd J (f g h * (x (g * h))⁻¹) = rd J (f g h * ρ (g * h)⁻¹) by rw [map_mul, map_mul, reduce_eq_iff_matrixCongruent.2 ic]))
    simpa using sub_mem (le4 t) this
  · replace hg : (g : 𝔾 p) ∈ v.1.place.D := hg
    have hu : IsUnit (c v g).det := by
      rw [show (c v g).det = (c v g).det - δ g + δ g by ring, ← hdet g]
      refine (residue_ne_zero_iff_isUnit _).1 ?_
      rw [map_add, show residue R ((c v g).det - (x g).det) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.2 (h₀ (by rw [hdet]; exact cdet v g hg)), zero_add]
      exact (residue_ne_zero_iff_isUnit _).2 (isUnit_det (res g))
    have ic : MatrixCongruent J (c v g)⁻¹ (ρ g⁻¹) := inv_cong hu (reduce_eq_iff_matrixCongruent.1 (by
      rw [map_mul, map_one, ← reduce_eq_iff_matrixCongruent.2 (MIn.mono (cx v g hg) le4), ρinv]))
    have t := trace_mem inj m (hU v g) hu (eU v g hg) (by simpa [hdet] using I₀.neg_mem (cdet v g hg))
    have := MCong.trace (reduce_eq_iff_matrixCongruent.1 (show rd J (U v g * (c v g)⁻¹) = rd J (U v g * ρ g⁻¹) by rw [map_mul, map_mul, reduce_eq_iff_matrixCongruent.2 ic]))
    simpa using sub_mem (le4 t) this

end ArtinAllFieldsProofs.NewtonStepAlgebra
