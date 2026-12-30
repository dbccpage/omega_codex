import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Artin.CharacterTwistNorm
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.DistinguishedPolynomials.Root
noncomputable section
namespace ArtinAllFields.EisensteinLadder.WeierstrassPowerSums
open ArtinSoluble IsLocalRing Polynomial
variable {p : ℕ} [Fact p.Prime] {O R B Γ Δ Γ' Δ' ι : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing B] {W W' : R[X]} {j : ℕ}

theorem psum_map [Nontrivial B] (g : R →+* B) (h : W.Monic) : psum j (W.map g) = g (psum j W) := by
  simp only [psum, reverse, h.natDegree_map, reflect_map]
  generalize reflect _ W = a
  induction j using Nat.strong_induction_on with | _ j ih
  cases j with
  | zero => simp [newton]
  | succ k => rw [newton, newton]; simp [fun i : Fin k => ih (i + 1) (by omega)]

theorem psum_mul (h : W.Monic) (h' : W'.Monic) : psum j (W * W') = psum j W + psum j W' := by
  obtain _ | j := j
  · simp [psum, newton, h.natDegree_mul h']
  let N (W : R[X]) : PowerSeries R := .mk fun k => psum (k + 1) W
  have key {W : R[X]} (h : W.Monic) : N W * W.reverse = -(derivative W.reverse : R[X]) := by
    ext k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range]
    simp only [N, PowerSeries.coeff_mk, coeff_coe, Nat.sub_self, coeff_zero_reverse, h.leadingCoeff, map_neg, coeff_derivative, psum]
    rw [newton]; simp only [mul_comm (W.reverse.coeff _)]; ring
  have e := key (h.mul h')
  rw [reverse, h.natDegree_mul h', reflect_mul _ _ le_rfl le_rfl, ← reverse, ← reverse, derivative_mul] at e
  push_cast at e
  have u : IsUnit (W.reverse * W'.reverse : PowerSeries R) := PowerSeries.isUnit_iff_constantCoeff.2 (by simp [h.leadingCoeff, h'.leadingCoeff])
  have : N (W * W') = N W + N W' := u.mul_right_cancel (by linear_combination e - key h * W'.reverse - key h' * W.reverse)
  simpa [N] using congrArg (PowerSeries.coeff j) this

theorem psum_prod {W : ι → R[X]} (h : ∀ i, (W i).Monic) (s : Finset ι) : psum j (∏ i ∈ s, W i) = ∑ i ∈ s, psum j (W i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using psum_mul (R := R) (j := j) monic_one monic_one
  | cons i s _ ih => rw [Finset.prod_cons, Finset.sum_cons, psum_mul (h i) (monic_prod_of_monic _ _ fun i _ => h i), ih]

theorem dvd_of_roots [IsArtinianRing R] (h : W.Monic)
    (H : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B] (g : R →+* B) u, W.eval₂ g u = 0 → W'.eval₂ g u = 0) : W ∣ W' := by
  have := h.finite_adjoinRoot
  have := IsArtinianRing.of_finite R (AdjoinRoot W)
  refine AdjoinRoot.mk_eq_zero.1 (eq_zero_of_localization _ fun J _ => ?_)
  rw [← AdjoinRoot.aeval_eq, aeval_def, hom_eval₂]
  exact H _ _ _ (by rw [← hom_eval₂, ← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero])

theorem eq_of_roots [IsArtinianRing R] [Nontrivial R] {a b : R}
    (H : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B] (g : R →+* B) (z : B), ∑ i ∈ .range p, z ^ i = 0 → g a = g b) : a = b :=
  by_contra fun ne => (cyclotomic.monic p R).not_dvd_of_degree_lt (C_ne_zero.2 (sub_ne_zero.2 ne))
    (degree_C_le.trans_lt (degree_cyclotomic_pos p R (NeZero.pos p))) (dvd_of_roots (cyclotomic.monic p R) fun B _ _ _ g z h => by
      simp [H B g z (by simpa [cyclotomic_prime, eval₂_finsetSum] using h)])

theorem sum_root {z : R} (h : ∑ i ∈ .range p, z ^ i = 0) (a : ZMod p) : ∑ i ∈ .range p, (z ^ a.val) ^ i = if a = 0 then (p : R) else 0 := by
  split_ifs with e
  · simp [e]
  have s (f : ℕ → R) : ∑ b : ZMod p, f b.val = ∑ i ∈ .range p, f i := Finset.sum_nbij ZMod.val (fun b _ => Finset.mem_range.2 b.val_lt)
    (ZMod.val_injective p).injOn (fun i m => ⟨i, by simp, ZMod.val_cast_of_lt (by simpa using m)⟩) fun _ _ => rfl
  rw [← h, ← s, ← s]
  exact Fintype.sum_bijective (a * ·) (mulLeft_bijective₀ a e) _ _ fun b => by rw [ZMod.val_mul, ← pow_eq_pow_mod _ (BaseChange₃.CharacterTwistNorm.pow_eq_one h), pow_mul]

scoped instance (priority := low) isLocalHom_of_isArtinianRing [IsLocalRing R] [IsArtinianRing R] [Nontrivial B] (g : R →+* B) : IsLocalHom g :=
  ⟨fun _ u => by_contra fun m => u.not_isNilpotent ((Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.2 m).map g)⟩

variable [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]
  [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommGroup Δ'] [TopologicalSpace Δ'] [IsFiniteZpModule p Δ']

theorem exists_pt {W : (Iwasawa O Γ)[X]} (h : W.Monic) {d : ℕ} (e : W.map (residue _) = (X - 1) ^ d) (y : Pt O Γ R) {u} (hu : W.eval₂ y u = 0) :
    ∃ z : Pt O (Γ × Multiplicative ℤ_[p]) R, z.fst = y ∧ (z.snd.chr (.ofAdd 1) : R) = u := by
  obtain ⟨z, a, b⟩ := ArtinAllFieldsProofs.DistinguishedPolynomialComparison.exists_root (p := p) (Pt.univ O Γ) (maximalIdeal _) (PComplete.mem_maximalIdeal p _) W h (fun i => by
    have : W.natDegree = d := by rw [← h.natDegree_map (residue _), e, natDegree_pow, ← C_1, natDegree_X_sub_C, mul_one]
    refine (residue_eq_zero_iff _).1 ?_
    rw [← coeff_map, Polynomial.map_sub, e, this]; simp) W h fun i => by simp [Pt.univ]
  exact ⟨z.map (AdjoinRoot.lift y u hu), RingHom.ext fun μ => (congrArg (AdjoinRoot.lift y u hu) (RingHom.congr_fun a μ)).trans (AdjoinRoot.lift_of hu),
    (congrArg (AdjoinRoot.lift y u hu) b).trans (AdjoinRoot.lift_root hu)⟩

theorem fst_pull (y : Pt O (Γ × Δ) R) (τ : Γ' →ₜ* Γ) (φ : Δ' →ₜ* Δ) : (y.pull (τ.prodMap φ)).fst = y.fst.pull τ := by
  simp only [Pt.pull_pull]; exact congrArg _ (ContinuousMonoidHom.ext fun _ => Prod.ext rfl (map_one φ))

theorem fst_twist (y : Pt O (Γ × Δ) R) (η : Δ →* Rˣ) : (y.twist (η.comp (.snd _ _))).fst = y.fst := by
  by_cases h : Pt.Small p (η.comp (.snd Γ Δ))
  · rw [Pt.fst, y.twist_pull _ h]; convert y.fst.twist_one; exact MonoidHom.ext fun _ => map_one η
  · rw [y.twist_of_not_small h]

variable [IsLocalRing R] {c : Δ →ₜ* Multiplicative ℤ_[p]} {y : Pt O (Γ × Δ) R} {Φ Φ' : ∀ (B : Type) [CommRing B], (R →+* B) → Pt O (Γ × Δ) B → B}

variable (c y Φ) in
structure Cut (W : R[X]) : Prop where
  monic : W.Monic
  dist : ∃ (W₀ : (Iwasawa O (Γ × Δ))[X]) (d : ℕ), W₀.Monic ∧ W₀.map (residue _) = (X - 1) ^ d ∧ W.map (residue R) = W₀.map ((residue R).comp y)
  val : ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B] (g : R →+* B) (z : Pt O ((Γ × Δ) × Multiplicative ℤ_[p]) B),
    z.fst = y.map g → Associated (Φ B g (z.along c)) (W.eval₂ g (z.snd.chr (.ofAdd 1) : B))

namespace Cut

theorem mul (h : Cut c y Φ W) (h' : Cut c y Φ' W') : Cut c y (fun B _ g v => Φ B g v * Φ' B g v) (W * W') := by
  obtain ⟨A, d, m, a, b⟩ := h.dist
  obtain ⟨A', d', m', a', b'⟩ := h'.dist
  exact ⟨h.monic.mul h'.monic, ⟨_, d + d', m.mul m', by simp [a, a', pow_add], by simp [b, b']⟩,
    fun g z e => by rw [eval₂_mul]; exact (h.val g z e).mul_mul (h'.val g z e)⟩

theorem prod {Φ : ι → ∀ (B : Type) [CommRing B], (R →+* B) → Pt O (Γ × Δ) B → B} {W : ι → R[X]} (h : ∀ i, Cut c y (Φ i) (W i)) (s : Finset ι) :
    Cut c y (fun B _ g v => ∏ i ∈ s, Φ i B g v) (∏ i ∈ s, W i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨monic_one, ⟨1, 0, by simp⟩, fun _ _ _ => .of_eq (by simp)⟩
  | cons i s _ ih => simpa only [Finset.prod_cons] using (h i).mul ih

theorem pull {τ : Γ' →ₜ* Γ} {φ : Δ' →ₜ* Δ} {Φ} (h : Cut (c.comp φ) (y.pull (τ.prodMap φ)) Φ W) :
    Cut c y (fun B _ g v => Φ B g (v.pull (τ.prodMap φ))) W := by
  obtain ⟨A, d, m, a, b⟩ := h.dist
  let k := (Iwasawa.push O (τ.prodMap φ)).toRingHom
  have : IsLocalHom k := ⟨fun a u => (IsLocalHom.of_surjective (Iwasawa.aug O (Γ' × Δ')).toRingHom
    fun a => ⟨_, (Iwasawa.aug O _).commutes a⟩).1 a (by simpa [k] using u.map (Iwasawa.aug O _))⟩
  refine ⟨h.monic, ⟨_, d, m.map k, ?_, by rw [b, map_map]; rfl⟩, fun g z e => ?_⟩
  · rw [map_map, ← ResidueField.map_comp_residue, ← map_map, a]; simp
  · convert h.val g (z.pull ((τ.prodMap φ).prodMap (.id _))) (by rw [fst_pull, e]; rfl) using 2
    · simp only [Pt.along, Pt.pull_pull]; rfl
    · simp only [Pt.chr_pull]; exact congrArg (fun a => (z.chr (a, _)).1) (map_one (τ.prodMap φ)).symm

variable [IsArtinianRing R]

theorem twist {η : Γ × Δ →* Rˣ} (hp : (p : R) ∈ maximalIdeal R) (s : ∀ a, (η a : R) - 1 ∈ maximalIdeal R) (h : Cut c (y.twist η) Φ W) :
    Cut c y (fun B _ g v => Φ B g (v.twist ((Units.map g.toMonoidHom).comp η))) W := by
  refine ⟨h.monic, ?_, fun {B} _ _ _ g z e => ?_⟩
  · rw [← show (residue R).comp (y.twist η) = (residue R).comp y from RingHom.ext fun μ => Ideal.Quotient.eq.2 (y.twist_sub_mem s μ)]
    exact h.dist
  have s₁ : Pt.Small p ((Units.map g.toMonoidHom).comp η) :=
    ⟨maximalIdeal B, inferInstance, map_natCast g p ▸ map_nonunit g _ hp, fun a => by have := map_nonunit g _ (s a); rwa [map_sub, map_one] at this⟩
  have s₂ : Pt.Small p (((Units.map g.toMonoidHom).comp η).comp (.fst _ (Multiplicative ℤ_[p]))) := s₁.comp Prod.fst
  convert h.val g (z.twist (((Units.map g.toMonoidHom).comp η).comp (.fst _ _)))
    (by rw [y.twist_map g ⟨_, inferInstance, hp, s⟩ s₁, ← e, Pt.fst, z.twist_pull _ s₂]; rfl) using 2
  · exact (z.twist_pull ((ContinuousMonoidHom.id _).prod (c.comp (.snd _ _))) s₂).symm
  · rw [Pt.chr_pull, Pt.chr_pull, z.chr_twist s₂]; simp

theorem eq (h : Cut c y Φ W) (h' : Cut c y Φ' W') (ht : tors O _ ≤ RingHom.ker y.snd)
    (H : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B] g (v : Pt O (Γ × Δ) B), v.fst = y.fst.map g →
      tors O _ ≤ RingHom.ker v.snd → Associated (Φ B g v) (Φ' B g v)) : W = W' := by
  suffices ∀ {Ψ V}, Cut c y Ψ V → ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B] (g : R →+* B) u, V.eval₂ g u = 0 →
      Associated (W.eval₂ g u) (W'.eval₂ g u) by
    obtain ⟨a, e⟩ := dvd_of_roots h.monic fun B _ _ _ g u z => (this h B g u z).eq_zero_iff.1 z
    refine eq_of_monic_of_dvd_of_natDegree_le h'.monic h.monic (dvd_of_roots h'.monic fun B _ _ _ g u z => (this h' B g u z).eq_zero_iff.2 z) ?_
    rw [e, h.monic.natDegree_mul (h.monic.of_mul_monic_left (e ▸ h'.monic))]; omega
  intro Ψ V hV B _ _ _ g u z
  obtain ⟨A, d, m, a, b⟩ := hV.dist
  have : residue B (V.eval₂ g u) = residue B (A.eval₂ (y.map g) u) := by
    have := congrArg (eval₂ (ResidueField.map g) (residue B u)) b
    rw [eval₂_map, eval₂_map] at this
    rw [hom_eval₂, hom_eval₂]; exact this
  rw [z, map_zero, eq_comm, residue_eq_zero_iff] at this
  clear z
  obtain ⟨k, hk⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 this
  obtain ⟨z, e, rfl⟩ := exists_pt (p := p) (m.pow k) (d := d * k) (by rw [Polynomial.map_pow, a, pow_mul]) (y.map g) (u := u) (by rwa [eval₂_pow])
  refine (h.val g z e).symm.trans (.trans (H B g _ ?_ ((Pt.augIdeal_le_ker _).2 fun t m => ?_)) (h'.val g z e))
  · rw [← Pt.map_pull, ← e]; simp only [Pt.along, Pt.pull_pull]
    exact congrArg _ (ContinuousMonoidHom.ext fun _ => Prod.ext rfl (map_one c))
  · have c1 : c t = 1 := (c.toMonoidHom.isOfFinOrder m).eq_one'
    have : z.fst.snd.chr t = 1 := Units.ext (by rw [e, Pt.snd, Pt.map_pull, Pt.coe_chr_map, (Pt.augIdeal_le_ker _).1 ht t m]; exact map_one g)
    simpa [Pt.along, c1] using this

end Cut
end ArtinAllFields.EisensteinLadder.WeierstrassPowerSums
