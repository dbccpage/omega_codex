import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPreparation.Polynomial
noncomputable section
namespace ArtinAllFields.EisensteinLadder.WeierstrassPreparation₂
open ArtinSoluble Iwasawa IsLocalRing AdicCompletionLimits Polynomial
variable {R R' : Type} [CommRing R] [CommRing R'] {P Q : R[X]}

lemma psum_succ (P : R[X]) (k : ℕ) :
    psum (k + 1) P = -(k + 1 : R) * P.reverse.coeff (k + 1) - ∑ i : Fin k, P.reverse.coeff (k - i) * psum (i + 1) P := by rw [psum, newton]; rfl

lemma psum_hom (g : R →+* R') (a : R') {Q : R'[X]} (d : Q.natDegree = P.natDegree) (h : ∀ i, Q.reverse.coeff i = a ^ i * g (P.reverse.coeff i)) (j) :
    psum j Q = a ^ j * g (psum j P) := by
  induction j using Nat.strong_induction_on with | _ j ih
  rcases j with _ | k
  · simp [psum, newton, d]
  rw [psum_succ, psum_succ, map_sub, mul_sub, map_sum, Finset.mul_sum]
  refine congrArg₂ _ (by simp [h]; ring) (Finset.sum_congr rfl fun i _ => ?_)
  rw [h, ih _ (by omega), map_mul, show k + 1 = k - i + (i + 1) by omega]; ring

lemma psum_map (m : P.Monic) (g : R →+* R') (j) : psum j (P.map g) = g (psum j P) := by
  nontriviality R'
  simpa using psum_hom g 1 (m.natDegree_map g) (by simp [coeff_reverse, m.natDegree_map]) j

lemma psum_scale (a : R) (j) : psum j (P.scaleRoots a) = a ^ j * psum j P := psum_hom (.id R) a (natDegree_scaleRoots ..) (fun i => by
  rcases le_or_gt i P.natDegree with l | l
  · simp [coeff_reverse, l, Nat.sub_sub_self, mul_comm]
  · simp [coeff_reverse, revAt_eq_self_of_lt l, coeff_eq_zero_of_natDegree_lt l]) j

lemma eq_of_psum [IsAddTorsionFree R] (a : P.Monic) (b : Q.Monic) (d : P.natDegree = Q.natDegree) (h : ∀ j, psum j P = psum j Q) : P = Q := by
  have this (j) : P.reverse.coeff j = Q.reverse.coeff j := by
    induction j using Nat.strong_induction_on with | _ j ih
    rcases j with _ | k
    · simp [a, b]
    have e := h (k + 1)
    have ih (i) := ih (k - i) (by omega)
    rw [psum_succ, psum_succ] at e
    simp only [h, ih] at e
    exact (nsmul_right_inj k.succ_ne_zero).1 (by rw [nsmul_eq_mul, nsmul_eq_mul]; push_cast; linear_combination -e)
  ext i; simpa [coeff_reverse, d] using this (revAt Q.natDegree i)

variable {p : ℕ} [Fact p.Prime] {O G H : Type} [CommRing O] [IsCoef p O] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]

lemma integral_push (c : G →ₜ* H) (μ : Iwasawa R G) (φ : LocallyConstant H ℤ) : integral (push R c μ) φ = integral μ (φ.comap ⟨c, c.continuous⟩) := by
  obtain ⟨V, a⟩ := Integral.exists_inv φ
  obtain ⟨U, b⟩ := Integral.exists_inv (φ.comap ⟨c, c.continuous⟩)
  obtain ⟨U', h⟩ := exists_level c V
  replace b := b.mono (inf_le_left (b := U'))
  rw [integral_eq a, integral_eq b, proj_push c (U ⊓ U') V fun g m => h g m.2]
  induction proj (U ⊓ U') μ using Level.induction with
  | single g r => rw [levelMap_single, Integral.lev_single a, Integral.lev_single b]; rfl
  | add x y a b => simp only [map_add, a, b]

lemma integral_fibre {c : G →ₜ* Multiplicative ℤ_[p]} {μ : Iwasawa R G} {j : ℕ}
    (h : of R (1, .ofAdd 1) ^ j * push R (.prod (.id G) c) μ = push R (.inl _ _) μ) {φ : LocallyConstant G ℤ}
    (z : ∀ g, (p : ℤ_[p]) ∣ (c g).toAdd + j → φ g = 0) : integral μ φ = 0 := by
  have cl : IsClopen {a : G × Multiplicative ℤ_[p] | (p : ℤ_[p]) ^ 1 ∣ a.2.toAdd} := (IsFiniteZpModule.isClopen_dvd 1).preimage (continuous_toAdd.comp continuous_snd)
  have := congrArg (Kernel.int R ((φ.comap .fst).indicator cl)) h
  rw [← map_pow, Kernel.int_of_mul, Kernel.int_apply, Kernel.int_apply, integral_push, integral_push] at this
  refine (congrArg _ ?_).trans (this.symm.trans ((congrArg _ ?_).trans (map_zero _))) <;> ext g
  · simp
  · simpa [Integral.shift, add_comm] using z g

lemma fin_fst (x : Pt O G R) (U : OpenSubgroup H) : (x.fin U).fst = x.map (algebraMap R _) := by
  rw [Pt.fin, Pt.fst, Pt.map_pull, ← Pt.fst, Pt.germ_fst, Pt.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]

theorem eq_zero_of_fin [IsLocalRing R] {I : Ideal (Iwasawa O G)} {x : Pt O G R} (c : IsAdicComplete (I.map x : Ideal R) R) {f} (nat : IsNat (Δ := H) I x.centre.primeCompl f)
    (h : ∀ U : OpenSubgroup H, CommGroup.torsion H ≤ U.toSubgroup → f _ (x.fin U) = 0) {g : R →+* R'} {y : Pt O (G × H) R'} (e : y.fst = x.map g)
    (c' : IsAdicComplete (I.map y.fst) R') (t : tors O _ ≤ RingHom.ker y.snd) : f R' y = 0 := by
  have ox : Ov I x.centre.primeCompl x := ⟨c, fun _ => not_not.1⟩
  have oy : Ov I x.centre.primeCompl y.fst := ⟨c', fun a m => e ▸ (ox.2 a m).map g⟩
  obtain ⟨B, _, u, hu⟩ : ∃ (B : Type) (_ : CommRing B) (u : Pt O G B), IsLocalisedAdicCompletion I x.centre.primeCompl u := exists_isLocalisedAdicCompletion _ _
  obtain ⟨_, -⟩ := hu.isLocalRing (Ideal.map_le_iff_le_comap.1 (ox.le_jacobson.trans (jacobson_eq_maximalIdeal _ bot_ne_top).le))
  generalize x.centre.primeCompl = M at *
  obtain ⟨k, hk : x = u.map k⟩ := hu.lift ox
  obtain ⟨_, q, s, qs, tor⟩ := IsFiniteZpModule.exists_torus H
  let π := ContinuousMonoidHom.prodMap (.id G) (s.comp q)
  have op {A : Type} [CommRing A] {y : Pt O (G × H) A} (o : Ov I M y.fst) : Ov I M (y.pull π).fst := by
    rwa [Pt.fst, Pt.pull_pull, show π.comp (.inl G H) = .inl G H from ContinuousMonoidHom.ext fun _ => Prod.ext rfl (map_one (s.comp q))]
  have og {A : Type} [CommRing A] {x : Pt O G A} (o : Ov I M x) : Ov I M (x.germ H).fst := by rw [Pt.germ_fst]; exact o.iwasawa H
  have nat' : IsNat I M fun A _ y => f A (y.pull π) := fun _ _ _ _ y g a b => nat (y.pull π) g (op a) (op b)
  have mc {A : Type} [CommRing A] {k : B →+* A} (o : Ov I M (u.map k)) : f _ (((u.map k).germ H).pull π) = mapCoeff H k (f _ ((u.germ H).pull π)) := by
    have := og o
    rw [Pt.germ_map] at this ⊢
    exact nat' _ _ (og hu.toOv) this
  have z : f _ ((x.germ H).pull π) = 0 := by
    have := op (og ox)
    rw [← Pt.germ_push] at this ⊢
    refine (nat _ _ (og ox) this).trans ((push_eq_zero_iff _ _).2 fun U l => ?_)
    exact (nat _ (proj U).toRingHom (og ox) (by rw [← Pt.fin, fin_fst]; exact ov_map_of_free_finite ox _)).symm.trans (h U fun a m => l (by simp [(tor a).1 m]))
  rw [hk, mc (hk ▸ ox)] at z
  have := nat'.mem_of_germ hu (J := RingHom.ker k) (fun C _ _ _ q _ l => (mc (hu.toOv.art q)).trans (ext_coeff fun U a => by
    rw [coeff_proj_mapCoeff]; exact l (by rw [RingHom.mem_ker, ← coeff_proj_mapCoeff, z]; rfl))) oy (g := g.comp k) (by rw [e, hk]; rfl)
  rw [(Ideal.map_eq_bot_iff_le_ker _).2 fun a (m : k a = 0) => by simp [m], y.pull_congr (φ := π) (ψ := .id _) fun a => ?_, Pt.pull_id] at this
  · exact this
  rw [← div_eq_one, ← _root_.map_div, ← y.snd.augIdeal_le_ker.1 t (s (q a.2) / a.2) ((tor _).2 (by simp [qs])), Pt.chr_pull]
  exact congrArg _ (Prod.ext (div_self' a.1) rfl)

end ArtinAllFields.EisensteinLadder.WeierstrassPreparation₂
