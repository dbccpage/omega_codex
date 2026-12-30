import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPreparation.LocalizationCompletion
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
noncomputable section
namespace ArtinAllFields.EisensteinLadder.WeierstrassPreparation₂
open ArtinSoluble Iwasawa IsLocalRing AdicCompletionLimits Polynomial Fld.Lev
variable {p : ℕ} [Fact p.Prime] {O G R R' : Type} [CommRing O] [IsCoef p O] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing R] [CommRing R']

lemma eq_of_dvd {P Q : R[X]} (a : P.Monic) (b : Q.Monic) (d : Nontrivial R → Q.natDegree = P.natDegree) (h : P ∣ Q) : Q = P := by
  nontriviality R; exact eq_of_monic_of_dvd_of_natDegree_le a b h (d ‹_›).le

section
variable {I : Ideal (Iwasawa O G)} {M : Submonoid (Iwasawa O G)} {c : G →ₜ* Multiplicative ℤ_[p]} {W₀ : (Iwasawa O G)[X]}
  {f : ∀ (R : Type) [CommRing R], Pt O G R → R} {w : ∀ (R : Type) [CommRing R], Pt O G R → R[X]} {y : Pt O G R}

variable (I M c W₀ f w) in
structure IsWeierstrassPolynomial₃ : Prop where
  dist : Dist W₀
  monic {R : Type} [CommRing R] {y : Pt O G R} : Ov I M y → (w R y).Monic
  deg {R : Type} [CommRing R] [Nontrivial R] {y : Pt O G R} : Ov I M y → (w R y).natDegree = W₀.natDegree
  red {R : Type} [CommRing R] {y : Pt O G R} : Ov I M y → ∀ i, (w R y).coeff i - y (W₀.coeff i) ∈ I.map y
  map {R R' : Type} [CommRing R] [CommRing R'] {y : Pt O G R} {g} : Ov I M y → Ov I M (y.map g) → w R' (y.map g) = (w R y).map g
  ass {R : Type} [CommRing R] {z : Pt O (G × _) R} : Ov I M z.fst → Associated (f R (z.pull (.prod (.id G) c))) ((w R z.fst).eval (uu z))

theorem exists_isWeierstrassPolynomial (d : Dist W₀) (nat : ∀ {R R' : Type} [CommRing R] [CommRing R'] (z : Pt O (G × _) R) g, Ov I M z.fst → Ov I M (z.map g).fst →
      f R' ((z.map g).pull (.prod (.id G) c)) = g (f R (z.pull (.prod (.id G) c))))
    (red : ∀ {R : Type} [CommRing R] (z : Pt O (G × _) R), Ov I M z.fst → ∃ u : Rˣ, f R (z.pull (.prod (.id G) c)) - W₀.eval₂ z.fst (uu z) * u ∈ I.map z.fst) :
    ∃ w, IsWeierstrassPolynomial₃ I M c W₀ f w := by
  obtain ⟨B, _, v, hv⟩ := exists_isLocalisedAdicCompletion I M
  obtain ⟨A, _, z, hz⟩ : ∃ (A : Type) (_ : CommRing A) (z : Pt O (G × Multiplicative ℤ_[p]) A), IsPair I M z := exists_isLocalisedAdicCompletion _ _
  have oz : Ov I M z.fst := over_map_push_iff.1 hz.toOv
  obtain ⟨φ, e⟩ := hv.lift oz
  obtain ⟨u, hu⟩ := red z oz
  have := hz.noetherian
  have := hv.complete
  have eI : (I.map v).map φ = I.map z.fst := by rw [Ideal.map_map, e]
  obtain ⟨r, deg, mem, ass⟩ := prepare φ (eI.trans_le oz.le_jacobson) (u := uu z) (t := f A (z.pull (.prod (.id G) c)) * ↑u⁻¹) (d.monic.map v) (by
    rw [eI, eval₂_map, ← e, ← neg_mem_iff]; simpa [sub_mul] using Ideal.mul_mem_right (↑u⁻¹) _ hu) (fun a => by
    obtain ⟨_, ⟨m, hm, rfl⟩, b, h⟩ := hz.dense a 1
    rw [pow_one, AdicCompletionLimits.map_pull] at h
    obtain ⟨P, q, hb⟩ := d.div z b
    obtain ⟨i, hi⟩ := (hv.isUnit m hm).exists_left_inv
    have k : φ i * z.fst m = 1 := by rw [e, RingHom.comp_apply, ← map_mul, hi, map_one]
    refine ⟨C i * P.map v, φ i * q, ?_⟩
    rw [eI, eval₂_mul, eval₂_C, eval₂_map, eval₂_map, ← e]
    convert (I.map z.fst).mul_mem_left (-φ i) (b := z.fst m * a - z b) h using 1
    linear_combination φ i * hb + a * k)
  have this (R : Type) [CommRing R] (y : Pt O G R) : ∃ w : R[X], Ov I M y → ∀ g : B →+* R, y = g.comp v → w = W₀.map y - r.map g := by
    by_cases o : Ov I M y
    · obtain ⟨g, rfl⟩ := hv.lift o
      exact ⟨W₀.map (g.comp v) - r.map g, fun _ g' e => by rw [hv.ext o.complete e]⟩
    · exact ⟨0, (absurd · o)⟩
  choose w hw using this
  have lt {R : Type} [CommRing R] [Nontrivial R] (y : Pt O G R) (g : B →+* R) : (r.map g).degree < (W₀.map y).degree := by
    rw [d.monic.degree_map, degree_eq_natDegree d.monic.ne_zero]
    exact degree_map_le.trans_lt (deg.trans_le (Nat.cast_le.2 natDegree_map_le))
  refine ⟨w, d, @fun A _ y o => ?_, fun o => ?_, fun o i => ?_, fun {_ _ _ _ y k} o o' => ?_, fun {_ _ z'} o => ?_⟩
  · obtain ⟨g, e⟩ := hv.lift o
    refine (subsingleton_or_nontrivial A).elim (fun _ => Subsingleton.elim _ _) fun _ => ?_
    rw [hw _ _ o g e]; exact (d.monic.map y).sub_of_left (lt y g)
  · obtain ⟨g, e⟩ := hv.lift o
    rw [hw _ _ o g e, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt (lt _ g)), d.monic.natDegree_map]
  · obtain ⟨g, rfl⟩ := hv.lift o
    simpa [hw _ _ o g rfl, Ideal.map_map] using Ideal.mem_map_of_mem g (mem i)
  · obtain ⟨g, rfl⟩ := hv.lift o
    rw [hw _ _ o g rfl, hw _ _ o' (k.comp g) rfl, Polynomial.map_sub, map_map, map_map, Pt.map]
  · obtain ⟨g, rfl⟩ : ∃ g, z' = z.map g := hz.lift (over_map_push_iff.2 o)
    have := ((associated_mul_unit_right _ _ u⁻¹.isUnit).trans ass).map g
    rw [eval₂_sub, eval₂_map, ← e, map_sub, hom_eval₂, hom_eval₂] at this
    rw [nat z g oz o, hw _ _ o (g.comp φ) (congrArg g.comp e), eval_sub, eval_map, eval_map]
    exact this

omit [IsFiniteZpModule p G] in
lemma ov_map_of_free_finite (h : Ov I M y) (A : Type) [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A] : Ov I M (y.map (algebraMap R A)) :=
  ⟨by rw [Pt.map, ← Ideal.map_map]; exact complete_free h.1, fun a m => (h.2 a m).map (algebraMap R A)⟩

lemma IsWeierstrassPolynomial₃.root (h : IsWeierstrassPolynomial₃ I M c W₀ f w) (o : Ov I M y) : ∃ (A : Type) (_ : CommRing A) (g : R →+* A) (a : A), Ov I M (y.map g) ∧
    W₀.eval₂ (y.map g) a ∈ I.map (y.map g) ∧ Function.Surjective (eval₂RingHom g a) ∧ ∀ P : R[X], P.eval₂ g a = 0 ↔ w R y ∣ P := by
  have := (h.monic o).free_adjoinRoot
  have := (h.monic o).finite_adjoinRoot
  refine ⟨_, _, _, AdjoinRoot.root (w R y), ov_map_of_free_finite o _, ?_, fun a => (AdjoinRoot.mk_surjective a).imp fun P => (AdjoinRoot.aeval_eq P).trans,
    fun P => by rw [← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]⟩
  have := Ideal.mem_map_of_mem (AdjoinRoot.mk (w R y)) ((Ideal.mem_map_C_iff (I := I.map y) (f := w R y - W₀.map y)).2 (by simpa using h.red o))
  rw [map_sub, AdjoinRoot.mk_self, zero_sub, neg_mem_iff, Ideal.map_map, Ideal.map_map, ← AdjoinRoot.aeval_eq, aeval_def, eval₂_map] at this
  exact this

lemma IsWeierstrassPolynomial₃.associated_pull_eval_map (h : IsWeierstrassPolynomial₃ I M c W₀ f w) (o : Ov I M y) {g : R →+* R'} (o' : Ov I M (y.map g)) {z : Pt O (G × _) R'} (e : z.fst = y.map g) :
    Associated (f R' (z.pull (.prod (.id G) c))) ((w R y).eval₂ g (uu z)) := by
  rw [← eval_map, ← h.map o o', ← e]; exact h.ass (e ▸ o')

lemma IsWeierstrassPolynomial₃.along (h : IsWeierstrassPolynomial₃ I M c W₀ f w) {z : Pt O (G × _) R} (o : Ov I M z.fst)
    (iff : ∀ {R : Type} [CommRing R] (z : Pt O (G × _) R), Ov I M (z.pull (.prod (.id G) c)) ↔ Ov I M z.fst) :
    (w R (z.pull (.prod (.id G) c))).scaleRoots (uu z) = w R z.fst := by
  have o₁ := (iff z).2 o
  obtain ⟨A, _, g, a, o', m, -, dvd⟩ := h.root o₁
  obtain ⟨t, e, rfl⟩ := (h.dist.map (.prod (.id G) c)).point (z.map g) o'.complete (a := a) (by rw [eval₂_map]; exact m)
  have a₁ := h.associated_pull_eval_map o₁ o' (z := t.pull (.prodMap (.prod (.id G) c) (.id _))) (by rw [← Pt.map_pull, ← e]; simp only [Pt.fst, Pt.pull_pull]; rfl)
  have a₂ := h.associated_pull_eval_map o (g := g) ((iff (z.map g)).1 o') (z := t.pull (.prod (.id _) (.snd _ _))) (by
    simp only [Pt.fst, ← Pt.map_pull, ← e, Pt.pull_pull]; rfl)
  have u₁ : uu (t.pull (.prodMap (.prod (.id G) c) (.id _))) = uu t := by simp [uu, Pt.pull_apply, Prod.mk_one_one]
  have u₂ : uu (t.pull (.prod (.id _) (.snd _ _))) = uu (z.map g) * uu t := by simp [← e, uu, Pt.pull_apply, ← map_mul]
  rw [Pt.pull_pull] at a₁ a₂
  have r := (a₁.symm.trans a₂).eq_zero_iff.1 (by rw [u₁, dvd])
  obtain ⟨i, hi : i * uu z = 1⟩ := (z.chr (1, .ofAdd 1)).isUnit.exists_left_inv
  replace r := scaleRoots_eval₂_eq_zero g (s := i) r
  rw [u₂, show uu (z.map g) = g (uu z) from rfl, ← mul_assoc, ← map_mul, hi, map_one, one_mul, dvd] at r
  rw [← eq_of_dvd (h.monic o₁) ((monic_scaleRoots_iff i).2 (h.monic o)) (fun _ => by rw [natDegree_scaleRoots, h.deg o, h.deg o₁]) r,
    ← scaleRoots_mul, hi, scaleRoots_one]
end

variable {E : ImagQuad p} {F : Fld E} {n : ℕ} {S T : F.Lev} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} {c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}

variable (O n S T) in
abbrev ExtendedEisensteinIdeal : Ideal (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := (S.eis O _).map (push O (.inl _ _)).toRingHom
variable (T 𝔰) in
abbrev MM : Submonoid (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := (Submonoid.closure {a | a ∉ 𝔰}).map (push O (.inl _ _)).toRingHom

lemma liesOver_eisensteinIdeal_iff_over_fst {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R} : Ov (ExtendedEisensteinIdeal O n S T) (MM T 𝔰) y ↔ S.Over 𝔰 y.fst := over_map_push_iff.trans
  ⟨fun h => ⟨h.1, fun a m => h.2 a (Submonoid.subset_closure m)⟩, fun h => ⟨h.1, (Submonoid.closure_le (S := (IsUnit.submonoid R).comap y.fst)).2 h.2⟩⟩

omit [IsCoef p O] in
lemma along_fst (z : Pt O ((S.Tor (n + 1) × T.LevelClassGroup) × Multiplicative ℤ_[p]) R) : (z.along c).fst = z.fst.fst := by
  simp only [Pt.along, Pt.fst, Pt.pull_pull]
  exact congrArg _ (ContinuousMonoidHom.ext fun _ => Prod.ext rfl (map_one c))

lemma ov_fst_iff_over_along {z : Pt O ((S.Tor (n + 1) × T.LevelClassGroup) × Multiplicative ℤ_[p]) R} : Ov (ExtendedEisensteinIdeal O n S T) (MM T 𝔰) z.fst ↔ S.Over 𝔰 (z.along c).fst := by
  rw [liesOver_eisensteinIdeal_iff_over_fst, along_fst]

lemma weier_eq {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R} {W} (h : θ.IsWeierstrassPolynomial c y W) : θ.weier c y = W := by
  have k : θ.IsWeierstrassPolynomial c y (θ.weier c y) := Classical.epsilon_spec ⟨W, h⟩
  have a := (h.2 _).2 ((k.2 _).1 dvd_rfl)
  have b := (k.2 _).2 ((h.2 _).1 dvd_rfl)
  exact (le_total _ _).elim (eq_of_monic_of_dvd_of_natDegree_le h.1 k.1 a) fun l => (eq_of_monic_of_dvd_of_natDegree_le k.1 h.1 b l).symm

lemma IsWeierstrassPolynomial₃.isWeier {W₀ w} (h : IsWeierstrassPolynomial₃ (ExtendedEisensteinIdeal O n S T) (MM T 𝔰) (c.comp (.snd _ _)) W₀ (fun _ _ y => θ.val T y) w) {y : Pt O _ R}
    (o : Ov (ExtendedEisensteinIdeal O n S T) (MM T 𝔰) y) : θ.IsWeierstrassPolynomial c y (w R y) := by
  refine ⟨h.monic o, fun P => ⟨fun d _ _ g z e o' t => ?_, fun H => ?_⟩⟩
  · exact eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ d (by rw [snd_chr]; exact (h.associated_pull_eval_map o (e ▸ liesOver_eisensteinIdeal_iff_over_fst.2 o') e).eq_zero_iff.1 t)
  obtain ⟨A, _, g, a, o', m, -, dvd⟩ := h.root o
  obtain ⟨z, e, rfl⟩ := h.dist.point _ o'.complete m
  rw [← dvd, ← snd_chr]
  exact H g z e (liesOver_eisensteinIdeal_iff_over_fst.1 (e ▸ o')) ((h.associated_pull_eval_map o o' e).eq_zero_iff.2 ((dvd _).2 dvd_rfl))

variable (O n) in
theorem main (le : S.DeepLE T) (hc : T.IsAxis c) : ∃ W₀, Dist W₀ ∧ ∀ {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰}, Reduces θ →
    IsWeierstrassPolynomial₃ (ExtendedEisensteinIdeal O n S T) (MM T 𝔰) (c.comp (.snd _ _)) W₀ (fun _ _ y => θ.val T y) fun _ _ y => θ.weier c y := by
  obtain ⟨W₀, d, ass⟩ := exists_dist (a := ∏ i : Fin (n + 1),
      push O (.prod (.id _) (c.comp (.snd _ _))) (push O (mulTw le.le i) (mapCoeff _ (padicIntHom p O) T.zeta))) (by
    rw [map_prod, map_prod]
    have := Iwasawa.charP_residueField O (Fact.out : p.Prime)
    refine Finset.prod_ne_zero_iff.2 fun i _ z => hc.zeta ?_
    rw [push_push, push_push, push_mapCoeff, mapCoeff_mapCoeff, ← RingHom.mem_ker, ker_mapCoeff _ (IsNoetherian.noetherian _)] at z
    have := Ideal.map_mono (le_maximalIdeal (RingHom.ker_ne_top _)) z
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at this
    exact this)
  refine ⟨W₀, d, fun {𝔰 θ} hθ => ?_⟩
  obtain ⟨w, h⟩ := exists_isWeierstrassPolynomial (I := ExtendedEisensteinIdeal O n S T) (M := MM T 𝔰) (c := c.comp (.snd _ _)) (f := fun _ _ y => θ.val T y) d
    (fun z g o o' => θ.val_map T (z.along c) g (ov_fst_iff_over_along.1 o) ((ov_fst_iff_over_along (c := c)).1 o')) fun z o => by
      obtain ⟨k, hk⟩ := hθ T le
      obtain ⟨u, e⟩ := (ass z).trans (associated_unit_mul_right _ _ (k.isUnit.map (z.along c)))
      have := hk (z.along c) (ov_fst_iff_over_along.1 o)
      rw [along_fst] at this
      exact ⟨u, by rw [e, map_prod, AdicCompletionLimits.map_pull]; exact this⟩
  have e {R : Type} [CommRing R] {y : Pt O _ R} (o : Ov (ExtendedEisensteinIdeal O n S T) (MM T 𝔰) y) := weier_eq (h.isWeier o)
  exact ⟨d, fun o => by rw [e o]; exact h.monic o, fun o => by rw [e o, h.deg o], fun o => by rw [e o]; exact h.red o,
    fun o o' => by rw [e o, e o', h.map o o'], fun o => by rw [e o]; exact h.ass o⟩

variable (hθ : Reduces θ) (le : S.DeepLE T) (hc : T.IsAxis c) {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R}
  {z : Pt O ((S.Tor (n + 1) × T.LevelClassGroup) × Multiplicative ℤ_[p]) R}
include hθ le hc

lemma w_is (o : S.Over 𝔰 y.fst) : θ.IsWeierstrassPolynomial c y (θ.weier c y) := ((main O n le hc).choose_spec.2 hθ).isWeier (liesOver_eisensteinIdeal_iff_over_fst.2 o)

lemma w_map (o : S.Over 𝔰 y.fst) (g : R →+* R') (o' : S.Over 𝔰 (y.map g).fst) : θ.weier c (y.map g) = (θ.weier c y).map g :=
  ((main O n le hc).choose_spec.2 hθ).map (liesOver_eisensteinIdeal_iff_over_fst.2 o) (liesOver_eisensteinIdeal_iff_over_fst.2 o')

lemma associated_weierstrass_eval (o : S.Over 𝔰 z.fst.fst) : Associated (θ.val T (z.along c)) ((θ.weier c z.fst).eval (uu z)) :=
  ((main O n le hc).choose_spec.2 hθ).ass (liesOver_eisensteinIdeal_iff_over_fst.2 o)

lemma w_along (o : S.Over 𝔰 z.fst.fst) : (θ.weier c (z.along c)).scaleRoots (uu z) = θ.weier c z.fst :=
  ((main O n le hc).choose_spec.2 hθ).along (liesOver_eisensteinIdeal_iff_over_fst.2 o) fun _ => liesOver_eisensteinIdeal_iff_over_fst.trans (ov_fst_iff_over_along (c := c)).symm

lemma w_deg {Ξ : S.BoundedMeasures 𝔰} (hΞ : Reduces Ξ) (o : S.Over 𝔰 y.fst) : (θ.weier c y).natDegree = (Ξ.weier c y).natDegree := by
  nontriviality R
  obtain ⟨_, -, h⟩ := main O n le hc
  exact ((h hθ).deg (liesOver_eisensteinIdeal_iff_over_fst.2 o)).trans ((h hΞ).deg (liesOver_eisensteinIdeal_iff_over_fst.2 o)).symm

end ArtinAllFields.EisensteinLadder.WeierstrassPreparation₂
