import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonIteration.AdicLimits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AdicLimitsAndRoots
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]

theorem mcong_iff {I : Ideal R} {a b : Mat n R} :
    MatrixCongruent I a b ↔ (Ideal.Quotient.mk I).mapMatrix a = (Ideal.Quotient.mk I).mapMatrix b :=
  ⟨fun h => Matrix.ext fun i k => Ideal.Quotient.eq.2 (h i k), fun h i k => Ideal.Quotient.eq.1 (congrFun₂ h i k)⟩

theorem red_smul {R' : Type} [CommRing R'] (φ : R →+* R') (a : R) (y : Mat n R) : φ.mapMatrix (a • y) = φ a • φ.mapMatrix y := by
  ext; simp

theorem mcong_mono {I J : Ideal R} (h : I ≤ J) {a b : Mat n R} (hab : MatrixCongruent I a b) : MatrixCongruent J a b := fun i k => h (hab i k)

theorem isSolMod_mono {S T : F.Lev} (hp : S.set ⊆ T.set) (hq : S.primes ⊆ T.primes) {I J : Ideal R} (h : I ≤ J) {P : Sol F n R}
    (hP : IsSolMod S I P) : IsSolMod T J P where
  cont := hP.cont
  mul g g' := mcong_mono h (hP.mul g g')
  res := hP.res
  comp := hP.comp
  unr g := fun ⟨w, hw, hg⟩ => mcong_mono h (hP.unr g ⟨w, fun hws => hw (hp hws), hg⟩)
  chart v := mcong_mono h (hP.chart v)
  η_res := hP.η_res
  η_zero v hv := hP.η_zero v fun hvs => hv (hq hvs)
  j_res := hP.j_res
  frame v g := mcong_mono h (hP.frame v g)

theorem solCong_refl (I : Ideal R) (P : Sol F n R) : SolCong I P P :=
  ⟨fun _ _ _ => by simp, fun _ _ => by simp, fun _ _ _ => by simp, rfl⟩

theorem solCong_mono {I J : Ideal R} (h : I ≤ J) {P Q : Sol F n R} (c : SolCong I P Q) : SolCong J P Q :=
  ⟨fun g => mcong_mono h (c.x g), fun v i => h (c.η v i), fun v => mcong_mono h (c.j v), c.c⟩

theorem solCong_trans {I : Ideal R} {P Q U : Sol F n R} (a : SolCong I P Q) (b : SolCong I Q U) : SolCong I P U :=
  ⟨fun g => mcong_iff.2 ((mcong_iff.1 (a.x g)).trans (mcong_iff.1 (b.x g))),
    fun v i => by simpa using add_mem (a.η v i) (b.η v i),
    fun v => mcong_iff.2 ((mcong_iff.1 (a.j v)).trans (mcong_iff.1 (b.j v))), a.c.trans b.c⟩

variable [IsLocalRing R]

theorem res1_iff {a : Mat n R} : IsResiduallyTrivial a ↔ MatrixCongruent (maximalIdeal R) a 1 :=
  forall₂_congr fun _ _ => by rw [Matrix.sub_apply, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem jac_eq : Ring.jacobson R = maximalIdeal R := IsLocalRing.ringJacobson_eq_maximalIdeal R

theorem isCont_iff {T : Type} [TopologicalSpace T] (x : T → Mat n R) :
    IsCont R x ↔ ∀ k t, ∀ᶠ t' in nhds t, MatrixCongruent (maximalIdeal R ^ k) (x t') (x t) := by
  constructor
  · rintro ⟨N, -, -, h⟩ k t
    refine (h k t).mono fun t' ht i j => ?_
    rw [jac_eq] at ht
    refine Submodule.smul_induction_on (p := fun z : Mat n R => z i j ∈ maximalIdeal R ^ k) ht ?_ ?_
    · intro r hr m _; exact Ideal.mul_mem_right _ _ hr
    · intro a b ha hb; exact add_mem ha hb
  · intro h
    refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun k t => (h k t).mono fun t' ht => ?_⟩
    rw [jac_eq, Matrix.matrix_eq_sum_single (x t' - x t)]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [show Matrix.single i j ((x t' - x t) i j) = (x t' - x t) i j • Matrix.single i j (1 : R) by simp]
    exact Submodule.smul_mem_smul (ht i j) trivial

variable [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]

theorem matrixCongruent_of_forall_sup_maximalIdeal_pow {I : Ideal R} {a b : Mat n R} (h : ∀ k, MatrixCongruent (I ⊔ maximalIdeal R ^ k) a b) : MatrixCongruent I a b :=
  fun i j => mem_of_forall_sup I fun k => h k i j

theorem exists_limit_sol {T : F.Lev} (hN : IsUnit ((n + 1 : ℕ) : R)) {I₀ : Ideal R} (hI : I₀ ≤ maximalIdeal R)
    {δ : F.G → R} {Q : ℕ → Sol F n R} (hQ : ∀ k, IsSolMod T (I₀ ⊔ maximalIdeal R ^ k) (Q k))
    (hd : ∀ k g, ((Q k).x g).det = δ g) (hc : ∀ k, SolCong (I₀ ⊔ maximalIdeal R ^ k) (Q (k + 1)) (Q k)) :
    ∃ P : Sol F n R, IsSolMod T I₀ P ∧ (∀ g, (P.x g).det = δ g) ∧ ∀ k, SolCong (I₀ ⊔ maximalIdeal R ^ k) P (Q k) := by
  classical
  obtain ⟨lim, lim0, limJ, limC⟩ := exists_limit I₀
  obtain ⟨rt, hrt, rt1, rtC⟩ := exists_root hN
  let J : ℕ → Ideal R := fun k => I₀ ⊔ maximalIdeal R ^ k
  let X : F.G → Mat n R := fun g => .of fun i j => lim fun k => (Q k).x g i j
  have hX : ∀ g k, MatrixCongruent (J k) (X g) ((Q k).x g) := fun g k i j => limJ _ (fun k => (hc k).x g i j) k
  have J1 : J 1 ≤ maximalIdeal R := sup_le hI (pow_one _).le
  have Xres : ∀ g, MatrixCongruent (maximalIdeal R) (X g) 1 := fun g =>
    mcong_iff.2 ((mcong_iff.1 (mcong_mono J1 (hX g 1))).trans (mcong_iff.1 (res1_iff.1 ((hQ 1).res g))))
  have detm : ∀ {I : Ideal R} {a b : Mat n R}, MatrixCongruent I a b → a.det - b.det ∈ I := fun {I a b} h => by
    rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det, mcong_iff.1 h]
  have Xu : ∀ g, IsUnit (X g).det := fun g => by
    refine IsLocalRing.notMem_maximalIdeal.1 fun hm => ?_
    have := sub_mem hm (detm (Xres g))
    rw [Matrix.det_one, sub_sub_cancel] at this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have Xd : ∀ g, (X g).det - δ g ∈ I₀ := fun g => mem_of_forall_sup I₀ fun k => hd k g ▸ detm (hX g k)
  let t : F.G → R := fun g => δ g * ↑(Xu g).unit⁻¹
  have ht : ∀ g, t g * (X g).det = δ g := fun g => by simp [t, mul_assoc]
  have t1 : ∀ g, t g - 1 ∈ I₀ := fun g => (Ideal.mul_unit_mem_iff_mem _ (Xu g)).1 <| by
    rw [sub_mul, ht, one_mul, ← neg_sub]; exact neg_mem (Xd g)
  have t1m : ∀ g, t g - 1 ∈ maximalIdeal R := fun g => hI (t1 g)
  have r1 : ∀ g, rt (t g) - 1 ∈ I₀ := fun g => by
    have := rtC (t g) 1 (t1m g) (by simp) I₀ (t1 g)
    rwa [rt1] at this
  let P : Sol F n R := ⟨fun g => rt (t g) • X g, fun v i => lim fun k => (Q k).η v i,
    fun v => .of fun i j => lim fun k => (Q k).j v i j, (Q 0).c⟩
  have cong : ∀ k, SolCong (I₀ ⊔ maximalIdeal R ^ k) P (Q k) := fun k => by
    refine ⟨fun g => ?_, fun v i => limJ _ (fun k => (hc k).η v i) k, fun v i j => limJ _ (fun k => (hc k).j v i j) k, ?_⟩
    · rw [mcong_iff]
      show _ = _
      rw [red_smul, Ideal.Quotient.eq.2 (Ideal.mem_sup_left (r1 g) : rt (t g) - 1 ∈ J k), map_one, one_smul]
      exact mcong_iff.1 (hX g k)
    · induction k with
      | zero => rfl
      | succ k ih => exact ih.trans (hc k).c.symm
  have x' : ∀ k g, (Ideal.Quotient.mk (I₀ ⊔ maximalIdeal R ^ k)).mapMatrix (P.x g) = (Ideal.Quotient.mk (I₀ ⊔ maximalIdeal R ^ k)).mapMatrix ((Q k).x g) :=
    fun k g => mcong_iff.1 ((cong k).x g)
  have j' : ∀ k v, (Ideal.Quotient.mk (I₀ ⊔ maximalIdeal R ^ k)).mapMatrix (P.j v) = (Ideal.Quotient.mk (I₀ ⊔ maximalIdeal R ^ k)).mapMatrix ((Q k).j v) :=
    fun k v => mcong_iff.1 ((cong k).j v)
  refine ⟨P, ?_, fun g => ?_, cong⟩
  · constructor
    · refine (isCont_iff _).2 fun k g => (((isCont_iff _).1 (hQ k).cont) k g).mono fun g' hg => ?_
      have hq : MatrixCongruent (maximalIdeal R ^ k) (X g') (X g) := fun i j =>
        limC _ _ (fun k => (hc k).x g' i j) (fun k => (hc k).x g i j) k (Ideal.mem_sup_right (hg i j))
      have hδ : δ g' - δ g ∈ maximalIdeal R ^ k := hd k g' ▸ hd k g ▸ detm hg
      have htt : t g' - t g ∈ maximalIdeal R ^ k := (Ideal.mul_unit_mem_iff_mem _ (Xu g')).1 <| by
        rw [show (t g' - t g) * (X g').det = (δ g' - δ g) - t g * ((X g').det - (X g).det) by linear_combination ht g' - ht g]
        exact sub_mem hδ (Ideal.mul_mem_left _ _ (detm hq))
      refine mcong_iff.2 ?_
      show _ = _
      rw [red_smul, red_smul, mcong_iff.1 hq, Ideal.Quotient.eq.2 (rtC _ _ (t1m g') (t1m g) _ htt)]
    · refine fun g h => matrixCongruent_of_forall_sup_maximalIdeal_pow fun k => mcong_iff.2 ?_
      simpa only [map_mul, x'] using mcong_iff.1 ((hQ k).mul g h)
    · exact fun g => res1_iff.2 (mcong_iff.2 ((mcong_iff.1 (mcong_mono J1 ((cong 1).x g))).trans
        (mcong_iff.1 (res1_iff.1 ((hQ 1).res g)))))
    · exact (hQ 0).comp
    · refine fun g hg => matrixCongruent_of_forall_sup_maximalIdeal_pow fun k => mcong_iff.2 ?_
      simpa only [x'] using mcong_iff.1 ((hQ k).unr g hg)
    · refine fun v => matrixCongruent_of_forall_sup_maximalIdeal_pow fun k => mcong_iff.2 ?_
      have := mcong_iff.1 ((hQ k).chart v)
      simp only [map_add, map_sum, red_smul, map_pow, map_sub, map_one, x'] at this ⊢
      simpa only [fun i => Ideal.Quotient.eq.2 ((cong k).η v i)] using this
    · intro v i h
      refine (IsLocalRing.mem_maximalIdeal _).1 ?_ h
      simpa using add_mem (J1 ((cong 1).η v i)) ((IsLocalRing.mem_maximalIdeal _).2 ((hQ 1).η_res v i))
    · intro v hv
      funext i
      show lim (fun k => (Q k).η v i) = 0
      simpa [fun k => (hQ k).η_zero v hv] using lim0
    · exact fun v => res1_iff.2 (mcong_iff.2 ((mcong_iff.1 (mcong_mono J1 ((cong 1).j v))).trans
        (mcong_iff.1 (res1_iff.1 ((hQ 1).j_res v)))))
    · refine fun v g => matrixCongruent_of_forall_sup_maximalIdeal_pow fun k => mcong_iff.2 ?_
      have := mcong_iff.1 ((hQ k).frame v g)
      simpa only [map_mul, x', j', (cong k).c] using this
  · show (rt (t g) • X g).det = δ g
    rw [Matrix.det_smul, Fintype.card_fin, (hrt _ (t1m g)).1, ht]

end ArtinAllFieldsProofs.AdicLimitsAndRoots
