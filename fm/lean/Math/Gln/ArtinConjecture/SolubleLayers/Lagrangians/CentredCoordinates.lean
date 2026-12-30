import Gln.ArtinConjecture.SolubleLayers.Lagrangians.LimitRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
namespace ArtinSoluble.T
open Filter Ultra IsLocalRing Topology
variable {F A O : Type} [NormedField F] [IsUltrametricDist F] [CommRing A]

noncomputable def limPt (x : ℕ → A →+* Ball F) : A →+* Ball (Ultra F) := Ball.lim.comp (RingHom.pi x)
lemma limPt_apply (x : ℕ → A →+* Ball F) (a : A) : limPt x a = Ball.lim fun n => x n a := rfl
noncomputable abbrev centre (x : ℕ → A →+* Ball F) : Ideal A := (maximalIdeal _).comap (limPt x)
lemma natCast_mem_centre {p : ℕ} (hp : ‖(p : F)‖ < 1) (x : ℕ → A →+* Ball F) : (p : A) ∈ centre x := by
  rw [Ideal.mem_comap, Ball.mem_max, limPt_apply]; simp only [map_natCast, Ball.norm_lim_const]; exact hp

lemma exists_speed (x : ℕ → A →+* Ball F) (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) :
    ∃ Q : Ideal A, Q.IsPrime ∧ ∀ a, a ∈ Q ↔ ∃ m, ∀ᶠ n in hyperfilter ℕ, ‖(x n a).1‖ ^ m ≤ r n := by
  let I : Ideal A :=
    { carrier := {a | ∀ᶠ n in hyperfilter ℕ, ‖(x n a).1‖ ≤ r n}
      zero_mem' := .of_forall (by simpa using h0)
      add_mem' := fun h k => (h.and k).mono fun n h => by
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 h.2)
      smul_mem' := fun c a h => h.mono fun n h => (Ball.dvd_iff.1 (map_dvd _ (dvd_mul_left a c))).trans h }
  have e (a) : a ∈ I.radical ↔ ∃ m, ∀ᶠ n in hyperfilter ℕ, ‖(x n a).1‖ ^ m ≤ r n :=
    exists_congr fun m => eventually_congr (.of_forall fun n => by simp)
  refine ⟨I.radical, ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩, e⟩ <;> obtain ⟨m, h⟩ := (e _).1 h
  · obtain ⟨n, h⟩ := h.exists; exact (h1 n).not_ge (by simpa using h)
  · refine (Ultrafilter.eventually_or (f := hyperfilter ℕ) |>.1 (.of_forall fun n => le_total ‖(x n a).1‖ ‖(x n b).1‖)).imp ?_ ?_ <;>
      refine fun k => (e _).2 ⟨m + m, (h.and k).mono fun n ⟨h, k⟩ => le_trans ?_ h⟩ <;>
      rw [map_mul, MulMemClass.coe_mul, norm_mul, mul_pow, pow_add] <;> gcongr

lemma eq_of_height_le_one [IsDomain A] {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (h0 : P ≠ ⊥) (h : P ≤ Q) (hQ : Q.height ≤ 1) : P = Q := by
  by_contra k
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime h0.bot_lt
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (h.lt_of_ne k)
  exact absurd (((add_le_add_left (le_add_self.trans h1) 1).trans h2).trans hQ) (by decide)

variable [CompleteSpace F] [IsAlgClosed F] [CharZero F] {p : ℕ} [Fact p.Prime] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (hp : ‖(p : F)‖ < 1) (j : O →+* Ball F) {l : ℕ}

omit [CompleteSpace F] [IsAlgClosed F] in
include j in
lemma comap_eq_max (f : O →+* A) {P : Ideal A} [P.IsPrime] (h : (p : A) ∈ P) : P.comap f = maximalIdeal O :=
  have := ((Ball F).subtype.comp j).charZero
  eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance ((Submodule.ne_bot_iff _).2 ⟨p, by simpa, NeZero.ne _⟩))

variable (p) in
structure IsRootPt (y : MvPowerSeries (Fin l) O →+* Ball F) : Prop where
  lin : ∀ c, y (.C c) = j c
  root : ∀ i, ∃ k, (1 + y (.X i)) ^ p ^ k = 1
  loc : (maximalIdeal _).comap y = maximalIdeal _

include hp
variable (l) in
lemma exists_steep : ∃ y : ℕ → MvPowerSeries (Fin l) O →+* Ball F, (∀ n, IsRootPt p j (y n)) ∧ (centre y).height ≤ 1 := by
  have hpm : (p : Ball F) ∈ maximalIdeal _ := Ball.mem_max.2 hp
  have step (n : ℕ) (s : maximalIdeal (Ball F)) : ∃ t : maximalIdeal (Ball F), (∃ k, (1 + t.1) ^ p ^ k = 1) ∧ ‖s.1.1‖ < ‖t.1.1‖ ^ (n + 1) := by
    obtain ⟨t, ⟨k, h⟩, ht⟩ := Ball.exists_near (F := F) (p := p) (Ball.mem_max.1 s.2) (n + 1)
    have m := Iwasawa.sub_one_mem_radical_of_pow Fact.out hpm (x := 1 + t) (n := k) (by simp [h])
    rw [Ideal.IsPrime.radical inferInstance, add_sub_cancel_left] at m
    exact ⟨⟨t, m⟩, ⟨k, h⟩, ht⟩
  choose s hs1 hs2 using step
  obtain ⟨t, t0, ts⟩ : ∃ t : ℕ → ℕ → maximalIdeal (Ball F), (∀ n, (t 0 n).1.1 = p) ∧ ∀ k n, t (k + 1) n = s n (t k n) :=
    ⟨fun k n => k.rec ⟨p, hpm⟩ fun _ => s n, fun _ => rfl, fun _ _ => rfl⟩
  have hy (n) : ∃ y : MvPowerSeries (Fin l) O →+* Ball F, (∀ c, y (.C c) = j c) ∧ ∀ i, y (.X i) = t (i + 1) n := by
    let _ := j.toAlgebra
    have := Ball.isAdicComplete (J := .span (Set.range fun i : Fin l => (t (i + 1) n).1)) (Submodule.fg_span (Set.finite_range _))
      (CA.span_range_le.2 fun _ => Subtype.prop _)
    obtain ⟨y, h⟩ := Iwasawa.Adic.exists_eval (A := O) (.span (Set.range fun i : Fin l => (t (i + 1) n).1)) _ fun i : Fin l => Ideal.subset_span ⟨i, rfl⟩
    exact ⟨y, y.commutes, h⟩
  choose y y1 y2 using hy
  refine ⟨y, fun n => ⟨y1 n, fun i => by rw [y2, ts]; exact hs1 _ _, (le_maximalIdeal Ideal.IsPrime.ne_top').antisymm fun a ha => ?_⟩, ?_⟩
  · rw [← sub_add_cancel a (.C a.constantCoeff)]
    refine add_mem (CA.span_range_le.2 (fun i => by rw [Ideal.mem_comap, y2]; exact Subtype.prop _) (Iwasawa.Adic.sub_C_mem a)) ?_
    rw [Ideal.mem_comap, y1]; exact (comap_eq_max j j hpm).ge (mt MvPowerSeries.isUnit_iff_constantCoeff.2 ha)
  choose Q _ hQ using fun k => exists_speed y (fun n => ‖(t k n).1.1‖) (fun _ => norm_nonneg _) fun n => Ball.mem_max.1 (t k n).2
  have key : ∀ k ≤ l, (centre y).height + k ≤ (Q k).height := fun k hk => by
    induction k with
    | zero =>
      rw [Nat.cast_zero, add_zero]; refine Ideal.height_mono fun a ha => ?_
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (NeZero.ne (p : F))) (Ball.mem_max.1 ha)
      simp only [hQ, t0]; exact ⟨m, ((Ball.hasLim fun n => y n a).tendsto_norm.pow m).eventually_le_const hm⟩
    | succ k ih =>
      have lt (m n) (h : m ≤ n + 1) : ‖(t k n).1.1‖ < ‖(t (k + 1) n).1.1‖ ^ m := by
        rw [ts]; exact (hs2 n _).trans_le (pow_le_pow_of_le_one (norm_nonneg _) (Ball.norm_le _) h)
      rw [Nat.cast_succ, ← add_assoc]
      refine (add_le_add_left (ih (by omega)) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime (SetLike.lt_iff_le_and_exists.2
        ⟨fun a ha => (hQ _ _).2 (((hQ _ _).1 ha).imp fun m h => h.mono fun n h => h.trans (by simpa using (lt 1 n (by omega)).le)),
          .X ⟨k, hk⟩, (hQ _ _).2 ⟨1, .of_forall (by simp [y2])⟩, fun h => ?_⟩))
      obtain ⟨m, h⟩ := (hQ _ _).1 h
      obtain ⟨n, h, hn⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop m))).exists
      rw [y2] at h; exact (lt m n (by omega)).not_ge h
  have d := Ideal.height_le_ringKrullDim_of_ne_top (I := Q l) Ideal.IsPrime.ne_top'
  rw [CA.ringKrullDim_mvPowerSeries, IsPrincipalIdealRing.ringKrullDim_eq_one O (IsDiscreteValuationRing.not_isField O), Fintype.card_fin] at d
  exact WithTop.le_of_add_le_add_right (ENat.coe_ne_top l) ((key l le_rfl).trans (WithBot.coe_le_coe.1 d))

variable [IsDomain A] (f : MvPowerSeries (Fin l) O →+* A) (hi : Function.Injective f) (hf : f.Finite)
include hi hf
lemma exists_generic (g : A) : ∃ x : ℕ → A →+* Ball F, (∀ n, IsRootPt p j ((x n).comp f)) ∧ Function.Injective (limPt x) ∧
    (centre x).height ≤ 1 ∧ ∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → g ∈ centre x → g ∈ P := by
  obtain ⟨y, hy, h1⟩ := exists_steep hp j l
  algebraize [f]
  have : FaithfulSMul (MvPowerSeries (Fin l) O) A := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have hg : IsIntegral (MvPowerSeries (Fin l) O) g := hf.to_isIntegral g
  have hm := minpoly.monic hg
  have hx (n) : ∃ x : A →+* Ball F, x.comp f = y n ∧ ∀ i < (minpoly (MvPowerSeries (Fin l) O) g).natDegree, x g ∣ y n ((minpoly _ g).coeff i) := by
    obtain ⟨a, h, k⟩ := Ball.exists_root (hm.map (y n)) (by rw [hm.natDegree_map]; exact minpoly.natDegree_pos hg)
    rw [Polynomial.eval_map] at h
    have h0 : (minpoly (MvPowerSeries (Fin l) O) g).eval₂ f g = 0 := minpoly.aeval _ g
    obtain ⟨x, e⟩ := Ball.exists_extend (AdjoinRoot.lift f g h0)
      ((injective_iff_map_eq_zero _).2 (AdjoinRoot.mk_surjective.forall.2 fun q h => AdjoinRoot.mk_eq_zero.2 (minpoly.isIntegrallyClosed_dvd hg h)))
      (.tower_top (AdjoinRoot.of _) _ (by rw [AdjoinRoot.lift_comp_of]; exact hf.to_isIntegral)) (AdjoinRoot.lift (y n) a h)
    obtain rfl : x g = a := by simpa using e (AdjoinRoot.root _)
    exact ⟨x, RingHom.ext fun s => by simpa using e (AdjoinRoot.of _ s), by simpa [hm.natDegree_map] using k⟩
  choose x e hx using hx
  obtain rfl := funext e
  have h2 : (centre x).height ≤ 1 := (CA.height_comap_of_isIntegral f hf.to_isIntegral hi _).ge.trans h1
  refine ⟨x, hy, ?_, h2, fun P hP hpP hc => ?_⟩
  · have := RingHom.ker_isPrime (limPt x)
    rw [RingHom.injective_iff_ker_eq_bot]; by_contra k
    have z := (eq_of_height_le_one k (Ideal.ker_le_comap _) h2).ge (natCast_mem_centre hp x)
    rw [RingHom.mem_ker, map_natCast] at z
    exact NeZero.ne (p : Ultra F) (congrArg Subtype.val z)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let G := RingHom.ker (MvPowerSeries.map (σ := Fin l) (residue O))
  have : G.IsPrime := RingHom.ker_isPrime _
  have hG (P : Ideal A) [P.IsPrime] (h : (p : A) ∈ P) : G ≤ P.comap f := fun a ha => by
    have d (m) : ϖ ∣ a.coeff m := Ideal.mem_span_singleton.1 (hϖ.maximalIdeal_eq.le ((residue_eq_zero_iff _).1 (congrArg (MvPowerSeries.coeff m) ha)))
    obtain ⟨c, hc⟩ : ∃ c : MvPowerSeries (Fin l) O, ∀ m, a.coeff m = ϖ * c.coeff m := ⟨fun m => (d m).choose, fun m => (d m).choose_spec⟩
    rw [show a = .C ϖ * c by ext; simp [hc]]
    exact Ideal.mul_mem_right _ _ ((comap_eq_max j (f.comp MvPowerSeries.C) h).ge hϖ.not_isUnit)
  have eG := eq_of_height_le_one ((Submodule.ne_bot_iff G).2 ⟨.C ϖ, by simp [G, (residue_eq_zero_iff ϖ).2 hϖ.not_isUnit],
    fun h => hϖ.ne_zero (by simpa using congrArg MvPowerSeries.constantCoeff h)⟩) (hG _ (natCast_mem_centre hp x)) h1
  exact hP.mem_of_pow_mem _ (Ideal.map_le_iff_le_comap.2 (hG P hpP)
    (Polynomial.IsWeaklyEisensteinAt.pow_natDegree_le_of_aeval_zero_of_monic_mem_map («𝓟» := G)
      ⟨fun {i} hi => eG.ge (Ideal.mem_of_dvd (maximalIdeal _) (map_dvd Ball.lim (pi_dvd_iff.2 fun n => hx n i hi)) hc)⟩ (minpoly.aeval _ g) hm _ le_rfl))

theorem exists_centred (P : Ideal A) [hP : P.IsPrime] (h1 : P.height = 1) (hpP : (p : A) ∈ P) :
    ∃ x : ℕ → A →+* Ball F, (∀ n, IsRootPt p j ((x n).comp f)) ∧ Function.Injective (limPt x) ∧ centre x = P := by
  classical
  have : IsNoetherianRing A := by algebraize [f]; exact .of_finite (MvPowerSeries (Fin l) O) A
  let s := (Ideal.finite_minimalPrimes_of_isNoetherianRing A (.span {(p : A)})).toFinset.filter (¬ · ≤ P)
  obtain ⟨g, hg, hgP⟩ := SetLike.not_le_iff_exists.1 (mt (hP.inf_le' (s := s) (f := id)).1 fun ⟨_, h, k⟩ => (Finset.mem_filter.1 h).2 k)
  obtain ⟨x, hx, hinj, h2, h3⟩ := exists_generic hp j f hi hf g
  have := ((Ball F).subtype.comp (x 0)).charZero
  have ne {Q : Ideal A} (h : (p : A) ∈ Q) : Q ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨p, h, NeZero.ne _⟩
  refine ⟨x, hx, hinj, eq_of_height_le_one (ne (natCast_mem_centre hp x)) ?_ h1.le⟩
  by_contra k
  refine hgP (h3 P hP hpP (Finset.inf_le (f := id) (s := s) (b := centre x) (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, k⟩) hg))
  exact ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_centre hp x)⟩, fun Q ⟨_, h⟩ le =>
    (eq_of_height_le_one (ne (h (Ideal.mem_span_singleton_self _))) le h2).ge⟩
end ArtinSoluble.T
