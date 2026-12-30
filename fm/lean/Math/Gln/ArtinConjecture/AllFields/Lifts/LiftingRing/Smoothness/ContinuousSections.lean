import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.FiniteExtension
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.GaloisLifts.LiftingRing.LiftSmoothness
open ArtinSoluble ArtinSoluble.CA Gal Function IsLocalRing Topology
variable (p : ℕ) [Fact p.Prime] {A B R R' T X Y : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing R'] [TopologicalSpace T]
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]

theorem exists_section [IsCNL A] (π : X →ₗ[A] Y) (su : Surjective π) {h : T → Y} (c : IsCont A h) :
    ∃ s : Y → X, (∀ t, π (s (h t)) = h t) ∧ IsCont A fun t => s (h t) := by
  obtain ⟨N, fg, mem, c⟩ := c
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  rw [ringJacobson_eq_maximalIdeal] at c
  have : ∀ n : ℕ, ∀ y ∈ maximalIdeal A ^ n • N, ∃ a : Fin m → A, (∀ i, a i ∈ maximalIdeal A ^ n) ∧ ∑ i, a i • v i = y := fun n y k => by
    rw [← hv, Submodule.mem_ideal_smul_span_iff_exists_sum] at k
    obtain ⟨a, k, e⟩ := k
    exact ⟨a, k, by rwa [Finsupp.sum_fintype _ _ (by simp)] at e⟩
  choose! L L1 L2 using this
  let r (n : ℕ) (y : Y) : Y := (Submodule.Quotient.mk (p := maximalIdeal A ^ n • N) y).out
  have hr (n y) : r n y - y ∈ maximalIdeal A ^ n • N := (Submodule.Quotient.eq _).1 (Submodule.Quotient.mk_out _)
  obtain ⟨s, s0, s1⟩ : ∃ s : Y → ℕ → Fin m → A, (∀ y, s y 0 = 0) ∧ ∀ y n, s y (n + 1) = s y n + L n (r (n + 1) y - ∑ i, s y n i • v i) :=
    ⟨fun y => Nat.rec 0 fun n a => a + L n (r (n + 1) y - ∑ i, a i • v i), fun _ => rfl, fun _ _ => rfl⟩
  have st {n : ℕ} {y z} (k : z - y ∈ maximalIdeal A ^ n • N) : r (n + 1) y - z ∈ maximalIdeal A ^ n • N := by
    simpa using sub_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ) (hr (n + 1) y)) k
  have near {y} (k : y ∈ N) (n) : ∑ i, s y n i • v i - y ∈ maximalIdeal A ^ n • N := by
    induction n with
    | zero => simpa [s0]
    | succ n ih => simpa [s1, add_smul, Finset.sum_add_distrib, L2 n _ (st ih)] using hr (n + 1) y
  have : ∀ y ∈ N, ∀ i, ∃ a, ∀ n, s y n i - a ∈ maximalIdeal A ^ n := fun y k i => by
    simpa [SModEq.sub_mem] using IsPrecomplete.prec' (I := maximalIdeal A) (s y · i)
      ((AdicCompletion.isAdicCauchy_iff (maximalIdeal A) A (s y · i)).2 fun n => by simpa [SModEq.sub_mem, s1] using L1 n _ (st (near k n)) i)
  choose! a ha using this
  choose w hw using su
  refine ⟨fun y => ∑ i, a y i • w (v i), fun t => sub_eq_zero.1 (IsCont.krull fg fun n => ?_),
    IsCont.sum _ fun i _ => IsCont.smul (f := fun t => a (h t) i) (isCont_self_iff.2 fun n t => ?_) (.const _)⟩
  · simpa [ringJacobson_eq_maximalIdeal, hw, sub_smul] using sub_mem (near (mem t) n)
      (sum_mem (t := .univ) fun i _ => Submodule.smul_mem_smul (ha _ (mem t) i n) (hv.le (Submodule.subset_span ⟨i, rfl⟩)))
  have : ∀ᶠ u in 𝓝 t, s (h u) n = s (h t) n := by
    induction n with
    | zero => simp [s0]
    | succ n ih =>
      filter_upwards [ih, c (n + 1) t] with u e k
      simp only [s1, e, r, (Submodule.Quotient.eq _).2 k]
  exact this.mono fun u e => by simpa [e] using sub_mem (ha _ (mem t) i n) (ha _ (mem u) i n)

variable (A) in
theorem finite_res [IsLocalRing A] [ResFin p A] : Finite (ResidueField A) := by
  have := ResFin.finite p A; rwa [ringJacobson_eq_maximalIdeal] at this

theorem resFin_of [IsLocalRing A] [IsLocalRing B] [ResFin p A] (f : A →+* B) [IsLocalHom f] (h : ∀ y, ∃ a, IsNilpotent (y - f a)) : ResFin p B := by
  have := finite_res p A
  refine ⟨?_, fun u => ResFin.p_mem p A (.of_map f _ (by simpa))⟩
  rw [ringJacobson_eq_maximalIdeal]
  exact .of_surjective (ResidueField.map f) (residue_surjective.forall.2 fun y => (h y).elim fun a n => ⟨residue A a, (Ideal.Quotient.eq.2 n.not_isUnit).symm⟩)

theorem exists_factor [IsLocalRing A] [IsCNL B] [ResFin p B] [Nontrivial R] {f : A →+* R} {g : B →+* R} (le : f.range ≤ g.range) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (s : B →+* C) (φ : A →+* C) (j : C →+* R), Surjective s ∧ IsLocalHom φ ∧ g = j.comp s ∧ f = j.comp φ := by
  have su := g.rangeRestrict_surjective
  have := isCNL_of_surjective_of_nontrivial _ su
  have := IsLocalHom.of_surjective _ su
  have := resFin_of p g.rangeRestrict (su.forall.2 fun a => ⟨a, by simp⟩)
  have := finite_res p g.range
  have lo (φ : A →+* g.range) : IsLocalHom φ := ⟨fun a u => by
    obtain ⟨m, m0, e⟩ := (u.map (residue _)).isOfFinOrder.exists_pow_eq_one
    refine (isUnit_pow_iff m0.ne').1 ((isUnit_or_isUnit_one_sub_self _).resolve_right fun u => ((u.map φ).map (residue _)).ne_zero ?_)
    simp only [map_sub, map_one, map_pow, e, sub_self]⟩
  exact ⟨g.range, _, ‹_›, _, f.codRestrict g.range fun a => le ⟨a, rfl⟩, g.range.subtype, su, lo _, rfl, rfl⟩

theorem cont_mono [IsLocalRing A] [IsCNL B] [ResFin p B] [Nontrivial R] {_ : Algebra A R} {_ : Algebra B R} {h : T → R} (c : IsCont A h)
    (le : (algebraMap A R).range ≤ (algebraMap B R).range) : IsCont B h := by
  obtain ⟨C, _, _, s, φ, j, su, _, a, e⟩ := exists_factor p le
  let _ := s.toAlgebra; let _ := φ.toAlgebra; let _ := j.toAlgebra
  have : IsScalarTower A C R := .of_algebraMap_eq' e
  have : IsScalarTower B C R := .of_algebraMap_eq' a
  exact (Det.isCont_surj (A := B) (B := C) su).2 (c.extend (IsCont.jacobson_le φ))

theorem enlarge [IsCNL A] [ResFin p A] [Algebra A R] [Nontrivial R] {s : Set R} (fs : s.Finite) (sN : s ⊆ nilradical R) :
    ∃ (B : Subalgebra A R) (_ : IsCNL B) (_ : ResFin p B), s ⊆ B ∧ (∀ y ∈ B, ∃ a, IsNilpotent (y - algebraMap A R a)) ∧
      ∀ {T : Type} [TopologicalSpace T] {h : T → R}, IsCont A h ↔ IsCont B h := by
  obtain ⟨B, sub, fin, near⟩ : ∃ B : Subalgebra A R, s ⊆ B ∧ Module.Finite A B ∧ ∀ y ∈ B, ∃ a, IsNilpotent (y - algebraMap A R a) := by
    have le : Algebra.adjoin A s ≤ (⊥ : Subalgebra A _).comap (Ideal.Quotient.mkₐ A (nilradical R)) := Algebra.adjoin_le fun x m => by
      rw [SetLike.mem_coe, Subalgebra.mem_comap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (sN m)]; exact zero_mem _
    exact ⟨_, Algebra.subset_adjoin, Algebra.finite_adjoin_of_finite_of_isIntegral fs fun x m => Univ.integral_of_nil (sN m),
      fun y m => (Algebra.mem_bot.1 ((Subalgebra.mem_comap ..).1 (le m))).imp fun a e => Ideal.Quotient.eq.1 e.symm⟩
  have nl (x : B) : ∃ a, IsNilpotent (x - algebraMap A B a) := (near x x.2).imp fun a n => (IsNilpotent.map_iff (f := B.val) Subtype.val_injective).1 n
  have : IsLocalRing B := .of_isUnit_or_isUnit_one_sub_self fun x => by
    obtain ⟨a, nl⟩ := nl x
    refine (isUnit_or_isUnit_one_sub_self a).imp (fun u => ?_) fun u => ?_
    · simpa using nl.isUnit_add_left_of_commute (u.map (algebraMap A B)) (.all _ _)
    · simpa using nl.neg.isUnit_add_left_of_commute (u.map (algebraMap A B)) (.all _ _)
  have fi := RingHom.finite_algebraMap.2 fin
  have lo : IsLocalHom (algebraMap A B) := ((local_hom_TFAE _).out 1 3).2 (Ideal.le_radical.trans (radical_map_maximalIdeal fi.to_isIntegral).le)
  have := isCNL_of_finite_of_isLocalRing _ fi
  exact ⟨B, this, resFin_of p _ nl, sub, near, by intros; exact ⟨(·.extend (IsCont.jacobson_le _)), L.KuriharaNumbers.Fn.isCont_of_finite⟩⟩

variable {p} {n : ℕ} {E : ImagQuad p} {F : Fld E} {b : Base F} {S : F.Lev}

def IsPDivisibleElement (g : F.G) : Prop := ∀ a : ℕ, ∃ h, h ^ p ^ a = g

theorem kills_clKer {N : Type} [CommGroup N] (χ : F.G →* N) (cl : IsClosed {g | χ g = 1}) (dv : ∀ g, IsPDivisibleElement g → χ g ^ p = 1)
    (unr : ∀ g ∈ inertiaOff F.G S.set, χ g = 1) : ∀ g ∈ clKer F.G S.set, χ g = 1 := fun g m => by
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨χ.ker, cl⟩).ge (Subgroup.mem_sInf.2 fun U ⟨o, le⟩ => Subgroup.mem_sInf.1 m U
    ⟨o, (Abelianization.commutator_subset_ker χ).trans le, ?_, fun w n g i => le (unr g ⟨w, n, i⟩)⟩)
  obtain ⟨a, h⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact (V := fun a : ℕ => Set.range fun g : F.G => g ^ p ^ a) (U := (· ^ p) ⁻¹' U)
    (antitone_nat_of_succ_le (f := fun a : ℕ => Set.range fun g : F.G => g ^ p ^ a)
      fun a => Set.range_subset_iff.2 fun g => ⟨g ^ p, by simp only [pow_succ', pow_mul]⟩).directed_ge
    (fun _ => isCompact_range (continuous_pow _)) fun g m =>
      (o.preimage (continuous_pow _)).mem_nhds (le ((map_pow χ _ _).trans (dv g (Set.mem_iInter.1 m))))
  exact ⟨a + 1, fun g => by rw [pow_succ, pow_mul]; exact h ⟨g, rfl⟩⟩

theorem IsPDivisibleElement.r {g : F.G} (d : IsPDivisibleElement g) : ∀ w ∈ b.null, b.r w g = 0 := by
  obtain ⟨a, h⟩ := b.exists_pow
  obtain ⟨g, rfl⟩ := d a
  exact b.mem_ker.1 (h g)

theorem IsPDivisibleElement.x {g : F.G} (d : IsPDivisibleElement g) (f : 𝒴 n b S →+* R) : (pt f).x g = 1 := by
  have k (m : ℕ) : ((universalLift n b S).x g).map (Ideal.Quotient.mk (maximalIdeal _ ^ m)) = El.map (Ideal.Quotient.mk _) 1 := by
    obtain ⟨a, h⟩ := (Nil.nil_of_loc (isLocLift_universalLift n b S) (Ideal.Quotient.mk (maximalIdeal _ ^ m)) Ideal.mk_ker.ge).galPExt.pow_mem
    obtain ⟨g, rfl⟩ := d a
    obtain ⟨x, k, e⟩ := h g g.2
    obtain rfl : x = g ^ p ^ a := Subtype.ext e
    exact k.2.trans (El.map_one _).symm
  have sep {x y : 𝒴 n b S} (h : ∀ m : ℕ, Ideal.Quotient.mk (maximalIdeal _ ^ m) x = Ideal.Quotient.mk _ y) : x = y :=
    (IsHausdorff.eq_iff_smodEq (I := maximalIdeal (𝒴 n b S))).2 fun m => by rw [smul_eq_mul, Ideal.mul_top]; exact h m
  refine (congrArg (El.map f) (?_ : (universalLift n b S).x g = 1)).trans (El.map_one f)
  exact El.ext (Matrix.ext fun i l => sep fun m => congrArg (·.y i l) (k m)) (funext fun j => sep fun m => congrArg (·.e j) (k m))

theorem isLift_range [IsCNL A] [ResFin p A] [Nontrivial R] [Algebra A R] (f : 𝒴 n b S →+* R) (le : f.range ≤ (algebraMap A R).range) :
    IsLift b S A (pt f) := let _ := f.toAlgebra
  { isLift_pt f with cont_y := fun i k => cont_mono p ((isLift_pt f).cont_y i k) le, cont_e := fun j => cont_mono p ((isLift_pt f).cont_e j) le }

theorem exists_point [IsCNL A] [ResFin p A] [Nontrivial R'] [Algebra A R] {P : GPt F n R} (h : IsLift b S A P) (π : R →+* R') {f : 𝒴 n b S →+* R'}
    (nil : ∀ a, π a = 0 → IsNilpotent a) (le : f.range ≤ (π.comp (algebraMap A R)).range) (e : P.map π = pt f) : ∃ g, pt g = P ∧ π.comp g = f := by
  obtain ⟨C, _, _, s, φ, j, su, _, c, rfl⟩ := exists_factor p le
  exact h.exists_lift s su φ j π nil c e
end ArtinAllFields.GaloisLifts.LiftingRing.LiftSmoothness
