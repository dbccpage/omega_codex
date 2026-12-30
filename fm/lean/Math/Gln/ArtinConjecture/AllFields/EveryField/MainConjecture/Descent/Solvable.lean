import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Main
noncomputable section
namespace ArtinAllFields.EF.MC.FlagPathCongruence
open ArtinSoluble Gal Gal.Framed Filter DiscreteCohomology Dual
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n a t c : ℕ} {R B : Type} [CommRing R] [CommRing B] [Algebra ℤ_[p] R] {S : F.Lev}

theorem solv_uniform [Finite R] {ρ : F.G →* Mat n R} (sρ : IsLocallyConstantOfLevel S.set ρ) (tors : (p : R) ^ a = 0) {b : ℕ}
    (hs : ∀ y : Mat n R, (b : R) • y ∈ Submodule.span R (ρ '' {g | F.ε g = 1})) (ht : F.q * b ^ 3 ∣ t) :
    ∃ T, S ≤ T ∧ (∀ w ∈ T.primes \ S.primes, Fresh w S) ∧ ∀ (B : Type) [CommRing B] [Finite B] (ι : R →+* B) (σ : F.G →* Mat n B),
      (∀ g, σ g = ι.mapMatrix (ρ g)) → (∀ y : Mat n B, (b : B) • y ∈ Submodule.span B (σ '' {g | F.ε g = 1})) → Solv S T σ (t * t) := by
  have dv (B : Type) [CommRing B] : (F.q : B) * (b : B) ^ 3 ∣ t := by simpa using Nat.cast_dvd_cast (α := B) ht
  have tR (x : R) : p ^ a • x = 0 := by simp [tors]
  have tM (m : Mat n R) : p ^ a • m = 0 := Matrix.ext fun i j => tR _
  obtain ⟨ρ', hB⟩ := exists_dual (ρ := Framed.ad ρ) ⟨inferInstance, sρ.ad.smooth, a, tM⟩ tM
  have := finite_Z1S hB.right S.isLevel.1
  choose w h1 h2 l hl using fun y : {y : Z1S ρ' S.set // t • y.1 ∉ B1 ρ' ⊤} => Framed.exists_prime sρ hB tR hs (dv R) isFrobeniusDense_univ y.1.2 y.2
  obtain ⟨T, hT⟩ := Framed.exists_lev S (Set.finite_range w).toFinset
  have le : S ≤ T := primes_subset.1 (hT ▸ Finset.subset_union_right)
  have new : ∀ v, v ∈ T.primes \ S.primes ↔ v ∈ Set.range w := fun v => by
    rw [hT, Finset.union_sdiff_right, Finset.mem_sdiff, Set.Finite.mem_toFinset, and_iff_left_iff_imp]
    rintro ⟨y, rfl⟩; exact (h2 y).notMem
  have fresh : ∀ v ∈ T.primes \ S.primes, Fresh v S := fun v hv => by
    obtain ⟨y, rfl⟩ := (new v).1 hv; exact h2 y
  refine ⟨T, le, fresh, fun B _ _ ι σ e hs' => ?_⟩
  let _ := (ι.comp (algebraMap ℤ_[p] R)).toAlgebra
  have sσ : IsLocallyConstantOfLevel S.set σ := (sρ.comp _).congr e
  have tB (x : B) : p ^ a • x = 0 := by rw [← one_mul x, ← smul_mul_assoc, ← ι.map_one, ← map_nsmul, tR, map_zero, zero_mul]
  have tN (m : Mat n B) : p ^ a • m = 0 := Matrix.ext fun i j => tB _
  obtain ⟨σ', hC⟩ := exists_dual (ρ := Framed.ad σ) ⟨inferInstance, sσ.ad.smooth, a, tN⟩ tN
  refine solv_of_kill sσ hC le fresh fun y hy h0 => not_not.1 fun h => ?_
  rw [mul_nsmul] at h
  obtain ⟨v, -, fr, k, hk⟩ := Framed.exists_prime sσ hC tB hs' (dv B) isFrobeniusDense_univ (nsmul_mem hy t) h
  obtain ⟨L, hL⟩ : ∃ L : Mat n R →+ Mat n B, ∀ m, L m = k • ι.mapMatrix m := ⟨k • ι.mapMatrix.toAddMonoidHom, fun _ => rfl⟩
  have m : (fun g => (y g).comp L) ∈ Z1S ρ' S.set := by
    refine ⟨⟨((sm_of_mem_Z1S hy).comp (·.comp L)).smoothOn _, fun g h _ _ => AddMonoidHom.ext fun m => ?_⟩, fun w a g b => by simp [hy.2 w a g b]⟩
    simp only [hy.1.2 g h trivial trivial, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, ArtinSoluble.R.ModelComparison₂.dual_apply hB, ArtinSoluble.R.ModelComparison₂.dual_apply hC,
      Framed.ad_apply, hL, map_mul, e, mul_smul_comm, smul_mul_assoc]
  obtain ⟨Z, hZ⟩ : t • (fun g => (y g).comp L) ∈ B1 ρ' ⊤ := not_not.1 fun h => hl ⟨⟨_, m⟩, h⟩ (by
    simp only [AddMonoidHom.comp_apply, hL, red_smul, smul_smul, ← e]
    exact h0 _ ((new _).2 ⟨_, rfl⟩) _)
  have := DFunLike.congr_fun (hZ (frob v) trivial) (ρ (frob v))
  rw [AddMonoidHom.sub_apply, ArtinSoluble.R.ModelComparison₂.dual_apply hB, ((isFrob_frob v).isDeep_iff fr.deep.not_wild).1 fr.deep, Units.val_one,
    ← map_pmul hB.left.torsion hB.tors, pmul_eq_smul hB.left.torsion, one_smul, Framed.ad_apply, rep_inv_mul, inv_inv, one_mul, sub_self] at this
  exact hk (by rw [e, ← hL]; exact this)

theorem integral_of_nil [Algebra R B] {x : B} (h : IsNilpotent x) : IsIntegral R x :=
  h.elim fun k e => .of_pow k.succ_pos (by rw [pow_succ, e, zero_mul]; exact isIntegral_zero)

variable [Module.Finite ℤ_[p] R] [Algebra R B] (tors : (p : B) ^ a = 0)
include tors

theorem exists_finite {D : Set B} (f : D.Finite) (h : ∀ x ∈ D, IsIntegral R x) : ∃ C : Subalgebra R B, Finite C ∧ D ⊆ C := by
  have := Algebra.finite_adjoin_of_finite_of_isIntegral f h
  refine ⟨Algebra.adjoin R D, ?_, Algebra.subset_adjoin⟩
  generalize Algebra.adjoin R D = C at *
  let _ := ((algebraMap R C).comp (algebraMap ℤ_[p] R)).toAlgebra
  have : IsScalarTower ℤ_[p] R C := .of_algebraMap_eq' rfl
  have := Module.Finite.trans (R := ℤ_[p]) R C
  exact finite_of_tors (p := p) (a := a) fun x => Subtype.ext (by simp [tors])

theorem exists_finite_mat {D : Set (Mat n B)} (f : D.Finite) (h : ∀ x ∈ D, ∀ i k, IsIntegral R (x i k)) :
    ∃ C : Subalgebra R B, Finite C ∧ ∀ x ∈ D, ∀ i k, x i k ∈ C :=
  (exists_finite tors (f.image2 (fun x (i : _ × _) => x i.1 i.2) Set.finite_univ) (by rintro _ ⟨x, m, i, -, rfl⟩; exact h x m _ _)).imp
    fun _ k => ⟨k.1, fun x m i j => k.2 ⟨x, m, (i, j), trivial, rfl⟩⟩

theorem solv_ring {ρ : F.G →* Mat n B} (sρ : IsLocallyConstantOfLevel S.set ρ) (int : ∀ g i k, IsIntegral R (ρ g i k))
    (hs : ∀ i k, Matrix.single i k ((p : B) ^ c) ∈ Submodule.span R (ρ '' {g | F.ε g = 1})) :
    ∃ T, S ≤ T ∧ (∀ w ∈ T.primes \ S.primes, Fresh w S) ∧ Solv S T ρ (p ^ (2 * (F.q + 3 * c) + 1)) := by
  have inj (C : Subalgebra R B) : Function.Injective (C.val.mapMatrix (m := Fin (n + 1))) := Matrix.map_injective Subtype.val_injective
  have key (C : Subalgebra R B) (h : ∀ g i k, ρ g i k ∈ C) : ∃ σ : F.G →* Mat n C, (∀ g, C.val.mapMatrix (σ g) = ρ g) ∧
      ∀ y : Mat n C, ((p ^ c : ℕ) : C) • y ∈ Submodule.span C (σ '' {g | F.ε g = 1}) := by
    obtain ⟨σ, e⟩ : ∃ σ : F.G → Mat n C, ∀ g, C.val.mapMatrix (σ g) = ρ g := ⟨fun g => .of fun i k => ⟨_, h g i k⟩, fun _ => rfl⟩
    refine ⟨⟨⟨σ, inj C (by simp only [e, map_one])⟩, fun g h => inj C (by simp only [e, map_mul])⟩, e, fun y => ?_⟩
    rw [Matrix.matrix_eq_sum_single y]
    simp only [Finset.smul_sum]
    refine sum_mem fun i _ => sum_mem fun k _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_comm, ← smul_eq_mul, ← Matrix.smul_single]
    refine Submodule.smul_mem _ _ (Submodule.span_subset_span R C _ ((Submodule.apply_mem_span_image_iff_mem_span (f := C.val.mapMatrix.toLinearMap) (inj C)).1 ?_))
    simp only [Set.image_image, AlgHom.toLinearMap_apply, MonoidHom.coe_mk, OneHom.coe_mk, e]
    rw [AlgHom.mapMatrix_apply, Matrix.map_single, map_natCast, Nat.cast_pow]
    exact hs i k
  obtain ⟨C, fC, mC⟩ := exists_finite_mat tors sρ.isLocallyConstant.range_finite (Set.forall_mem_range.2 int)
  rw [Set.forall_mem_range] at mC
  obtain ⟨σ, e, sp⟩ := key C mC
  let _ := ((algebraMap R C).comp (algebraMap ℤ_[p] R)).toAlgebra
  obtain ⟨T, le, fr, H⟩ := solv_uniform (ρ := σ) (S := S) (a := a) (t := p ^ (F.q + 3 * c)) (R := C) (p := p)
    (sρ.imp fun _ h u m g => inj C (by rw [e, e, h u m])) (Subtype.ext (by simpa using tors)) sp (by
      obtain ⟨k, -, hk⟩ := F.q_spec
      rw [pow_add _ F.q, pow_mul', hk]
      exact mul_dvd_mul_right (pow_dvd_pow _ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le) _)
  refine ⟨T, le, fr, fun f u d o => ?_⟩
  have ev (y : Mat n B) : ∀ᶠ D : Finset _ in atTop, y ∈ D := (eventually_ge_atTop {y}).mono fun _ => Finset.singleton_subset_iff.1
  obtain ⟨D, Df, Du, Dd⟩ := ((o.sm.1.eventually (fun k D => ∀ h, k h ∈ D) fun g => (o.sm.2.comp (· g)).eventually (· ∈ ·) fun _ => ev _).and
    ((eventually_all.2 fun v => (o.auxiliary_property₂ v).eventually (· ∈ ·) fun _ => ev _).and (eventually_all.2 fun w => ev (d w)))).exists
  obtain ⟨C₁, f1, m1⟩ := exists_finite_mat (R := R) tors (D.finite_toSet.image (p • ·)) (Set.forall_mem_image.2 fun x _ i k =>
    integral_of_nil ⟨a, by rw [Matrix.smul_apply, nsmul_eq_mul, mul_pow, tors, zero_mul]⟩)
  obtain ⟨C', f', m'⟩ := exists_finite (R := R) tors (Set.Finite.union (s := (C : Set B)) (t := C₁) fC f1) fun x m => m.elim
    (fun m => (IsIntegral.of_finite R (⟨x, m⟩ : C)).map C.val) fun m => (IsIntegral.of_finite R (⟨x, m⟩ : C₁)).map C₁.val
  obtain ⟨τ, e', sp'⟩ := key C' fun g i k => m' (.inl (mC g i k))
  have (x : Mat n B) (m : x ∈ D) : ∃ z, C'.val.mapMatrix z = p • x := ⟨.of fun i k => ⟨_, m' (.inr (m1 _ ⟨x, m, rfl⟩ i k))⟩, rfl⟩
  choose! L hL using this
  have Lf := fun g h => hL _ (Df g h)
  have Lu := fun v g => hL _ (Du v g)
  have Ld := fun w => hL _ (Dd w)
  obtain ⟨k, sk, h1, h2, h3⟩ := H C' (Subalgebra.inclusion fun x m => m' (.inl m)).toRingHom τ (fun g => inj _ ((e' g).trans (e g).symm)) sp'
    (fun g h => L (f g h)) (fun v g => L (u v g)) (fun w => L (d w)) (by
      refine ⟨o.sm.comp _, fun v => (o.auxiliary_property₂ v).comp _, fun g h l => inj _ ?_, fun v g hg h hh => inj _ ?_, fun w => inj _ ?_⟩ <;>
        simp only [map_add, map_sub, map_mul, Lf, Lu, Ld, e', smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_sub] <;> congr 1
      exacts [o.mul g h l, o.frame v g hg h hh, o.chart w])
  rw [pow_succ, two_mul, pow_add _ (F.q + 3 * c)]
  refine ⟨_, sk.comp C'.val.mapMatrix, fun g h => ?_, fun v => ?_, fun w => ?_⟩
  · simpa only [map_nsmul, map_add, map_sub, map_mul, Lf, e', smul_smul] using congrArg C'.val.mapMatrix (h1 g h)
  · obtain ⟨m, h⟩ := h2 v
    exact ⟨C'.val.mapMatrix m, fun g hg => by simpa only [map_nsmul, map_add, map_sub, map_mul, Lu, e', smul_smul] using congrArg C'.val.mapMatrix (h g hg)⟩
  · obtain ⟨η, h⟩ := h3 w
    have (x : C') (y : Mat n C') : C'.val.mapMatrix (x • y) = x.1 • C'.val.mapMatrix y := rfl
    exact ⟨fun i => η i, by simpa only [map_nsmul, map_add, map_sub, map_sum, this, map_pow, map_one, Ld, e', smul_smul] using congrArg C'.val.mapMatrix h⟩

end ArtinAllFields.EF.MC.FlagPathCongruence
