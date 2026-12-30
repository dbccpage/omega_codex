import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.InducedSpace.Basic
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.InducedSpace₂
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa Topology Function Space
variable {p N : ℕ} {K R Q : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {S : Set (Pl K)} {θ : Torus N K →* Equiv.Perm Q}
  {χ : Torus N K →* Rˣ} {f : GA K N → Q → R}

theorem ind_iff : (∀ x, (fun a => f (x * part S a)) ∈ ind X S (permRep θ χ)) ↔
    ∀ a q b t, X.IsTri b t → χ (part S ∘ t) * f (a * part S b) q = f a (θ (part S ∘ t) q) :=
  ⟨fun h a q b t k => by simpa [part_part] using congrFun (h a b t k 1) (θ (part S ∘ t) q),
    fun h x b t k a => funext fun q => by simpa [part_part, mul_assoc] using h (x * part S a) ((θ (part S ∘ t)).symm q) b t k⟩

theorem inducedCoefficient_apply_mul_stabilizer (hf : f ∈ inducedCoefficientModule X S θ χ) (a : GA K N) (h : standardFlagStabilizer p N S) (q) : χ (stabilizerDiagonal X S h) * f (a * h) q = f a (θ (stabilizerDiagonal X S h) q) := by
  have := ind_iff.1 hf.1 a q _ _ (isTri_tor X ⟨part S h.1, h.2.1⟩)
  rw [← hf.2.1 _ (mem_stb_iff_part_mem.1 h.2).2] at this
  simp only [part_part, Set.inter_self, mul_assoc, part_mul_compl] at this
  exact this

theorem isLocallyConstant_of_mem_sch (hf : f ∈ inducedCoefficientModule X S θ χ) (q) : IsLocallyConstant (f · q) := (Ind.lc_of_smooth hf.2.2.1).comp (· q)

theorem mem_supp (hf : f ∈ inducedCoefficientModule X S θ χ) (a q) : mk X S θ a q ∈ supp X S θ f ↔ f a q ≠ 0 := by
  refine ⟨fun ⟨b, r, e, n⟩ => ?_, fun n => ⟨a, q, rfl, n⟩⟩
  obtain ⟨h, rfl, rfl⟩ := mk_eq.1 e
  rwa [← inducedCoefficient_apply_mul_stabilizer hf, Ne, Units.mul_right_eq_zero]

theorem isClopen_supp (hf : f ∈ inducedCoefficientModule X S θ χ) : IsClopen (supp X S θ f) := by
  refine ⟨⟨isOpen_iff.2 fun q => ?_⟩, isOpen_iff.2 fun q => ?_⟩ <;> simp only [Set.mem_compl_iff, mem_supp hf]
  exacts [isLocallyConstant_of_mem_sch hf q {x | ¬ x ≠ 0}, isLocallyConstant_of_mem_sch hf q {x | x ≠ 0}]

variable [Fact p.Prime]

theorem exists_evG_eq_one_of_neat (h : IsNeatAction p S θ) {g : GA K N} (e : g ^ p = 1) {a q} (fix : mk X S θ (g * a) q = mk X S θ a q) : ∃ v ∈ S, evG v g = 1 := by
  obtain ⟨k, hk, fx⟩ := mk_eq.1 fix
  obtain ⟨b, hb, fx⟩ : ∃ b : borel₂ N K, b.1 = part S (MulAut.conj a⁻¹ g) ∧ θ (part S ∘ tor X b) q = q :=
    ⟨⟨part S k.1, k.2.1⟩, congrArg (part S) (by simp [mul_assoc, hk]), fx⟩
  have bp : b ^ p = 1 := Subtype.ext (by simp only [Subgroup.coe_pow, hb, ← map_pow, e, map_one, Subgroup.coe_one])
  obtain ⟨v, hv, one⟩ := h _ q (by rw [← map_pow, bp, map_one]) fx
  have d (i) : evU v (dg i b) = 1 := by
    have : evU v (mix X.P ((dg i b)⁻¹, dg i b)) = 1 := Units.ext (one i)
    by_cases m : v ∈ X.P <;> simpa [m] using this
  have pw (n : ℕ) (i j) : ((evG v b.1).val ^ n) i j = ev v ((b ^ n).1.val i j) := by rw [← Units.val_pow_eq_pow_val, ← map_pow]; rfl
  have dn (n : ℕ) (i) : ev v ((b ^ n).1.val i i) = 1 := congrArg Units.val (show evU v (dg i (b ^ n)) = 1 by simp only [map_pow, d, one_pow])
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have u : IsUnit (∑ n ∈ .range p, (evG v b.1).val ^ n) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular]
    · simp only [Matrix.sum_apply, pw, dn]; simp [NeZero.ne p]
    · intro i j l
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun n _ => by rw [pw, (b ^ n).2 l, map_zero]
  have b1 : evG v b.1 = 1 := by
    rw [← Units.val_eq_one, ← sub_eq_zero, ← u.mul_right_eq_zero, geom_sum_mul, ← Units.val_pow_eq_pow_val, ← map_pow, ← Subgroup.coe_pow, bp]
    simp
  rw [hb, evalGL_part, if_pos hv, MulAut.conj_apply, map_mul, map_mul, map_inv _ a⁻¹, conj_eq_one_iff] at b1
  exact ⟨v, hv, b1⟩

theorem eq_one_of_evG_emb_eq_one (v) {γ : GeneralLinearOver K N} (b1 : evG v (X.emb γ) = 1) : γ = 1 := by
  rw [evalGL_emb, map_eq_one_iff (Matrix.GeneralLinearGroup.map (n := Fin N) (algebraMap K (v.adicCompletion K)))
      (Units.map_injective (Matrix.map_injective (algebraMap K _).injective))] at b1
  split_ifs at b1
  exacts [by simpa using congrArg inverseTranspose₇ b1, b1]

theorem eq_one_of_pow_eq_one_of_fixed_point (h : IsNeatAction p S θ) {γ : GeneralLinearOver K N} (e : γ ^ p = 1) {a q} (fix : mk X S θ (X.emb γ * a) q = mk X S θ a q) : γ = 1 :=
  (exists_evG_eq_one_of_neat h (by rw [← map_pow, e, map_one]) fix).elim fun v k => eq_one_of_evG_emb_eq_one v k.2

open Classical in
theorem lattice_mem (x : Lat p N S) : (fun (a : GA K N) (_ : Q) => if (a : Lat p N S) = x then (1 : R) else 0) ∈ inducedCoefficientModule X S θ (1 : _ →* Rˣ) := by
  refine ⟨fun y b t _ a => funext fun q => by simp only [permRep_apply, lat_left]; simp, fun u h a => ?_, ?_, ?_⟩
  · simp only [QuotientGroup.mk_mul_of_mem a (Subgroup.mem_comap.2 (part_mem_cong Sᶜ (part_mem_cong Sᶜ h)))]
  · filter_upwards [(stabilizer_isOpen (GA K N) x).mem_nhds (Subgroup.one_mem _)] with g (h : g • x = x) a
    have : ((g * a : GA K N) : Lat p N S) = g • x ↔ (a : Lat p N S) = x := smul_left_cancel_iff g (x := (a : Lat p N S))
    simp only [← this, h]
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨_, (isCompact_cong (p := p)).image (continuous_const_mul (part Sᶜ x)),
    fun a n => funext fun q => if_neg fun e => n ⟨_, lat_iff.1 e.symm, by simp⟩⟩

variable [Finite Q]

theorem compact_supp (hf : f ∈ inducedCoefficientModule X S θ χ) : IsCompact (supp X S θ f) := by
  obtain ⟨C, c, z⟩ := hf.2.2.2
  refine (proper_lat (c.image QuotientGroup.continuous_mk)).of_isClosed_subset (isClopen_supp hf).1 ?_
  rintro _ ⟨a, q, rfl, n⟩
  exact ⟨part Sᶜ a, by_contra fun h => n (congrFun (z a h) q), by rw [lat_of, lat_iff]; simp [part_part]⟩

theorem mul_mem_inducedCoefficientModule (sm : Smooth S θ) {φ : Space X S θ → R} (hφ : IsLocallyConstant φ) (hf : f ∈ inducedCoefficientModule X S θ χ) :
    (fun a q => φ (mk X S θ a q) * f a q) ∈ inducedCoefficientModule X S θ χ := by
  refine ⟨(ind_iff (f := fun a q => φ (mk X S θ a q) * f a q)).2 fun a q b t k => by rw [mk_flag k, mul_left_comm, ind_iff.1 hf.1 a q b t k],
    fun u h a => by simp only [mk_lat h, hf.2.1 u h], ?_, hf.2.2.2.imp fun C h => ⟨h.1, fun a n => funext fun q => by simp [h.2 a n]⟩⟩
  filter_upwards [hf.2.2.1, eventually_left sm hφ (compact_supp hf)] with x h k a
  funext q
  by_cases z : f a q = 0
  · simp only [h, z, mul_zero]
  · rw [h, k a q ⟨a, q, rfl, z⟩]

theorem mem_inducedCoefficientModule_one_iff (sm : Smooth S θ) : f ∈ inducedCoefficientModule X S θ (1 : _ →* Rˣ) ↔
    ∃ φ : Space X S θ → R, IsLocallyConstant φ ∧ HasCompactSupport φ ∧ ∀ a q, φ (mk X S θ a q) = f a q := by
  constructor
  · intro hf
    obtain ⟨φ, e⟩ : ∃ φ : Space X S θ → R, ∀ a q, φ (mk X S θ a q) = f a q := ⟨fun y => f (Quot.out y).2 (Quot.out y).1,
      fun a q => congr_mk f (by simpa using ind_iff.1 hf.1) (fun a q u h => congrFun (hf.2.1 u h a) q) (mk_out (mk X S θ a q))⟩
    refine ⟨φ, lc_of (by simpa only [e] using isLocallyConstant_of_mem_sch hf), .intro' (compact_supp hf) (isClopen_supp hf).1 fun y n => ?_, e⟩
    obtain ⟨a, q, rfl⟩ := mk_surjective y
    rwa [mem_supp hf, not_not, ← e] at n
  rintro ⟨φ, lc, c, e⟩
  have fin := (IsCompact.image c continuous_lat).finite_of_discrete
  convert mul_mem_inducedCoefficientModule sm lc (Submodule.sum_mem _ fun x (_ : x ∈ fin.toFinset) => lattice_mem x) using 1
  funext a q
  rw [← e]
  by_cases z : φ (mk X S θ a q) = 0
  · rw [z, zero_mul]
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem _ (fin.mem_toFinset.2 ⟨_, subset_tsupport φ z, lat_of a q⟩), if_pos rfl, mul_one]
  exact fun x _ n => if_neg n.symm

end ArtinAllFields.SphereSpectrum.SmithTheory.InducedSpace₂
