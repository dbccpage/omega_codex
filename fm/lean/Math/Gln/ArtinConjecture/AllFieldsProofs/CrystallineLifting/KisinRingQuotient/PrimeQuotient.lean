import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinAllFieldsProofs.KisinRingPrimeQuotient
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

theorem p_not_mem_min (kr : KisinCrystallineLiftingRing 𝒦 n m E) {𝔮 : Ideal kr.R} (hq : 𝔮 ∈ minimalPrimes kr.R) : (p : kr.R) ∉ 𝔮 := fun h =>
  Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hq |>.ne_of_mem h
    (mem_nonZeroDivisors_iff_right.2 fun r z => kr.flat r (by rwa [mul_comm])) rfl

theorem charZero_quot (kr : KisinCrystallineLiftingRing 𝒦 n m E) [FiniteDimensional ℚ_[p] E] (P : Ideal kr.R) [P.IsPrime] (hp : (p : kr.R) ∉ P) :
    CharZero (kr.R ⧸ P) :=
  charZero_of_injective_ringHom (IntegerSubring₂.injective (algebraMap (IntegerSubring₂ E) (kr.R ⧸ P)) fun z => hp (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact z)))

def quot (kr : KisinCrystallineLiftingRing 𝒦 n m E) [FiniteDimensional ℚ_[p] E] (P : Ideal kr.R) [P.IsPrime] (hp : (p : kr.R) ∉ P) : Dom E :=
  have s := Ideal.Quotient.mk_surjective (I := P)
  have := CA.isCNL_of_surjective_of_nontrivial _ s
  have := IsLocalHom.of_surjective _ s
  have := DomainFamilyAlgebra.finite_res _ (RingHom.Finite.of_surjective _ s)
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (kr.R ⧸ P)) := RingHom.isLocalHom_comp (Ideal.Quotient.mk P) (algebraMap (IntegerSubring₂ E) kr.R)
  have := charZero_quot kr P hp
  ⟨kr.R ⧸ P⟩

variable [FiniteDimensional ℚ_[p] E] (kr : KisinCrystallineLiftingRing 𝒦 n m E) (P : Ideal kr.R) [P.IsPrime] (hp : (p : kr.R) ∉ P)

def proj : kr.R →ₐ[IntegerSubring₂ E] quot kr P hp := Ideal.Quotient.mkₐ (IntegerSubring₂ E) P

theorem proj_surj : Function.Surjective (proj kr P hp) := Ideal.Quotient.mk_surjective

theorem proj_local : IsLocalHom (proj kr P hp).toRingHom := IsLocalHom.of_surjective _ (proj_surj kr P hp)

def algPt (b : (quot kr P hp).Pt) : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p := (ptAlg b).comp (proj kr P hp)

theorem algPt_le (b : (quot kr P hp).Pt) : P ≤ RingHom.ker (algPt kr P hp b) := fun a h =>
  show b.f (proj kr P hp a) = 0 by rw [show proj kr P hp a = 0 from Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]

theorem exists_algPt (g : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (h : P ≤ RingHom.ker g) :
    ∃ b : (quot kr P hp).Pt, algPt kr P hp b = g := by
  obtain ⟨b, e⟩ := (quot kr P hp).exists_pt (Ideal.Quotient.lift P g.toRingHom h) fun a => g.commutes a
  exact ⟨b, AlgHom.ext fun a => (congrArg (fun φ : _ →+* PadicAlgCl p => φ (proj kr P hp a)) e).trans rfl⟩

omit [FiniteDimensional ℚ_[p] E] in
theorem ker_prime (g : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g

omit [FiniteDimensional ℚ_[p] E] in
theorem p_not_mem_ker (g : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) : (p : kr.R) ∉ RingHom.ker g := fun h =>
  NeZero.ne (p : PadicAlgCl p) (by simpa using h)

omit P hp in
theorem exists_dom (g : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) : ∃ (D : Dom E) (π : kr.R →ₐ[IntegerSubring₂ E] D) (b : D.Pt),
    IsLocalHom π.toRingHom ∧ ∀ a, b.f (π a) = g a := by
  have := ker_prime kr g
  obtain ⟨b, e⟩ := exists_algPt kr _ (p_not_mem_ker kr g) g le_rfl
  exact ⟨_, proj kr _ (p_not_mem_ker kr g), b, proj_local _ _ _, fun a => congrArg (fun φ : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p => φ a) e⟩

omit P hp in
theorem alg_le (g : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (a : kr.R) : ‖g a‖ ≤ 1 := by
  obtain ⟨D, π, b, _, e⟩ := exists_dom kr g
  rw [← e]; exact b.le _

omit P hp in
theorem alg_lt (g : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) {a : kr.R} (h : ¬ IsUnit a) : ‖g a‖ < 1 := by
  obtain ⟨D, π, b, hl, e⟩ := exists_dom kr g
  rw [← e]; exact b.lt _ fun u => h (hl.map_nonunit a u)

omit P hp in
theorem alg_finite (g : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) : ∃ L : PField p, FiniteDimensional ℚ_[p] L ∧ ∀ a, g a ∈ L := by
  obtain ⟨D, π, b, _, e⟩ := exists_dom kr g
  obtain ⟨L, _, fd, hL⟩ := b.finite
  exact ⟨L, fd, fun a => e a ▸ hL _⟩

omit P hp in
theorem alg_small (g : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) {ε : ℝ} (pos : 0 < ε) :
    ∃ k, ∀ a ∈ IsLocalRing.maximalIdeal kr.R ^ k, ‖g a‖ < ε := by
  let I : Ideal kr.R := ⟨⟨⟨{a | ‖g a‖ < ε}, fun x y => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt x.out y.out)⟩, by simpa⟩,
    fun c a m => by simpa using (mul_le_of_le_one_left (norm_nonneg (g a)) (alg_le kr g c)).trans_lt m⟩
  obtain ⟨j, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := IsLocalRing.maximalIdeal kr.R) (J := I)
    (fun a m => (exists_pow_lt_of_lt_one pos (alg_lt kr g m)).imp fun j h => show ‖_‖ < ε by simpa) (IsNoetherian.noetherian _)
  exact ⟨j, fun a m => le m⟩

omit P hp in
theorem alg_ext (g g' : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (h : ∀ s, (kr.ρ s).map g = (kr.ρ s).map g') : g = g' := by
  refine AlgHom.ext fun a => sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_))
  obtain ⟨k, hk⟩ := alg_small kr g pos
  obtain ⟨k', hk'⟩ := alg_small kr g' pos
  obtain ⟨q, hq, hm⟩ := kr.gen a (max k k')
  have eq : g q = g' q := by
    refine Algebra.adjoin_le (S := AlgHom.equalizer g g') ?_ hq
    rintro _ ⟨s, i, j, rfl⟩
    exact congrFun₂ (h s) i j
  rw [show g a - g' a = g (a - q) - g' (a - q) by rw [map_sub, map_sub, eq]; ring]
  rw [sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_; rw [norm_neg]; exact (max_le (hk _ (Ideal.pow_le_pow_right (le_max_left _ _) hm)).le
    (hk' _ (Ideal.pow_le_pow_right (le_max_right _ _) hm)).le)

def fam (s : 𝒦.fixingSubgroup) : Mat n (quot kr P hp) := (kr.ρ s).map (proj kr P hp)

theorem fam_lift : IsLift (fam kr P hp) := kr.lift.map (proj kr P hp).toRingHom (proj_local kr P hp)

theorem pt_fam (b : (quot kr P hp).Pt) : pt (fam kr P hp) b = fun s => (kr.ρ s).map (algPt kr P hp b) := rfl

theorem fam_crys (b : (quot kr P hp).Pt) : IsCrys 𝒦 m (toL (pt (fam kr P hp) b)) := kr.crys (algPt kr P hp b)

theorem fam_gen (a : quot kr P hp) (k : ℕ) :
    ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) {c : quot kr P hp | ∃ s i j, c = fam kr P hp s i j},
      a - q ∈ IsLocalRing.maximalIdeal (quot kr P hp) ^ k := by
  obtain ⟨a, rfl⟩ := proj_surj kr P hp a
  obtain ⟨q, hq, hm⟩ := kr.gen a k
  refine ⟨proj kr P hp q, ?_, ?_⟩
  · have := Subalgebra.map_mono (f := proj kr P hp) (le_refl (Algebra.adjoin (IntegerSubring₂ E) {c : kr.R | ∃ s i j, c = kr.ρ s i j})) ⟨q, hq, rfl⟩
    rw [AlgHom.map_adjoin] at this
    refine Algebra.adjoin_mono ?_ this
    rintro _ ⟨_, ⟨s, i, j, rfl⟩, rfl⟩
    exact ⟨s, i, j, rfl⟩
  · have := proj_local kr P hp
    have hle : (IsLocalRing.maximalIdeal kr.R).map (proj kr P hp).toRingHom ≤ IsLocalRing.maximalIdeal (quot kr P hp) :=
      ((IsLocalRing.local_hom_TFAE (proj kr P hp).toRingHom).out 1 3).1 this
    refine Ideal.pow_right_mono hle k ?_
    rw [← Ideal.map_pow, ← map_sub]
    exact Ideal.mem_map_of_mem _ hm

theorem bar_map (b : (quot kr P hp).Pt) (c : PadicAlgCl p ⊗[IntegerSubring₂ E] kr.R) :
    bar b (Algebra.TensorProduct.map (AlgHom.id (PadicAlgCl p) (PadicAlgCl p)) (proj kr P hp) c) = geometricPointOfAlgHom (algPt kr P hp b) c := by
  induction c with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, bar, geometricPointOfAlgHom, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    rfl

theorem fam_geo (h : GeomIrrQ E P) : GeomIrr (quot kr P hp) := by
  intro c d z
  have s : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id (PadicAlgCl p) (PadicAlgCl p)) (proj kr P hp)) :=
    fun t => by
    induction t with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
    | tmul x y =>
      obtain ⟨y, rfl⟩ := proj_surj kr P hp y
      exact ⟨x ⊗ₜ[IntegerSubring₂ E] y, Algebra.TensorProduct.map_tmul _ _ x y⟩
  obtain ⟨c, rfl⟩ := s c
  obtain ⟨d, rfl⟩ := s d
  refine (h c d fun g hg => ?_).imp (fun hc b => ?_) (fun hd b => ?_)
  · obtain ⟨b, rfl⟩ := exists_algPt kr P hp g hg
    rw [← bar_map kr P hp b c, ← bar_map kr P hp b d]; exact z b
  · exact (bar_map kr P hp b c).trans (hc _ (algPt_le kr P hp b))
  · exact (bar_map kr P hp b d).trans (hd _ (algPt_le kr P hp b))

theorem min_unique (sm : KSmooth kr) {𝔮 𝔮' : Ideal kr.R} (hq : 𝔮 ∈ minimalPrimes kr.R) (hq' : 𝔮' ∈ minimalPrimes kr.R)
    (g : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p) (h : 𝔮 ≤ RingHom.ker g) (h' : 𝔮' ≤ RingHom.ker g) : 𝔮 = 𝔮' := by
  obtain ⟨L, fd, hL⟩ := alg_finite kr g
  obtain ⟨d, ψ, e, -⟩ := sm L fd g hL
  rw [(e _ hq).1 h, (e _ hq').1 h']

theorem fam_max (sm : KSmooth kr) (hq : P ∈ minimalPrimes kr.R) (E' : PField p) (le : E ≤ E') (B : Dom E')
    (ρ' : 𝒦.fixingSubgroup → Mat n B) (hl : IsLift ρ') (hc : ∀ b : B.Pt, IsCrys 𝒦 m (toL (pt ρ' b)))
    (meet : ∃ (b : B.Pt) (x : (quot kr P hp).Pt), pt ρ' b = pt (fam kr P hp) x) (b : B.Pt) :
    ∃ x : (quot kr P hp).Pt, pt ρ' b = pt (fam kr P hp) x := by
  obtain ⟨φ, lin, eq⟩ := kr.univ E' le B ρ' hl hc
  let g (b : B.Pt) : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p :=
    { toRingHom := b.f.comp φ
      commutes' := fun a => show b.f (φ (algebraMap _ kr.R a)) = a.1 by rw [lin a ⟨a.1, le a.2.1, a.2.2⟩ rfl, b.lin] }
  have hg (b : B.Pt) : pt ρ' b = fun s => (kr.ρ s).map (g b) := funext fun s => by
    show (ρ' s).map b.f = _
    rw [← eq s]; rfl
  obtain ⟨b₀, x₀, e₀⟩ := meet
  have hker (b : B.Pt) : RingHom.ker φ ≤ RingHom.ker (g b) := fun a h => show b.f (φ a) = 0 by rw [show φ a = 0 from h, map_zero]
  have := RingHom.ker_isPrime φ
  obtain ⟨𝔮', hq', le'⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal kr.R)) (J := RingHom.ker φ) bot_le
  have e : g b₀ = algPt kr P hp x₀ := alg_ext kr _ _ fun s => congrFun ((hg b₀).symm.trans (e₀.trans (pt_fam kr P hp x₀))) s
  have same : P = 𝔮' := min_unique kr sm hq hq' (g b₀) (e ▸ algPt_le kr P hp x₀) (le'.trans (hker b₀))
  obtain ⟨x, ex⟩ := exists_algPt kr P hp (g b) (same ▸ le'.trans (hker b))
  exact ⟨x, by rw [hg, pt_fam, ex]⟩

end ArtinAllFieldsProofs.KisinRingPrimeQuotient
