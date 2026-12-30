import Gln.ArtinConjecture.AllFields.PatchedComplexes.OneModule.ColonIdeals
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
namespace ArtinAllFields.CyclicPatchedModules.OneModule₂
open Ideal IsLocalRing Module RingTheory.Sequence
variable {A M M' : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  {b : Ideal A} {x y π : A}

theorem len_map (f : M →ₗ[A] M') (N : Submodule A M) : length A N = length A ↥(N ⊓ LinearMap.ker f) + length A (N.map f) :=
  length_eq_add_of_exact (Submodule.inclusion inf_le_left) (f.submoduleMap N) (Submodule.inclusion_injective _)
    (f.submoduleMap_surjective N) fun m =>
      ⟨fun h => ⟨⟨m, m.2, congrArg Subtype.val h⟩, rfl⟩, by rintro ⟨m, rfl⟩; exact Subtype.ext m.2.2⟩
theorem len_mono {N N' : Submodule A M} (h : N ≤ N') : length A N ≤ length A N' :=
  length_le_of_injective _ (Submodule.inclusion_injective h)
theorem len_eq {N N' : Submodule A M} (h : N ≤ N') (e : length A N = length A N') (f : length A N' ≠ ⊤) : N = N' := by
  rw [← e] at f
  simp only [length_submodule] at e f
  by_contra ne
  exact (Order.height_strictMono (h.lt_of_ne ne) f.lt_top).ne e
theorem map_top_mul (x : A) : Submodule.map (LinearMap.mulLeft A x) ⊤ = span {x} := by
  ext; simp [mem_span_singleton, dvd_def, eq_comm]
theorem ker_iff : (∀ z, x * z = 0 ↔ y ∣ z) ↔ LinearMap.ker (LinearMap.mulLeft A x) = span {y} := by
  simp [Submodule.ext_iff, mem_span_singleton]

theorem exactPair_symm_of_isArtinianRing [IsArtinianRing A] (h : ∀ z, x * z = 0 ↔ y ∣ z) : ∀ z, y * z = 0 ↔ x ∣ z := by
  have e := (len_map (LinearMap.mulLeft A x) ⊤).symm.trans (len_map (LinearMap.mulLeft A y) ⊤)
  rw [top_inf_eq, top_inf_eq, map_top_mul, map_top_mul, ker_iff.1 h, add_comm] at e
  exact ker_iff.2 (len_eq ((span_singleton_le_iff_mem _).2 ((mul_comm y x).trans ((h y).2 dvd_rfl)))
    (WithTop.add_right_cancel length_ne_top e) length_ne_top).symm

theorem reg_quot : Reg b π ↔ Ideal.Quotient.mk b π ∈ nonZeroDivisors (A ⧸ b) := by
  rw [mem_nonZeroDivisors_iff_left, Ideal.Quotient.mk_surjective.forall]
  simp only [Reg, ← map_mul, Quotient.eq_zero_iff_mem]
theorem reg_weak (h : Reg b π) : IsWeaklyRegular (A ⧸ b) [Ideal.Quotient.mk b π] :=
  (isWeaklyRegular_singleton_iff _ _).2 (isRegular_iff_mem_nonZeroDivisors.2 (reg_quot.1 h)).left
theorem cm_quot : IsCM (A ⧸ b ⊔ span {x}) ↔ IsCM ((A ⧸ b) ⧸ span {Ideal.Quotient.mk b x}) := by
  rw [← Set.image_singleton (f := Ideal.Quotient.mk b), ← map_span]
  exact ⟨fun _ => .of_equiv (DoubleQuot.quotQuotEquivQuotSup _ _).symm, fun _ => .of_equiv (DoubleQuot.quotQuotEquivQuotSup _ _)⟩

variable [IsNoetherianRing A]

theorem ann_symm_of_cm (h : Ann b x y) (cm : IsCM (A ⧸ b ⊔ span {x})) (thin : (b ⊔ span {x}).minimalPrimes ⊆ b.minimalPrimes) :
    Ann b y x := by
  refine ann_mk (by by_mem ann_mul h) fun z hz => mem_sup.1 (IsCM.mem_of_minimalPrimes _ fun P hP => ?_)
  have := hP.1.1
  let L := Localization.AtPrime P
  have e : ∀ t : A, b.map (algebraMap A L) ⊔ span {algebraMap A L t} = (b ⊔ span {t}).map (algebraMap A L) := fun t => by
    rw [Ideal.map_sup, map_span, Set.image_singleton]
  have : IsArtinianRing (L ⧸ b.map (algebraMap A L)) := by
    apply IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing
    rw [IsLocalization.minimalPrimes_map P.primeCompl, Set.mem_preimage]
    convert thin hP
    ext t; exact IsLocalization.AtPrime.to_map_mem_maximal_iff L P t
  have H : Ann (b.map (algebraMap A L)) (algebraMap A L x) (algebraMap A L y) := fun z => by
    obtain ⟨z, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
    rw [e, IsLocalization.mul_mk'_eq_mk'_of_mul]
    simp only [IsLocalization.mk'_mem_map_algebraMap_iff, mul_left_comm _ x, h _]
  have := (ann_quot.2 (exactPair_symm_of_isArtinianRing (ann_quot.1 H)) (algebraMap A L z)).1 (by rw [← map_mul]; exact mem_map_of_mem _ hz)
  rwa [e, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at this

theorem cm_down (h : Reg b π) (cm : IsCM (A ⧸ b)) : IsCM (A ⧸ b ⊔ span {π}) := by
  rw [cm_quot, ← ofList_singleton]; exact IsCM.quotient_regular (reg_weak h)

variable [IsLocalRing A]

theorem isArtinianRing_of_exactPair (hx : x ∈ maximalIdeal A) (h : ∀ z, x * z = 0 ↔ y ∣ z) (h' : ∀ z, y * z = 0 ↔ x ∣ z)
    [IsArtinianRing (A ⧸ span {x})] : IsArtinianRing A := by
  have : IsArtinian A (A ⧸ span {x}) := isArtinian_of_surjective_algebraMap (R := A ⧸ span {x}) Ideal.Quotient.mk_surjective
  let N : ℕ → Submodule A A := fun n => LinearMap.ker (LinearMap.mulLeft A (x ^ n))
  have hN : ∀ n z, z ∈ N n ↔ x ^ n * z = 0 := fun _ _ => Iff.rfl
  have sN : ∀ n z, z ∈ N (n + 1) ↔ x * z ∈ N n := fun n z => by rw [hN, hN, pow_succ, mul_assoc]
  have l1 := (LinearMap.mulLeft A y).quotKerEquivRange.length_eq
  rw [ker_iff.1 h', ← Submodule.map_top, map_top_mul, ← ker_iff.1 h] at l1
  have l2 : ∀ n, length A (N (n + 1)) = length A (A ⧸ span {x}) + length A ((N (n + 1)).map (LinearMap.mulLeft A x)) := fun n => by
    rw [len_map (LinearMap.mulLeft A x) (N (n + 1)), inf_eq_right.2, l1]
    intro z (hz : x * z = 0); simp [sN, hz]
  have le : ∀ n, (N (n + 1)).map (LinearMap.mulLeft A x) ≤ N n := by rintro n _ ⟨z, hz, rfl⟩; exact (sN n z).1 hz
  have fin : ∀ n, length A (N n) ≠ ⊤ := fun n => by
    induction n with
    | zero => rw [show N 0 = ⊥ by ext; simp [hN]]; simp
    | succ n ih => rw [l2]; exact WithTop.add_ne_top.2 ⟨length_ne_top, ne_top_of_le_ne_top ih (len_mono (le n))⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ m, n ≤ m → N n = N m := monotone_stabilizes_iff_noetherian.2 inferInstance
    ⟨N, monotone_nat_of_le_succ fun n z hz => (sN n z).2 ((N n).smul_mem x hz)⟩
  have e := len_map (Submodule.mkQ (span {x})) (N (n + 1))
  have k : N (n + 1) ⊓ span {x} = (N (n + 1)).map (LinearMap.mulLeft A x) := by
    refine le_antisymm ?_ (le_inf ((le n).trans (hn _ (by omega)).le) (map_top_mul x ▸ Submodule.map_mono le_top))
    rintro z ⟨h1, h2⟩
    obtain ⟨z, rfl⟩ := mem_span_singleton.1 h2
    exact ⟨z, (hn _ (by omega)).le ((hn _ (by omega)).ge ((sN _ z).2 h1)), rfl⟩
  rw [Submodule.ker_mkQ, k, l2, add_comm] at e
  have e := WithTop.add_left_cancel (ne_top_of_le_ne_top (fin n) (len_mono (le n))) e
  have t := (Submodule.map_mkQ_eq_top _ _).1 (len_eq le_top (e.symm.trans length_top.symm) length_ne_top)
  have t : N (n + 1) = ⊤ := by
    by_contra ne
    exact (maximalIdeal.isMaximal A).ne_top (top_unique (t ▸ sup_le ((span_singleton_le_iff_mem _).2 hx) (le_maximalIdeal ne)))
  have := fin (n + 1)
  rw [t, length_top, length_ne_top_iff] at this
  exact (isFiniteLength_iff_isNoetherian_isArtinian.1 this).2

theorem of_depth (hx : x ∈ maximalIdeal A) (h : ∀ z, x * z = 0 ↔ y ∣ z) (h' : ∀ z, y * z = 0 ↔ x ∣ z)
    (cm : IsCM (A ⧸ span {x})) (d : ∀ t ∈ maximalIdeal A, t ∉ nonZeroDivisors A) : IsArtinianRing A := by
  obtain ⟨z, hz, z0⟩ := SetLike.exists_of_lt (Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors (Set.disjoint_left.2 d))
  have hz : ∀ t ∈ maximalIdeal A, t * z = 0 := fun t ht =>
    (mul_comm _ _).trans (congrArg Subtype.val (Module.mem_annihilator.1 hz ⟨t, ht⟩))
  obtain ⟨w, rfl⟩ := (h z).1 (hz x hx)
  have : IsArtinianRing (A ⧸ span {x}) := by
    rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_iff, ringKrullDim_le_iff_height_le]
    intro P hP
    obtain ⟨_ | ⟨t, l⟩, h1, h2, h3⟩ := cm.out P hP
    · exact_mod_cast h3
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    have ht : t ∈ maximalIdeal A := fun u => hP.ne_top (eq_top_of_isUnit_mem _ (h1 _ List.mem_cons_self) (u.map _))
    refine (z0 ((h' w).2 ((Quotient.eq_zero_iff_dvd _ _).1 (((isWeaklyRegular_cons_iff _ _ _).1 h2).1.right_eq_zero_of_smul ?_)))).elim
    rw [smul_eq_mul, ← map_mul, Quotient.eq_zero_iff_dvd, ← h', mul_left_comm, hz t ht]
  exact isArtinianRing_of_exactPair hx h h'

theorem cm_up (hπ : π ∈ maximalIdeal A) (h : Reg b π) (cm : IsCM (A ⧸ b ⊔ span {π})) : IsCM (A ⧸ b) := by
  cases subsingleton_or_nontrivial (A ⧸ b); · infer_instance
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk b) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk b) Ideal.Quotient.mk_surjective
  rw [cm_quot, ← ofList_singleton] at cm
  exact IsCM.of_quotient (IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _
    (List.forall_mem_singleton.2 (map_nonunit _ _ hπ)) (reg_weak h))

theorem cm_pair (hx : x ∈ maximalIdeal A) (h : Ann b x y) (h' : Ann b y x) (cm : IsCM (A ⧸ b ⊔ span {x})) : IsCM (A ⧸ b) := by
  induction b using WellFoundedGT.induction with | _ b ih
  cases subsingleton_or_nontrivial (A ⧸ b); · infer_instance
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk b) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk b) Ideal.Quotient.mk_surjective
  by_cases d : ∃ π ∈ maximalIdeal A, Reg b π
  · obtain ⟨π, hπ, reg⟩ := d
    have R : ∀ {x y}, Ann b y x → Reg (b ⊔ span {x}) π := fun h z hz => (h z).1 (reg _ (by by_mem (h _).2 hz))
    have P : ∀ {x y}, Ann b x y → Ann b y x → Ann (b ⊔ span {π}) x y := fun h h' =>
      ann_mk (mem_sup_left (ann_mul h)) fun z hz => by
        obtain ⟨w, hw⟩ := mem_sup.1 hz
        obtain ⟨v, hv⟩ := mem_sup.1 (R h' w (mem_sup.2 ⟨z, by by_mem neg_mem hw⟩))
        obtain ⟨t, ht⟩ := ann_ex h (z := z - π * v) (by by_mem add_mem hw (b.mul_mem_left π hv))
        exact ⟨t, mem_sup.2 ⟨v, by by_mem ht⟩⟩
    refine cm_up hπ reg (ih _ (left_lt_sup.2 fun le => ?_) (P h h') (P h' h) (by rw [sup_right_comm]; exact cm_down (R h') cm))
    exact nonZeroDivisors.ne_zero (reg_quot.1 reg) (Quotient.eq_zero_iff_mem.2 (le (mem_span_singleton_self π)))
  · have := of_depth (map_nonunit (Ideal.Quotient.mk b) _ hx) (ann_quot.1 h) (ann_quot.1 h') (cm_quot.1 cm)
      (Ideal.Quotient.mk_surjective.forall.2 fun t ht r => d ⟨t, fun u => ht (u.map _), reg_quot.2 r⟩)
    infer_instance
end ArtinAllFields.CyclicPatchedModules.OneModule₂
