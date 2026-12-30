import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Section
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A k O G : Type} [CommRing A] [Field k] [CommRing O] {n t : ℕ}
  [CommGroup G] [TopologicalSpace G]

theorem mem_ker_pow {f : MvPowerSeries (Fin n) A} : f ∈ RingHom.ker (constantCoeff (σ := Fin n) (R := A)) ^ t ↔ ∀ d, d.degree < t → coeff d f = 0 :=
  (Adic.mem_pow_iff ⊥ t f).trans (forall_congr' fun d => by
    by_cases h : d.degree < t
    · rw [Ideal.bot_pow (by omega)]; simp [h]
    · simp [h, Nat.sub_eq_zero_of_le (not_lt.1 h)])
theorem max_eq : RingHom.ker (constantCoeff (σ := Fin n) (R := k)) = maximalIdeal _ := ker_eq_maximalIdeal _ fun a => ⟨C a, by simp⟩
theorem mem_max_pow {f : MvPowerSeries (Fin n) k} : f ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ t ↔ t ≤ f.order := by
  rw [← max_eq, mem_ker_pow]
  exact ⟨nat_le_order, fun h d l => coeff_of_lt_order ((Nat.cast_lt.2 l).trans_le h)⟩

theorem exists_coords [PComplete p k] (l2 : S.L2) (f : ℤ_[p] →+* k) : ∃ (n : ℕ) (ρ : Iwasawa k S.LevelClassGroup →ₐ[k] MvPowerSeries (Fin n) k), Function.Surjective ρ ∧
    ρ (mapCoeff _ f S.zeta) ∉ maximalIdeal (MvPowerSeries (Fin n) k) ^ (S.primes.card - 1) := by
  obtain ⟨n, q, s, e, tor⟩ := IsFiniteZpModule.exists_torus S.LevelClassGroup
  have sq : Function.Surjective q := fun x => ⟨_, e x⟩
  refine ⟨n, (coords k (.refl _)).toAlgHom.comp (push k q), (coords k _).surjective.comp (push_surjective sq), fun m => l2 ?_⟩
  generalize S.primes.card - 1 = t at m ⊢
  generalize S.zeta = ζ at m ⊢
  change coords k _ (push k q _) ∈ _ at m
  rw [push_mapCoeff, coords_mapCoeff, ← max_eq, mem_ker_pow] at m
  let ρ := (coords ℤ_[p] (.refl _)).toAlgHom.comp (push ℤ_[p] q)
  have sr : Function.Surjective ρ := (coords ℤ_[p] _).surjective.comp (push_surjective sq)
  have (d) (l : d.degree < t) : (p : ℤ_[p]) ∣ coeff d (ρ ζ) :=
    Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le fun u => (u.map f).ne_zero (m d l))
  choose! a ha using this
  obtain ⟨b, rfl⟩ := sr a
  have le : RingHom.ker constantCoeff ≤ (augIdeal ℤ_[p] Set.univ).map ρ := sr.forall.2 fun x m =>
    Ideal.mem_map_of_mem _ (ker_aug.le (((constantCoeff_coords _ _).trans (aug_push q x)).symm.trans m))
  have := Ideal.pow_right_mono le t ((mem_ker_pow (f := ρ (ζ - p • b))).2 fun d l => by
    simp only [map_sub, map_nsmul]; rw [ha d l, nsmul_eq_mul]; exact sub_self _)
  rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ sr] at this
  obtain ⟨c, hc, e⟩ := this
  rw [show ζ = p * b + (ζ - p • b - c) + c by simp only [nsmul_eq_mul]; ring]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup (Ideal.mem_span_singleton.2 ⟨b, rfl⟩) ?_) hc
  rw [tors, show (CommGroup.torsion S.LevelClassGroup : Set S.LevelClassGroup) = {g | q g = 1} from Set.ext tor, ← ker_push, RingHom.sub_mem_ker_iff]
  exact (coords ℤ_[p] _).injective e.symm

theorem exists_form [IsLocalRing A] [Algebra k A] (ρ : A →ₐ[k] MvPowerSeries (Fin n) k) (sr : Function.Surjective ρ) (D : A →ₗ[k] MvPowerSeries (Fin n) k)
    (lb : ∀ x y, D (x * y) = D x * ρ y + ρ x * D y) {ζ : A} (hζ : ρ ζ ∉ maximalIdeal (MvPowerSeries (Fin n) k) ^ t)
    (lo : ∀ x ∈ maximalIdeal A ^ 2, ζ * x ∈ maximalIdeal A ^ (t + 1)) (c : k) :
    ∃ φ : A →ₗ[k] k, (∀ x ∈ maximalIdeal A ^ (t + 1), φ x = 0) ∧ ∀ x, φ (ζ * x) = c * constantCoeff (ρ x) + constantCoeff (D x) := by
  have mp (t : ℕ) : (maximalIdeal A ^ t).map ρ = maximalIdeal _ ^ t := by rw [Ideal.map_pow]; exact congrArg (· ^ t) (map_maximalIdeal_of_surjective ρ.toRingHom sr)
  have r {t : ℕ} {x} (m : x ∈ maximalIdeal A ^ t) := (mp t).le (Ideal.mem_map_of_mem ρ m)
  have d {t : ℕ} {x} (m : x ∈ maximalIdeal A ^ (t + 1)) : D x ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ t := by
    induction t generalizing x with
    | zero => simp
    | succ t ih =>
      rw [pow_add] at m
      refine Submodule.mul_induction_on m (fun a ha b hb => ?_) fun a b u v => map_add D a b ▸ add_mem u v
      rw [lb]; exact add_mem (by rw [pow_add]; exact Ideal.mul_mem_mul (ih ha) (r hb)) (Ideal.mul_mem_right _ _ (r ha))
  let π := (Ideal.Quotient.mkₐ k (maximalIdeal A ^ (t + 1))).toLinearMap
  obtain ⟨φ, e⟩ : coeff 0 ∘ₗ (c • ρ.toLinearMap + D) ∈ LinearMap.range (π ∘ₗ LinearMap.mulLeft k ζ).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x m
    replace m : ζ * x ∈ _ := Ideal.Quotient.eq_zero_iff_mem.1 m
    have two : ρ x ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ 2 := by
      have := r m
      rw [mem_max_pow] at this hζ ⊢
      rw [map_mul, order_mul] at this
      generalize (ρ x).order = a, (ρ ζ).order = b at this hζ ⊢
      cases a <;> cases b <;> first | exact le_top | exact (hζ le_top).elim | (norm_cast at this hζ ⊢; omega)
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ sr).1 ((mp 2).ge two)
    have z := d (sub_mem m (lo y hy))
    rw [← mul_sub, lb, map_sub, e, sub_self, mul_zero, zero_add, map_sub] at z
    have u : D x - D y ∈ maximalIdeal _ := fun u => hζ ((Ideal.mul_unit_mem_iff_mem _ u).1 z)
    exact max_eq.ge (add_mem (Submodule.smul_of_tower_mem _ c (Ideal.pow_le_self two_ne_zero two))
      ((Submodule.sub_mem_iff_left _ (Ideal.pow_le_self one_ne_zero (d hy))).1 u))
  exact ⟨φ ∘ₗ π, fun x m => (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans φ.map_zero, LinearMap.congr_fun e⟩

theorem taylor_algebraMap [IsFiniteZpModule p G] [PComplete p O] (x : Pt O G A) (a : O) : x.taylor (algebraMap O _ a) = algebraMap A _ (x (algebraMap O _ a)) := by
  change mapCoeff G x (prodEquiv O G G (push O _ _)) = _
  rw [AlgHom.commutes, AlgEquiv.commutes, Iwasawa.algebraMap_apply, mapCoeff_algebraMap]
theorem conv_eq [IsFiniteZpModule p G] [CA.IsCNL A] {l : G → A} (h : IsLetter l) (μ g) : conv μ l g = integ (μ * of A g) l := by
  rw [← h.integ_conv, (h.conv μ).integ_of]
theorem of_mem [IsFiniteZpModule p G] [IsLocalRing A] [PComplete p A] (g : G) : of A g - 1 ∈ maximalIdeal (Iwasawa A G) :=
  Iwasawa.maximalIdeal_eq.ge (of_sub_one_mem_adicIdeal _ g)

theorem exists_der [CharP k p] [CharP A p] [Algebra k A] (ρ : Iwasawa k S.LevelClassGroup →ₐ[k] A) {η} (hη : η ∈ S.homs (ZMod p)) :
    ∃ D : Iwasawa k S.LevelClassGroup →ₗ[k] A, (∀ x y, D (x * y) = D x * ρ y + ρ x * D y) ∧ ∀ g, D (of k g) = ρ (of k g) * ((η (S.out g)).val : ℕ) := by
  have c := (isFn_val hη).continuous
  have s (a : A) (μ) : S.der (algebraMap A _ a * μ) η = a * S.der μ η := by rw [← Algebra.smul_def]; exact moment_smul_left _ c a
  refine ⟨IsLinearMap.mk' (fun x => S.der (Pt.taylor ρ.toRingHom x) η) ⟨fun x y => ?_, fun a x => ?_⟩, fun x y => ?_, fun g => ?_⟩
  · rw [map_add]; exact moment_add_left _ _ c
  · rw [Algebra.smul_def, map_mul, taylor_algebraMap, s, Algebra.smul_def, ← ρ.commutes]; rfl
  · simpa [sub_eq_zero] using der_mul (Pt.taylor ρ.toRingHom x) (Pt.taylor ρ.toRingHom y) hη
  · rw [IsLinearMap.mk'_apply, Pt.taylor_of, s]; exact congrArg _ ((measureIntegral_of c g).trans (map_natCast _ _))

variable [IsCoef p O]
theorem exists_letter [IsFiniteZpModule p G] [CharP (ResidueField O) p] (φ : Iwasawa (ResidueField O) G →ₗ[ResidueField O] ResidueField O)
    (z : ∀ x ∈ maximalIdeal (Iwasawa (ResidueField O) G) ^ t, φ x = 0) : ∃ l : G → O, IsLetter l ∧ ∀ μ, residue O (integ μ l) = φ (mapCoeff G (residue O) μ) := by
  obtain ⟨U, hU⟩ := adicCont_univChar G (maximalIdeal (ResidueField O)) (by simp) t
  rw [← Iwasawa.maximalIdeal_eq] at hU
  obtain ⟨ψ, rfl⟩ : φ ∈ LinearMap.range (Iwasawa.proj (A := ResidueField O) U).toLinearMap.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun x m => z x ((ker_proj U).le.trans (augIdeal_le.2 hU) m)
  choose c hc using fun g => residue_surjective (ψ (.single g 1))
  have h : IsLetter fun g : G => c g := fun _ => ⟨U, fun g u m => by simp only [QuotientGroup.mk_mul_of_mem (s := U.toSubgroup) g m, sub_self, zero_mem]⟩
  refine ⟨_, h, fun μ => ?_⟩
  have := h.integ_spec μ 1 U c (by simp)
  rw [pow_one, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at this
  rw [this, LinearMap.dualMap_apply, AlgHom.toLinearMap_apply, proj_mapCoeff]
  induction Iwasawa.proj U μ using Level.induction with
  | single g a => simpa [hc] using (ψ.map_smul (residue O a) (.single (g : G ⧸ U.toSubgroup) 1)).symm
  | add x y a b => rw [map_add, map_add, ← a, ← b, ← map_add, MonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp [add_mul]

variable (l2 : S.L2) {ζ : Iwasawa O S.LevelClassGroup} (hζ : ζ ∣ mapCoeff S.LevelClassGroup (padicIntHom p O) S.zeta)
include l2 hζ
theorem exists_coords' : ∃ (n : ℕ) (ρ : Iwasawa (ResidueField O) S.LevelClassGroup →ₐ[ResidueField O] MvPowerSeries (Fin n) (ResidueField O)), Function.Surjective ρ ∧
    ρ (mapCoeff _ (residue O) ζ) ∉ maximalIdeal (MvPowerSeries (Fin n) (ResidueField O)) ^ (S.primes.card - 1) := by
  have := charP_residueField O (Fact.out : p.Prime)
  obtain ⟨n, ρ, s, e⟩ := exists_coords l2 ((residue O).comp (padicIntHom p O))
  rw [← mapCoeff_mapCoeff] at e
  exact ⟨n, ρ, s, fun m => e (Ideal.mem_of_dvd _ (map_dvd ρ (map_dvd _ hζ)) m)⟩

theorem primitive : Iwasawa.IsPrimitive ζ := fun z => by
  obtain ⟨n, ρ, -, e⟩ := exists_coords' l2 hζ
  exact e ((z.map ρ).eq_zero ▸ zero_mem _)

theorem polar (lo : ∀ g h, (of O g - 1) * (of O h - 1) * ζ ∈ S.J O ⊔ Ideal.span {(p : Iwasawa O S.LevelClassGroup)}) (c : ℤ_[p]) {η} (hη : η ∈ S.homs (ZMod p)) :
    ∃ l, IsLetter l ∧ (∀ j ∈ S.J O, (p : O) ∣ integ j l) ∧ conv ζ l = fun g => padicIntHom p O (c + (η (S.out g)).val) := by
  have := charP_residueField O (Fact.out : p.Prime)
  obtain ⟨n, ρ, s, e⟩ := exists_coords' l2 hζ
  have : CharP (MvPowerSeries (Fin n) (ResidueField O)) p := charP_of_injective_ringHom (C (σ := Fin n) (R := ResidueField O)).injective p
  obtain ⟨D, lb, hD⟩ := exists_der ρ hη
  have J : S.J O ⊔ Ideal.span {(p : Iwasawa O S.LevelClassGroup)} ≤ (maximalIdeal (Iwasawa (ResidueField O) S.LevelClassGroup) ^ (S.primes.card - 1 + 1)).comap (mapCoeff _ (residue O)) := by
    refine sup_le (.trans ?_ (Ideal.le_comap_pow _ _)) (by simp)
    rw [Nat.sub_one_add_one fun z => e (by simp [z])]
    exact Finset.prod_le_pow_card _ _ _ fun v _ => augIdeal_le.2 fun g _ => by rw [Ideal.mem_comap, map_sub, map_one, mapCoeff_of]; exact of_mem g
  obtain ⟨φ, z, hφ⟩ := exists_form ρ s D lb e (fun x m => by
    rw [Iwasawa.maximalIdeal_eq, adicIdeal, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq, sq, augIdeal, Ideal.span_mul_span'] at m
    refine (Ideal.span_le (I := Submodule.comap (LinearMap.mulLeft (Iwasawa (ResidueField O) S.LevelClassGroup) (mapCoeff _ (residue O) ζ))
      (maximalIdeal (Iwasawa (ResidueField O) S.LevelClassGroup) ^ (S.primes.card - 1 + 1)))).2 ?_ m
    rintro _ ⟨_, ⟨g, -, rfl⟩, _, ⟨h, -, rfl⟩, rfl⟩
    have := J (lo g h)
    rw [mul_comm] at this
    simpa using this) (residue O (padicIntHom p O c))
  obtain ⟨l, h, hl⟩ := exists_letter φ z
  have f : IsLetter fun g => padicIntHom p O (c + (η (S.out g)).val) := isLetter_padicIntHom_comp (continuous_const.add (isFn_val hη).continuous)
  obtain ⟨k, hk, ek⟩ := (letter_sub f (h.conv ζ)).exists_sum (fun _ : Unit => (p : O)) fun g => by
    have one := max_eq.ge ((map_maximalIdeal_of_surjective ρ.toRingHom s).le (Ideal.mem_map_of_mem _ (of_mem g)))
    replace one : constantCoeff (ρ (of _ g)) = 1 := by simpa [sub_eq_zero] using one
    rw [Set.range_const, ← IsCoef.maximalIdeal_eq, ← residue_eq_zero_iff, Pi.sub_apply, map_sub, conv_eq h, hl, map_mul, hφ, mapCoeff_of, hD]
    simp only [map_mul, one, map_add, map_natCast, mul_one, one_mul, sub_self]
  obtain ⟨u, hu, eu⟩ := (hk ()).exists_conv ζ (primitive l2 hζ).residue_mem_nonZeroDivisors
  have lin (μ) : integ μ (l + (p : O) • u) = integ μ l + p * integ μ u := by rw [h.integ_add μ (hu.smul _), hu.integ_smul]
  refine ⟨l + (p : O) • u, h.add (hu.smul _), fun j m => lin j ▸ dvd_add ?_ (dvd_mul_right ..), funext fun g => ?_⟩
  · rw [← Ideal.mem_span_singleton, ← IsCoef.maximalIdeal_eq, ← residue_eq_zero_iff, hl]; exact z _ (J (Ideal.mem_sup_left m))
  · rw [conv_eq (h.add (hu.smul _)), lin, ← conv_eq h, ← conv_eq hu, eu]
    exact add_eq_of_eq_sub' (congrFun (ek.trans (Fintype.sum_unique _)) g).symm

end ArtinAllFields.CyclicPatchedModules.PolarWords
