import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLemmas
set_option autoImplicit false
open NumberField Matrix DworkFamily.St
open scoped Matrix.Norms.Operator Topology
noncomputable section
namespace ArtinGaloisProofs.e_loc3
open LocalCorrespondence LocalCorrespondence.LF

theorem no_small {R : Type} [NormedRing R] [NormedSpace ℂ R] (a : R) (h : ∀ k : ℕ, ‖a ^ k - 1‖ ≤ 1 / 2) : a = 1 := by
  have hk : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖a - 1‖ ≤ ‖a ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set u := a ^ (2 ^ k) - 1 with hu
      have e : (2 : ℂ) • u = (a ^ (2 ^ (k + 1)) - 1) - u * u := by
        rw [hu, pow_succ 2 k, pow_mul, two_smul, sq]
        noncomm_ring
      have h2 : 2 * ‖u‖ ≤ ‖a ^ (2 ^ (k + 1)) - 1‖ + ‖u‖ * ‖u‖ := by
        have := congrArg norm e
        rw [norm_smul, Complex.norm_two] at this
        rw [this]
        exact (norm_sub_le _ _).trans (by linarith [norm_mul_le u u])
      have hu2 : ‖u‖ * ‖u‖ ≤ ‖u‖ * (1 / 2) := mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
      rw [pow_succ (3 / 2 : ℝ) k]
      linarith [mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
  by_contra hne
  have hpos : 0 < ‖a - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((1 / 2) / ‖a - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  have := (hk k).trans (h _)
  rw [div_lt_iff₀ hpos] at hk'
  linarith

variable {F : Fld} {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ}

theorem map_one' (hρ : ArtinGalois.Aut.ArtinRep F ρ) : ρ 1 = 1 := by
  have h := hρ.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact mul_eq_left.1 h.symm

theorem map_pow' (hρ : ArtinGalois.Aut.ArtinRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) : ∀ k : ℕ, ρ (g ^ k) = ρ g ^ k
  | 0 => by rw [pow_zero, pow_zero, map_one' hρ]
  | k + 1 => by rw [pow_succ, pow_succ, hρ.1 _ (pow_mem hg k) _ hg, map_pow' hρ hg k]

theorem exists_triv (hρ : ArtinGalois.Aut.ArtinRep F ρ) :
    ∃ (d : ℕ) (b : Fin d → Qb), ∀ g ∈ Gal F, (∀ k, g (b k) = b k) → ρ g = 1 := by
  have hc := hρ.2 1 (one_mem _)
  have hball : Metric.ball (1 : Matrix (Fin n) (Fin n) ℂ) (1 / 2) ∈ 𝓝 ((ρ 1).val) := by
    rw [map_one' hρ]
    exact Metric.ball_mem_nhds _ (by norm_num)
  have hm := hc.tendsto hball
  rw [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hm
  obtain ⟨U, hU, hUs⟩ := hm
  obtain ⟨L, hL, hLU⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU
  let b := Module.finBasis ℚ L
  refine ⟨_, fun k => (b k : Qb), fun g hg hb => Units.ext ?_⟩
  have hfix : g ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    have e : (g : Qb →ₐ[ℚ] Qb).toLinearMap.comp L.val.toLinearMap = L.val.toLinearMap := b.ext fun k => hb k
    exact LinearMap.congr_fun e ⟨z, hz⟩
  refine no_small _ fun k => ?_
  have := hUs ⟨hLU (pow_mem hfix k), pow_mem hg k⟩
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, map_pow' hρ hg, Units.val_pow_eq_pow_val] at this
  exact this.le

theorem finite_range (hρ : ArtinGalois.Aut.ArtinRep F ρ) : (Set.image (fun g => (ρ g).val) (Gal F : Set AbsGaloisRat)).Finite := by
  obtain ⟨d, b, hb⟩ := exists_triv hρ
  have hf : (Set.image (fun g : AbsGaloisRat => fun k => g (b k)) (Gal F : Set AbsGaloisRat)).Finite := by
    refine (Set.Finite.pi fun k => Polynomial.rootSet_finite (minpoly ℚ (b k)) Qb).subset ?_
    rintro _ ⟨g, -, rfl⟩ k -
    have hi : IsIntegral ℚ (b k) := Algebra.IsIntegral.isIntegral _
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hi), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have : ∀ p ∈ Set.image (fun g : AbsGaloisRat => fun k => g (b k)) (Gal F : Set AbsGaloisRat), ∃ g ∈ Gal F, (fun k => g (b k)) = p := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩
  choose! c hc1 hc2 using this
  refine (hf.image fun p => (ρ (c p)).val).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨_, Set.mem_image_of_mem _ hg, ?_⟩
  set p := (fun k => g (b k)) with hp
  have hm : p ∈ Set.image (fun g : AbsGaloisRat => fun k => g (b k)) (Gal F : Set AbsGaloisRat) := Set.mem_image_of_mem _ hg
  set g' := c p
  have h1 : g' ∈ Gal F := hc1 p hm
  have h2 : ρ (g'⁻¹ * g) = 1 := hb _ (mul_mem (inv_mem h1) hg) fun k => by
    have e := congrFun (hc2 p hm) k
    simp only [hp] at e
    rw [AlgEquiv.mul_apply, ← e]
    exact g'.symm_apply_apply _
  have h3 := hρ.1 g' h1 (g'⁻¹ * g) (mul_mem (inv_mem h1) hg)
  rw [mul_inv_cancel_left, h2, mul_one] at h3
  exact congrArg Units.val h3.symm

variable [NumberField F] {v : RamanujanSelberg.Pl F}

set_option synthInstance.maxHeartbeats 400000 in
theorem over_ex (v : RamanujanSelberg.Pl F) : ∃ i, RegularReciprocity.St.Over v i := by
  letI : Algebra F (lf v).Kb := ((algebraMap (lf v).K (lf v).Kb).comp (algebraMap F (lf v).K)).toAlgebra
  haveI : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let j : Qb →ₐ[F] (lf v).Kb := IsAlgClosed.lift
  exact ⟨j.toRingHom, fun a => j.commutes a⟩

theorem mem_range {L : Type} [Field L] [CharZero L] (i : Qb →+* L) (w : L ≃+* L) (z : Qb) : ∃ y, i y = w (i z) := by
  have hx : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have h : Polynomial.aeval ((w.toRingHom.comp i).toRatAlgHom z) (minpoly ℚ z) = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hr := ((IsAlgClosed.splits ((minpoly ℚ z).map (algebraMap ℚ Qb))).image_rootSet i.toRatAlgHom)
  obtain ⟨y, -, hy⟩ : w (i z) ∈ i.toRatAlgHom '' (minpoly ℚ z).rootSet Qb := by
    rw [hr, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx)]
    exact h
  exact ⟨y, hy⟩

theorem img_ex {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) (w : (lf v).W) : ∃ g, RegularReciprocity.St.IsWeilGroupImage i w g ∧ g ∈ Gal F := by
  have hinj : Function.Injective i := i.injective
  haveI : CharZero (lf v).Kb := (RingHom.charZero_iff hinj).1 inferInstance
  choose f hf using mem_range i w.1.1.toRingEquiv
  let φ : Qb →+* Qb :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [map_mul, hf, hf, hf, map_mul, map_mul])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [map_add, hf, hf, hf, map_add, map_add]) }
  have hb : Function.Bijective φ.toRatAlgHom := Algebra.IsAlgebraic.algHom_bijective _
  refine ⟨AlgEquiv.ofBijective φ.toRatAlgHom hb, hf, ?_⟩
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  refine hinj ((hf a).trans ?_)
  rw [show i a = _ from hi ⟨a, ha⟩]
  exact w.1.1.commutes _

theorem img_uniq {i : Qb →+* (lf v).Kb} {w : (lf v).W} {g g' : AbsGaloisRat} (h : RegularReciprocity.St.IsWeilGroupImage i w g) (h' : RegularReciprocity.St.IsWeilGroupImage i w g') :
    g = g' := AlgEquiv.ext fun z => i.injective ((h z).trans (h' z).symm)

theorem res_ex (hρ : ArtinGalois.Aut.ArtinRep F ρ) {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) :
    ∃ U : WD (lf v) n, (Set.range U.ρ).Finite ∧ ∀ w g, RegularReciprocity.St.IsWeilGroupImage i w g → U.ρ w = (ρ g).val := by
  choose G hG hGF using img_ex hi
  have G1 : G 1 = 1 := img_uniq (hG 1) fun z => rfl
  have Gm : ∀ a b, G (a * b) = G a * G b := fun a b => img_uniq (hG _) fun z => by
    rw [AlgEquiv.mul_apply, hG a, hG b]
    rfl
  let r : (lf v).W →* Mat n :=
    { toFun := fun w => (ρ (G w)).val
      map_one' := by rw [G1, map_one' hρ, Units.val_one]
      map_mul' := fun a b => by rw [Gm, hρ.1 _ (hGF a) _ (hGF b), Units.val_mul] }
  have hfin : (Set.range r).Finite := (finite_range hρ).subset <| by
    rintro _ ⟨w, rfl⟩
    exact ⟨G w, hGF w, rfl⟩
  obtain ⟨d, b, hb⟩ := exists_triv hρ
  let M : IntermediateField (lf v).K (lf v).Kb := IntermediateField.adjoin _ (Set.range fun k => i (b k))
  haveI : Finite (Set.range fun k => i (b k)) := Set.finite_range _
  haveI : FiniteDimensional (lf v).K M :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have hop : IsOpen {w : (lf v).W | w.1 ∈ (M.fixingSubgroup : Set _) ×ˢ ({1} : Set (Multiplicative ℤ))} :=
    (M.fixingSubgroup_isOpen.prod (isOpen_discrete _)).preimage continuous_subtype_val
  have hsm : IsOpen {w | r w = 1} := Subgroup.isOpen_of_mem_nhds r.ker (g := 1) <| Filter.mem_of_superset
    (hop.mem_nhds ⟨one_mem _, rfl⟩) fun w hw => by
      show (ρ (G w)).val = 1
      rw [hb _ (hGF w) fun k => i.injective ((hG w (b k)).trans
        (hw.1 ⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_range_self k)⟩)), Units.val_one]
  have hss : ∀ w, Module.End.IsSemisimple (r w).mulVecLin := by
    intro w
    obtain ⟨p, q, hlt, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (f := fun k : ℕ => r (w ^ k)) (fun k => Set.mem_range_self _) hfin
    have he' : r w ^ (q - p) = 1 := by
      have hu : IsUnit (r w ^ p) := ((Group.isUnit w).map r).pow p
      apply hu.mul_left_cancel
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, ← map_pow, ← map_pow]
      exact he.symm
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ (q - p) - 1) ?_ ?_
    · exact ((Polynomial.X_pow_sub_one_separable_iff).2 (by exact_mod_cast (by omega : q - p ≠ 0))).squarefree
    · rw [map_sub, map_pow, map_one, Polynomial.aeval_X, ← Matrix.toLin'_apply', ← Matrix.toLin'_pow, he',
        Matrix.toLin'_one]
      exact sub_self _
  refine ⟨⟨r, 0, hsm, IsNilpotent.zero, fun w => by simp, hss⟩, hfin, fun w g h => ?_⟩
  show (ρ (G w)).val = _
  rw [img_uniq (hG w) h]

theorem artBdd (hW : ArtinGalois.EL.WDa) : ArtinGalois.WeilDeligneLocalFacts.ArtinFamilyBounded := by
  intro F _ n ρ A hρ hA v
  obtain ⟨hn, h, -⟩ := hA
  subst hn
  obtain ⟨i, hi⟩ := over_ex v
  obtain ⟨U, hf, hU⟩ := res_ex hρ hi
  have ht : (A.fin v).tr = U.tr := funext fun w => by
    obtain ⟨g, hg, -⟩ := img_ex hi w
    rw [(h v i hi).2 w g hg, WD.tr, hU w g hg]
  obtain ⟨_, X, hX⟩ := (hW (lf v)).1 _ _ (A.fin v) U ht
  have hr : (Set.range (A.fin v).ρ).Finite := (hf.image fun M => X.val * M * X⁻¹.val).subset <| by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, by
      show X.val * U.ρ w * X⁻¹.val = _
      rw [← hX w, mul_assoc, Units.mul_inv, mul_one]⟩
  obtain ⟨C, hC⟩ := (hr.image (norm : Mat A.n → ℝ)).bddAbove
  refine ⟨C, fun w a b => le_trans ?_ (hC ⟨_, ⟨w, rfl⟩, rfl⟩)⟩
  rw [Matrix.linfty_opNorm_def]
  exact le_trans (by exact_mod_cast (Finset.single_le_sum (f := fun j => ‖(A.fin v).ρ w a j‖₊) (fun _ _ => zero_le) (Finset.mem_univ b)))
    (by exact_mod_cast (Finset.le_sup (f := fun a => ∑ j, ‖(A.fin v).ρ w a j‖₊) (Finset.mem_univ a)))

end ArtinGaloisProofs.e_loc3
