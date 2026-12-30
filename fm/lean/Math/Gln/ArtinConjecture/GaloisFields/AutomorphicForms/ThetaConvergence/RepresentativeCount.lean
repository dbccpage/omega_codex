import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.Reduction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ClassGroupRepresentatives
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaRegularity
open DworkFamily.St ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs

section lemmas
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem psi_alg (w : InfinitePlace k) (a : k) : ψw w (algebraMap k (RamanujanSelberg.Ad k) a) = w.embedding a := by
  show InfinitePlace.Completion.extensionEmbedding w ((algebraMap k (RamanujanSelberg.Ad k) a).1 w) = _
  rw [NumberField.AdeleRing.algebraMap_fst_apply]
  exact (InfinitePlace.Completion.extensionEmbedding_coe w _).trans (by simp)

theorem complexComponent_algebraMap (γ : GL (Fin N) k) (w : InfinitePlace k) :
    cI w (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ) = γ.val.map w.embedding := by
  ext i j
  rw [complexComponent_eq_map]
  simp only [Matrix.map_apply]
  exact psi_alg w _

theorem complexComponent_of_mul (w : InfinitePlace k) (x y : RamanujanSelberg.G k N) : cI w (x * y) = cI w x * cI w y := by
  rw [complexComponent_eq_map, complexComponent_eq_map, complexComponent_eq_map, Units.val_mul, Matrix.map_mul]

theorem complexComponent_one_eq_one (w : InfinitePlace k) : cI w (1 : RamanujanSelberg.G k N) = 1 := by
  rw [complexComponent_eq_map, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem complexComponent_bar_algebraMap (g : GlobalChoices k) (γ : GL (Fin N) k) (w : InfinitePlace k) :
    cI w (g.bar (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ)) = (γ.val.map w.embedding).map star := by
  ext i j
  rw [complexComponent_eq_map]
  simp only [Matrix.map_apply]
  show ψw w (g.c (algebraMap k (RamanujanSelberg.Ad k) (γ.val i j))) = _
  rw [g.hc.2, psi_alg, IsCMField.complexEmbedding_complexConj]
  rfl

theorem entry_le (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖A i j‖ ≤ ArtinGalois.KA.entrywiseNorm A := by
  unfold ArtinGalois.KA.entrywiseNorm
  calc ‖A i j‖ ≤ ∑ j', ‖A i j'‖ := Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖A i' j'‖ := Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem one_le_mnorm_of_mul_map_star_eq_one (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) (h : A * A.map star = 1) : 1 ≤ ArtinGalois.KA.entrywiseNorm A := by
  have e := congrFun (congrFun h ⟨0, hN⟩) ⟨0, hN⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
  have h1 : (1 : ℝ) ≤ ∑ j, ‖A ⟨0, hN⟩ j‖ * ‖A j ⟨0, hN⟩‖ := by
    have := norm_sum_le Finset.univ fun j => A ⟨0, hN⟩ j * (A.map star) j ⟨0, hN⟩
    rw [e, norm_one] at this
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_mul, Matrix.map_apply, norm_star]
  have h2 : ∑ j, ‖A ⟨0, hN⟩ j‖ * ‖A j ⟨0, hN⟩‖ ≤ ArtinGalois.KA.entrywiseNorm A * ArtinGalois.KA.entrywiseNorm A := by
    calc ∑ j, ‖A ⟨0, hN⟩ j‖ * ‖A j ⟨0, hN⟩‖ ≤ ∑ j, ArtinGalois.KA.entrywiseNorm A * ‖A j ⟨0, hN⟩‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (entry_le A _ _) (norm_nonneg _)
      _ = ArtinGalois.KA.entrywiseNorm A * ∑ j, ‖A j ⟨0, hN⟩‖ := by rw [Finset.mul_sum]
      _ ≤ ArtinGalois.KA.entrywiseNorm A * ArtinGalois.KA.entrywiseNorm A := by
          apply mul_le_mul_of_nonneg_left _ (mnorm_nonneg A)
          unfold ArtinGalois.KA.entrywiseNorm
          exact Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := fun j' => ‖A j j'‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  nlinarith [mnorm_nonneg A]

theorem mnorm_ge_one (hN : 0 < N) (g : GlobalChoices k) (γ : GL (Fin N) k)
    (hs : g.InAdelicSymmetricSpace (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ)) (w : InfinitePlace k) :
    1 ≤ ArtinGalois.KA.entrywiseNorm (cI w (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ)) := by
  apply one_le_mnorm_of_mul_map_star_eq_one hN
  have := congrArg (cI w) hs
  rw [complexComponent_of_mul, complexComponent_one_eq_one, complexComponent_bar_algebraMap] at this
  rw [complexComponent_algebraMap] at this ⊢; exact this

theorem emb_norm_one (w : InfinitePlace k) {ζ : k} (h : ζ * IsCMField.complexConj k ζ = 1) : ‖w.embedding ζ‖ = 1 := by
  have e := congrArg w.embedding h
  rw [map_mul, IsCMField.complexEmbedding_complexConj, map_one, Complex.mul_conj] at e
  have : Complex.normSq (w.embedding ζ) = 1 := by exact_mod_cast e
  rw [Complex.normSq_eq_norm_sq] at this
  nlinarith [norm_nonneg (w.embedding ζ)]
end lemmas

section bound
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem prod_ge (f : InfinitePlace k → ℝ) (hf : ∀ w, 1 ≤ f w) (w : InfinitePlace k) : f w ≤ ∏ v, f v := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  apply le_mul_of_one_le_right (le_trans zero_le_one (hf w))
  have := Finset.prod_le_prod₀ (s := Finset.univ.erase w) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) (fun v _ => hf v)
  rwa [Finset.prod_const_one] at this

set_option backward.isDefEq.respectTransparency false in
theorem bound_aux (hN : 0 < N) (g : GlobalChoices k) (γ : GL (Fin N) k)
    (hInS : g.InAdelicSymmetricSpace (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ)) (ζ : k)
    (hζ1 : ζ * IsCMField.complexConj k ζ = 1) (m : ℕ) (hm : 0 < m)
    (Φ : Fin N → Fin N → mixedEmbedding.mixedSpace k) (hΦ : ∀ i j, Φ i j = mixedEmbedding k ((m : k) * ζ * γ.val i j))
    (hΦpos : 0 < ‖Φ‖) (κ : ℕ) :
    (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ)) ^ (-(κ : ℝ))) ≤
      (m : ℝ) ^ (κ : ℝ) * ‖Φ‖ ^ (-(κ : ℝ)) := by
  simp only [complexComponent_algebraMap]
  set f : InfinitePlace k → ℝ := fun w => ArtinGalois.KA.entrywiseNorm (γ.val.map w.embedding) with hf
  have hx1 : ∀ w, 1 ≤ f w := fun w => by
    have := mnorm_ge_one hN g γ hInS w
    rwa [complexComponent_algebraMap] at this
  have hP0 : 1 ≤ ∏ v, f v := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => (1 : ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun v _ => hx1 v)
    rwa [Finset.prod_const_one] at this
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hΦle : ‖Φ‖ ≤ (m : ℝ) * ∏ v, f v := by
    have h0 : (0 : ℝ) ≤ (m : ℝ) * ∏ v, f v := by nlinarith
    refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    show max ‖(Φ i j).1‖ ‖(Φ i j).2‖ ≤ _
    refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg h0).2 fun w => ?_)
    · exact absurd w.2 (NumberField.InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
    rw [hΦ, mixedEmbedding.mixedEmbedding_apply_isComplex, map_mul, map_mul, norm_mul, norm_mul,
      emb_norm_one w.1 hζ1, mul_one, map_natCast, Complex.norm_natCast]
    have := entry_le (γ.val.map w.1.embedding) i j
    rw [Matrix.map_apply] at this
    exact mul_le_mul_of_nonneg_left (this.trans (prod_ge f hx1 w.1)) hmr.le
  calc (∏ w, f w ^ (-(κ : ℝ))) = (∏ v, f v) ^ (-(κ : ℝ)) :=
        Real.finsetProd_rpow Finset.univ f (fun w _ => le_trans zero_le_one (hx1 w)) _
    _ = (m : ℝ) ^ (κ : ℝ) * ((m : ℝ) * ∏ v, f v) ^ (-(κ : ℝ)) := by
        rw [Real.mul_rpow hmr.le (by linarith), ← mul_assoc, Real.rpow_neg hmr.le, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (m : ℝ) ^ (κ : ℝ) * ‖Φ‖ ^ (-(κ : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hΦpos hΦle (by simp)) (by positivity)

theorem pos_aux (hN : 0 < N) (γ : GL (Fin N) k) (ζ : k) (hζ : ζ ≠ 0) (m : ℕ) (hm : 0 < m)
    (Φ : Fin N → Fin N → mixedEmbedding.mixedSpace k) (hΦ : ∀ i j, Φ i j = mixedEmbedding k ((m : k) * ζ * γ.val i j)) :
    0 < ‖Φ‖ := by
  rw [norm_pos_iff]
  intro h0
  have hγne : γ.val ≠ 0 := by
    intro h
    have e := γ.mul_inv
    rw [h, zero_mul] at e
    have := congrFun (congrFun e ⟨0, hN⟩) ⟨0, hN⟩
    simp at this
  obtain ⟨i, j, hij⟩ : ∃ i j, γ.val i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hγne (Matrix.ext hc)
  have e := congrFun (congrFun h0 i) j
  rw [hΦ] at e
  have e2 : (m : k) * ζ * γ.val i j = 0 := (map_eq_zero_iff _ (mixedEmbedding_injective k)).1 e
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') hζ) hij e2
end bound

section main
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem dia_mul_val_apply (u : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) (i j : Fin N) :
    (RamanujanSelberg.blockScalarDiagonal N u * x).val i j = u.val * x.val i j := by
  rw [Units.val_mul]
  show ((Matrix.diagonal fun a : Fin N => if a.val < N then (u : RamanujanSelberg.Ad k) else 1) * x.val) i j = _
  rw [Matrix.diagonal_mul, if_pos i.isLt]

theorem localComponent_scalar_mul_entry (z : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k) (i j : Fin N) :
    (cpt w (RamanujanSelberg.blockScalarDiagonal N z * x)).val i j = z.val.2 w * (x.val i j).2 w := by
  show ((RamanujanSelberg.blockScalarDiagonal N z * x).val i j).2 w = _
  rw [dia_mul_val_apply]
  rfl
end main

theorem repCnt : ArtinGalois.AutomorphicHeckeAnalysis.Th.RepCnt := by
  intro hcs k _ _ g N
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨0, fun κ _ L _ => ?_⟩
    have : Subsingleton (g.RationalSymmetricSpaceModCenter 0) := ⟨fun a b => by
      induction a using Quot.ind
      induction b using Quot.ind
      congr 1
      apply Subtype.ext; apply Subtype.ext; apply Units.ext; apply Matrix.ext; intro i; exact i.elim0⟩
    exact Summable.of_finite
  obtain ⟨M, hM, hcore⟩ := core hcs g
  let b := Pi.basis fun _ : Fin N => Pi.basis fun _ : Fin N => mixedEmbedding.latticeBasis k
  let Λ := Submodule.span ℤ (Set.range b)
  refine ⟨Module.finrank ℝ (Fin N → Fin N → mixedEmbedding.mixedSpace k) + 1, fun κ hκ L hL => ?_⟩
  have hsumΛ : Summable fun p : Λ => ‖p‖ ^ (-(κ : ℝ)) := by
    apply ZLattice.summable_norm_rpow
    rw [ZLattice.rank ℝ Λ]
    have : ((Module.finrank ℝ (Fin N → Fin N → mixedEmbedding.mixedSpace k) + 1 : ℕ) : ℝ) ≤ κ := by exact_mod_cast hκ
    push_cast at this; linarith
  let P : g.RationalSymmetricSpaceModCenter N → Prop := fun s => ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ ∀ (w : RamanujanSelberg.Pl k) i j,
    Valued.v ((L : w.adicCompletion k) * (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s.out.1.1)).val i j) ≤ 1
  have hdata : ∀ s : {s : g.RationalSymmetricSpaceModCenter N // P s}, ∃ (γ : GL (Fin N) k) (ζ : k),
      Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ = s.1.out.1.1 ∧ ζ ≠ 0 ∧
      ζ * IsCMField.complexConj k ζ = 1 ∧ ∀ i j, ((M * L : ℕ) : k) * ζ * γ.val i j ∈ (algebraMap (𝓞 k) k).range := by
    intro s
    obtain ⟨z, hz1, hz2⟩ := s.2
    obtain ⟨γ, hγ⟩ := s.1.out.1.2
    obtain ⟨ζ, h0, h1, h2⟩ := hcore z hz1
    refine ⟨γ, ζ, hγ, h0, h1, fun i j => h2 L (γ.val i j) hL fun w => ?_⟩
    have := hz2 w i j
    rw [localComponent_scalar_mul_entry, ← hγ] at this
    exact this
  choose γf ζf hγ hζ0 hζ1 hζint using hdata
  have hML : ((M * L : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hM hL).ne'
  let Φ : {s : g.RationalSymmetricSpaceModCenter N // P s} → (Fin N → Fin N → mixedEmbedding.mixedSpace k) :=
    fun s i j => mixedEmbedding k (((M * L : ℕ) : k) * ζf s * (γf s).val i j)
  have hΦmem : ∀ s, Φ s ∈ Λ := by
    intro s
    have hsingle : ∀ (i j : Fin N) (e : mixedEmbedding.mixedSpace k),
        e ∈ Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis k)) →
        (Pi.single i (Pi.single j e : Fin N → mixedEmbedding.mixedSpace k) : Fin N → Fin N → _) ∈ Λ := by
      intro i j e he
      let f : mixedEmbedding.mixedSpace k →ₗ[ℤ] (Fin N → Fin N → mixedEmbedding.mixedSpace k) :=
        (LinearMap.single ℤ (fun _ : Fin N => Fin N → mixedEmbedding.mixedSpace k) i).comp
          (LinearMap.single ℤ (fun _ : Fin N => mixedEmbedding.mixedSpace k) j)
      have h1 : f e ∈ Submodule.map f (Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis k))) :=
        Submodule.mem_map_of_mem he
      rw [Submodule.map_span] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨⟨i, ⟨j, l⟩⟩, by simp [b, Pi.basis_apply, f]⟩
    have hdec : Φ s = ∑ i, ∑ j, (Pi.single i (Pi.single j (Φ s i j) : Fin N → mixedEmbedding.mixedSpace k) :
        Fin N → Fin N → mixedEmbedding.mixedSpace k) := by
      ext i j : 2
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
      rw [Finset.sum_eq_single j (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
      simp
    rw [hdec]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => hsingle i j _ ?_
    rw [mixedEmbedding.mem_span_latticeBasis]
    obtain ⟨a, ha⟩ := hζint s i j
    exact ⟨a, by simp [Φ, ha]⟩
  let Φ' : {s : g.RationalSymmetricSpaceModCenter N // P s} → Λ := fun s => ⟨Φ s, hΦmem s⟩
  have hinj : Function.Injective Φ' := by
    intro s1 s2 h
    have h' : ∀ i j, ζf s1 * (γf s1).val i j = ζf s2 * (γf s2).val i j := fun i j => by
      have := mixedEmbedding_injective k (congrFun (congrFun (congrArg Subtype.val h) i) j)
      exact mul_left_cancel₀ hML (by simpa only [mul_assoc] using this)
    apply Subtype.ext
    have hz0 : ζf s1 / ζf s2 ≠ 0 := div_ne_zero (hζ0 s1) (hζ0 s2)
    have hrel : s2.1.out.1.1 =
        RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom (Units.mk0 _ hz0)) * s1.1.out.1.1 := by
      rw [← hγ s1, ← hγ s2]
      apply Units.ext; apply Matrix.ext; intro i j
      rw [dia_mul_val_apply]
      show algebraMap k (RamanujanSelberg.Ad k) ((γf s2).val i j) =
        algebraMap k (RamanujanSelberg.Ad k) (ζf s1 / ζf s2) * algebraMap k (RamanujanSelberg.Ad k) ((γf s1).val i j)
      rw [← map_mul]
      congr 1
      rw [div_mul_eq_mul_div, eq_div_iff (hζ0 s2)]
      linear_combination -(h' i j)
    rw [← Quot.out_eq s1.1, ← Quot.out_eq s2.1]
    exact Quot.sound ⟨_, hrel⟩
  have hbound : ∀ s : {s : g.RationalSymmetricSpaceModCenter N // P s}, (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w s.1.out.1.1) ^ (-(κ : ℝ))) ≤
      ((M * L : ℕ) : ℝ) ^ (κ : ℝ) * ‖Φ' s‖ ^ (-(κ : ℝ)) := by
    intro s
    have hInS : g.InAdelicSymmetricSpace (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (γf s)) := by
      rw [hγ s]; exact s.1.out.2
    have hΦ : ∀ i j, Φ s i j = mixedEmbedding k (((M * L : ℕ) : k) * ζf s * (γf s).val i j) := fun i j => rfl
    have h1 := bound_aux hN g (γf s) hInS (ζf s) (hζ1 s) (M * L) (Nat.mul_pos hM hL) (Φ s) hΦ
      (pos_aux hN (γf s) (ζf s) (hζ0 s) (M * L) (Nat.mul_pos hM hL) (Φ s) hΦ) κ
    rw [hγ s] at h1
    exact h1
  have hsub : Summable fun s : {s : g.RationalSymmetricSpaceModCenter N // P s} => ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w s.1.out.1.1) ^ (-(κ : ℝ)) :=
    Summable.of_nonneg_of_le (fun s => Finset.prod_nonneg fun w _ => Real.rpow_nonneg (mnorm_nonneg _) _) hbound
      ((hsumΛ.comp_injective hinj).mul_left _)
  have hind := (summable_subtype_iff_indicator (f := fun s : g.RationalSymmetricSpaceModCenter N => ∏ w : InfinitePlace k,
    ArtinGalois.KA.entrywiseNorm (cI w s.out.1.1) ^ (-(κ : ℝ))) (s := {s | P s})).mp hsub
  refine hind.congr fun s => ?_
  by_cases hs : P s
  · rw [Set.indicator_of_mem (show s ∈ {s | P s} from hs), if_pos hs]
  · rw [Set.indicator_of_notMem (show s ∉ {s | P s} from hs), if_neg hs]

end ArtinGaloisProofs.ThetaRegularity
