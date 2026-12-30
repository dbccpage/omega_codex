import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SteinbergIwahoriVector
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
namespace SteinbergAndConvergenceLemmas
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem memSubgroupProduct_mul_iwahori_iff {a} (h : a ∈ Iwb v n 1) {g} : Om (LowerTriangularBorel v n) (N0 v n) (g * a) ↔ Om (LowerTriangularBorel v n) (N0 v n) g :=
  memSubgroupProduct_mul_right N_J (fun _ h => (J_fac h).imp fun _ h => ⟨h.1, h.2.1⟩) h
theorem fn_J {Y : Type} [AddCommGroup Y] [Module ℂ Y] (z : ℂ) (y : Y) {a} (h : a ∈ Iwb v n 1) :
    rt a (fn (LowerTriangularBorel v n) (N0 v n) (dz z) y) = fn (LowerTriangularBorel v n) (N0 v n) (dz z) y := funext fun g => by
  simp only [rt, fn, memSubgroupProduct_mul_iwahori_iff h, map_mul, dz_eq_one_of_mem_integralGL z (J_K h), mul_one]
theorem quo_eig {Y : Type} [AddCommGroup Y] [Module ℂ Y] {ρ : Rp (GLv (Fin n) v)} [Nontrivial ρ.Y] {z : ℂ}
    {A : Submodule ℂ (GLv (Fin n) v → Y)} (hA : ∀ f, f ∈ A ↔ FSmooth f ∧ Eqv (LowerTriangularBorel v n) (dz z) f)
    (iA : IsRightInvariantSpace A) (q : AutomorphicComparison.Quo A ρ) : ∃ y : ρ.Y, y ≠ 0 ∧ (∀ g ∈ Iwb v n 1, ρ.π g y = y) ∧
      (∀ ν, Antitone ν → HeckeEig ρ (Iwb v n 1) (LocalHarmonicAnalysis.Jac.tG v ν) y (dz z (LocalHarmonicAnalysis.Jac.tG v ν))) ∧
      ρ.π (LocalHarmonicAnalysis.Jac.tG v fun _ => 1) y = (dz z (LocalHarmonicAnalysis.Jac.tG v fun _ : Fin n => 1) : ℂ) • y := by
  obtain ⟨T, hT, eT⟩ := q
  have fA : ∀ y, fn (LowerTriangularBorel v n) (N0 v n) (dz z) y ∈ A := fun y =>
    (hA _).2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open 1, fun j hj => fn_J z y (C_J hj)⟩, fn_eqv y⟩
  have hd : ∀ u ∈ N0 v n, dz z u = 1 := fun u h => dz_eq_one_of_mem_integralGL z h.2
  obtain ⟨y, hy⟩ : ∃ y, T (fn (LowerTriangularBorel v n) (N0 v n) (dz z) y) ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := exists_ne (0 : ρ.Y)
    obtain ⟨φ, hφ, rfl⟩ : x ∈ A.map T := hT ▸ trivial
    obtain ⟨s, e⟩ := (hA φ).1 hφ
    obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (s.mem_nhds (show rt 1 φ = φ from funext fun g => by simp [rt]))
    obtain ⟨S, SK, hS⟩ := cover (v := v) (n := n)
    obtain ⟨R, RN, hR⟩ := reps_t (v := v) ((m + 1 : ℕ) • mu n)
    refine hx (gen NP hd (tG_mem_parGL _ _) inf_le_right (C := PrincipalCongruenceSubgroupGL v (Fin n) (m + 1)) (fun _ a _ b => principalCongruenceSubgroupGL_conj a b)
      (fun c hc g => memSubgroupProduct_mul_iwahori_iff (C_J (principalCongruenceSubgroupGL_anti (by omega) hc))) (fun u hu => up_conj _ (fun a b c => ?_) hu) RN hR
      (W := A ⊓ LinearMap.ker T) (fun g f hf => ⟨iA g f hf.1, ?_⟩) (fun y => ⟨fA y, h y⟩) S SK φ e
      (fun c hc g => congrFun (hm c (principalCongruenceSubgroupGL_anti (by omega) hc)) g)
      fun g hg => let ⟨s, a, b⟩ := hS g; absurd b (hg s a)).2
    · have : (a : ℤ) + 1 ≤ b := by exact_mod_cast c
      simp only [mu, Pi.smul_apply, nsmul_eq_mul]; nlinarith
    · exact (eT g f hf.1).trans (by rw [show T f = 0 from hf.2, map_zero])
  refine ⟨_, hy, fun g hg => by rw [← eT _ _ (fA y), fn_J z y hg], fun ν hν => ?_, ?_⟩
  · obtain ⟨R, RN, hR⟩ := reps_t (v := v) ν
    refine ⟨R.image (· * LocalHarmonicAnalysis.Jac.tG v ν), fun x hx => ?_, fun a ha => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨r, N_J (RN r hr), 1, one_mem _, (mul_one _).symm⟩
    · obtain ⟨u, hu, h1, h2⟩ := J_fac ha
      have b := C_J (low_conj hν h1 h2)
      obtain ⟨r, ⟨r1, r2⟩, r3⟩ := hR _ (inv_mem hu)
      refine ⟨_, ⟨Finset.mem_image_of_mem _ r1, by simpa [mul_assoc] using mul_mem (N_J r2) b⟩, ?_⟩
      rintro x ⟨hx, h⟩
      obtain ⟨r', hr, rfl⟩ := Finset.mem_image.1 hx
      have := par_norm (inv_mem (tG_mem_parGL ν _)) (mul_mem (inv_mem (RN r' hr).1) (inv_mem hu.1))
      rw [inv_inv] at this
      rw [r3 r' ⟨hr, this, by simpa [mul_assoc] using J_K (mul_mem h (inv_mem b))⟩]
    · have k := key NP hd (tG_mem_parGL ν _) (fun u hu => (up_conj 0 (fun a b c => by simpa using hν c.le) hu).1)
        RN hR (fn_eqv y) (fun g hg => if_neg hg) fun r hr u hu g => congrFun (fn_J z y (N_J (mul_mem (mul_mem hr
          (up_conj 0 (fun a b c => by simpa using hν c.le) hu).1) (inv_mem hr)))) g
      rw [Finset.sum_image fun _ _ _ _ h => mul_right_cancel h]
      conv_rhs => rw [k]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [map_smul, smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul, eT _ _ (fA _)]
      congr 3
      rw [fn, if_pos ⟨r, RN r hr, by simp⟩, hd _ (inv_mem (RN r hr))]; simp
  · rw [← eT _ _ (fA y), ← map_smul]
    congr 1; funext g
    rw [rt, ← tμ_eq, tμ_const_comm, tμ_eq]
    exact fn_eqv y _ (tG_mem_parGL _ _) g
theorem ind_eig {ρ : Rp (GLv (Fin n) v)} [Nontrivial ρ.Y] {β : Blocks n} {x z} (e : ∀ i, x i + β.rho i = z)
    (hβ : ∀ a b, β.blk b < β.blk a ↔ b < a) (q : AutomorphicComparison.Quo (ParabolicInducedSpace β (fun _ => triv _) x) ρ) : ∃ y : ρ.Y, y ≠ 0 ∧
    (∀ g ∈ Iwb v n 1, ρ.π g y = y) ∧
      (∀ ν, Antitone ν → HeckeEig ρ (Iwb v n 1) (LocalHarmonicAnalysis.Jac.tG v ν) y (dz z (LocalHarmonicAnalysis.Jac.tG v ν))) ∧
      ρ.π (LocalHarmonicAnalysis.Jac.tG v fun _ => 1) y = (dz z (LocalHarmonicAnalysis.Jac.tG v fun _ : Fin n => 1) : ℂ) • y := by
  obtain ⟨T, hT, eT⟩ := q
  let L := LinearMap.funLeft ℂ (⨂[ℂ] i : Fin β.r, (triv (GLv (β.B i) v)).Y)
    fun g : GLv (Fin n) v => Jn n _ * g
  have Lr : ∀ g f, L (rt g f) = rt g (L f) := fun g f => funext fun x => congrArg f (mul_assoc ..)
  have LL : ∀ f, L (L f) = f := fun f => funext fun x => congrArg f (w_w x)
  refine quo_eig (A := (ParabolicInducedSpace β (fun _ => triv _) x).comap L) (fun f => mem_A e hβ)
    (fun g f hf => (mem_A (f := rt g f) e hβ).2 ?_) ⟨T ∘ₗ L, eq_top_iff.2 fun x _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨a, b⟩ := (mem_A (f := f) e hβ).1 hf
    exact ⟨a.rt g, fun p hp x => by simpa [rt, mul_assoc] using b p hp (x * g)⟩
  · obtain ⟨φ, hφ, rfl⟩ := hT.ge (Submodule.mem_top (x := x))
    exact ⟨L φ, by rwa [SetLike.mem_coe, Submodule.mem_comap, LL], congrArg T (LL φ)⟩
  · exact (congrArg T (Lr g f)).trans (eT g _ hf)
theorem st_eig {ρ : Rp (GLv (Fin n) v)} (h : IsSt ρ) : ∃ z : ℂ, ∃ y : ρ.Y, y ≠ 0 ∧
    (∀ g ∈ Iwb v n 1, ρ.π g y = y) ∧
      (∀ ν, Antitone ν → HeckeEig ρ (Iwb v n 1) (LocalHarmonicAnalysis.Jac.tG v ν) y (dz z (LocalHarmonicAnalysis.Jac.tG v ν))) ∧
      ρ.π (LocalHarmonicAnalysis.Jac.tG v fun _ => 1) y = (dz z (LocalHarmonicAnalysis.Jac.tG v fun _ : Fin n => 1) : ℂ) • y := by
  obtain ⟨g, z, q⟩ := h
  have := g.2.1
  have e : ∀ i : Fin n, z - rhoB n i + (borel n).rho i = z := fun i => by rw [borel_rho, sub_add_cancel]
  exact ⟨z, ind_eig (β := borel n) e (fun _ _ => Iff.rfl) q⟩
theorem dz_tG_eq_prod_norm_cpow (z : ℂ) (ν : Fin n → ℤ) : (dz z (LocalHarmonicAnalysis.Jac.tG v ν) : ℂ) = ∏ i, (‖(unif v ^ ν i).val‖ : ℂ) ^ z := by
  show (‖(diagonal _).det‖ : ℂ) ^ z = _
  rw [det_diagonal, norm_prod, Lc.cpow_prod _ _ fun _ => norm_nonneg _]
end SteinbergAndConvergenceLemmas
open CharactersWithLocalConditions AutomorphyLiftingStatement SteinbergAndConvergenceLemmas
theorem geraghtySteinbergOrdinary_holds (K : GaloisRepresentationFacts) (B : Bas) : GeraghtySteinbergOrdinary := by
  intro n π l _ ι h w st a wa P hP hl
  obtain rfl := (K.wtOps _ n π.π).2.1 _ _ w wa
  obtain ⟨z, y, y0, h1, h2, h3⟩ := st_eig (st P hP hl)
  refine ⟨1, y, one_pos, y0, h1, fun j j1 jn => ?_⟩
  obtain ⟨ω, c, -⟩ := B.cc _ n π.π (by omega)
  obtain ⟨N, N0, hN⟩ := cc_fin K B (.inl h) w (by simp) c
  have cc := (B.locF _ n π.π (π.pt P hP).v).2.2.2.2.2.1 ω c (SymplecticTransfer.unif _)
  have e : LocalHarmonicAnalysis.Jac.tG (π.pt P hP).v (fun _ : Fin n => 1) = GeneralLinearGroup.scalar _ (SymplecticTransfer.unif _) :=
    Units.ext (by simp [LocalHarmonicAnalysis.Jac.uniformizerTorus_val])
  have h4 := (congrArg (fun g => (π.loc P hP).π g y) e).symm.trans h3
  have h5 := smul_left_injective ℂ y0 ((LinearMap.congr_fun cc y).symm.trans h4)
  have h6 : ((‖(SymplecticTransfer.unif (π.pt P hP).v).val‖ : ℂ) ^ z) ^ (n * N) = 1 := by
    have : ((ω.loc (π.pt P hP).v (SymplecticTransfer.unif (π.pt P hP).v) : ℂˣ) : ℂ) ^ N = 1 := congrArg Units.val
      ((congrArg (· ^ N) ((((B.abs _).2 ω).2 _).2 _)).trans (hN (localIdeleEmbedding₂ _ (SymplecticTransfer.unif (π.pt P hP).v))))
    simpa [dz_tG_eq_prod_norm_cpow, pow_mul] using (congrArg (· ^ N) h5).symm.trans this
  refine ⟨ι.symm (dz z (LocalHarmonicAnalysis.Jac.tG (π.pt P hP).v (SymplecticTransfer.om n j))), ?_, ?_⟩
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_pos (show 0 < n by omega) N0).ne').1 ?_
    rw [← norm_pow, ← map_pow, dz_tG_eq_prod_norm_cpow, ← Finset.prod_pow, Finset.prod_eq_one, map_one, norm_one]
    intro i _
    unfold SymplecticTransfer.om; split_ifs
    · simpa using h6
    · simp
  · have := h2 (SymplecticTransfer.om n j) fun a b c => by
      have : a.val ≤ b.val := c
      unfold SymplecticTransfer.om; split_ifs <;> omega
    rw [tμ_eq]
    simpa using this
end AutomorphicRepresentationsGL
