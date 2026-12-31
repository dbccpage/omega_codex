import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SteinbergOrdinary
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.GaloisFromLocalComponents
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem exists_iwahori_eigenvector_quotient {Y : Type} [AddCommGroup Y] [Module ℂ Y] {ρ : Rp (GLv (Fin n) v)} [Nontrivial ρ.Y] {z : ℂ}
    {A : Submodule ℂ (GLv (Fin n) v → Y)} (hA : ∀ f, f ∈ A ↔ FSmooth f ∧ Eqv (LowerTriangularBorel v n) (dz z) f)
    (iA : IsRightInvariantSpace A) (q : AutomorphicComparison.Quo A ρ) : ∃ y : ρ.Y, y ≠ 0 ∧
      (∀ J : Subgroup (GLv (Fin n) v), N0 v n ≤ J → (∀ a ∈ J, ∃ u ∈ N0 v n, u * a ∈ LowerTriangularBorel v n) → J ≤ IntegralGLSubgroup v (Fin n) →
        ∀ g ∈ J, ρ.π g y = y) ∧
      (∀ ν, Antitone ν → ∀ R : Finset (GLv (Fin n) v), (∀ r ∈ R, r ∈ N0 v n) →
        (∀ u ∈ N0 v n, ∃! r, r ∈ R ∧ (LocalHarmonicAnalysis.Jac.tG v ν)⁻¹ * (r⁻¹ * u) * LocalHarmonicAnalysis.Jac.tG v ν ∈ N0 v n) →
        ∑ r ∈ R, ρ.π (r * LocalHarmonicAnalysis.Jac.tG v ν) y = (dz z (LocalHarmonicAnalysis.Jac.tG v ν) : ℂ) • y) ∧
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
  refine ⟨_, hy, fun J NJ fac KJ g hg => ?_, fun ν hν R RN hR => ?_, ?_⟩
  · rw [← eT _ _ (fA y)]
    congr 1; funext x
    simp only [rt, fn, memSubgroupProduct_mul_right NJ fac hg, map_mul, dz_eq_one_of_mem_integralGL z (KJ hg), mul_one]
  · have k := key NP hd (tG_mem_parGL ν _) (fun u hu => (up_conj 0 (fun a b c => by simpa using hν c.le) hu).1)
      RN hR (fn_eqv y) (fun g hg => if_neg hg) fun r hr u hu g => congrFun (fn_J z y (N_J (mul_mem (mul_mem hr
        (up_conj 0 (fun a b c => by simpa using hν c.le) hu).1) (inv_mem hr)))) g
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
theorem exists_iwahori_eigenvector_induced {ρ : Rp (GLv (Fin n) v)} [Nontrivial ρ.Y] {β : Blocks n} {x z} (e : ∀ i, x i + β.rho i = z)
    (hβ : ∀ a b, β.blk b < β.blk a ↔ b < a) (q : AutomorphicComparison.Quo (ParabolicInducedSpace β (fun _ => triv _) x) ρ) : ∃ y : ρ.Y, y ≠ 0 ∧
      (∀ J : Subgroup (GLv (Fin n) v), N0 v n ≤ J → (∀ a ∈ J, ∃ u ∈ N0 v n, u * a ∈ LowerTriangularBorel v n) → J ≤ IntegralGLSubgroup v (Fin n) →
        ∀ g ∈ J, ρ.π g y = y) ∧
      (∀ ν, Antitone ν → ∀ R : Finset (GLv (Fin n) v), (∀ r ∈ R, r ∈ N0 v n) →
        (∀ u ∈ N0 v n, ∃! r, r ∈ R ∧ (LocalHarmonicAnalysis.Jac.tG v ν)⁻¹ * (r⁻¹ * u) * LocalHarmonicAnalysis.Jac.tG v ν ∈ N0 v n) →
        ∑ r ∈ R, ρ.π (r * LocalHarmonicAnalysis.Jac.tG v ν) y = (dz z (LocalHarmonicAnalysis.Jac.tG v ν) : ℂ) • y) ∧
      ρ.π (LocalHarmonicAnalysis.Jac.tG v fun _ => 1) y = (dz z (LocalHarmonicAnalysis.Jac.tG v fun _ : Fin n => 1) : ℂ) • y := by
  obtain ⟨T, hT, eT⟩ := q
  let L := LinearMap.funLeft ℂ (⨂[ℂ] i : Fin β.r, (triv (GLv (β.B i) v)).Y)
    fun g : GLv (Fin n) v => Jn n _ * g
  have Lr : ∀ g f, L (rt g f) = rt g (L f) := fun g f => funext fun x => congrArg f (mul_assoc ..)
  have LL : ∀ f, L (L f) = f := fun f => funext fun x => congrArg f (w_w x)
  refine exists_iwahori_eigenvector_quotient (A := (ParabolicInducedSpace β (fun _ => triv _) x).comap L) (fun f => mem_A e hβ)
    (fun g f hf => (mem_A (f := rt g f) e hβ).2 ?_) ⟨T ∘ₗ L, eq_top_iff.2 fun x _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨a, b⟩ := (mem_A (f := f) e hβ).1 hf
    exact ⟨a.rt g, fun p hp x => by simpa [rt, mul_assoc] using b p hp (x * g)⟩
  · obtain ⟨φ, hφ, rfl⟩ := hT.ge (Submodule.mem_top (x := x))
    exact ⟨L φ, by rwa [SetLike.mem_coe, Submodule.mem_comap, LL], congrArg T (LL φ)⟩
  · exact (congrArg T (Lr g f)).trans (eT g _ hf)
theorem heckeOperator_eq_sum_representatives {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (TameTaylorWilesSystems.Gv v 2) M) (J : Subgroup (TameTaylorWilesSystems.Gv v 2))
    (t : TameTaylorWilesSystems.Gv v 2) (y : M) (hy : ∀ g ∈ J, ρ g y = y) (R : Finset (TameTaylorWilesSystems.Gv v 2)) (h1 : ∀ r ∈ R, r ∈ J)
    (h2 : ∀ a ∈ J, ∃! r, r ∈ R ∧ r⁻¹ * a ∈ J ∧ t⁻¹ * (r⁻¹ * a) * t ∈ J) :
    TameTaylorWilesSystems.hkR ρ J J 1 t y = ∑ r ∈ R, ρ (r * t) y := by
  have mem : ∀ c : J, c ∈ TameTaylorWilesSystems.cap J J t ↔ t⁻¹ * c * t ∈ J := fun c => by
    simp only [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨j, hj, e⟩
      have : (c : TameTaylorWilesSystems.Gv v 2) = t * j * t⁻¹ := e.symm
      rw [this]; simpa [mul_assoc] using hj
    · intro h
      exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩
  let f : R → J ⧸ TameTaylorWilesSystems.cap J J t := fun r => QuotientGroup.mk ⟨r, h1 r r.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro r r' e
      have e' := (QuotientGroup.eq (s := TameTaylorWilesSystems.cap J J t)).1 e
      have m := (mem _).1 e'
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv] at m
      obtain ⟨x, -, hx⟩ := h2 r' (h1 _ r'.2)
      have a1 := hx r ⟨r.2, mul_mem (inv_mem (h1 _ r.2)) (h1 _ r'.2), m⟩
      have a2 := hx r' ⟨r'.2, by simp, by simp [one_mem]⟩
      exact Subtype.ext (a1.trans a2.symm)
    · intro c
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨r, ⟨hr, m1, m2⟩, -⟩ := h2 a a.2
      refine ⟨⟨r, hr⟩, (QuotientGroup.eq (s := TameTaylorWilesSystems.cap J J t)).2 ((mem _).2 ?_)⟩
      simpa using m2
  let e := Equiv.ofBijective f bij
  have fin : Finite (J ⧸ TameTaylorWilesSystems.cap J J t) := Finite.of_equiv _ e
  have := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J t)
  rw [TameTaylorWilesSystems.hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, ← e.sum_comp, ← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun r _ => ?_
  have o : (e r).out⁻¹ * ⟨r, h1 r r.2⟩ ∈ TameTaylorWilesSystems.cap J J t :=
    (QuotientGroup.eq (s := TameTaylorWilesSystems.cap J J t)).1 ((QuotientGroup.out_eq' (e r)))
  have m := (mem _).1 (inv_mem o)
  have e2 : ((e r).out : TameTaylorWilesSystems.Gv v 2) * t = r * t * (t⁻¹ * ((((e r).out⁻¹ * ⟨r, h1 r r.2⟩)⁻¹ : J) : TameTaylorWilesSystems.Gv v 2) * t) := by
    simp [mul_assoc]
  simp only [Pi.one_apply, one_smul]
  rw [e2, map_mul, Module.End.mul_apply, hy _ m]
section two
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
theorem mem_iwahori_iff₄ {x : TameTaylorWilesSystems.Gv v 2} : x ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ↔ x ∈ IntegralGLSubgroup v (Fin 2) ∧ ‖x.val 1 0‖ < 1 := by
  rw [((TameTaylorWilesSystems.finIdx F v 2 (fun i => i.val) (fun i => i.val) 1).2.1 x), mem_integralGLSubgroup]
  refine ⟨fun h => ⟨⟨fun i j => (TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).2 (h.1 i j).1, fun i j => (TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).2 (h.1 i j).2⟩,
    (TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).2 (h.2 1 0 (by simp))⟩, fun h => ⟨fun i j => ⟨(TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.1.1 i j), (TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.1.2 i j)⟩,
    fun i j e => ?_⟩⟩
  have : i = 1 ∧ j = 0 := by omega
  obtain ⟨rfl, rfl⟩ := this
  exact (TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 h.2
def nU (x : Fv F v) : GLv (Fin 2) v :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
theorem unipotent_mem_of_norm_le_one {x : Fv F v} (h : ‖x‖ ≤ 1) : nU x ∈ N0 v 2 := by
  refine ⟨mem_rad.2 fun i j e => ?_, mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [nU]
  · fin_cases i <;> fin_cases j <;> simp_all [nU]
  · fin_cases i <;> fin_cases j <;> simp_all [nU]
theorem norm_iwahori_entry_eq_one {a : TameTaylorWilesSystems.Gv v 2} (h : a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) : ‖a.val 1 1‖ = 1 := by
  obtain ⟨k, l⟩ := mem_iwahori_iff₄.1 h
  have i := (mem_integralGLSubgroup.1 k).1
  refine le_antisymm (i 1 1) (not_lt.1 fun c => ?_)
  have d := norm_det_integralGLSubgroup k
  rw [Matrix.det_fin_two, sub_eq_add_neg] at d
  have b := IsUltrametricDist.norm_add_le_max (a.val 0 0 * a.val 1 1) (-(a.val 0 1 * a.val 1 0))
  rw [d, norm_neg, norm_mul, norm_mul] at b
  have b1 : ‖a.val 0 0‖ * ‖a.val 1 1‖ < 1 := by nlinarith [i 0 0, norm_nonneg (a.val 1 1), norm_nonneg (a.val 0 0)]
  have b2 : ‖a.val 0 1‖ * ‖a.val 1 0‖ < 1 := by nlinarith [i 0 1, norm_nonneg (a.val 1 0), norm_nonneg (a.val 0 1)]
  exact absurd b (not_le.2 (max_lt b1 b2))
theorem exists_unipotent_mul_mem_of_iwahori {a : TameTaylorWilesSystems.Gv v 2} (h : a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) : ∃ u ∈ N0 v 2, u * a ∈ LowerTriangularBorel v 2 := by
  have e := norm_iwahori_entry_eq_one h
  have n0 : a.val 1 1 ≠ 0 := fun z => by simp [z] at e
  refine ⟨nU (-(a.val 0 1 / a.val 1 1)), unipotent_mem_of_norm_le_one ?_, mem_lowerTriangularBorel_iff.2 fun i j c => ?_⟩
  · rw [norm_neg, norm_div, e, div_one]
    exact (mem_integralGLSubgroup.1 (mem_iwahori_iff₄.1 h).1).1 0 1
  · have : i = 0 ∧ j = 1 := by omega
    obtain ⟨rfl, rfl⟩ := this
    simp [nU, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
end two
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AdelicSymplecticBasics (Fv)
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
def ν2 : Fin 2 → ℤ := ![1, 0]
theorem ν2_anti : Antitone ν2 := fun a b h => by
  fin_cases a <;> fin_cases b <;> simp_all [ν2]
theorem tG_eq_diagonalPowerOnSet : tG v ν2 = TameTaylorWilesSystems.diagonalPowerOnSet (unif v) (TameTaylorWilesSystems.firstS 2 1) := Units.ext (by
  rw [uniformizerTorus_val]
  show _ = Matrix.diagonal _
  congr 1
  funext i
  fin_cases i <;> simp [ν2, TameTaylorWilesSystems.firstS])
theorem conj_tG_mem_iwahori {b : TameTaylorWilesSystems.Gv v 2} (hb : b ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (hp : b ∈ LowerTriangularBorel v 2) : (tG v ν2)⁻¹ * b * tG v ν2 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 := by
  have e : ((tG v ν2)⁻¹ * b * tG v ν2).val = Cj (-ν2) b.val := by
    have := uniformizerTorus_conj_val (v := v) (μ := -ν2) (g := b)
    rwa [tG_map_neg, inv_inv] at this
  obtain ⟨k, l⟩ := mem_iwahori_iff₄.1 hb
  have i := (mem_integralGLSubgroup.1 k).1
  have z := mem_lowerTriangularBorel_iff.1 hp 0 1 (by simp)
  have nu : ‖(unif v).val‖ < 1 := by
    rw [norm_unif]; exact inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)
  have nb : ‖(unif v).val‖ * ‖b.val 1 0‖ < 1 := by nlinarith [norm_nonneg (unif v).val, norm_nonneg (b.val 1 0)]
  refine mem_iwahori_iff₄.2 ⟨mem_integralGL_iff_norm_det.2 ⟨fun x y => ?_, ?_⟩, ?_⟩
  · rw [e]
    fin_cases x <;> fin_cases y <;> simp [Cj, ν2, z, i 0 0, i 1 1]
    exact nb.le
  · have : ((tG v ν2)⁻¹ * b * tG v ν2).val.det = b.val.det := by
      simp only [Units.val_mul, Matrix.det_mul]
      rw [mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]
      simp
    rw [this]; exact norm_det_integralGLSubgroup k
  · rw [e]
    simp [Cj, ν2]
    exact nb
theorem integralUnipotent_le_iwahori : N0 v 2 ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 := fun g h => mem_iwahori_iff₄.2 ⟨h.2, by
  rw [mem_rad.1 h.1 1 0 (by simp)]; simp⟩
theorem iwahori_le_integralGL₁₄ : TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ≤ IntegralGLSubgroup v (Fin 2) := fun _ h => (mem_iwahori_iff₄.1 h).1
theorem st_U {ρ : Rp (GLv (Fin 2) v)} [Nontrivial ρ.Y] {z : ℂ}
    (q : AutomorphicComparison.Quo (ParabolicInducedSpace (borel 2) (fun _ => triv _) fun i : Fin 2 => z - rhoB 2 i) ρ) :
    ∃ y : ρ.Y, y ≠ 0 ∧ y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 ∧
      TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (unif v) (TameTaylorWilesSystems.firstS 2 1)) y = (dz z (tG v ν2) : ℂ) • y ∧
      ρ.π (tG v fun _ => 1) y = (dz z (tG v fun _ : Fin 2 => 1) : ℂ) • y := by
  have e : ∀ i : Fin 2, z - rhoB 2 i + (borel 2).rho i = z := fun i => by rw [borel_rho, sub_add_cancel]
  obtain ⟨y, y0, hJ, hS, hC⟩ := exists_iwahori_eigenvector_induced (β := borel 2) e (fun _ _ => Iff.rfl) q
  have fx := hJ (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) integralUnipotent_le_iwahori (fun a ha => exists_unipotent_mul_mem_of_iwahori ha) iwahori_le_integralGL₁₄
  refine ⟨y, y0, ?_, ?_, hC⟩
  · refine Submodule.mem_iInf _ |>.2 fun u => Submodule.mem_iInf _ |>.2 fun hu => ?_
    simp [fx u hu, sub_eq_zero]
  obtain ⟨R, RN, hR⟩ := reps_t (v := v) ν2
  rw [← tG_eq_diagonalPowerOnSet, heckeOperator_eq_sum_representatives ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) _ y fx R (fun r hr => integralUnipotent_le_iwahori (RN r hr))]
  · exact hS ν2 ν2_anti R RN hR
  intro a ha
  obtain ⟨u, hu, hb⟩ := exists_unipotent_mul_mem_of_iwahori ha
  have bJ : u * a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 := mul_mem (integralUnipotent_le_iwahori hu) ha
  have bc := conj_tG_mem_iwahori bJ hb
  obtain ⟨r, ⟨r1, r2⟩, r3⟩ := hR _ (inv_mem hu)
  refine ⟨r, ⟨r1, mul_mem (inv_mem (integralUnipotent_le_iwahori (RN r r1))) ha, ?_⟩, ?_⟩
  · have : (tG v ν2)⁻¹ * (r⁻¹ * a) * tG v ν2 =
        ((tG v ν2)⁻¹ * (r⁻¹ * u⁻¹) * tG v ν2) * ((tG v ν2)⁻¹ * (u * a) * tG v ν2) := by simp [mul_assoc]
    rw [this]
    exact mul_mem (integralUnipotent_le_iwahori r2) bc
  · rintro r' ⟨hr', m1, m2⟩
    have par := par_norm (inv_mem (tG_mem_parGL ν2 _)) (mul_mem (inv_mem (RN r' hr').1) (inv_mem hu.1))
    rw [inv_inv] at par
    refine r3 r' ⟨hr', par, iwahori_le_integralGL₁₄ ?_⟩
    have : (tG v ν2)⁻¹ * (r'⁻¹ * u⁻¹) * tG v ν2 =
        ((tG v ν2)⁻¹ * (r'⁻¹ * a) * tG v ν2) * ((tG v ν2)⁻¹ * (u * a) * tG v ν2)⁻¹ := by simp [mul_assoc]
    rw [this]
    exact mul_mem m2 (inv_mem bc)
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
