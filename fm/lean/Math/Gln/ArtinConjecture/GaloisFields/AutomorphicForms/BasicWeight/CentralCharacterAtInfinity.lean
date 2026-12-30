import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.Integrality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterValuation
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {n : ℕ}

theorem rho_sum : ∀ n : ℕ, ∑ a : Fin n, AutomorphicRepresentationsGL.rhoB n a = 0 := by
  intro n
  have h : ∑ a : Fin n, AutomorphicRepresentationsGL.rhoB n a = ∑ a : Fin n, -AutomorphicRepresentationsGL.rhoB n a := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun a => ?_
    simp only [Fin.revPerm_apply, AutomorphicRepresentationsGL.rhoB, Fin.val_rev]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Finset.sum_neg_distrib] at h
  linear_combination h / 2

theorem prod_zpow_sum {ι : Type} (S : Finset ι) {u : ℂ} (hu : u ≠ 0) (k : ι → ℤ) :
    ∏ a ∈ S, u ^ k a = u ^ ∑ a ∈ S, k a := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hu, ih]

theorem cen_mult {a : Fin n → ℤ × ℂ} (h0 : ∀ i, (a i).2 = 0) (hs : ∑ i, (a i).1 = 0) (c : ℂ) (hc : c ≠ 0) :
    (∏ i, AutomorphicRepresentationsGL.chC (a i).1 (a i).2 c * (‖c‖ : ℂ) ^ ((Module.finrank ℝ ℂ : ℂ) * AutomorphicRepresentationsGL.rhoB n i)) = 1 := by
  have hr : (‖c‖ : ℂ) ≠ 0 := by simp [hc]
  have hu : c / (‖c‖ : ℂ) ≠ 0 := div_ne_zero hc hr
  simp only [AutomorphicRepresentationsGL.chC, h0, mul_zero, Complex.cpow_zero, mul_one, Finset.prod_mul_distrib]
  rw [prod_zpow_sum _ hu, hs, zpow_zero, one_mul]
  simp only [Complex.cpow_def_of_ne_zero hr]
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Finset.mul_sum, rho_sum]
  simp

theorem scalarMatrix_val₂ {A : Type} [CommRing A] (z : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A).val = Matrix.diagonal fun _ => (z : A) := ArtinGaloisProofs.F8B_cen.val_scalarGL z

theorem span_cen {a : Fin n → ℤ × ℂ} (h0 : ∀ i, (a i).2 = 0) (hs : ∑ i, (a i).1 = 0) {f : GL (Fin n) ℂ → ℂ}
    (hf : f ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)) (c : ℂˣ) (g : GL (Fin n) ℂ) :
    f (g * RamanujanSelberg.blockScalarDiagonal n c) = f g := by
  induction hf using Submodule.span_induction generalizing g with
  | mem x hx =>
    rw [ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, hx.2.2 _ g (by rw [scalarMatrix_val₂]; exact Matrix.blockTriangular_diagonal _)]
    simp only [scalarMatrix_val₂, Matrix.diagonal_apply_eq]
    rw [cen_mult h0 hs _ c.ne_zero, one_mul]
  | zero => rfl
  | add x y _ _ hx hy => exact congrArg₂ (· + ·) (hx g) (hy g)
  | smul r x _ hx => exact congrArg (r • ·) (hx g)

def eu (t : ℝ) : ℂˣ := Units.mk0 (Complex.exp t) (Complex.exp_ne_zero _)

theorem exp_one_eq_scalar (t : ℝ) : AutomorphicRepresentationsGL.matrixExpGL (1 : Matrix (Fin n) (Fin n) ℂ) t = RamanujanSelberg.blockScalarDiagonal n (eu t) := by
  apply Units.ext
  rw [scalarMatrix_val₂]
  show NormedSpace.exp ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = _
  rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [eu, ← Complex.exp_eq_exp_ℂ]

theorem expUnit_add₄ (s t : ℝ) : eu (s + t) = eu s * eu t := Units.ext (by simp [eu, Complex.exp_add])

theorem maps_cen {H : Type} [Group H] (j : GL (Fin n) ℂ →* H) (V : Submodule ℂ (H → ℂ)) {a : Fin n → ℤ × ℂ}
    (h0 : ∀ i, (a i).2 = 0) (hs : ∑ i, (a i).1 = 0)
    (hm : AutomorphicRepresentationsGL.Maps j (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)) V) :
    ∃ ψ ∈ V, ∃ g, ψ g ≠ 0 ∧ ∀ c : ℂˣ, ψ (g * j (RamanujanSelberg.blockScalarDiagonal n c)) = ψ g := by
  obtain ⟨T, hT, f, hf, hne⟩ := hm
  obtain ⟨hV, hK, hL⟩ := hT f hf
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  refine ⟨T f, hV, g, hg, fun c => ?_⟩
  have hl : AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (1 : Matrix (Fin n) (Fin n) ℂ) f = 0 := by
    funext x
    simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, MonoidHom.id_apply, exp_one_eq_scalar, span_cen h0 hs hf, deriv_const, Pi.zero_apply]
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => T f (g * j (RamanujanSelberg.blockScalarDiagonal n (eu t)))) 0 t := by
    intro t
    have h1 := hL 1 (g * j (RamanujanSelberg.blockScalarDiagonal n (eu t)))
    rw [hl, map_zero] at h1
    simp only [exp_one_eq_scalar, Pi.zero_apply] at h1
    have h1' : HasDerivAt (fun s : ℝ => T f (g * j (RamanujanSelberg.blockScalarDiagonal n (eu t)) * j (RamanujanSelberg.blockScalarDiagonal n (eu s)))) 0 (t + -t) := by
      simpa using h1
    have h2 := HasDerivAt.comp_add_const t (-t) h1'
    have e2 : (fun u : ℝ => T f (g * j (RamanujanSelberg.blockScalarDiagonal n (eu u)))) =
        fun u => T f (g * j (RamanujanSelberg.blockScalarDiagonal n (eu t)) * j (RamanujanSelberg.blockScalarDiagonal n (eu (u + -t)))) := by
      funext u
      rw [mul_assoc, ← map_mul, ← ArtinGaloisProofs.F8B_cen.scalarGL_mul₃, ← expUnit_add₄, show t + (u + -t) = u by ring]
    rw [e2]
    exact h2
  have hconst : ∀ t : ℝ, T f (g * j (RamanujanSelberg.blockScalarDiagonal n (eu t))) = T f g := by
    intro t
    rw [is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0]
    have : eu 0 = 1 := Units.ext (by simp [eu])
    rw [this, ArtinGaloisProofs.F8B_cen.scalarGL_one₂, map_one, mul_one]
  have hu : ∀ u : ℂˣ, ‖(u : ℂ)‖ = 1 → ∀ x, T f (x * j (RamanujanSelberg.blockScalarDiagonal n u)) = T f x := by
    intro u hu x
    have hk : (RamanujanSelberg.blockScalarDiagonal n u : GL (Fin n) ℂ) ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) := Subgroup.subset_closure (by
      show (RamanujanSelberg.blockScalarDiagonal n u : GL (Fin n) ℂ).valᴴ * (RamanujanSelberg.blockScalarDiagonal n u : GL (Fin n) ℂ).val = 1
      rw [scalarMatrix_val₂, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [Complex.conj_mul', hu])
    have e : SymplecticTransfer.rt (RamanujanSelberg.blockScalarDiagonal n u) f = f := funext fun y => span_cen h0 hs hf u y
    have := congrFun (hK _ hk) x
    rw [e] at this
    exact this.symm
  let u : ℂˣ := (eu (Real.log ‖(c : ℂ)‖))⁻¹ * c
  have hn : ‖(u : ℂ)‖ = 1 := by
    have hp : (0 : ℝ) < ‖(c : ℂ)‖ := norm_pos_iff.2 c.ne_zero
    simp [u, eu, Complex.norm_exp, Real.exp_log hp, hp.ne']
  have hc : c = eu (Real.log ‖(c : ℂ)‖) * u := by simp [u]
  conv_lhs => rw [hc, ArtinGaloisProofs.F8B_cen.scalarGL_mul₃, map_mul, ← mul_assoc]
  rw [hu u hn, hconst]

variable {B : Base} {D : Datum B}

theorem tcK (D : Datum B) : IsTotallyComplex D.K := by
  let _ : Algebra B.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
  exact isTotallyComplex_of_algebra B.E D.K

theorem basic_sum (τ : D.F →+* Ql B.p) : ∑ k, (basic D).a τ k = 0 := by
  have h : ∑ k, (basic D).a τ k = ∑ k, -(basic D).a τ k := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    have h1 := k.2
    have h2 : D.N = 2 * B.b + 1 := B.hp
    simp only [Fin.revPerm_apply, RegularWeightTuple.a, basic, Fin.val_rev]
    have h2z : (D.N : ℤ) = 2 * (B.b : ℤ) + 1 := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega), h2z]
    push_cast
    ring
  rw [Finset.sum_neg_distrib] at h
  omega

theorem exists_archimedeanParameter_sum_eq_zero {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : HasWt (basic D) φ) (w : InfinitePlace D.K) (hw : w.IsComplex) :
    ∃ P : Multiset (ℤ × ℂ), ArtinGalois.Aut.HasComplexLocalParameter w hw φ P ∧ (∀ x ∈ P, x.2 = 0) ∧ (P.map Prod.fst).sum = 0 := by
  have key : ∀ τ, (∀ x ∈ parOf (basic D) τ, x.2 = 0) ∧ ((parOf (basic D) τ).map Prod.fst).sum = 0 := by
    intro τ
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      rfl
    · rw [parOf, Multiset.map_map]
      show ∑ i, 2 * (basic D).a τ i = 0
      rw [← Finset.mul_sum, basic_sum, mul_zero]
  rcases ArtinGaloisProofs.DescentRationality.above_or w.embedding with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
  · exact ⟨_, (h w hw τ).1 hτ, key τ⟩
  · refine ⟨_, (h w hw τ).2 hτ, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact (key τ).1 y hy
    · rw [Multiset.map_map, show (Prod.fst ∘ fun x : ℤ × ℂ => (-x.1, x.2)) = fun x : ℤ × ℂ => -x.1 from rfl,
        Multiset.sum_map_neg, (key τ).2, neg_zero]

def infinitePlaceIdele₃ (w : InfinitePlace D.K) : w.Completion →* RamanujanSelberg.Ad D.K where
  toFun z := (Pi.mulSingle (M := fun w : InfinitePlace D.K => w.Completion) w z, 1)
  map_one' := Prod.ext (Pi.mulSingle_one _) rfl
  map_mul' x y := Prod.ext (Pi.mulSingle_mul _ x y) (one_mul _).symm

def singleInfiniteAdele (w : InfinitePlace D.K) (y : w.Completion) : RamanujanSelberg.Ad D.K :=
  (Pi.single (M := fun w : InfinitePlace D.K => w.Completion) w y, 0)

theorem infinitePlaceEmbedding_scalar (w : InfinitePlace D.K) (e : w.Completion ≃+* ℂ) (c : ℂˣ) :
    RamanujanSelberg.infinitePlaceEmbedding w e (RamanujanSelberg.blockScalarDiagonal n c) = (RamanujanSelberg.blockScalarDiagonal n (Units.map (infinitePlaceIdele₃ w) (Units.map e.symm.toMonoidHom c)) : RamanujanSelberg.G D.K n) := by
  apply Units.ext
  rw [scalarMatrix_val₂]
  ext i j
  rcases eq_or_ne i j with rfl | h
  · rw [Matrix.diagonal_apply_eq]
    show (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad D.K)) i i +
      singleInfiniteAdele w (e.symm (((RamanujanSelberg.blockScalarDiagonal n c : GL (Fin n) ℂ).val - 1) i i)) = _
    rw [scalarMatrix_val₂, Matrix.one_apply_eq, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    refine Prod.ext (funext fun v => ?_) (add_zero _)
    show (1 : v.Completion) + Pi.single (M := fun w : InfinitePlace D.K => w.Completion) w (e.symm ((c : ℂ) - 1)) v =
      Pi.mulSingle (M := fun w : InfinitePlace D.K => w.Completion) w (e.symm (c : ℂ)) v
    by_cases hv : v = w
    · subst hv
      rw [Pi.single_eq_same, Pi.mulSingle_eq_same, map_sub, map_one]
      ring
    · rw [Pi.single_eq_of_ne hv, Pi.mulSingle_eq_of_ne hv, add_zero]
  · rw [Matrix.diagonal_apply_ne _ h]
    show (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad D.K)) i j +
      singleInfiniteAdele w (e.symm (((RamanujanSelberg.blockScalarDiagonal n c : GL (Fin n) ℂ).val - 1) i j)) = 0
    rw [scalarMatrix_val₂, Matrix.one_apply_ne h, Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h,
      sub_zero, map_zero, singleInfiniteAdele, Pi.single_zero]
    exact zero_add _

theorem cc_inf {φ : RamanujanSelberg.G D.K D.N → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (h : HasWt (basic D) φ)
    {g0 : RamanujanSelberg.G D.K D.N} (h0 : φ g0 ≠ 0) (w : InfinitePlace D.K) (z : w.Completionˣ) :
    ArtinGaloisProofs.F8B_cen.cc φ g0 (Units.map (infinitePlaceIdele₃ w) z) = 1 := by
  have := tcK D
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  obtain ⟨P, ⟨a, -, hP, hm⟩, hP2, hP1⟩ := exists_archimedeanParameter_sum_eq_zero h w hw
  have a0 : ∀ i, (a i).2 = 0 := fun i => hP2 _ (by rw [hP]; exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)
  have a1 : ∑ i, (a i).1 = 0 := by
    rw [hP, Multiset.map_map] at hP1
    exact hP1
  obtain ⟨ψ, hψ, g, hg, hinv⟩ := maps_cen _ _ a0 a1 hm
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  have hz : Units.map e.symm.toMonoidHom (Units.map e.toMonoidHom z) = z := Units.ext (e.symm_apply_apply _)
  have h1 := hinv (Units.map e.toMonoidHom z)
  rw [infinitePlaceEmbedding_scalar, hz, ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, (ArtinGaloisProofs.F8B_cen.good_of_mem hc hs h0 hψ).cen] at h1
  exact (mul_eq_right₀ hg).1 h1

end ArtinGaloisProofs.CentralCharacterValuation
