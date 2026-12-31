import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.ChartsAlongIsomorphism
open NumberField Filter RamanujanSelberg Matrix
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local ArithmeticRepresentations₂
open FiniteCoverTheory.Statement (GaloisGroup)
open GaussianFoundations.Motives (GalQ)
open GaussianFoundations.EllipticCurves (HasType semicircle angle)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
namespace Strong

theorem roots {H H' : Subgroup GalQ} {u : GalQ → ℂ} (i : IsIrr H u) (le : H' ≤ H) (o : IsOpen (H' : Set GalQ)) (m : unit H' ∈ pieces H' (unit H' * u)) :
    ∃ N, 0 < N ∧ ∀ σ ∈ H, ∀ z ∈ eigen u σ, z ^ N = 1 := by
  have := Res.finiteIndex o
  have ker : H'.normalCore ≤ kernel u := by
    refine le_trans (fun τ t => mem_kernel.2 fun σ => ?_) ((isIrr_unit.isChar.induce le).kernel_le_of_mem ((isIrr_unit.mem_induce i le).2 m))
    rw [induce_apply, induce_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show g⁻¹ * (σ * τ) * g = g⁻¹ * σ * g * (g⁻¹ * τ * g⁻¹⁻¹) by group]
    rw [unit_apply, unit_apply]
    exact if_congr (H'.mul_mem_cancel_right (t g⁻¹)) rfl rfl
  refine ⟨H'.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun σ s z hz => ?_⟩
  obtain ⟨d, one⟩ : ∃ d : ℕ, u 1 = d := by
    obtain ⟨d, ρ, -, rfl⟩ := i
    exact ⟨d, (char_coe ρ 1).trans (by simp)⟩
  have e : eigen u (σ ^ H'.normalCore.index) = Multiset.replicate d 1 := eigen_eq fun n => by
    have := mem_kernel.1 (ker (pow_mem (H'.normalCore.pow_index_mem σ) n)) 1
    rw [one_mul] at this
    simp [this, one]
  rw [i.isChar.eigen_pow s] at e
  exact Multiset.eq_of_mem_replicate (e ▸ Multiset.mem_map_of_mem _ hz)

theorem not_roots (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) {E : WeierstrassCurve K} {r : LAdicRep K ℓ 2} {s} (P : Powers E r s) {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    ¬ ∀ σ ∈ C.H, ∀ z ∈ eigen (⇑(cycloPow (emb j) (-(m : ℤ))) * C.ch j (s (2 * m))) σ, z ^ N = 1 := by
  intro h
  have := P.elliptic
  have H : GaussianFoundations.EllipticCurves.Holds E := GaussianFoundations.Fourth.elliptic_curves K E
  obtain ⟨-, c, p⟩ := Charts.twist C j (-m) (s (2 * m)) _ (Tate.tw_val (ℓ := ℓ) _ _)
  obtain ⟨v, ⟨pr, nd⟩, g, p⟩ := (P.ordinary.and_eventually (H.good.and (p _ _ (P.pure (2 * m) j)).2)).exists
  obtain ⟨σ, f⟩ := Traces.frob v
  have := h _ (C.g σ).2 _ <| by
    rw [← c, (Charts.val C j _ σ).2, Charts.eig_eq j p f]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Multiset.mem_range.2 (Nat.succ_pos _)))
  obtain ⟨a, b⟩ := Elliptic.sum_and_product (H.hasse g).2
  refine Elliptic.pow_ne pr a b nd (mul_pos hm hN) ?_
  rw [show ((2 * m : ℕ) : ℤ) + 2 * -(m : ℤ) = 0 by push_cast; ring, zpow_zero, one_mul, ← Complex.exp_nat_mul] at this
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← mul_one (Complex.exp (_ * (-_ * _))), ← this, ← Complex.exp_add]
  congr 2
  push_cast; ring

end Strong

theorem s_strong (_G : ∀ (F : Type) [Field F] [NumberField F], Given F ℓ)
    (S : ∀ (F : Type) [Field F] [NumberField F] (C : Chart F) (j : PadicAlgCl ℓ ≃+* ℂ), St_schur C j) (E : WeierstrassCurve K)
    (M : ∀ (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ), St_simple C j E) : St_strong ℓ E := by
  intro r s P ty L _ _ _ ψ n
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  obtain ⟨C, D, le, key⟩ := Res.pair ψ
  let ι : D.k.fixingSubgroup →ₜ* C.k.fixingSubgroup := ⟨Subgroup.inclusion le, continuous_inclusion le⟩
  let t : LAdicRep L ℓ (n + 1) := (s n).comp (ContinuousMonoidHom.comp (C.g.symm : _ →ₜ* GaloisGroup K) (ι.comp (D.g : GaloisGroup L →ₜ* _)))
  have ht σ τ (e : (C.g σ).1 = (D.g τ).1) : t τ = s n σ := congrArg (s n) (C.g.symm_apply_eq.2 (Subtype.ext e.symm))
  refine ⟨t, fun σ τ e => ht σ τ ((key σ τ).1 e), (S L D j _ t).2.1.2 ?_⟩
  have irr (m : ℕ) : IsIrr C.H (⇑(cycloPow (emb j) (-(m : ℤ))) * C.ch j (s (2 * m))) :=
    ((S K C j _ _).1.1 (((M C j r s P _).2 _ _ ty).2.2 fun m hm _ h => by omega)).twist _
  have e : D.ch j t * dual (D.ch j t) = unit D.H * (C.ch j (s n) * dual (C.ch j (s n))) := by
    rw [Res.chart_character_eq_unit_mul le j ht, show dual (unit D.H * C.ch j (s n)) = dual (unit D.H) * dual (C.ch j (s n)) from rfl, dual_unit, mul_mul_mul_comm, unit_mul_unit le_rfl]
  have zero : unit D.H * (⇑(cycloPow (emb j) (-((0 : ℕ) : ℤ))) * C.ch j (s (2 * 0))) = unit D.H := funext fun x => by
    by_cases m : x ∈ D.H
    · obtain ⟨σ, e⟩ := C.g.surjective ⟨x, le m⟩
      obtain rfl : (C.g σ).1 = x := congrArg Subtype.val e
      rw [Pi.mul_apply, Pi.mul_apply, (Charts.val C j _ σ).1, P.isSym, cycloPow_apply]
      simp [Elliptic.sym, trace]
    · rw [Pi.mul_apply, unit_apply, ite_eq_right m, zero_mul]
  rw [e, (M C j r s P n).1, Finset.mul_sum, mult, pieces_sum fun m _ => (irr m).isChar.restrict le, Multiset.count_sum', Finset.sum_range_succ', zero,
    isIrr_unit.pieces_eq, Multiset.count_singleton_self, Finset.sum_eq_zero fun m _ => Multiset.count_eq_zero.2 fun h => ?_]
  obtain ⟨N, hN, h⟩ := Strong.roots (irr _) le (Res.isOpen D) h
  exact Strong.not_roots C j P m.succ_pos hN h

end GeneralLinearForms.Reciprocity.Curve
