import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.Satake
import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
noncomputable section
open scoped Classical
namespace ArtinAllFields.Tm
open Cx.HeckeOperators Cx.HeckeOperators.Dvr Loc WithZero
variable {F Λ : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] [CommRing Λ] {N i : ℕ} (D : Dvr F) {b b' k : GL (Fin N) F}

section
variable {G Γ I V : Type} [Group G] [CommGroup Γ] [AddCommGroup I] [Module Λ I] [AddCommGroup V] [Module Λ V]
open MonoidAlgebra

theorem exists_finsum (L : Γ → I →ₗ[Λ] V) (h : ∀ f, ∃ s : Finset Γ, ∀ γ ∉ s, L γ f = 0) : ∃ S : I →ₗ[Λ] V, ∀ f, S f = ∑ᶠ γ, L γ f := by
  have fin (f) : (Function.support (L · f)).Finite := let ⟨s, k⟩ := h f; s.finite_toSet.subset (Function.support_subset_iff'.2 k)
  exact ⟨⟨⟨fun f => ∑ᶠ γ, L γ f, fun a b => by simpa using finsum_add_distrib (fin a) (fin b)⟩,
    fun r a => by simpa using (smul_finsum' r (fin a)).symm⟩, fun _ => rfl⟩

theorem flat_of_height [Module.Flat Λ I] [Module (MonoidAlgebra Λ Γ) I] [IsScalarTower Λ (MonoidAlgebra Λ Γ) I] (χ : Γ →* Λ) {H : G → Γ} {d : Γ →* G}
    {ev : I →ₗ[Λ] G → Λ} (inj : Function.Injective ev) (hd : ∀ g γ, H (g * d γ) = H g * γ) (act : ∀ γ f g, ev (of Λ Γ γ • f) g = ev f (g * d γ))
    (fin : ∀ f, ∃ s : Finset Γ, ∀ g, H g ∉ s → ev f g = 0) (cut : ∀ f, ∃ f', ∀ g, ev f' g = if H g = 1 then ev f g else 0) :
    Module.Flat (MonoidAlgebra Λ Γ) I ∧ ∃ π : I →ₗ[Λ] G → Λ, (∀ f g, π f g = ∑ᶠ γ, χ γ⁻¹ * ev f (g * d γ)) ∧
      ∀ J : Ideal (MonoidAlgebra Λ Γ), (∀ γ, of Λ Γ γ - algebraMap Λ _ (χ γ) ∈ J) → ∀ f, π f = 0 → f ∈ J • (⊤ : Submodule (MonoidAlgebra Λ Γ) I) := by
  obtain ⟨ε, hε⟩ : ∃ ε : I →ₗ[Λ] I, ∀ f g, ev (ε f) g = if H g = 1 then ev f g else 0 := by
    choose ε h using cut
    exact ⟨⟨⟨ε, fun a b => inj (funext fun g => by simp [h, ite_add_ite])⟩, fun r a => inj (funext fun g => by simp [h])⟩, h⟩
  choose s hs using fin
  have z (f γ) (n : γ ∉ s f) : ε (of Λ Γ γ • f) = 0 := inj (funext fun g => by simp +contextual [-of_apply, hε, act, hs, hd, n])
  have sum (f) : ∑ γ ∈ s f, of Λ Γ γ⁻¹ • ε (of Λ Γ γ • f) = f := inj (funext fun g => by
    simp only [map_sum, Finset.sum_apply, act, hε, hd, mul_inv_eq_one]; simp +contextual [hs])
  constructor
  · obtain ⟨S, (e : ∀ f, S f = ∑ᶠ γ, of Λ Γ γ⁻¹ ⊗ₜ[Λ] ε (of Λ Γ γ • f))⟩ :=
      exists_finsum (fun γ => TensorProduct.mk Λ _ I (of Λ Γ γ⁻¹) ∘ₗ ε ∘ₗ (of Λ Γ γ • .id)) fun f => ⟨s f, fun γ n => by simp [-of_apply, z f γ n]⟩
    refine .of_retract (equivariantOfLinearOfComm S fun a f => (?_ : S (of Λ Γ a • f) = of Λ Γ a • S f)) (LinearMap.liftBaseChange _ .id) (LinearMap.ext fun f => ?_)
    · rw [e, e, smul_finsum' _ ((s f).finite_toSet.subset (Function.support_subset_iff'.2 fun γ n => by rw [z f γ n, TensorProduct.tmul_zero]))]
      exact finsum_eq_of_bijective _ (Group.mulRight_bijective a) fun γ => by simp [TensorProduct.smul_tmul', smul_smul]
    · change LinearMap.liftBaseChange _ _ (S f) = f
      rw [e, finsum_eq_sum_of_support_subset _ (s := s f) (Function.support_subset_iff'.2 fun γ n => by rw [z f γ n, TensorProduct.tmul_zero]), map_sum]
      exact sum f
  choose π e using fun g => exists_finsum (fun γ => χ γ⁻¹ • (LinearMap.proj (g * d γ) ∘ₗ ev)) fun f =>
    ⟨(s f).image ((H g)⁻¹ * ·), by simp +contextual [hs, hd]⟩
  refine ⟨.pi π, fun f g => e g f, fun J hJ f k => ?_⟩
  have : ∑ γ ∈ s f, χ γ⁻¹ • ε (of Λ Γ γ • f) = 0 := inj (funext fun g => by
    by_cases o : H g = 1
    · have := (e g f).symm.trans (congrFun k g)
      rw [finsum_eq_sum_of_support_subset _ (s := s f) (Function.support_subset_iff'.2 (by simp +contextual [hs, hd, o]))] at this
      simpa [-of_apply, hε, act, o] using this
    · simp [hε, o])
  have m := sum_mem (t := s f) fun γ _ => Submodule.smul_mem_smul (hJ γ⁻¹) (Submodule.mem_top (R := MonoidAlgebra Λ Γ) (x := ε (of Λ Γ γ • f)))
  simpa only [sub_smul, algebraMap_smul, Finset.sum_sub_distrib, sum, this, sub_zero] using m
end

def ex : Multiplicative (Fin N → ℤ) →* Fin N → Fˣ := .mk' (fun n j => D.π ^ n.toAdd j) fun _ _ => funext fun _ => zpow_add ..

def dg : Multiplicative (Fin N → ℤ) →* GL (Fin N) F := Loc.diag.comp (ex D)

theorem triangular_diagonal (n) : Tri (dg (N := N) D n) := Matrix.blockTriangular_diagonal _

theorem hb_dg_eq (n) : hb (N := N) D (dg D n) = n := by simp [hb, dg, ex, IwahoriSchwartzHecke.diag_val, D.unif]

variable [fit : Fits D]

theorem mem_units_iff {u : Fˣ} : u ∈ units F ↔ log (D.v u) = 0 := by
  rw [IwahoriGroup₂.mem_units, ← norm_one (α := F), le_antisymm_iff, fit.le, fit.le, ← le_antisymm_iff, ← exp_inj (M := ℤ), exp_log (by simp), map_one, exp_zero]

theorem tri_one : Tri b ∧ hb D b = 1 ↔ ∃ t : Fin N → Fˣ, (∀ i, t i ∈ units F) ∧ ∃ n ∈ unip _ F, Loc.diag t * n = b := by
  constructor
  · refine fun ⟨h, e⟩ => ⟨fun i => .mk0 _ (tri_ne h i), fun i => (mem_units_iff D).2 (congrFun e i), _, ?_, mul_inv_cancel_left ..⟩
    rw [← map_inv]
    exact ⟨fun i j l => by simp [-map_inv, IwahoriSchwartzHecke.diag_val, h l], fun i => by simp [-map_inv, IwahoriSchwartzHecke.diag_val, tri_ne h i]⟩
  · rintro ⟨t, h, n, hn, rfl⟩
    exact ⟨(Matrix.blockTriangular_diagonal _).mul (IwahoriSchwartzHecke.unip_tri hn), by simp [hb, IwahoriSchwartzHecke.diag_val, hn.2, (mem_units_iff D).1 (h _)]; rfl⟩

theorem schwartz_apply_mul_triangular_eq {f} (h : f ∈ framedFlagSchwartzFunctions (Fin N) Λ (units F)) (t : Tri b) (g) : f (g * b) = f (g * dg D (hb D b)) := by
  obtain ⟨u, hu, n, hn, e⟩ := (tri_one D (b := dg D (hb D b)⁻¹ * b)).1 ⟨(triangular_diagonal D _).mul t, by rw [hb_mul_of_tri D (triangular_diagonal D _) t, hb_dg_eq, inv_mul_cancel]⟩
  rw [← h.2.2.1 (g * dg D _) u hu, ← h.2.1 (_ * Loc.diag u) n hn, mul_assoc _ _ n, e, map_inv]; group

theorem cut_mem {f : GL (Fin N) F → Λ} (lc : IsLocallyConstant f) (h : ∀ b, Tri b → hb D b = 1 → ∀ g, f (g * b) = f g) :
    (fun g => if ht D g = 1 then f g else 0) ∈ framedFlagSchwartzFunctions (Fin N) Λ (units F) := by
  have k (g) {b} (t : Tri b ∧ hb D b = 1) : (if ht D (g * b) = 1 then f (g * b) else 0) = if ht D g = 1 then f g else 0 := by
    rw [ht_right D t.1, h b t.1 t.2, t.2, mul_one]
  refine ⟨(ht_smooth D).comp₂ lc fun a b => if a = 1 then b else 0, fun g n hn => k g ((tri_one D).2 ⟨1, fun _ => one_mem _, n, hn, by simp⟩),
    fun g t m => k g ((tri_one D).2 ⟨t, m, 1, IwahoriSchwartzHecke.unip_one, mul_one _⟩), _, isCompact_maxCompact, fun g m => ?_⟩
  obtain ⟨u, hu, b, t, rfl⟩ := exists_iwasawa_decomposition₃ g
  obtain ⟨t, a, n, hn, rfl⟩ := (tri_one D).1 ⟨t, (ht_eq D hu t).symm.trans (ite_ne_right_iff.1 m).1⟩
  exact ⟨_, mul_mem hu (iwahori_le_maxCompact fit.tame (IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame fit.tame a)), n, hn, mul_assoc ..⟩

theorem exists_finset_eq_zero_of_mem_sch {f} (h : f ∈ framedFlagSchwartzFunctions (Fin N) Λ (units F)) : ∃ s : Finset _, ∀ g, ht D g ∉ s → f g = 0 := by
  obtain ⟨C, c, le⟩ := h.2.2.2
  refine ⟨(c.image (ht_smooth D).continuous).finite_of_discrete.toFinset, fun g => not_imp_comm.1 fun m => ?_⟩
  obtain ⟨a, ha, n, hn, rfl⟩ := le m
  exact (Set.Finite.mem_toFinset _).2 ⟨a, ha, by rw [ht_right D (IwahoriSchwartzHecke.unip_tri hn), left_eq_mul]; simp [hb, hn.2]; rfl⟩

theorem isUniformizer : IsUniformizer D.π⁻¹ := by
  have lt (x : F) : ‖x‖ < 1 ↔ D.v x < 1 := by simpa using (fit.le 1 x).not
  refine ⟨(lt _).2 (mul_le.1 (by simp)), fun x h => (fit.le ..).2 ?_⟩
  simpa using mul_le_mul_left (mul_le.2 ((lt x).1 h)) (D.v D.π)⁻¹

theorem almost_lat (deep : IsDeep Λ (units F)) (y : Fin N → Λˣ) :
    Almost (fun i : Fin N => (-1 : Λ) ^ (i.1 + 1) • tt D (i + 1) - cf (fun j => (y j : Λ)) (i + 1) • 1) (disc fun j => (y j : Λ)) (poissonTransform D y · = 0) ∧
      ∀ q ∈ unramifiedPrincipalSeries₃ D y, ∃ m, poissonTransform D y m = (disc fun j => (y j : Λ)) • q := by
  obtain ⟨_, _, sm⟩ : ∃ _ : Module (LaurentRing₂ Λ N) (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal _ (units F) →₀ Λ), IsScalarTower Λ (LaurentRing₂ Λ N) (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal _ (units F) →₀ Λ) ∧
      ∀ n (f : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal _ (units F) →₀ Λ), (.of Λ _ n : LaurentRing₂ Λ N) • f = tor Λ (units F) (ex D n)⁻¹ f := by
    let ρ := MonoidAlgebra.lift Λ _ (Multiplicative (Fin N → ℤ)) ⟨⟨fun n => tor Λ (units F) (ex D n)⁻¹, tor_eq_one deep.1 (by simp)⟩,
      fun a b => by simp only [map_mul, mul_inv, tor_mul deep]⟩
    let _ := Module.compHom (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal _ (units F) →₀ Λ) ρ.toRingHom
    exact ⟨‹_›, .of_algebraMap_smul fun r => LinearMap.congr_fun (ρ.commutes r), fun n => LinearMap.congr_fun (f := ρ _) (MonoidAlgebra.lift_of ..)⟩
  have mem (f) : integ Λ (units F) f ∈ framedFlagSchwartzFunctions (Fin N) Λ _ := (range_integ deep).le ⟨f, rfl⟩
  have cut {f} (a b) := ((range_integ deep).ge (cut_mem (N := N) (f := f) D a b)).imp fun _ => congrFun
  have hd (g : GL (Fin N) F) (n) : ht D (g * dg D n) = ht D g * n := by rw [ht_right D (triangular_diagonal D _), hb_dg_eq]
  have act (n f g) : integ Λ (units F) ((.of Λ _ n : LaurentRing₂ Λ N) • f) g = integ Λ (units F) f (g * dg D n) := by rw [sm, integ_tor deep, map_inv, inv_inv]; rfl
  obtain ⟨_, π, e, ker⟩ := flat_of_height (pw y) (integ_injective deep) hd act (fun f => exists_finset_eq_zero_of_mem_sch D (mem f)) fun f => by
    convert cut (mem f).1 fun b t o g => by rw [schwartz_apply_mul_triangular_eq D (mem f) t, o, map_one, mul_one]
  have up1 (x g : GL (Fin N) F) : integ Λ _ (up Λ (units F) (.single x 1)) g = if ht D (x⁻¹ * g) = 1 then 1 else 0 := by
    rw [integ_up deep.1]
    refine if_congr ?_ rfl rfl
    simp only [@eq_comm _ _ (x : _ ⧸ maxCompact (Fin N) F), QuotientGroup.eq, ← mul_assoc]
    generalize x⁻¹ * g = g
    refine ⟨fun ⟨n, hn, m⟩ => ?_, fun o => ?_⟩
    · simpa [ht_right D (IwahoriSchwartzHecke.unip_tri hn), hb, hn.2] using ht_eq D (b := 1) m Matrix.blockTriangular_one
    obtain ⟨u, hu, b, t, rfl⟩ := exists_iwasawa_decomposition₃ g
    obtain ⟨t, a, n, hn, rfl⟩ := (tri_one D).1 ⟨t, (ht_eq D hu t).symm.trans o⟩
    exact ⟨_, IwahoriSchwartzHecke.unip_inv hn, by rw [mul_assoc, mul_inv_cancel_right]; exact mul_mem hu (iwahori_le_maxCompact deep.1 (IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame deep.1 a))⟩
  have πu : ∀ m, π (up Λ _ m) = poissonTransform D y m := lat_ext (π ∘ₗ up Λ _) _ fun x => funext fun g => by
    simp only [LinearMap.comp_apply, e, up1, pois_single_one, ← mul_assoc, hd, mul_eq_one_iff_eq_inv']
    rw [finsum_eq_single _ (ht D (x⁻¹ * g))⁻¹] <;> simp +contextual
  simp only [← πu]
  refine (almost_of_weyl _ (flat_eval2Hom_tau_laurent _) π (fun a b h => Finsupp.ext (QuotientGroup.forall_mk.2 fun g => by rw [← up_apply deep.1, h, up_apply deep.1]))
    (up_down deep) (weyl_up deep) weyl_one (fun w i f => ?_) (fun i m => ?_) (fun i f => funext fun g => ?_) (ker _ fun n => ?_)).imp_right fun H q hq => ?_
  · rw [sm, sm, ← Module.End.mul_apply (tor ..), tor_mul_weyl deep, Module.End.mul_apply]
    congr 3; funext j; simp [ex, gen, Pi.single_apply]
  · have a : (D.uniformiserDiagonal₃ N (i + 1))⁻¹ = Loc.diag (onSet D.π⁻¹ (.Iic i)) := by
      rw [inv_eq_iff_eq_inv, ← map_inv]
      refine Units.ext (congrArg Matrix.diagonal (funext fun j => ?_))
      by_cases h : j ≤ i <;> simp [onSet, h]
    have b (s : Finset (Fin N)) : (ex D (∏ j ∈ s, gen j))⁻¹ = onSet D.π⁻¹ s := funext fun j => by
      by_cases h : j ∈ s <;> simp [onSet, ex, gen, Pi.single_apply, h]
    have c := LinearMap.congr_fun (satake_hecke_eq_esymm deep (isUniformizer D) (.Iic i)) m
    rw [tau, sub_smul, algebraMap_smul, cf.eq_1 (A := LaurentRing₂ Λ N), mul_smul, Finset.sum_smul,
      show (-1 : LaurentRing₂ Λ N) = algebraMap Λ _ (-1) by rw [map_neg, map_one], ← map_pow, algebraMap_smul]
    simp only [LinearMap.comp_apply, Fin.card_Iic, LinearMap.sum_apply] at c
    simp only [← map_prod (MonoidAlgebra.of Λ (Multiplicative (Fin N → ℤ))), sm, b, ← c, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, LinearMap.map_smul, tt, a, Module.End.one_apply]
  · rw [Pi.smul_apply, e, e]
    refine (finsum_eq_of_bijective _ (Group.mulRight_bijective (gen i)) fun n => ?_).trans ((DistribMulAction.toAddEquiv Λ (y i)).map_finsum _).symm
    rw [act, DistribMulAction.toAddEquiv_apply, Units.smul_def, smul_eq_mul, ← pw_gen_eq, ← mul_assoc, ← map_mul]; simp [mul_assoc]
  · refine Ideal.Quotient.eq.1 (DFunLike.congr_fun (gen_ext (f := (Ideal.Quotient.mk _).toMonoidHom.comp (MonoidAlgebra.of Λ _))
      (g := ((Ideal.Quotient.mk _).comp (algebraMap Λ (LaurentRing₂ Λ N))).toMonoidHom.comp (pw y))
      fun i => Ideal.Quotient.eq.2 (Ideal.subset_span ?_)) n)
    exact ⟨i, by rw [pw_gen_eq]⟩
  · obtain ⟨f, hf⟩ := cut hq.1 fun b t o g => by rw [hq.2 b t, o, map_one, mul_one]
    suffices π f = q from this ▸ H f
    funext g
    simp only [e, hf, hd, mul_eq_one_iff_eq_inv', hq.2 _ (triangular_diagonal D _), hb_dg_eq]
    rw [finsum_eq_single _ (ht D g)⁻¹ (by simp +contextual), if_pos rfl, mul_left_comm, ← map_mul]; simp

end ArtinAllFields.Tm
