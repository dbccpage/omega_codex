import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.Relations
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.FunctionRings

open Complex Matrix Filter
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace H
open MvPolynomial P

theorem flat_loc {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (h : ∀ l (x : Fin l → M) (m : Ideal R), m.IsMaximal → ∃ δ ∉ m, ∃ (d : ℕ) (y : Fin d → M),
    (∀ i, ∃ a : Fin d → R, ∑ j, a j • y j = δ • x i) ∧ ∀ a : Fin d → R, ∑ j, a j • y j = 0 → ∀ j, δ * a j = 0) : Module.Flat R M := by
  refine .of_forall_isTrivialRelation fun {l f x} e => ?_
  let N := Submodule.span R {v : Fin l → M | ∃ (a : Fin l → R) (y : M), ∑ i, f i * a i = 0 ∧ v = fun i => a i • y}
  have : N.comap (LinearMap.toSpanSingleton R _ x) = ⊤ := by
    by_contra c
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ c
    obtain ⟨δ, n, d, y, a, k⟩ := h l x m hm
    choose a ha using a
    refine n (hm.isPrime.mem_of_pow_mem 2 (le ?_))
    have : δ ^ 2 • x = ∑ j, fun i => (δ * a i j) • y j := _root_.funext fun i => by simp [pow_two, mul_smul, ← ha, Finset.smul_sum]
    change δ ^ 2 • x ∈ N
    rw [this]
    refine sum_mem fun j _ => Submodule.subset_span ⟨_, _, ?_, rfl⟩
    simp only [mul_left_comm _ δ, ← Finset.mul_sum]
    refine k (fun j => ∑ i, f i * a i j) ?_ j
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ha, smul_comm _ δ, e, smul_zero]
  obtain ⟨k, c, v, hv⟩ := Submodule.mem_span_set'.1 (show (1 : R) • x ∈ N from this.ge Submodule.mem_top)
  choose a y h1 h2 using fun j => (v j).2
  refine ⟨k, fun i j => c j * a j i, y, fun i => ?_, fun j => ?_⟩
  · simpa [h2, mul_smul] using (congrFun hv i).symm
  · simp only [mul_left_comm _ (c j), ← Finset.mul_sum, h1, mul_zero]

section
variable {A R ι : Type} [CommRing A] [CommRing R] (L : Subring A) (ρ : R →+* A) (x : ι → Aˣ) (s : Finset ι) (o : ι)
def fr (N : ℕ) (F : MP ι R) : A := (∏ i ∈ s, P.uu x i o) ^ N * eval₂Hom ρ (P.uu x o) F
def FlatnessAuxSubmodule (N e : ℕ) : Submodule L A := Submodule.span L (fr ρ x s o N '' {F | F.IsHomogeneous e})
variable {L ρ x s o}
theorem transitionFunction_mul (i j k) : P.uu x i j * P.uu x j k = P.uu x i k := by rw [← Units.val_mul]; simp
theorem transitionFunction_self (i) : P.uu x i i = 1 := by simp [P.uu]
theorem Wd_mul {N e N' e' a b} (h : a ∈ FlatnessAuxSubmodule L ρ x s o N e) (k : b ∈ FlatnessAuxSubmodule L ρ x s o N' e') : a * b ∈ FlatnessAuxSubmodule L ρ x s o (N + N') (e + e') := by
  refine (?_ : FlatnessAuxSubmodule L ρ x s o N e * FlatnessAuxSubmodule L ρ x s o N' e' ≤ FlatnessAuxSubmodule L ρ x s o (N + N') (e + e')) (Submodule.mul_mem_mul h k)
  rw [FlatnessAuxSubmodule, FlatnessAuxSubmodule, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨F, h, rfl⟩, _, ⟨G, k, rfl⟩, rfl⟩
  exact ⟨F * G, IsHomogeneous.mul h k, by simp only [fr, map_mul]; ring⟩
theorem hom_prod (t : Finset ι) : (∏ i ∈ t, X i : MP ι R).IsHomogeneous t.card := by
  simpa using IsHomogeneous.prod t (fun i => (X i : MP ι R)) (fun _ => 1) fun i _ => isHomogeneous_X _ _
theorem Wd_one (a b) : 1 ∈ FlatnessAuxSubmodule L ρ x s o a (s.card * a + 1 * b) :=
  Submodule.subset_span ⟨_, ((hom_prod s).pow a).mul ((isHomogeneous_X _ o).pow b), by
    simp only [fr, map_mul, map_pow, map_prod, eval₂Hom_X', transitionFunction_self, one_pow, mul_one, ← mul_pow, ← Finset.prod_mul_distrib, transitionFunction_mul, Finset.prod_const_one]⟩
theorem Wd_up {N e a} (h : a ∈ FlatnessAuxSubmodule L ρ x s o N e) : ∀ᶠ N in atTop, ∀ᶠ e in atTop, a ∈ FlatnessAuxSubmodule L ρ x s o N e := by
  filter_upwards [eventually_ge_atTop N] with N' hN
  filter_upwards [eventually_ge_atTop (e + s.card * (N' - N))] with e' he
  have := Wd_mul h (Wd_one (N' - N) (e' - (e + s.card * (N' - N))))
  rwa [mul_one, one_mul, ← add_assoc, Nat.add_sub_cancel' hN, Nat.add_sub_cancel' he] at this
theorem Wd_all {a} (h : a ∈ chB L (P.uu x) s) : ∀ᶠ N in atTop, ∀ᶠ e in atTop, a ∈ FlatnessAuxSubmodule L ρ x s o N e := by
  classical
  induction h using Subring.closure_induction with
  | mem a h =>
    obtain h | ⟨i, hi, j, rfl⟩ := h
    · exact mul_one a ▸ Wd_up (a := a * 1) (Submodule.smul_mem _ (⟨a, h⟩ : L) (Wd_one 0 0))
    · refine Wd_up (N := 1) (Submodule.subset_span ⟨_, (hom_prod (s.erase i)).mul (isHomogeneous_X _ j), ?_⟩)
      simp only [fr, map_mul, map_prod, eval₂Hom_X', pow_one]
      rw [← Finset.prod_erase_mul s _ hi, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      simp only [transitionFunction_mul, transitionFunction_self, Finset.prod_const_one, one_mul]
  | zero => exact Wd_up (N := 0) (e := 0) (zero_mem _)
  | one => exact Wd_up (Wd_one 0 0)
  | add _ _ _ _ a b => exact (a.and b).mono fun N h => (h.1.and h.2).mono fun e h => add_mem h.1 h.2
  | neg _ _ a => exact a.mono fun N h => h.mono fun e h => neg_mem h
  | mul _ _ _ _ a b =>
    obtain ⟨N, a⟩ := a.exists
    obtain ⟨N', b⟩ := b.exists
    obtain ⟨e, a, b⟩ := (a.and b).exists
    exact Wd_up (Wd_mul a b)
theorem fr_mem (h : ∀ r, ρ r ∈ L) (ho : o ∈ s) (N F) : fr ρ x s o N F ∈ chB L (P.uu x) s :=
  mul_mem (pow_mem (prod_mem fun i hi => Subring.subset_closure (.inr ⟨i, hi, o, rfl⟩)) _)
    (eval₂_mem (fun _ _ => le_chartRing _ _ _ (h _)) fun j => Subring.subset_closure (.inr ⟨o, ho, j, rfl⟩))
end

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ} {S : Set (Fin n → ℂ)} {O : Set ℂ}
def rho (Φ : Raw K₀ n g) (S) : Φ.Reg →+* Tot Φ S → ℂ := Pi.ringHom fun w => evR Φ w.1.1
theorem fr_at (s o N e) (w : Tot Φ S) : ∃ t ≠ 0, ∀ F : HomogeneousFormsOfFamily Φ e, fr (rho Φ S) (xx Φ S) s o N F.1 w = t * frm Φ w.1.1 (map (evR Φ w.1.1) F.1) (Φ.P w.1.1 *ᵥ w.1.2) := by
  have n := right_ne_zero_of_mul (w.2.2 o)
  rw [add_zero] at n
  refine ⟨((∏ i ∈ s, P.uu (xx Φ S) i o) ^ N) w * (Φ.θ o w.1.1 (Φ.P w.1.1 *ᵥ w.1.2))⁻¹ ^ e, mul_ne_zero
    (((IsUnit.prod_iff.2 fun i _ => Units.isUnit _).pow N).map (Pi.evalRingHom (fun _ => ℂ) w)).ne_zero (pow_ne_zero _ (inv_ne_zero n)), fun F => ?_⟩
  rw [mul_assoc, frm, ← hom_smul (IsHomogeneous.map F.2 _), eval_map, fr, Pi.mul_apply]
  refine congrArg _ ((map_eval₂Hom (rho Φ S) _ (Pi.evalRingHom (fun _ => ℂ) w) F.1).trans (congrArg (eval₂ _ · _) (_root_.funext fun j => ?_)))
  rw [P.uu, div_eq_mul_inv]
  change Φ.Ψ j _ _ 0 * (Φ.Ψ o _ _ 0)⁻¹ = _
  simp only [Raw.Ψ, add_zero, Pi.smul_apply, smul_eq_mul]
  field_simp
theorem eq_of_same_base_point {a} (h : a ∈ LL Φ S O) {w w' : Tot Φ S} (e : w.1.1 = w'.1.1) : a w = a w' := by
  refine (Subring.closure_le (t := (Pi.evalRingHom (fun _ => ℂ) w).eqLocus (Pi.evalRingHom (fun _ => ℂ) w'))).2 ?_ h
  rintro _ (⟨c, -, rfl⟩ | ⟨h, -, rfl⟩)
  exacts [rfl, congrArg h e]

theorem flat_K [Fact l.Prime] (hK : Stk) (hD : DimRow) (hP : SpanRow) (hS : Std Φ Z c) (h : Φ.Fam l) (hT : S ⊆ Φ.T) {K : IntermediateField ℚ ℂ} (hle : K₀ ≤ K)
    (pt : ∀ φ : LL Φ S K →+* ℂ, (∀ c k, φ ⟨_, P.cst_mem (c := c) k⟩ = c) → ∃ τ ∈ S, ∀ h k, φ ⟨_, P.reg_mem (h := h) k⟩ = h τ) (s) :
    (Subring.inclusion (le_chartRing (LL Φ S K) (P.uu (xx Φ S)) s)).Flat := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact .of_bijective ⟨Subring.inclusion_injective _, fun a => ⟨⟨a.1, Subring.closure_le.2 (by simp) a.2⟩, rfl⟩⟩
  lift s to Finset Φ.ι using s.toFinite
  letI := (Subring.inclusion (le_chartRing (LL Φ S K) (P.uu (xx Φ S)) s)).toAlgebra
  refine flat_loc fun q x m hm => ?_
  obtain ⟨f, ft, hf⟩ := fin_type (Φ := Φ) (S := S) (O := K) (algebraMap K ℂ) Subtype.range_coe.symm fun x h _ => hle h
  obtain ⟨φ, rfl, e⟩ := ex_pt (algebraMap K ℂ) f ft m hm
  obtain ⟨z, hz, hφ⟩ := pt φ fun c k => (congrArg φ (Subtype.ext (hf ⟨c, k⟩).symm)).trans (e ⟨c, k⟩)
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => Wd_all (ρ := rho Φ S) (o := o) (x i).2).exists
  obtain ⟨r, hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_all.2 hN)).exists
  obtain ⟨Δ, d, k, b, n0, H⟩ := loc hD hP hS h r (hT hz)
  let y : Fin d → BB Φ S K s := fun j => ⟨_, fr_mem (ρ := rho Φ S) (fun r => P.reg_mem r.2) ho N (k j).1⟩
  have co : ∀ a : Fin d → LL Φ S K, (∑ j, a j • y j).1 = ∑ j, a j • (y j).1 := fun a => map_sum (BB Φ S K s).subtype _ _
  refine ⟨⟨_, P.reg_mem Δ.2⟩, fun c => n0 ((hφ _ Δ.2).symm.trans c), d, y, fun i => ?_, fun a ha j => Subtype.ext (_root_.funext fun w => ?_)⟩
  · have : FlatnessAuxSubmodule (LL Φ S K) (rho Φ S) (xx Φ S) s o N (2 ^ r) ≤ (Submodule.span (LL Φ S K) (Set.range fun j => (y j).1)).comap
        (LinearMap.lsmul _ _ ⟨_, P.reg_mem Δ.2⟩) := Submodule.span_le.2 <| by
      rintro _ ⟨F, hF, rfl⟩
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => ⟨_, P.reg_mem (b ⟨F, hF⟩ j).2⟩, ?_⟩
      have : fr (rho Φ S) (xx Φ S) s o N (formCombination₂ Δ ⟨F, hF⟩ (b ⟨F, hF⟩) k).1 = 0 := _root_.funext fun w => by
        obtain ⟨t, -, ht⟩ := fr_at s o N (2 ^ r) w
        rw [ht, (H _ (hT w.2.1)).2]; simp
      simp only [fr, formCombination₂, map_sub, map_sum, map_mul, eval₂Hom_C, mul_sub,
        Finset.mul_sum, mul_left_comm _ (rho Φ S _), sub_eq_zero] at this
      exact this.symm
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (this (hr i))
    exact ⟨a, Subtype.ext ((co a).trans ha)⟩
  · refine (H _ (hT w.2.1)).1 (fun j => (a j).1 w) (frm_zero hK hS h (hT w.2.1) ?_) j
    rintro ⟨⟨τ, v⟩, h1, hv⟩
    have e1 : τ = w.1.1 := h1
    subst e1
    obtain ⟨t, t0, ht⟩ := fr_at s o N (2 ^ r) (⟨(w.1.1, v), w.2.1, hv⟩ : Tot Φ S)
    have := congrFun ((co a).symm.trans (congrArg Subtype.val ha)) ⟨(w.1.1, v), w.2.1, hv⟩
    refine (mul_eq_zero.1 (Eq.trans ?_ this)).resolve_left t0
    rw [← formEvalLinear_apply, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, formEvalLinear_apply, ← ht, eq_of_same_base_point (a j).2 (w := w) (w' := ⟨(w.1.1, v), w.2.1, hv⟩) rfl]
    rfl

theorem flat_pull {n'} {r : Fin n' → Fin n} {A X} (h : Model Φ S O r A X) (H : ∀ s, (Subring.inclusion (le_chartRing (LL Φ S O) (P.uu (xx Φ S)) s)).Flat)
    (s) (k : X.L ≤ X.B s) : (Subring.inclusion k).Flat := by
  have : ∀ (L B : Subring (Tot Φ S → ℂ)) (k' : L ≤ B), X.L.map A.subtype = L → (X.B s).map A.subtype = B → (Subring.inclusion k').Flat →
      (Subring.inclusion k).Flat := by
    rintro _ _ k' rfl rfl H
    have := (RingHom.Flat.comp (RingHom.Flat.of_bijective (f := (X.L.equivMapOfInjective _ A.subtype_injective).toRingHom) (RingEquiv.bijective _)) H).comp
      (RingHom.Flat.of_bijective (f := ((X.B s).equivMapOfInjective _ A.subtype_injective).symm.toRingHom) (RingEquiv.bijective _))
    refine (congrArg RingHom.Flat (RingHom.ext fun a => ?_)).mp this
    exact ((X.B s).equivMapOfInjective _ A.subtype_injective).symm_apply_eq.2 rfl
  exact this _ _ _ h.L_eq (congrFun (B_eq h) s) (H s)
end H

theorem flRow_of (hK : Stk) (hB : BrgRow) (hD : DimRow) (hP : SpanRow) : FlRow := by
  intro K₀ n g Φ Z c l _ hS hF K hle hfin
  refine ⟨⟨1, one_ne_zero, fun _ _ _ A X h => H.flat_pull h (H.flat_K hK hD hP hS hF le_rfl hle fun φ e => ?_)⟩, fun z hz hf =>
    ⟨1, one_ne_zero, fun _ _ _ A X h => H.flat_pull h (H.flat_K hK hD hP hS hF (Set.singleton_subset_iff.2 hz) hle fun φ e => ⟨z, rfl, fun h k => ?_⟩)⟩⟩
  · have hb := hB K₀ n g Φ hF.b_dvd.2.1
    let pl : RegK Φ K₀ →+* (Tot Φ Φ.T → ℂ) := (Pi.ringHom fun w => Pi.evalRingHom _ ⟨w.1.1, w.2.1⟩).comp (RegK Φ K₀).subtype
    have : ∀ f, pl f ∈ P.LL Φ Φ.T K := fun f => by
      obtain ⟨h, k, e⟩ := (hb f).1 f.2
      exact (show (fun w => h w.1.1) = pl f from funext fun w => (e ⟨w.1.1, w.2.1⟩).symm) ▸ P.reg_mem k
    obtain ⟨τ, hτ⟩ := hS.full (φ.comp (pl.codRestrict _ this)) fun f a ha k =>
      (congrArg φ (Subtype.ext (funext fun w => congrFun k _))).trans (e a (hle ha))
    exact ⟨τ, τ.2, fun h k => hτ ⟨fun τ => h τ, (hb _).2 ⟨h, k, fun _ => rfl⟩⟩⟩
  · exact (congrArg φ (Subtype.ext (funext fun w => congrArg h (show w.1.1 = z from w.2.1)))).trans (e _ (hf (MumfordTateTateForms.LG.LevelRing.Z.reg_fld Φ z k)))

end MumfordTateTateForms.LG.LevelRing
