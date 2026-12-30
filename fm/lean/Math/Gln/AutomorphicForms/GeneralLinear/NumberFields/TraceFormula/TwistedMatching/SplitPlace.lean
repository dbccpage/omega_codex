import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.AdeleComponents

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)


section
variable {G G' I : Type} [Group G] [Group G'] {d : I → G' →* G} {τ : G' →* G'} {π : Equiv.Perm I} (hτ : ∀ w t, d w (τ t) = d (π w) t)
include hτ
theorem nrm_mem (S : Subgroup G) (y : G') (n : ℕ) (w) (h : ∀ a < n, d ((π ^ a) w) y ∈ S) : d w (nrm τ y n) ∈ S := by
  induction n generalizing w with
  | zero => rw [nrm, map_one]; exact one_mem _
  | succ n ih =>
    rw [nrm, map_mul, hτ]
    exact mul_mem (h 0 n.succ_pos) (ih _ fun a ha => by simpa [pow_succ] using h (a + 1) (by omega))
theorem nrm_single {p : G'} {w₀ : I} {γ : G} (h : ∀ w, d w p = if w = w₀ then γ else 1) (n : ℕ) (w) :
    d w (nrm τ p n) = γ ^ ∑ a ∈ Finset.range n, if (π ^ a) w = w₀ then 1 else 0 := by
  induction n generalizing w with
  | zero => simp [nrm]
  | succ n ih =>
    rw [nrm, map_mul, hτ, ih, h, Finset.sum_range_succ', add_comm, pow_add]
    simp [pow_succ]
variable [TopologicalSpace G] [TopologicalSpace G'] [T2Space G] [Finite I] {e : G →* G'} {r : ℕ}
theorem split_abs (u : (I → G) → G') (cd : ∀ w, Continuous (d w)) (cu : Continuous u) (hu : ∀ y w, d w (u y) = y w)
    (ext : ∀ x y, (∀ w, d w x = d w y) → x = y) (he : ∀ w x, d w (e x) = x) (hπ : ∀ w w', ∃! a, a < r ∧ (π ^ a) w = w')
    (w₀ : I) (U : Subgroup G) (c : IsCompact (U : Set G)) (o : IsOpen (U : Set G)) :
    (∀ y, (∀ w ≠ w₀, d w y ∈ U) → ∃ κ ∈ U, d w₀ (nrm τ y r) = d w₀ y * κ) ∧
    ∃ C, Cell e C 1 ∧ C ⊆ {t | ∀ w, d w t ∈ U} ∧ {t | ∀ w, d w t ∈ U} ⊆ Set.range e * C ∧ ∀ f : G → ℂ, (∀ κ ∈ U, ∀ t, f (κ * t) = f t) → ∀ γ,
      ∃ p, (∀ w, d w p = if w = w₀ then γ else 1) ∧ M1 e τ r C 1 f (fun t => if ∀ w ≠ w₀, d w t ∈ U then f (d w₀ t) else 0) γ p := by
  have ne : ∀ a, a + 1 < r → (π ^ a) (π w₀) ≠ w₀ := fun a h k =>
    a.succ_ne_zero ((hπ w₀ w₀).unique ⟨h, by simpa [pow_succ] using k⟩ ⟨by omega, rfl⟩)
  have sub : {t | ∀ w, d w t ∈ U} ⊆ Set.range e * {t | (∀ w, d w t ∈ U) ∧ d (π w₀) t = 1} := fun t h =>
    ⟨_, ⟨d (π w₀) t, rfl⟩, (e (d (π w₀) t))⁻¹ * t, ⟨fun w => by
      rw [map_mul, map_inv, he]; exact mul_mem (inv_mem (h _)) (h _), by simp [he]⟩, by simp⟩
  refine ⟨fun y h => ?_, {t | (∀ w, d w t ∈ U) ∧ d (π w₀) t = 1}, ⟨by simp, ?_, fun x a ha b hb h => ?_, fun _ _ _ => rfl, continuousOn_const, one_ne_zero, ?_⟩,
    fun t h => h.1, sub, fun f hf γ => ⟨u fun w => if w = w₀ then γ else 1, hu _, ext _ _ fun w => ?_, ext _ _ fun w => ?_, fun x a ha => ?_, fun g h => ?_⟩⟩
  · obtain ⟨a, ⟨ha, -⟩, -⟩ := hπ w₀ w₀
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    exact ⟨_, nrm_mem hτ U y n (π w₀) fun a ha => h _ (ne a (by omega)), by rw [nrm, map_mul, hτ]⟩
  · refine ((isCompact_univ_pi fun _ : I => c).image cu).of_isClosed_subset ?_ fun t h => ⟨fun w => d w t, fun w _ => h.1 w, ext _ _ (hu _)⟩
    rw [Set.setOf_and, Set.setOf_forall]
    exact (isClosed_iInter fun w => c.isClosed.preimage (cd w)).inter (isClosed_eq (cd _) continuous_const)
  · obtain rfl : x = 1 := by simpa [he, ha.2] using h.2
    simpa using hb
  · refine mem_of_superset (IsOpen.mem_nhds ?_ (by simp)) sub
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun w => o.preimage (cd w)
  · simp only [map_mul, he, hu]; split_ifs <;> simp
  · obtain ⟨a, ⟨h1, h2⟩, h3⟩ := hπ w w₀
    rw [nrm_single hτ (hu _), he, Finset.sum_eq_single_of_mem a (Finset.mem_range.2 h1) fun b hb n =>
      if_neg fun k => n (h3 b ⟨Finset.mem_range.1 hb, k⟩), if_pos h2, pow_one]
  · simp only [map_mul, map_inv, hτ, he, hu, ha.2, Pi.one_apply, one_smul, if_true]
    rw [if_pos fun w n => by simpa [n, mul_assoc] using mul_mem (inv_mem (ha.1 w)) (ha.1 (π w)), ← hf _ (ha.1 w₀)]
    simp [mul_assoc]
  · have h' : ∀ w ≠ w₀, (d w g)⁻¹ * d (π w) g ∈ U := fun w n => by
      simpa [hτ, hu, n] using (not_not.1 fun k => h (if_neg k)) w n
    refine ⟨d (π w₀) g, (e (d (π w₀) g))⁻¹ * g, ⟨fun w => ?_, by simp [he]⟩, by simp⟩
    obtain ⟨a, ⟨h1, rfl⟩, -⟩ := hπ (π w₀) w
    rw [map_mul, map_inv, he]
    induction a with
    | zero => simp
    | succ a ih => simpa [pow_succ', mul_assoc] using mul_mem (ih (by omega)) (h' _ (ne a h1))
end

variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] {m : ℕ} (X : CyclicTwistData k K) {v : Pl k} (h : Splits K v)
def CyclicTwistData.ρ (w : Ov K v) : CompletionsAbove K v →+* v.adicCompletion k := (RingEquiv.ofBijective _ (X.iso' v h w).1).symm.toRingHom.comp (Pi.evalRingHom _ w)
theorem CyclicTwistData.loc_ρ (w : Ov K v) (x) : X.loc w.1 v w.2 (X.ρ h w x) = x w := (RingEquiv.ofBijective _ (X.iso' v h w).1).apply_symm_apply _
theorem CyclicTwistData.ρ_cont (w : Ov K v) : Continuous (X.ρ h w) :=
  (AddMonoidHomClass.isometry_of_norm _ fun x => ((X.iso' v h w).2.2 x).1).isEmbedding.continuous_iff.2 (by
    rw [show X.loc w.1 v w.2 ∘ X.ρ h w = fun x => x w from funext (X.loc_ρ h w)]; exact continuous_apply w)
theorem CyclicTwistData.lo_inj (w : Ov K v) : Function.Injective (X.lo (m := m) w) := mp_inj (RingHom.injective _)
theorem CyclicTwistData.lo_cont (w : Ov K v) : Continuous (X.lo (m := m) w) := mp_cont ((continuous_apply w).comp (X.emb.2 v).continuous)
theorem CyclicTwistData.lo_ρ (w : Ov K v) (t : GL (Fin m) (CompletionsAbove K v)) : X.lo w (mp (X.ρ h w) t) = cw w t := mp_congr fun _ _ => X.loc_ρ h w _
theorem CyclicTwistData.dn_eq (w : Ov K v) (t : GL (Fin m) (CompletionsAbove K v)) : X.dn w t = mp (X.ρ h w) t :=
  (congrArg _ (X.lo_ρ h w t).symm).trans (Function.leftInverse_invFun (X.lo_inj w) _)
include h
theorem CyclicTwistData.lo_dn (w : Ov K v) (t : GL (Fin m) (CompletionsAbove K v)) : X.lo w (X.dn w t) = cw w t := by rw [X.dn_eq h, X.lo_ρ]
theorem CyclicTwistData.localMap_mem_integralGL_iff (w : Ov K v) (x : AdicGeneralLinear v m) : X.lo w x ∈ KO w.1 m ↔ x ∈ KO v m := by
  rw [(adelicAnalysis_aux_three_holds K m).ko, (adelicAnalysis_aux_three_holds k m).ko]
  exact forall₂_congr fun a b => by rw [← ((X.iso' v h w).2.2 _).1, ← ((X.iso' v h w).2.2 (x.inv a b)).1]; rfl
theorem CyclicTwistData.mem_KV_iff_forall_mp_rho_mem_KO (t : GL (Fin m) (CompletionsAbove K v)) : t ∈ IntegralGLAbove K v m ↔ ∀ w, mp (X.ρ h w) t ∈ KO v m := by
  rw [mem_integralGLAbove_iff_component]; exact forall_congr' fun w => by rw [← X.localMap_mem_integralGL_iff h w, X.lo_ρ]
omit h

theorem s_split : St_split X := fun m v w₀ U h c o => by
  obtain ⟨π, hπ, hs⟩ := X.rot v h
  obtain ⟨h1, C, h2, h3, h4, h5⟩ := split_abs (d := fun w => mp (m := m) (X.ρ h w)) (τ := mp (X.sv v)) (π := π) (e := mp (lv X.toExt v))
    (fun w t => mp_congr fun a b => (X.loc w.1 v w.2).injective (by
      have := congrFun (hs fun w => X.ρ h w (t.val a b)) w
      rw [funext fun w => X.loc_ρ h w (t.val a b)] at this
      rw [X.loc_ρ]; exact this))
    (fun y => cwp fun w => X.lo w (y w)) (fun w => mp_cont (X.ρ_cont h w))
    (continuous_componentsAbove_pi.comp (continuous_pi fun w => (X.lo_cont w).comp (continuous_apply w))) (fun y w => X.lo_inj w (by rw [X.lo_ρ, cw_cwp_apply]))
    (fun x y e => ext_componentAbove fun w => by rw [← X.lo_ρ h, e, X.lo_ρ]) (fun w x => X.lo_inj w (X.lo_ρ h w _)) hπ w₀ U c o
  refine ⟨by simpa only [X.dn_eq h] using h1, C, h2, ?_, fun f hf γ => ?_⟩
  · rintro rfl
    exact ⟨fun t ht => (X.mem_KV_iff_forall_mp_rho_mem_KO h t).2 (h3 ht), fun t ht => h4 ((X.mem_KV_iff_forall_mp_rho_mem_KO h t).1 ht)⟩
  · obtain ⟨p, hp, hM⟩ := h5 f hf γ
    refine .inr ⟨p, fun hγ => (X.mem_KV_iff_forall_mp_rho_mem_KO h p).2 fun w => ?_, ?_⟩
    · rw [hp]; split_ifs; exacts [hγ, one_mem _]
    · convert hM using 2 with t
      simp only [CyclicTwistData.spl, X.dn_eq h]

end GeneralLinearForms.TwistedTrace
