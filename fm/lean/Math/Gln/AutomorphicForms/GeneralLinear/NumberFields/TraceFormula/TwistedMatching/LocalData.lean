import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.LocalFunctionProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.SplitPlace

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)

theorem exists_sub {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] {B S : Subgroup A} (c : IsCompact (B : Set A)) (o : IsOpen (B : Set A))
    (h : (S : Set A) ∈ 𝓝 1) : IsCompact ((B ⊓ S : Subgroup A) : Set A) ∧ IsOpen ((B ⊓ S : Subgroup A) : Set A) :=
  ⟨c.inter_right (S.isClosed_of_isOpen (S.isOpen_of_mem_nhds h)), o.inter (S.isOpen_of_mem_nhds h)⟩
def leftStabilizer₂ {A : Type} [Group A] (F : A → ℂ) : Subgroup A where
  carrier := {κ | ∀ t, F (κ * t) = F t}
  mul_mem' a b t := by rw [mul_assoc, a, b]
  one_mem' t := by rw [one_mul]
  inv_mem' a t := by rw [← a, mul_inv_cancel_left]

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {m : ℕ} (X : CyclicTwistData k K) {v : Pl k}
theorem isCompact_isOpen_KO (v : Pl k) : IsCompact (KO v m : Set (AdicGeneralLinear v m)) ∧ IsOpen (KO v m : Set (AdicGeneralLinear v m)) :=
  have := s_Ra_adelesLocallyCompact k
  ⟨Proofs₂.IwahoriHeckeIdentityKey.isCompact_maximalCompact₁₀ (adelicAnalysis_aux_three_holds k m) (reduction_theory_aux_two k m) v, Proofs₂.ZonalSphericalFunction.isOpen_integralGL₆ (adelicAnalysis_aux_three_holds k m) v⟩
theorem isCompact_cw_mem {L : ∀ w : Ov K v, Set (AdicGeneralLinear w.1 m)} (h : ∀ w, IsCompact (L w)) : IsCompact {t | ∀ w, cw w t ∈ L w} := by
  convert (isCompact_univ_pi h).image continuous_componentsAbove_pi using 1
  exact Set.ext fun t => ⟨fun h => ⟨fun w => cw w t, fun w _ => h w, ext_componentAbove fun w => cw_cwp_apply ..⟩, fun ⟨y, h, e⟩ w => by simpa [← e] using h w⟩
theorem isCompact_isOpen_integralGLAbove (v : Pl k) : IsCompact (IntegralGLAbove K v m : Set (GL (Fin m) (CompletionsAbove K v))) ∧ IsOpen (IntegralGLAbove K v m : Set (GL (Fin m) (CompletionsAbove K v))) := by
  rw [show (IntegralGLAbove K v m : Set (GL (Fin m) (CompletionsAbove K v))) = {t | ∀ w, cw w t ∈ (KO w.1 m : Set (AdicGeneralLinear w.1 m))} from Set.ext fun _ => mem_integralGLAbove_iff_component]
  exact ⟨isCompact_cw_mem fun w => (isCompact_isOpen_KO w.1).1, Set.setOf_forall _ ▸ isOpen_iInter_of_finite fun w => (isCompact_isOpen_KO w.1).2.preimage (continuous_componentAbove w)⟩

def CyclicTwistData.at (w : Ov K v) : AdicGeneralLinear v m →* GL (Fin m) (CompletionsAbove K v) := (mp (ProjectionToCompletionsAbove v)).comp ((finitePlaceEmbedding w.1).comp (X.lo w))
theorem CyclicTwistData.componentAbove_singlePlace_eq_ite (w w' : Ov K v) (y : AdicGeneralLinear v m) : cw w' (X.at w y) = X.lo w' (if w' = w then y else 1) := by
  split_ifs with e
  · subst e; exact ((adelicAnalysis_aux_three_holds K m).jF _ _).2.1
  · exact (((adelicAnalysis_aux_three_holds K m).jF _ _).2.2 _ fun h => e (Subtype.ext h)).trans (map_one _).symm
theorem CyclicTwistData.singlePlace_mem_integralGLAbove (w : Ov K v) {y : AdicGeneralLinear v m} (h : y ∈ KO v m) : X.at w y ∈ IntegralGLAbove K v m := mem_integralGLAbove_iff_component.2 fun w' => by
  rw [X.componentAbove_singlePlace_eq_ite]; exact mem_integralGLAbove_iff_component.1 (X.mp_lv_mem_KV_iff.2 (by split_ifs; exacts [h, one_mem _])) w'
theorem CyclicTwistData.ρ_at (h : Splits K v) (w w' : Ov K v) (y : AdicGeneralLinear v m) : mp (X.ρ h w') (X.at w y) = if w' = w then y else 1 := X.lo_inj w' (by rw [X.lo_ρ, X.componentAbove_singlePlace_eq_ite])
theorem CyclicTwistData.rot_at (w₀ : Ov K v) : ∃ ρ : ℕ → Ov K v, Splits K v → (∀ w, ∃ a < finrank k K, ρ a = w) ∧ (∀ a < finrank k K, 0 < a → ρ a ≠ w₀) ∧
    ∀ a (y : AdicGeneralLinear v m), mp (X.sv v ^ a) (X.at w₀ y) = X.at (ρ a) y := by
  by_cases h : Splits K v
  swap; · exact ⟨fun _ => w₀, fun s => (h s).elim⟩
  obtain ⟨π, hπ, hs⟩ := X.rot v h
  refine ⟨fun a => (π ^ a)⁻¹ w₀, fun _ => ⟨fun w => (hπ w w₀).exists.imp fun a h => ⟨h.1, by simp [← h.2]⟩, fun a ha h0 e => h0.ne' ((hπ w₀ w₀).unique
    ⟨ha, (Equiv.Perm.inv_eq_iff_eq.1 e).symm⟩ ⟨by omega, rfl⟩), fun a y => ?_⟩⟩
  have t : ∀ w (t : GL (Fin m) (CompletionsAbove K v)), cw w (mp (X.sv v) t) = X.lo w (mp (X.ρ h (π w)) t) := fun w t => mp_congr fun a b => by
    have := congrFun (hs fun w => X.ρ h w (t.val a b)) w
    rwa [funext fun w => X.loc_ρ h w (t.val a b)] at this
  induction a with
  | zero => exact Units.ext (Matrix.ext fun _ _ => rfl)
  | succ a ih =>
    rw [pow_succ', RingHom.mul_def, ← mp_mp, ih]
    exact ext_componentAbove fun w => by simp only [t, X.ρ_at, X.componentAbove_singlePlace_eq_ite, Equiv.Perm.eq_inv_iff_eq, pow_succ, Equiv.Perm.mul_apply]

structure TwistedLocalData (w₀ : Ov K v) (B : Subgroup (AdicGeneralLinear v m)) (c : AdicGeneralLinear v m → ℂ) where
  B' : Subgroup (GL (Fin m) (CompletionsAbove K v))
  c' : GL (Fin m) (CompletionsAbove K v) → ℂ
  F' : GL (Fin m) (CompletionsAbove K v) → ℂ
  C : Set (GL (Fin m) (CompletionsAbove K v))
  chr : IsLocalSubgroupCharacter B c ∧ IsLocalSubgroupCharacter B' c' ∧ LC F' ∧ ∀ κ ∈ B', ∀ t, F' (κ * t) = c' κ * F' t
  cell : X.CellAtPlace v C
  mt : ∀ y, (¬Splits K v → y = 1) → ∀ γ, Comp γ.val → X.MtV v .univ C (fun t => c (t * y)) (fun t => F' (t * X.at w₀ y)) γ
  sp : Splits K v → F' = c' ∧ (∀ x ∈ B, X.at w₀ x ∈ B' ∧ c' (X.at w₀ x) = c x) ∧ (∀ t ∈ B', ∀ w, ∃ x ∈ B, X.lo w x = cw w t) ∧
    ∀ y t, F' (t * X.at w₀ y⁻¹) ≠ 0 → ∃ x ∈ B, ∃ κ ∈ B, cw w₀ (nrm (mp (X.sv v)) t (finrank k K)) = X.lo w₀ (x * y * κ)
variable {X} in
def TwistedLocalData.Std {w₀ : Ov K v} {B : Subgroup (AdicGeneralLinear v m)} {c} (D : TwistedLocalData X w₀ B c) : Prop := (B = KO v m ∧ c = ind ↑(KO v m)) ∧ D.c' = ind ↑(IntegralGLAbove K v m) ∧ D.F' = ind ↑(IntegralGLAbove K v m) ∧
  (D.C ⊆ IntegralGLAbove K v m ∧ (IntegralGLAbove K v m : Set _) ⊆ Set.range (mp (lv X.toExt v)) * D.C) ∧ ∀ γ ∈ KO v m, Comp γ.val → X.MtV (m := m) v (IntegralGLAbove K v m) D.C (ind ↑(KO v m)) (ind ↑(IntegralGLAbove K v m)) γ

theorem exists_twistedLocalData_of_splits (h : Splits K v) (w₀ : Ov K v) {B : Subgroup (AdicGeneralLinear v m)} {c} (cB : IsCompact (B : Set (AdicGeneralLinear v m))) (oB : IsOpen (B : Set (AdicGeneralLinear v m))) (L : IsLocalSubgroupCharacter B c) :
    ∃ D : TwistedLocalData X w₀ B c, B = KO v m → c = ind ↑(KO v m) → D.Std := by
  obtain ⟨cU, oU⟩ := exists_sub (S := leftStabilizer₂ c) cB oB (L.lc.nhd.mono fun κ h t => (h t).1)
  obtain ⟨nm, C, ce, st, mt⟩ := s_split X m v w₀ _ h cU oU
  obtain ⟨d, hd⟩ : ∃ d : Ov K v → GL (Fin m) (CompletionsAbove K v) →* AdicGeneralLinear v m, d = fun w => mp (X.ρ h w) := ⟨_, rfl⟩
  have dn : ∀ w t, X.dn w t = d w t := hd ▸ X.dn_eq h
  have da : ∀ w y, d w (X.at w₀ y) = if w = w₀ then y else 1 := hd ▸ fun w => X.ρ_at h w₀ w
  have dc : ∀ w, Continuous (d w) := hd ▸ fun w => mp_cont (X.ρ_cont h w)
  obtain ⟨V, hV⟩ : ∃ V : Subgroup (GL (Fin m) (CompletionsAbove K v)), ∀ t, t ∈ V ↔ ∀ w ≠ w₀, d w t ∈ B ⊓ leftStabilizer₂ c := ⟨⨅ w ≠ w₀, (B ⊓ leftStabilizer₂ c).comap (d w), by simp only [Subgroup.mem_iInf]; exact fun _ => .rfl⟩
  have e : ∀ f t, X.spl w₀ (B ⊓ leftStabilizer₂ c) f t = ind V t * f (d w₀ t) := fun f t => by simp only [CyclicTwistData.spl, dn, ← hV, ind, Set.indicator_apply, SetLike.mem_coe]; split_ifs <;> simp
  have aV : ∀ y, X.at w₀ y ∈ V := fun y => (hV _).2 fun w n => by rw [da, ite_eq_right n]; exact one_mem _
  have oV : IsOpen (V : Set (GL (Fin m) (CompletionsAbove K v))) := V.isOpen_of_mem_nhds (g := 1) ((eventually_all.2 fun w => (oU.preimage (dc w)).mem_nhds (x := 1) (by
    rw [Set.mem_preimage, map_one]; exact one_mem _)).mono fun t h => (hV t).2 fun w _ => h w)
  have mem : ∀ t, X.spl w₀ (B ⊓ leftStabilizer₂ c) c t ≠ 0 → t ∈ V ⊓ B.comap (d w₀) := fun t ht => by
    rw [e] at ht; exact ⟨Set.support_indicator_subset (left_ne_zero_of_mul ht), L.mem _ (right_ne_zero_of_mul ht)⟩
  have inB : ∀ t ∈ V ⊓ B.comap (d w₀), ∀ w, ∃ x ∈ B, X.lo w x = cw w t := fun t ht w =>
    ⟨d w t, if e : w = w₀ then e ▸ ht.2 else ((hV t).1 ht.1 w e).1, dn w t ▸ X.lo_dn h w t⟩
  have L' : IsLocalSubgroupCharacter (V ⊓ B.comap (d w₀)) (X.spl w₀ (B ⊓ leftStabilizer₂ c) c) := ⟨⟨?_, _, isCompact_cw_mem fun w => cB.image (X.lo_cont w), fun t ht => inB t (mem t ht)⟩, mem, fun κ hκ => ?_⟩
  · refine ⟨⟨_, _, _, C, ⟨L, L', L'.lc, fun κ hκ t => ((L'.mul κ hκ).2 t).1⟩, ce, fun y _ γ _ => ?_, fun _ => ⟨rfl, fun x hx => ⟨⟨aV x, show d w₀ _ ∈ B by simpa [da]⟩,
      by simp [e, da, ind_one (aV x)]⟩, inB, fun y t ht => ?_⟩⟩, ?_⟩
    · rw [show (fun t => X.spl w₀ (B ⊓ leftStabilizer₂ c) c (t * X.at w₀ y)) = X.spl w₀ (B ⊓ leftStabilizer₂ c) fun t => c (t * y) from funext fun t => by simp [e, da, ind_mul (aV y)]]
      exact (mt _ (fun κ hκ t => by rw [mul_assoc, hκ.2]) γ).imp_right fun ⟨p, _, h⟩ => ⟨p, trivial, h⟩
    · obtain ⟨a, b⟩ := mem _ ht
      obtain ⟨κ, hκ, e⟩ := nm t (by simpa only [dn] using (hV t).1 ((mul_mem_cancel_right (aV _)).1 a))
      exact ⟨_, b, κ, hκ.1, by rw [← X.lo_dn h, e, map_mul (d w₀), da]; simp [dn]⟩
    rintro rfl rfl
    have u : KO v m ⊓ leftStabilizer₂ (ind ↑(KO v m)) = KO v m := inf_eq_left.2 fun κ hκ t => (ind_mul hκ t).1
    have : X.spl w₀ (KO v m ⊓ leftStabilizer₂ (ind ↑(KO v m))) (ind ↑(KO v m)) = ind ↑(IntegralGLAbove K v m) := funext fun t => by
      by_cases ht : t ∈ IntegralGLAbove K v m
      · have := (X.mem_KV_iff_forall_mp_rho_mem_KO h t).1 ht
        rw [e, ind_one ht, ind_one ((hV t).2 fun w _ => u.ge (hd ▸ this w)), ind_one (hd ▸ this w₀), mul_one]
      · exact (of_not_not fun n => ht (mem_integralGLAbove_iff_component.2 fun w => let ⟨x, a, b⟩ := inB t (mem t n) w; b ▸ (X.localMap_mem_integralGL_iff h w x).2 a)).trans (Set.indicator_of_notMem ht _).symm
    exact ⟨⟨rfl, rfl⟩, this, this, st u, fun γ hγ _ => this ▸ (mt _ (fun κ hκ => hκ.2) γ).imp_right fun ⟨p, a, b⟩ => ⟨p, a hγ, b⟩⟩
  · rw [funext (e c)]
    refine IsLocallyConstant.mul ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_) (L.lc.1.comp_continuous (dc w₀))
    filter_upwards [(oV.preimage (continuous_const_mul x⁻¹)).mem_nhds (x := x) (by simp)] with y hy
    simpa using (ind_mul hy x).2
  · simp only [e, ind_one hκ.1, ind_mul hκ.1, one_mul, map_mul, (L.mul _ hκ.2).1, (L.mul _ hκ.2).2, mul_left_comm, and_self, implies_true]

theorem exists_twistedLocalData_standard_cofinite (go : St_good X) (ba : St_bad X) (w₀ : ∀ v : Pl k, Ov K v) (S : ∀ v : Pl k, Subgroup (AdicGeneralLinear v m)) (hS : ∀ v, (S v : Set (AdicGeneralLinear v m)) ∈ 𝓝 1)
    (ae : ∀ᶠ v in cofinite, KO v m ≤ S v) : ∃ Q : Pl k → Prop, (∀ᶠ v in cofinite, Q v) ∧ ∀ v, ∃ B ≤ S v, ∃ D : TwistedLocalData X (w₀ v) B (ind B), Q v → D.Std := by
  refine ⟨_, ae.and (go m), fun v => ?_⟩
  by_cases h : Splits K v
  · obtain ⟨c, o⟩ := exists_sub (isCompact_isOpen_KO v).1 (isCompact_isOpen_KO v).2 (hS v)
    obtain ⟨D, hD⟩ := exists_twistedLocalData_of_splits X h (w₀ v) c o (localChar_ind c o)
    exact ⟨_, inf_le_right, D, fun q => hD (inf_eq_left.2 q.1) (by rw [inf_eq_left.2 q.1])⟩
  refine (em _).elim (fun q => (?_ : ∃ B ≤ S v, ∃ D : TwistedLocalData X (w₀ v) B (ind B), D.Std).imp fun _ h => ⟨h.1, h.2.imp fun _ h _ => h⟩)
    fun q => (?_ : ∃ B ≤ S v, Nonempty (TwistedLocalData X (w₀ v) B (ind B))).imp fun _ h => ⟨h.1, h.2.some, fun a => (q a).elim⟩
  · have L := localChar_ind (isCompact_isOpen_integralGLAbove (K := K) (m := m) v).1 (isCompact_isOpen_integralGLAbove v).2
    exact ⟨_, q.1, ⟨_, _, _, _, ⟨localChar_ind (isCompact_isOpen_KO v).1 (isCompact_isOpen_KO v).2, L, L.lc, fun κ hκ t => ((L.mul κ hκ).2 t).1⟩, q.2.1, fun y hy γ hγ => by
      simp only [hy h, map_one, mul_one]; exact (q.2.2 γ hγ).imp_right fun ⟨p, _, h⟩ => ⟨p, trivial, h⟩, fun s => (h s).elim⟩,
      ⟨rfl, rfl⟩, rfl, rfl, ⟨le_rfl, fun t ht => ⟨_, ⟨1, rfl⟩, t, ht, by simp⟩⟩, fun γ _ => q.2.2 γ⟩
  obtain ⟨U, C, Ω, s, c, o, c', o', ce, mt⟩ := ba m v _ (hS v)
  obtain ⟨a, b⟩ := exists_sub (S := leftStabilizer₂ (ind Ω)) (isCompact_isOpen_integralGLAbove (K := K) v).1 (isCompact_isOpen_integralGLAbove v).2 ((lc_ind c' o').nhd.mono fun κ h t => (h t).1)
  exact ⟨U, s, ⟨⟨_, _, _, C, ⟨localChar_ind c o, localChar_ind a b, lc_ind c' o', fun κ hκ t => by rw [ind_one hκ, one_mul, hκ.2]⟩, ce, fun y hy γ _ => by
    simpa only [hy h, map_one, mul_one] using mt γ, fun s => (h s).elim⟩⟩⟩

end GeneralLinearForms.TwistedTrace
