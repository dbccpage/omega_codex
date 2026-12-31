import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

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


variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] {m : ℕ}

instance finOv (v : Pl k) : Finite (Ov K v) := by
  have := (Proofs₂.AdelicExtensionEmbedding.under_tendsto (k := k) (k' := K)).eventually (eventually_cofinite_ne v)
  exact (Set.Finite.subset this fun w hw => by simpa using hw : {w : Pl K | w.under (𝓞 k) = v}.Finite).to_subtype
instance nonempty_places_over (v : Pl k) : Nonempty (Ov K v) := by
  obtain ⟨⟨P, h1, h2⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 K)))
  exact ⟨⟨⟨P, h1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, HeightOneSpectrum.ext h2.over.symm⟩⟩
def ovr (k : Type) [Field k] [NumberField k] [Algebra k K] (w : Pl K) : Ov K (w.under (𝓞 k)) := ⟨w, rfl⟩
theorem eventually_cofinite_forall_placesAbove {P : Pl K → Prop} (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ v : Pl k in cofinite, ∀ w : Ov K v, P w.1 :=
  (Set.Finite.image (fun w : Pl K => w.under (𝓞 k)) h).subset fun v hv => by
    obtain ⟨w, hw⟩ := not_forall.1 hv
    exact ⟨w.1, hw, w.2⟩
theorem eventually_cofinite_under₇ {P : Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ w : Pl K in cofinite, P (w.under (𝓞 k)) :=
  Proofs₂.AdelicExtensionEmbedding.under_tendsto.eventually h

@[simp] theorem Pv_apply_eq_pv (v : Pl k) (x : Ad K) (w : Ov K v) : ProjectionToCompletionsAbove v x w = pv w.1 x := rfl
@[simp] theorem localEmbedding_apply₃ (X : Ext k K) (v : Pl k) (x) (w : Ov K v) : lv X v x w = X.loc w.1 v w.2 x := rfl
theorem continuous_Pv (v : Pl k) : Continuous (ProjectionToCompletionsAbove (K := K) v) := continuous_pi fun w => ((adelic_analysis_basis_statement K).cont.2.2 w.1).1
theorem Pv_iota_eq_lv_pv (X : Ext k K) (v : Pl k) (x) : ProjectionToCompletionsAbove v (X.ι x) = lv X v (pv v x) := funext fun w => X.fin w.1 v w.2 x
theorem mem_integersAbove_iff {v : Pl k} {x : CompletionsAbove K v} : x ∈ IntegersAbove K v ↔ ∀ w, ‖x w‖ ≤ 1 := by
  simp only [IntegersAbove, Subring.mem_iInf, Subring.mem_comap]
  exact forall_congr' fun w => ((adelic_analysis_basis_statement K).nrm w.1 _).1.symm
theorem adele_ext_pinf_Pv {x y : Ad K} (h : pinf x = pinf y) (h' : ∀ v : Pl k, ProjectionToCompletionsAbove v x = ProjectionToCompletionsAbove v y) : x = y :=
  (adelic_analysis_basis_statement K).ext _ _ h fun w => congrFun (h' _) (ovr k w)
theorem eventually_Pv_mem_OV (x : Ad K) : ∀ᶠ v : Pl k in cofinite, ProjectionToCompletionsAbove v x ∈ IntegersAbove K v :=
  (eventually_cofinite_forall_placesAbove ((adelic_analysis_basis_statement K).ae x)).mono fun _ h => mem_integersAbove_iff.2 h
theorem exists_pinf_eq_Pv_eq (e : EE K) (f : ∀ v : Pl k, CompletionsAbove K v) (h : ∀ᶠ v in cofinite, f v ∈ IntegersAbove K v) : ∃ x, pinf x = e ∧ ∀ v, ProjectionToCompletionsAbove v x = f v := by
  obtain ⟨x, h1, h2⟩ := (adelic_analysis_basis_statement K).ex e (fun w => f _ (ovr k w)) ((eventually_cofinite_under₇ (K := K) h).mono fun w hw => mem_integersAbove_iff.1 hw _)
  exact ⟨x, h1, fun v => funext fun ⟨w, hw⟩ => by subst hw; exact h2 w⟩
theorem Pv_surjective₂ (v : Pl k) : Function.Surjective (ProjectionToCompletionsAbove (K := K) v) := fun y => by
  obtain ⟨x, -, h⟩ := exists_pinf_eq_Pv_eq 0 (Pi.single (M := fun v : Pl k => CompletionsAbove K v) v y)
    ((eventually_cofinite_ne v).mono fun u hu => by rw [Pi.single_eq_of_ne hu]; exact zero_mem _)
  exact ⟨x, by rw [h, Pi.single_eq_same]⟩

theorem mp_mp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (x : GL (Fin m) R) :
    mp g (mp f x) = mp (g.comp f) x := rfl
theorem mp_congr {R R' S : Type} [CommRing R] [CommRing R'] [CommRing S] {f : R →+* S} {g : R' →+* S} {x : GL (Fin m) R} {y : GL (Fin m) R'}
    (h : ∀ a b, f (x.val a b) = g (y.val a b)) : mp f x = mp g y := Units.ext (Matrix.ext h)
theorem mp_inj {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (h : Function.Injective f) : Function.Injective (mp (m := m) f) :=
  fun _ _ e => Units.ext (Matrix.ext fun a b => h (congrArg (fun z : GL (Fin m) S => z.val a b) e))
theorem mp_cont {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S] {f : R →+* S} (h : Continuous f) :
    Continuous (mp (m := m) f) := Continuous.units_map _ (continuous_id.matrix_map h)
theorem mp_ex {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (h : Function.Injective f) (y : GL (Fin m) S)
    (h1 : ∀ a b, y.val a b ∈ f.range) (h2 : ∀ a b, y.inv a b ∈ f.range) : ∃ x, mp f x = y := by
  choose p hp using h1
  choose p' hp' using h2
  have i : Function.Injective (f.mapMatrix (m := Fin m)) := fun _ _ e => Matrix.ext fun a b => h (congrFun (congrFun e a) b)
  have e : f.mapMatrix (of p) = y.val := Matrix.ext hp
  have e' : f.mapMatrix (of p') = y.inv := Matrix.ext hp'
  exact ⟨⟨of p, of p', i (by rw [map_mul, e, e', y.val_inv, map_one]), i (by rw [map_mul, e, e', y.inv_val, map_one])⟩, Units.ext e⟩
abbrev cw {v : Pl k} (w : Ov K v) : GL (Fin m) (CompletionsAbove K v) →* AdicGeneralLinear w.1 m := mp (Pi.evalRingHom _ w)
theorem cw_mp_Pv_eq_gv {v : Pl k} (w : Ov K v) (g : G K m) : cw w (mp (ProjectionToCompletionsAbove v) g) = gv w.1 g := rfl
theorem continuous_componentAbove {v : Pl k} (w : Ov K v) : Continuous (cw (m := m) w) := mp_cont (continuous_apply w)
theorem ext_componentAbove {v : Pl k} {x y : GL (Fin m) (CompletionsAbove K v)} (h : ∀ w, cw w x = cw w y) : x = y :=
  Units.ext (Matrix.ext fun a b => funext fun w => congrArg (fun z : AdicGeneralLinear w.1 m => z.val a b) (h w))
def cwp {v : Pl k} (f : ∀ w : Ov K v, AdicGeneralLinear w.1 m) : GL (Fin m) (CompletionsAbove K v) :=
  ⟨of fun a b w => (f w).val a b, of fun a b w => (f w).inv a b,
    Matrix.ext fun a b => funext fun w => by
      have := congrFun (congrFun (f w).val_inv a) b
      simpa [mul_apply, one_apply, ite_apply] using this,
    Matrix.ext fun a b => funext fun w => by
      have := congrFun (congrFun (f w).inv_val a) b
      simpa [mul_apply, one_apply, ite_apply] using this⟩
@[simp] theorem cw_cwp_apply {v : Pl k} (f : ∀ w : Ov K v, AdicGeneralLinear w.1 m) (w) : cw w (cwp f) = f w := Units.ext rfl
theorem continuous_componentsAbove_pi {v : Pl k} : Continuous (cwp (K := K) (m := m) (v := v)) :=
  Units.continuous_iff.2 ⟨continuous_matrix fun a b => continuous_pi fun w => (Units.continuous_val.comp (continuous_apply w)).matrix_elem a b,
    continuous_matrix fun a b => continuous_pi fun w => (Units.continuous_coe_inv.comp (continuous_apply w)).matrix_elem a b⟩
theorem mem_integralGLAbove_iff_component {v : Pl k} {x : GL (Fin m) (CompletionsAbove K v)} : x ∈ IntegralGLAbove K v m ↔ ∀ w, cw w x ∈ KO w.1 m := by
  simp only [IntegralGLAbove, Subgroup.mem_iInf, Subgroup.mem_comap]
theorem mem_integralGLAbove_iff_entries {v : Pl k} {x : GL (Fin m) (CompletionsAbove K v)} : x ∈ IntegralGLAbove K v m ↔ ∀ a b, x.val a b ∈ IntegersAbove K v ∧ x.inv a b ∈ IntegersAbove K v := by
  simp only [mem_integralGLAbove_iff_component, mem_integersAbove_iff, (adelicAnalysis_aux_three_holds K m).ko]
  exact ⟨fun h a b => ⟨fun w => (h w a b).1, fun w => (h w a b).2⟩, fun h w a b => ⟨(h a b).1 w, (h a b).2 w⟩⟩
theorem mem_integralGLAbove_iff_exists_map {v : Pl k} {x : GL (Fin m) (CompletionsAbove K v)} : x ∈ IntegralGLAbove K v m ↔ ∃ y, mp (IntegersAbove K v).subtype y = x := by
  rw [mem_integralGLAbove_iff_entries]
  refine ⟨fun h => mp_ex Subtype.val_injective x (fun a b => ⟨⟨_, (h a b).1⟩, rfl⟩) fun a b => ⟨⟨_, (h a b).2⟩, rfl⟩, ?_⟩
  rintro ⟨y, rfl⟩ a b
  exact ⟨(y.val a b).2, (y.inv a b).2⟩
theorem mPv_cont (v : Pl k) : Continuous (mp (m := m) (ProjectionToCompletionsAbove (K := K) v)) := mp_cont (continuous_Pv v)
theorem mPv_ext {x y : G K m} (h : glInfiniteComponent x = glInfiniteComponent y) (h' : ∀ v : Pl k, mp (ProjectionToCompletionsAbove v) x = mp (ProjectionToCompletionsAbove v) y) : x = y :=
  (adelicAnalysis_aux_three_holds K m).ext _ _ h fun w => congrArg (cw (ovr k w)) (h' _)
theorem mPv_ae (x : G K m) : ∀ᶠ v : Pl k in cofinite, mp (ProjectionToCompletionsAbove v) x ∈ IntegralGLAbove K v m :=
  (eventually_cofinite_forall_placesAbove ((adelicAnalysis_aux_three_holds K m).ae x)).mono fun _ h => mem_integralGLAbove_iff_component.2 h
theorem mPv_ex (e : GL (Fin m) (EE K)) (f : ∀ v : Pl k, GL (Fin m) (CompletionsAbove K v)) (h : ∀ᶠ v in cofinite, f v ∈ IntegralGLAbove K v m) :
    ∃ x : G K m, glInfiniteComponent x = e ∧ ∀ v, mp (ProjectionToCompletionsAbove v) x = f v := by
  obtain ⟨x, h1, h2⟩ := (adelicAnalysis_aux_three_holds K m).ex e (fun w => cw (ovr k w) (f _)) ((eventually_cofinite_under₇ (K := K) h).mono fun w hw => mem_integralGLAbove_iff_component.1 hw (ovr k w))
  exact ⟨x, h1, fun v => ext_componentAbove fun ⟨w, hw⟩ => by subst hw; exact h2 w⟩
theorem mPv_ι (X : Ext k K) (v : Pl k) (x : G k m) : mp (ProjectionToCompletionsAbove v) (mp X.ι x) = mp (lv X v) (gv v x) := mp_congr fun _ _ => Pv_iota_eq_lv_pv X v _
theorem ginf_mp_iota (X : Ext k K) (x : G k m) : glInfiniteComponent (mp X.ι x) = mp (X.ιE : EE k →+* EE K) (glInfiniteComponent x) := mp_congr fun _ _ => X.inf _
theorem projectionToCompletionsAbove_archEmbedding (v : Pl k) (y : GL (Fin m) (EE K)) : mp (ProjectionToCompletionsAbove v) (jE y) = 1 :=
  ext_componentAbove fun w => (((adelicAnalysis_aux_three_holds K m).jE y).2 w.1).trans (map_one _).symm
variable (X : CyclicTwistData k K)
theorem CyclicTwistData.mPv_s (v : Pl k) (x : G K m) : mp (ProjectionToCompletionsAbove v) (mp X.s x) = mp (X.sv v) (mp (ProjectionToCompletionsAbove v) x) := mp_congr fun _ _ => X.cmp.2.2.1 v _
theorem CyclicTwistData.ginf_mp_s (x : G K m) : glInfiniteComponent (mp X.s x) = mp (X.sE : EE K →+* EE K) (glInfiniteComponent x) := mp_congr fun _ _ => X.cmp.2.1 _
theorem CyclicTwistData.cw_mp_lv_eq_lo {v : Pl k} (w : Ov K v) (x : AdicGeneralLinear v m) : cw w (mp (lv X.toExt v) x) = X.lo w x := rfl
theorem CyclicTwistData.mp_lv_mem_KV_iff {v : Pl k} {x : AdicGeneralLinear v m} : mp (lv X.toExt v) x ∈ IntegralGLAbove K v m ↔ x ∈ KO v m := by
  rw [mem_integralGLAbove_iff_entries, (adelicAnalysis_aux_three_holds k m).ko]
  exact forall₂_congr fun a b => and_congr (X.int v _) (X.int v _)
theorem CyclicTwistData.sv_mem_OV {v : Pl k} {x : CompletionsAbove K v} (h : x ∈ IntegersAbove K v) : X.sv v x ∈ IntegersAbove K v := X.cmp.2.2.2 v ⟨x, h⟩ ▸ (X.so v ⟨x, h⟩).2
theorem CyclicTwistData.mp_sv_mem_KV {v : Pl k} {x : GL (Fin m) (CompletionsAbove K v)} (h : x ∈ IntegralGLAbove K v m) : mp (X.sv v) x ∈ IntegralGLAbove K v m :=
  mem_integralGLAbove_iff_entries.2 fun a b => ⟨X.sv_mem_OV (mem_integralGLAbove_iff_entries.1 h a b).1, X.sv_mem_OV (mem_integralGLAbove_iff_entries.1 h a b).2⟩
theorem map_nrm {M M' F : Type} [Monoid M] [Monoid M'] [FunLike F M M'] [MonoidHomClass F M M'] (f : F) {σ : M → M} {σ' : M' → M'}
    (h : ∀ x, f (σ x) = σ' (f x)) (y : M) (r : ℕ) : f (nrm σ y r) = nrm σ' (f y) r := by
  induction r with
  | zero => exact map_one f
  | succ r ih => rw [nrm, nrm, map_mul, h, ih]

end GeneralLinearForms.TwistedTrace
