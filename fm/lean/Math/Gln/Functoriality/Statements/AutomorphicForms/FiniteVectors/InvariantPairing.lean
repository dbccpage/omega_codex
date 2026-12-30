import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
section
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.InvariantPairing
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL (IsRightTranslationFinite)
section alg
variable {E : Type} [AddCommGroup E] [Module ℂ E] (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ)
theorem uniq {S : Submodule ℂ E} (pos : ∀ b ∈ S, B b b = 0 → b = 0) {s t : E} (hs : s ∈ S) (ht : t ∈ S)
    (h : ∀ b ∈ S, B s b = B t b) : s = t :=
  sub_eq_zero.1 (pos _ (S.sub_mem hs ht) (by rw [B.map_sub s t, LinearMap.sub_apply, h _ (S.sub_mem hs ht), sub_self]))
theorem riesz (S : Submodule ℂ E) [FiniteDimensional ℂ S] (pos : ∀ b ∈ S, B b b = 0 → b = 0) (a : E) :
    ∃ t ∈ S, ∀ b ∈ S, B t b = B a b := by
  let e := Module.finBasis ℂ S
  let Φ : E →ₗ[ℂ] (Fin (Module.finrank ℂ S) → ℂ) := LinearMap.pi fun i => B.flip (e i).1
  have ext : ∀ x y : E, Φ x = Φ y → ∀ b ∈ S, B x b = B y b := fun x y h b hb => by
    have := congrArg Subtype.val (e.sum_repr ⟨b, hb⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    rw [← this, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
    exact congrArg _ (congrFun h i)
  have inj : Function.Injective (Φ ∘ₗ S.subtype) := fun x y h => Subtype.ext (uniq B pos x.2 y.2 (ext _ _ h))
  obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 inj (Φ a)
  exact ⟨t.1, t.2, ext _ _ ht⟩
theorem exists_linear_representative {V S : Submodule ℂ E} (pos : ∀ b ∈ S, B b b = 0 → b = 0)
    (ex : ∀ a ∈ V, ∃ t ∈ S, ∀ b ∈ S, B t b = B a b) :
    ∃ T : E →ₗ[ℂ] E, ∀ a ∈ V, T a ∈ S ∧ ∀ b ∈ S, B (T a) b = B a b := by
  choose t h1 h2 using fun a : V => ex a.1 a.2
  let T0 : V →ₗ[ℂ] E :=
    { toFun := t
      map_add' := fun x y => uniq B pos (h1 _) (S.add_mem (h1 _) (h1 _)) fun b hb => by
        simp [h2 _ b hb]
      map_smul' := fun c x => uniq B pos (h1 _) (S.smul_mem _ (h1 _)) fun b hb => by
        simp [h2 _ b hb] }
  obtain ⟨T, hT⟩ := T0.exists_extend
  have e : ∀ a : V, T a.1 = t a := fun a => DFunLike.congr_fun hT a
  exact ⟨T, fun a ha => by rw [e ⟨a, ha⟩]; exact ⟨h1 _, h2 _⟩⟩
end alg
section grp
variable {G : Type} [Group G] (Kc : Subgroup G)
theorem rightTranslate_rightTranslate₉ (x y : G) (f : G → ℂ) : rt x (rt y f) = rt (x * y) f := by
  ext g; simp [rt, mul_assoc]
theorem rightTranslate_one₁₃ (f : G → ℂ) : rt 1 f = f := by ext g; simp [rt]
def compactOrbitSpan (f : G → ℂ) : Submodule ℂ (G → ℂ) := Submodule.span ℂ ((fun k => rt k f) '' Kc)
def IsCompactStable (S : Submodule ℂ (G → ℂ)) : Prop := ∀ k ∈ Kc, ∀ f ∈ S, rt k f ∈ S
theorem mem_orb (f : G → ℂ) : f ∈ compactOrbitSpan Kc f := Submodule.subset_span ⟨1, one_mem _, rightTranslate_one₁₃ f⟩
theorem orb_st (f : G → ℂ) : IsCompactStable Kc (compactOrbitSpan Kc f) := fun k hk =>
  (Submodule.span_le (p := (compactOrbitSpan Kc f).comap (SymplecticTransfer.rtL k))).2 (by
    rintro _ ⟨k', h, rfl⟩; exact Submodule.subset_span ⟨k * k', mul_mem hk h, (rightTranslate_rightTranslate₉ _ _ _).symm⟩)
theorem orb_le {S : Submodule ℂ (G → ℂ)} (h : IsCompactStable Kc S) {f} (hf : f ∈ S) : compactOrbitSpan Kc f ≤ S :=
  Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact h k hk f hf)
theorem hull {F W : Submodule ℂ (G → ℂ)} (hF : IsCompactStable Kc F) (fF : ∀ f ∈ F, IsRightTranslationFinite (Kc : Set G) f) [FiniteDimensional ℂ W]
    (le : W ≤ F) : ∃ S : Submodule ℂ (G → ℂ), FiniteDimensional ℂ S ∧ IsCompactStable Kc S ∧ W ≤ S ∧ S ≤ F := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional W).2 inferInstance
  have m : ∀ x : s, x.1 ∈ F := fun x => le (Submodule.subset_span x.2)
  have : ∀ x : s, FiniteDimensional ℂ (compactOrbitSpan Kc x.1) := fun x => fF _ (m x)
  refine ⟨⨆ x : s, compactOrbitSpan Kc x.1, inferInstance, fun k hk => ?_, Submodule.span_le.2 fun x hx =>
    Submodule.mem_iSup_of_mem ⟨x, hx⟩ (mem_orb Kc x), iSup_le fun x => orb_le Kc hF (m x)⟩
  exact (show (⨆ x : s, compactOrbitSpan Kc x.1) ≤ (⨆ x : s, compactOrbitSpan Kc x.1).comap (SymplecticTransfer.rtL k) from
    iSup_le fun x f hf => Submodule.mem_iSup_of_mem x (orb_st Kc _ k hk f hf))
def coefs (φ : G → ℂ) : Submodule ℂ (Kc → ℂ) := LinearMap.range
  ({ toFun := fun l k => l ⟨rt k.1 φ, orb_st Kc φ _ k.2 _ (mem_orb Kc φ)⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Module.Dual ℂ (compactOrbitSpan Kc φ) →ₗ[ℂ] (Kc → ℂ))
theorem coefs_fin {φ : G → ℂ} (h : IsRightTranslationFinite (Kc : Set G) φ) : FiniteDimensional ℂ (coefs Kc φ) := by
  have : FiniteDimensional ℂ (compactOrbitSpan Kc φ) := h
  unfold coefs; infer_instance
variable (B : (G → ℂ) →ₗ[ℂ] (G → ℂ) →ₗ⋆[ℂ] ℂ)
theorem pairing_rightTranslate_adjoint {S : Submodule ℂ (G → ℂ)} (hS : IsCompactStable Kc S) {a} {k} (hk : k ∈ Kc)
    (iv : ∀ b ∈ S, B (rt k a) (rt k b) = B a b) {b} (hb : b ∈ S) : B (rt k a) b = B a (rt k⁻¹ b) := by
  rw [← iv _ (hS _ (inv_mem hk) b hb), rightTranslate_rightTranslate₉, mul_inv_cancel, rightTranslate_one₁₃]
theorem exists_linearMap_representing_pairing {F V : Submodule ℂ (G → ℂ)} (pos : ∀ b ∈ F, B b b = 0 → b = 0) (hF : IsCompactStable Kc F) (hV : IsCompactStable Kc V)
    (fF : ∀ f ∈ F, IsRightTranslationFinite (Kc : Set G) f) (fV : ∀ f ∈ V, IsRightTranslationFinite (Kc : Set G) f)
    (iF : ∀ k ∈ Kc, ∀ a ∈ F, ∀ b ∈ F, B (rt k a) (rt k b) = B a b)
    (iV : ∀ k ∈ Kc, ∀ a ∈ V, ∀ b ∈ F, B (rt k a) (rt k b) = B a b)
    (adm : ∀ T : Submodule ℂ (Kc → ℂ), FiniteDimensional ℂ T → ∃ W : Submodule ℂ (G → ℂ), FiniteDimensional ℂ W ∧
      ∀ φ ∈ F, (∀ a, (fun κ : Kc => φ (a * κ.1)) ∈ T) → φ ∈ W) :
    ∃ T : (G → ℂ) →ₗ[ℂ] (G → ℂ), ∀ a ∈ V, T a ∈ F ∧ ∀ b ∈ F, B (T a) b = B a b := by
  refine exists_linear_representative B pos fun φ hφ => ?_
  obtain ⟨W, Wf, hW⟩ := adm _ (coefs_fin Kc (fV φ hφ))
  have : FiniteDimensional ℂ ↥(W ⊓ F) := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨t, t1, t2⟩ := riesz B (W ⊓ F) (fun b hb => pos b hb.2) φ
  refine ⟨t, t1.2, fun ψ hψ => ?_⟩
  obtain ⟨S, Sf, Sk, S1, S2⟩ := hull Kc (W := W ⊓ F ⊔ Submodule.span ℂ {ψ}) hF fF
    (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).2 hψ))
  have pS : ∀ b ∈ S, B b b = 0 → b = 0 := fun b hb => pos b (S2 hb)
  obtain ⟨T, hT⟩ := exists_linear_representative B (V := ⊤) pS fun a _ => riesz B S pS a
  have T1 := fun a => (hT a trivial).1
  have T2 := fun a => (hT a trivial).2
  have eq : ∀ k ∈ Kc, T (rt k φ) = rt k (T φ) := fun k hk =>
    uniq B pS (T1 _) (Sk k hk _ (T1 _)) fun b hb => by
      rw [T2 _ b hb, pairing_rightTranslate_adjoint Kc B Sk hk (fun b hb => iV k hk φ hφ b (S2 hb)) hb,
        pairing_rightTranslate_adjoint Kc B Sk hk (fun b hb => iF k hk _ (S2 (T1 _)) b (S2 hb)) hb, T2 _ _ (Sk _ (inv_mem hk) b hb)]
  have mW : T φ ∈ W ⊓ F := ⟨hW _ (S2 (T1 _)) fun a =>
    ⟨(LinearMap.proj a : (G → ℂ) →ₗ[ℂ] ℂ) ∘ₗ T ∘ₗ (compactOrbitSpan Kc φ).subtype, funext fun k => congrFun (eq k.1 k.2) a⟩, S2 (T1 _)⟩
  have e : t = T φ := uniq B (S := W ⊓ F) (fun b hb => pos b hb.2) t1 mW fun b hb => by
    rw [t2 b hb, T2 _ b (S1 (Submodule.mem_sup_left hb))]
  rw [e]
  exact T2 _ _ (S1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ψ)))
end grp
end AutomorphicRepComparison.InvariantPairing
end
end
section
open NumberField MeasureTheory Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin ipK PairsWithCuspidal)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
namespace InvariantPairing
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def AtOne (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) : Prop :=
  ∀ Q : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop, AtI Q → Q 𝕜 j
theorem atInfinitePlaces_of_atOne {P : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop}
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] j, AtOne 𝕜 j → P 𝕜 j) : AtI P :=
  ⟨fun w => h _ _ fun Q q => q.1 w, fun w => ⟨h _ _ fun Q q => (q.2 w).1, h _ _ fun Q q => (q.2 w).2⟩⟩
theorem isCompactStable_of_adelicSubmodule {V : Submodule ℂ (Fa K n)} (h : IsAdelicLieCompactSubmodule V) : IsCompactStable (StandardMaximalCompactAdelic K n) V := fun k hk f hf => by
  have := (h _ ((h f hf).2.2 k.2)).2.1 k.1 (mem_KA'.1 hk).1
  rwa [rightTranslate_rightTranslate₉, Prod.mk_mul_mk, mul_one, one_mul] at this
theorem fin_K {φ : Fa K n} (h : Fin' φ) : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (GK K n)) φ := by
  obtain ⟨U, Uo, hU⟩ := h.lev
  obtain ⟨s, -, hs⟩ := (AutomorphicRepresentationsGL.Loc.Kf_compact (K := K) (ι := Fin n)).elim_nhds_subcover (fun c => {x | c⁻¹ * x ∈ U})
    fun c _ => (Uo.preimage (continuous_const_mul c⁻¹)).mem_nhds (by simp)
  set S := Submodule.span ℂ ((fun k => rt k φ) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n))
  have : FiniteDimensional ℂ S := h.kf
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ c : s, S.map (SymplecticTransfer.rtL ((1, c.1) : GK K n))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨c, hc, hu⟩ := Set.mem_iUnion₂.1 (hs (mem_KA'.1 hk).2)
  refine Submodule.mem_iSup_of_mem ⟨c, hc⟩ ⟨_, Submodule.subset_span ⟨_, ⟨k.1, (mem_KA'.1 hk).1, rfl⟩, rfl⟩, ?_⟩
  ext g
  show φ (g * (1, c) * (k.1, 1)) = φ (g * k)
  rw [← hU _ hu]
  congr 1
  ext : 1 <;> simp
theorem norm_one {G : Type} [Group G] {φ : G → ℂ} {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (h0 : φ ≠ 0) {z : G} {c : ℂ}
    (h : ∀ g, φ (z * g) = c * φ g) : ‖c‖ = 1 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have p : 0 < ⨆ g, ‖φ g‖ := (norm_pos_iff.2 hg).trans_le (le_ciSup (f := fun g => ‖φ g‖) ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩ g)
  have e : ⨆ g, ‖φ (z * g)‖ = ⨆ g, ‖φ g‖ := (Equiv.mulLeft z).iSup_comp (g := fun g => ‖φ g‖)
  simp only [h, norm_mul] at e
  rw [← Real.mul_iSup_of_nonneg (norm_nonneg c)] at e
  exact (mul_eq_right₀ p.ne').1 e
variable {π : Cusp K (Fin n)} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
theorem unitary_of_pairable {φ} (p : PairsWithCuspidal φ π μ D) : π.Unitary := let ⟨_, _, _, s, a, b, _⟩ := p; ⟨s, a, b⟩
theorem cen_le {V W : Submodule ℂ (Fa K n)} {s} (h : Cen W s) (l : V ≤ W) : Cen V s := fun φ hφ => h φ (l hφ)
theorem pairable_of_mem {φ ψ} (p : PairsWithCuspidal φ π μ D) (h : ψ ∈ π.1) : PairsWithCuspidal ψ π μ D :=
  let ⟨a, b, c, s, d, e, _⟩ := p
  ⟨a, b, c, s, d, e, cen_le e ((Submodule.span_singleton_le_iff_mem _ _).2 h)⟩
theorem sameSplitCentreAction_of_pairable {φ ψ} (p : PairsWithCuspidal φ π μ D) (h : ψ ∈ π.1) : SameSplitCentreAction φ ψ :=
  let ⟨a, b, c, s, d, e, f⟩ := p
  ⟨s, d, f, cen_le e ((Submodule.span_singleton_le_iff_mem _ _).2 h)⟩
theorem cm_fin (hn : 0 < n) {φ ψ} (p : PairsWithCuspidal φ π μ D) (h : ψ ∈ π.fin) (sc : RankinSelbergTheory.IsSmoothBoundedCuspidal ψ) : IsModerateCuspFunction ψ := by
  have b : (∃ C, ∀ g, ‖ψ g‖ ≤ C) ∧ ∀ z : IdeleGroup₃ K, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, ψ (scA z * g) = c * ψ g := by
    by_cases h0 : ψ = 0
    · subst h0; exact ⟨⟨0, by simp⟩, fun z => ⟨1, by simp⟩⟩
    · have c := RamanujanSelberg.bdd K n π hn (unitary_of_pairable p) ψ h h0
      obtain ⟨C, hC⟩ := c.bdd
      exact ⟨⟨C, hC⟩, fun z => let ⟨a, ha⟩ := c.cen z; ⟨a, norm_one hC h0 ha, ha⟩⟩
  obtain ⟨⟨C, hC⟩, b⟩ := b
  exact ⟨sc.cont, sc.inv, b, sc.lev, fun g => ⟨C, 0, fun x => by simpa using hC _⟩,
    fun g => (p.2.2.1.1.1 ⟨_, π.rinv g _ h.1, rfl⟩).2.2.2⟩
theorem pos_fin (hn : 0 < n) {φ ψ} (p : PairsWithCuspidal φ π μ D) (h : ψ ∈ π.fin) (z : ipK μ D ψ ψ = 0) : ψ = 0 := by
  by_contra h0
  obtain ⟨B, s, e⟩ := RamanujanSelberg.spec2 K n ψ π μ D hn (RamanujanSelberg.bdd K n π hn (unitary_of_pairable p) ψ h h0) (pairable_of_mem p h.1)
  have := s.pos ψ h.1 h0
  rw [e ψ h.1, z] at this
  simp at this
theorem ex_B (M F : Submodule ℂ (Fa K n))
    (it : ∀ a ∈ M, ∀ b ∈ F, IntegrableOn (fun y : G1 K (Fin n) => a y.1 * conj (b y.1)) D μ) :
    ∃ B : Fa K n →ₗ[ℂ] Fa K n →ₗ⋆[ℂ] ℂ, ∀ a ∈ M, ∀ b ∈ F, B a b = ipK μ D a b := by
  obtain ⟨p, hp⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  obtain ⟨q, hq⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => ipK μ D (p a).1 (q b).1)
    (fun a a' b => ?_) (fun c a b => ?_) (fun a b b' => ?_) (fun c a b => ?_), fun a ha b hb => ?_⟩
  · simp only [ipK, map_add, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (it _ (p a).2 _ (q b).2) (it _ (p a').2 _ (q b).2)
  · simp only [ipK, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul _ _
  · simp only [ipK, map_add, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (it _ (p a).2 _ (q b).2) (it _ (p a).2 _ (q b').2)
  · simp only [ipK, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (conj c)]
    exact integral_const_mul _ _
  · have e1 : p a = ⟨a, ha⟩ := DFunLike.congr_fun hp ⟨a, ha⟩
    have e2 : q b = ⟨b, hb⟩ := DFunLike.congr_fun hq ⟨b, hb⟩
    show ipK μ D (p a).1 (q b).1 = _
    rw [e1, e2]
theorem integrableOn_mul_conj_of_mem_sup {V F : Submodule ℂ (Fa K n)} {b : Fa K n}
    (h1 : ∀ a ∈ V, IntegrableOn (fun y : G1 K (Fin n) => a y.1 * conj (b y.1)) D μ)
    (h2 : ∀ a ∈ F, IntegrableOn (fun y : G1 K (Fin n) => a y.1 * conj (b y.1)) D μ) :
    ∀ a ∈ V ⊔ F, IntegrableOn (fun y : G1 K (Fin n) => a y.1 * conj (b y.1)) D μ := fun a ha => by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
  simp only [Pi.add_apply, add_mul]
  exact (h1 x hx).add (h2 y hy)
end InvariantPairing
open InvariantPairing
theorem d4 : D4 := by
  intro u1 u2 mg pair K _ _ n hn V π μ D hV h
  obtain ⟨eF, sF, -⟩ := u1 K n hn π
  have mF : ∀ {ψ}, ψ ∈ fin π ↔ ψ ∈ π.fin := fun {ψ} => by rw [← eF]; rfl
  have p0 := (h 0 V.zero_mem).2.2
  have sc : ∀ ψ ∈ fin π, RankinSelbergTheory.IsSmoothBoundedCuspidal ψ := fun ψ hψ => u2 K n hn π (unitary_of_pairable p0) ψ (mF.1 hψ)
  have cm : ∀ ψ ∈ fin π, IsModerateCuspFunction ψ := fun ψ hψ => cm_fin hn p0 (mF.1 hψ) (sc ψ hψ)
  have P := pair mg K n hn μ D ⟨p0.1, p0.2.1⟩
  have PV := fun a (ha : a ∈ V) b (hb : b ∈ fin π) => P a b (h a ha).1 (sc b hb) (sameSplitCentreAction_of_pairable (h a ha).2.2 (mF.1 hb).1)
  have PF := fun a (ha : a ∈ fin π) b (hb : b ∈ fin π) =>
    P a b (cm a ha) (sc b hb) (sameSplitCentreAction_of_pairable (pairable_of_mem p0 (mF.1 ha).1) (mF.1 hb).1)
  obtain ⟨B, hB⟩ := ex_B (V ⊔ fin π) (fin π) fun a ha b hb =>
    integrableOn_mul_conj_of_mem_sup (fun a ha => (PV a ha b hb).1) (fun a ha => (PF a ha b hb).1) a ha
  have BV := fun a (ha : a ∈ V) => hB a (Submodule.mem_sup_left ha)
  have BF := fun a (ha : a ∈ fin π) => hB a (Submodule.mem_sup_right ha)
  have pos : ∀ b ∈ fin π, B b b = 0 → b = 0 := fun b hb z => pos_fin hn p0 (mF.1 hb) (BF b hb b hb ▸ z)
  obtain ⟨T, hT⟩ := exists_linearMap_representing_pairing (StandardMaximalCompactAdelic K n) B pos (isCompactStable_of_adelicSubmodule sF) (isCompactStable_of_adelicSubmodule hV) (fun f hf => (mF.1 hf).2) (fun f hf => fin_K (h f hf).2.1)
    (fun k hk a ha b hb => by
      rw [BF _ (isCompactStable_of_adelicSubmodule sF k hk a ha) _ (isCompactStable_of_adelicSubmodule sF k hk b hb), BF a ha b hb]; exact (PF a ha b hb).2.1 k)
    (fun k hk a ha b hb => by
      rw [BV _ (isCompactStable_of_adelicSubmodule hV k hk a ha) _ (isCompactStable_of_adelicSubmodule sF k hk b hb), BV a ha b hb]; exact (PV a ha b hb).2.1 k)
    fun T hT => let ⟨W, a, b⟩ := UnitaryWhittaker.CuspidalAdmissibility.cuspidal_representation_admissible π T; ⟨W, a, fun φ hφ c => b φ ⟨(mF.1 hφ).1, c⟩⟩
  have T1 := fun a ha => (hT a ha).1
  have T2 : ∀ a ∈ V, ∀ b ∈ fin π, ipK μ D (T a) b = ipK μ D a b := fun a ha b hb => by
    rw [← BF _ (T1 a ha) b hb, (hT a ha).2 b hb, BV a ha b hb]
  have un : ∀ s ∈ fin π, ∀ t ∈ fin π, (∀ b ∈ fin π, ipK μ D s b = ipK μ D t b) → s = t := fun s hs t ht e =>
    uniq B pos hs ht fun b hb => by rw [BF s hs b hb, BF t ht b hb, e b hb]
  have tr : ∀ x : GK K n, ∀ φ ∈ V, rt x φ ∈ V → rt x (T φ) ∈ fin π → (∀ b ∈ fin π, rt x⁻¹ b ∈ fin π) →
      T (rt x φ) = rt x (T φ) := fun x φ hφ a1 a2 a3 => un _ (T1 _ a1) _ a2 fun b hb => by
    have e : b = rt x (rt x⁻¹ b) := by rw [rightTranslate_rightTranslate₉, mul_inv_cancel, rightTranslate_one₁₃]
    rw [T2 _ a1 b hb, e, (PV φ hφ _ (a3 b hb)).2.1 x, (PF _ (T1 φ hφ) _ (a3 b hb)).2.1 x, T2 φ hφ _ (a3 b hb)]
  refine ⟨T, fun φ hφ => ⟨atInfinitePlaces_of_atOne fun 𝕜 _ j hj X => ?_, fun k hk => tr _ φ hφ ((hV φ hφ).2.1 k hk)
    ((sF _ (T1 φ hφ)).2.1 k hk) fun b hb => ?_, fun k => tr _ φ hφ ((hV φ hφ).2.2 k)
    ((sF _ (T1 φ hφ)).2.2 k) fun b hb => ?_⟩, fun φ hφ => ⟨mF.1 (T1 φ hφ), fun ψ hψ => T2 φ hφ ψ (mF.2 hψ)⟩⟩
  · have lV : lieDerivativeAlong j X φ ∈ V := hj _ (hV φ hφ).1 X
    have lF : ∀ b ∈ fin π, lieDerivativeAlong j X b ∈ fin π := fun b hb => hj _ (sF b hb).1 X
    refine un _ (T1 _ lV) _ (lF _ (T1 φ hφ)) fun b hb => ?_
    have e1 := hj _ (PV φ hφ b hb).2.2.1 X (h φ hφ).2.1.sm (h _ lV).1 (sc _ (lF b hb))
    have e2 := hj _ (PF _ (T1 φ hφ) b hb).2.2.1 X (sc _ (T1 φ hφ)).sm (cm _ (lF _ (T1 φ hφ))) (sc _ (lF b hb))
    rw [T2 φ hφ _ (lF b hb)] at e2
    rw [T2 _ lV b hb]
    exact add_right_cancel (e1.trans e2.symm)
  · simpa using (sF b hb).2.1 _ (inv_mem hk)
  · simpa using (sF b hb).2.2 k⁻¹
end AutomorphicRepComparison
end
end
