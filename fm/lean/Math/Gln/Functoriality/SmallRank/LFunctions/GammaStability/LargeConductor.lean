import Gln.Functoriality.SmallRank.LFunctions.GammaStability.Integrands
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.RankinSelbergData
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.GammaStabilityLargeConductor
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (good_charTwist)
variable {x : Pt} {n m k : ℕ} {a b : Cl x} {χ μ : Chr x} {S S₀ T T₁ R : Multiset (Cl x)} {ψ : AddChar x.K Circle}
  {g h : ℂ → ℂ} {f f' : ℤ}
def LargeEvenConductorFilter (x : Pt) : Filter (Chr x) := comap (cond x) atTop ⊓ 𝓟 {μ | Continuous μ ∧ Even (cond x μ)}
theorem ev_iff {p : Chr x → Prop} :
    (∀ᶠ μ in LargeEvenConductorFilter x, p μ) ↔ ∃ N, ∀ μ : Chr x, Continuous μ → Even (cond x μ) → N ≤ cond x μ → p μ := by
  rw [LargeEvenConductorFilter, eventually_inf_principal, eventually_comap, eventually_atTop]
  exact exists_congr fun N => ⟨fun h μ a b c => h _ c μ rfl ⟨a, b⟩, fun h _ c μ e d => h μ d.1 d.2 (e ▸ c)⟩
theorem eventually_continuous_char : ∀ᶠ μ : Chr x in LargeEvenConductorFilter x, Continuous μ := ev_iff.2 ⟨0, fun _ a _ _ => a⟩
theorem ev_ge (N) : ∀ᶠ μ in LargeEvenConductorFilter x, N ≤ cond x μ := ev_iff.2 ⟨N, fun _ _ _ a => a⟩
section
variable {ρ : Rp (GLv (Fin n) x.v)}
theorem lvl_mono {k'} (h : Lvl ρ ψ k) (l : k ≤ k') : Lvl ρ ψ k' :=
  let ⟨Λ, y, a, b, c⟩ := h
  ⟨Λ, y, a, b, fun g e => c g fun i j => (e i j).trans (WithZero.exp_le_exp.2 (by omega))⟩
theorem lvl_gen (h : Lvl ρ ψ k) : Generic ρ ψ :=
  let ⟨Λ, y, a, b, _⟩ := h
  ⟨_, ⟨Λ, a, y, rfl⟩, fun e => b (by simpa using congrFun e 1)⟩
theorem eventually_level_of_WS {Λ} (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) : ∀ᶠ k in atTop, Lvl ρ ψ k :=
  let ⟨y, a, b⟩ := LocalCoefficients.Stab.ex_lev S
  ((tendsto_add_atTop_nat 1).eventually b).mono fun k e => ⟨Λ, y, S.w, a ▸ one_ne_zero, fun g c =>
    e g ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos k.succ_pos).2 fun i j => (S3.nq _ _).2 (c i j))⟩
theorem lvl_cc (g : ρ.Good) (h : Lvl ρ ψ k) : cond x (cc (cl ρ)) ≤ k + 1 := ClassFieldsTheory.H.cond_le fun u _ e => by
  obtain ⟨Λ, y, a, b, c⟩ := h
  have := c (GeneralLinearGroup.scalar _ u) fun i j => by
    by_cases z : i = j
    · simpa [z, GeneralLinearGroup.scalar] using e
    · simp [z, GeneralLinearGroup.scalar]
  rw [cc_spec g u] at this
  have := congrArg Λ this
  exact Units.ext (by simpa [b] using this)
end
def HasRankAndLevel (ψ : AddChar x.K Circle) (T : Multiset (Cl x)) (m k : ℕ) : Prop :=
  ∃ ρ : Rp (GLv (Fin m) x.v), ρ.Good ∧ Lvl ρ ψ k ∧ Lvl ρ ψ⁻¹ k ∧ supp (cl ρ) = T ∧ cc (cl ρ) = ccM T
theorem HasRankAndLevel.mono {k'} (h : HasRankAndLevel ψ T m k) (l : k ≤ k') : HasRankAndLevel ψ T m k' :=
  let ⟨ρ, a, b, c, d⟩ := h; ⟨ρ, a, lvl_mono b l, lvl_mono c l, d⟩
theorem HasRankAndLevel.cc (h : HasRankAndLevel ψ T m k) : cond x (ccM T) ≤ k + 1 := let ⟨_, a, b, _, _, e⟩ := h; e ▸ lvl_cc a b
theorem cu1 : Cu (ch (1 : Chr x)) := cuspidal_charClass continuous_const
theorem allCuspidal_singleton (h : Cu a) : AllCuspidal {a} := fun _ m => Multiset.mem_singleton.1 m ▸ h
theorem cuspidal_replicate (h : Cu a) (j) : AllCuspidal (Multiset.replicate j a) := fun _ m => Multiset.eq_of_mem_replicate m ▸ h
theorem rkR (h : dm a = 1) (j) : rk (Multiset.replicate j a) = j := by simp [rk, h]
theorem dm1 : dm (ch (1 : Chr x)) = 1 := dim_charClass continuous_const
variable (G : GoodPsi x ψ)
include G
theorem ex_rep (c : AllCuspidal T) (e : rk T = m) (m0 : 0 < m) : ∃ ρ : Rp (GLv (Fin m) x.v), ρ.Good ∧ Generic ρ ψ ∧
    supp (cl ρ) = T ∧ cc (cl ρ) = ccM T := by
  obtain ⟨a, p, q, rfl⟩ := exists_gen G c (by rintro rfl; simp at e; omega)
  obtain ⟨ρ, g, rfl⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_surj (Fin m) a p (by rw [← rk_supp p, e, Fintype.card_fin])
  exact ⟨ρ, g, (generic_class_iff_generic g).1 q, rfl, (multisetCentralChar_support p).symm⟩
theorem eventually_hasRankAndLevel (c : AllCuspidal T) (e : rk T = m) (m0 : 0 < m) : ∀ᶠ k in atTop, HasRankAndLevel ψ T m k := by
  obtain ⟨ρ, g, w, d⟩ := ex_rep G c e m0
  obtain ⟨Λ, S⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic G.1 G.2 g w
  exact ((eventually_level_of_WS S).and (eventually_level_of_WS S.flip)).mono fun k h => ⟨ρ, g, h.1, h.2, d⟩
theorem hasRankAndLevel_of_monomial_gamma (H : LevelBoundedByConductor) (m0 : 0 < m) : (∀ f, ∀ᶠ k in atTop, ∀ T, AllCuspidal T → rk T = m → Mono x (multisetGammaFactor T {ch 1} ψ) f →
    HasRankAndLevel ψ T m k) ∧ ∃ f₀, ∀ T f, AllCuspidal T → rk T = m → Mono x (multisetGammaFactor T {ch 1} ψ) f → f₀ ≤ f := by
  have key : ∀ T f, AllCuspidal T → rk T = m → Mono x (multisetGammaFactor T {ch 1} ψ) f → ∃ ρ : Rp (GLv (Fin m) x.v), ρ.Good ∧ Generic ρ ψ ∧
      Mono x (rankinSelbergGammaFactor ρ (chr x 1) ψ) f ∧ supp (cl ρ) = T ∧ cc (cl ρ) = ccM T := fun T f c e ⟨d, d0, M⟩ => by
    obtain ⟨ρ, g, w, p, q⟩ := ex_rep G c e m0
    have g1 := good_chr (x := x) (χ := 1) continuous_const
    have := (gamLE x m 1 ρ _ ψ m0 one_pos G g g1 w ((generic_class_iff_generic g1).1 (cu1.gp G))).2.2
    rw [p, show supp (cl (chr x 1)) = {ch 1} from cu1.supp] at this
    exact ⟨ρ, g, w, ⟨d, d0, this.trans M⟩, p, q⟩
  obtain ⟨a, f₀, b⟩ := H x ψ m G m0
  refine ⟨fun f => ?_, f₀, fun T f c e M => let ⟨ρ, g, w, p, _⟩ := key T f c e M; b ρ f g w p⟩
  obtain ⟨k, hk⟩ := a f
  exact (eventually_ge_atTop k).mono fun k' l T c e M => let ⟨ρ, g, w, p, q⟩ := key T f c e M
    HasRankAndLevel.mono ⟨ρ, g, (hk ρ g w p).1, (hk ρ g w p).2, q⟩ l
def TwistedGammaEq (ψ : AddChar x.K Circle) (S S₀ : Multiset (Cl x)) (μ : Chr x) (T : Multiset (Cl x)) : Prop :=
  MeromorphicEq (multisetGammaFactor (S.map (tw μ)) T ψ) (multisetGammaFactor (S₀.map (tw μ)) T ψ)
theorem TwistedGammaEq.cancel (c₀ : AllCuspidal S₀) (c : AllCuspidal T₁) (k : Continuous μ) (h : TwistedGammaEq ψ S S₀ μ (T + T₁)) (h' : TwistedGammaEq ψ S S₀ μ T₁) :
    TwistedGammaEq ψ S S₀ μ T := by
  rw [TwistedGammaEq, multisetGamma_add_right, multisetGamma_add_right] at h
  exact MeromorphicEq.cancel_right (meromorphic_gamM_of_cuspidal G (c₀.tw k) c) ((MeromorphicEq.rfl.mul h'.symm).trans h)
variable (c : AllCuspidal S) (c₀ : AllCuspidal S₀) (e : rk S = rk S₀) (e' : ccM S = ccM S₀)
include c c₀ e e'
theorem padded (m0 : 0 < m) (l : rk S ≤ m + 1) (k : ℕ) : ∀ᶠ μ in LargeEvenConductorFilter x, ∀ T, HasRankAndLevel ψ T m k → TwistedGammaEq ψ S S₀ μ T := by
  have u := cuspidal_replicate (cu1 (x := x)) (m + 1 - rk S)
  obtain ⟨k', ⟨π, p1, p2, -, p3, p4⟩, ⟨π₀, q1, q2, -, q3, q4⟩, kk⟩ := ((eventually_hasRankAndLevel G (c.add u) (m := m + 1)
    (by rw [rk_add, rkR dm1]; omega) m.succ_pos).and ((eventually_hasRankAndLevel G (c₀.add u) (m := m + 1)
    (by rw [rk_add, rkR dm1]; omega) m.succ_pos).and (eventually_ge_atTop k))).exists
  filter_upwards [ev_iff.2 (st3 x ψ m k' G m0), eventually_continuous_char] with μ H cμ T ⟨ρ, r1, r2, r3, r4, r5⟩
  have := H π π₀ ρ ρ _ _ p1 q1 r1 r1 p2 q2 (lvl_mono r3 kk) (lvl_mono r3 kk) (cc_spec p1)
    (by rw [p4, multisetCentralChar_add, e', ← multisetCentralChar_add, ← q4]; exact cc_spec q1) (cc_spec r1) (cc_spec r1)
  have key : ∀ π : Rp (GLv (Fin (m + 1)) x.v), π.Good → Lvl π ψ k' → MeromorphicEq (rankinSelbergGammaFactor (twC π (μ.comp GeneralLinearGroup.det)) ρ ψ)
      (multisetGammaFactor ((supp (cl π)).map (tw μ)) T ψ) := fun π g w => by
    have t := good_charTwist g cμ
    have := (gamLE x _ _ _ ρ ψ m.succ_pos m0 G t r1 ((generic_class_iff_generic t).1 (tw_cl μ π ▸ ((generic_class_iff_generic g).2 (lvl_gen w)).tw cμ))
      (lvl_gen r2)).2.2
    rwa [← tw_cl, supp_tw cμ (by rw [dm_class_eq_card g]; simp), r4] at this
  have z := ((key π p1 p2).symm.trans this).trans (key π₀ q1 q2)
  rw [p3, q3, Multiset.map_add, Multiset.map_add, multisetGamma_add_left, multisetGamma_add_left] at z
  exact MeromorphicEq.cancel_right (meromorphic_gamM_of_cuspidal G (u.tw cμ) (r4 ▸ allCuspidal_support (by rw [dm_class_eq_card r1]; simpa))) z
theorem fixed0 (t : AllCuspidal T) (l : rk S + 1 ≤ rk T) : ∀ᶠ μ in LargeEvenConductorFilter x, TwistedGammaEq ψ S S₀ μ T :=
  let ⟨k, h⟩ := (eventually_hasRankAndLevel G t rfl (by omega)).exists
  (padded G c c₀ e e' (by omega) (by omega) k).mono fun _ a => a T h
theorem fixed (t : AllCuspidal T) : ∀ᶠ μ in LargeEvenConductorFilter x, TwistedGammaEq ψ S S₀ μ T := by
  have u := cuspidal_replicate (cu1 (x := x)) (rk S + 1)
  filter_upwards [fixed0 G c c₀ e e' (t.add u) (by rw [rk_add, rkR dm1]; omega),
    fixed0 G c c₀ e e' u (rkR dm1 _).ge, eventually_continuous_char] with μ p q k
  exact p.cancel G c₀ u k q
end BaseChangeAndInduction.GammaStabilityLargeConductor
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.GammaStabilityLargeConductor
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (good_charTwist)
variable {x : Pt} {n m k : ℕ} {a b : Cl x} {χ μ : Chr x} {S S₀ T T₁ R : Multiset (Cl x)} {ψ : AddChar x.K Circle}
  {g h : ℂ → ℂ} {f f' : ℤ}
theorem q0 : (SymplecticTransfer.qv x.v : ℂ) ≠ 0 := LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0
theorem mono_mul (p : Mono x g f) (q : Mono x h f') : Mono x (fun s => g s * h s) (f + f') :=
  let ⟨c, c0, a⟩ := p; let ⟨d, d0, b⟩ := q
  ⟨c * d, mul_ne_zero c0 d0, (a.mul b).trans (.of_eq fun s => by
    rw [mul_mul_mul_comm, ← Complex.cpow_add _ _ q0]; congr 2; push_cast; ring)⟩
theorem mono_uniq (p : Mono x g f) (q : Mono x g f') : f = f' := by
  obtain ⟨c, c0, a⟩ := p
  obtain ⟨d, d0, b⟩ := q
  have k : ∀ (c : ℂ) (f : ℤ), Continuous fun s : ℂ => c * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * s)) := fun c f =>
    continuous_const.mul (Continuous.const_cpow (by fun_prop) (.inl q0))
  have e := (a.symm.trans b).eq_of_cont (k _ _) (k _ _)
  have e0 := congrFun e 0
  have e1 := congrFun e (-1)
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one, mul_neg, neg_neg, Complex.cpow_intCast] at e0 e1
  rw [e0, mul_right_inj' d0] at e1
  exact zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ x.v) (LocalCoefficients.Loc.q1 x).ne' (by exact_mod_cast e1)
theorem mono_sh (p : Mono x g f) (z : ℂ) : Mono x (fun s => g (s + z)) f :=
  let ⟨c, c0, a⟩ := p
  ⟨c * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * z)), mul_ne_zero c0 fun e => q0 ((Complex.cpow_eq_zero_iff _ _).1 e).1,
    (a.shift z).trans (.of_eq fun s => by rw [mul_assoc, ← Complex.cpow_add _ _ q0]; congr 2; ring)⟩
theorem mono_sc {c d : ℂ} (c0 : c ≠ 0) (d0 : d ≠ 0) (e : MeromorphicEq (fun s => c * g s) fun s => d * h s) (p : Mono x h f) :
    Mono x g f :=
  let ⟨b, b0, a⟩ := p
  ⟨c⁻¹ * d * b, mul_ne_zero (mul_ne_zero (inv_ne_zero c0) d0) b0, (e.and a).mono fun s k => by
    have := k.1; simp only [k.2] at this; field_simp; linear_combination this⟩
theorem mono_rep (p : Mono x (multisetGammaFactor {a} T ψ) f) (j : ℕ) : Mono x (multisetGammaFactor (Multiset.replicate j a) T ψ) (j * f) := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, .of_eq fun s => by simp [multisetGammaFactor]⟩
  | succ j ih => rw [Multiset.replicate_succ, multisetGamma_cons_left, Nat.cast_succ, add_mul, one_mul, add_comm]; exact mono_mul p ih
def IsUnramifiedCharacterClass₂ (a : Cl x) : Prop := ∃ s, tw (nu x s) a = ch 1
def nr (T : Multiset (Cl x)) : Multiset (Cl x) := T.filter (¬ IsUnramifiedCharacterClass₂ ·)
theorem dualClass_trivialChar₂ : mirrorClass (ch (1 : Chr x)) = ch 1 := (classDual_character 1).trans (congrArg ch (MonoidHom.ext fun _ => inv_one))
theorem IsUnramifiedCharacterClass₂.eq (h : IsUnramifiedCharacterClass₂ a) : ∃ z, a = tw (nu x z) (ch 1) := let ⟨s, e⟩ := h; ⟨-s, by rw [← e, nu_neg, tw_inv]⟩
theorem unramified_twist_iff₂ (z) : IsUnramifiedCharacterClass₂ (tw (nu x z) a) ↔ IsUnramifiedCharacterClass₂ a :=
  ⟨fun ⟨s, e⟩ => ⟨s + z, by rwa [nu_add, ← tw_tw]⟩, fun ⟨s, e⟩ => ⟨s - z, by rwa [tw_tw, ← nu_add, sub_add_cancel]⟩⟩
theorem cuspidal_filter (c : AllCuspidal T) (p : Cl x → Prop) [DecidablePred p] : AllCuspidal (T.filter p) := fun a m => c a (Multiset.mem_of_mem_filter m)
theorem cuspidal_normalisation (c : AllCuspidal T) : AllCuspidal (nr T) := cuspidal_filter c _
theorem nr_le : nr T ≤ T := Multiset.filter_le _ T
theorem split (T : Multiset (Cl x)) : T.filter IsUnramifiedCharacterClass₂ + nr T = T := Multiset.filter_add_not IsUnramifiedCharacterClass₂ T
theorem twistDualCount_trivial_eq_zero_of_le_nr (h : R ≤ nr T) (s) : FF R {ch 1} s = 0 := twistDualCount_eq_zero_iff.2 fun a m b m' e =>
  (Multiset.mem_filter.1 (Multiset.mem_of_le h m)).2 ⟨s, by rw [e, Multiset.mem_singleton.1 m', dualClass_trivialChar₂]⟩
theorem rk_le (h : R ≤ T) : rk R ≤ rk T := by
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 h; rw [rk_add]; omega
variable (G : GoodPsi x ψ) (D : DivLoc)
include G D
theorem twistDualCount_eq_of_gamma_order_eq {S' T'} (c : AllCuspidal S) (t : AllCuspidal T) (c' : AllCuspidal S') (t' : AllCuspidal T')
    (e : ∀ s, meromorphicOrderAt (multisetGammaFactor S T ψ) s = meromorphicOrderAt (multisetGammaFactor S' T' ψ) s) : FF S T = FF S' T' :=
  eq_of_sub_shift_eq_of_bounded_support (D x ψ S T G c t).2.1 (D x ψ S' T' G c' t').2.1 fun s => by
    have := e s
    rw [(D x ψ S T G c t).1, (D x ψ S' T' G c' t').1] at this
    exact_mod_cast this
theorem nr_mono {c d : ℂ} (t : AllCuspidal T) (t₁ : AllCuspidal T₁) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (e : MeromorphicEq (fun s => c * multisetGammaFactor T {ch 1} ψ s) fun s => d * multisetGammaFactor T₁ {ch 1} ψ s) (p : Mono x (multisetGammaFactor (nr T₁) {ch 1} ψ) f) :
    Mono x (multisetGammaFactor (nr T) {ch 1} ψ) f := by
  have o := allCuspidal_singleton (cu1 (x := x))
  have F := twistDualCount_eq_of_gamma_order_eq G D t o t₁ o fun s => by
    have := e.order s
    rwa [(isMeromorphicNowhereLocallyZero_const c0).order_mul (meromorphic_gamM_of_cuspidal G t o), (isMeromorphicNowhereLocallyZero_const d0).order_mul (meromorphic_gamM_of_cuspidal G t₁ o), meromorphicOrderAt_const,
      meromorphicOrderAt_const, if_neg c0, if_neg d0, zero_add, zero_add] at this
  have U : T.filter IsUnramifiedCharacterClass₂ = T₁.filter IsUnramifiedCharacterClass₂ := Multiset.ext.2 fun a => by
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with u
    · obtain ⟨s, u⟩ := u
      have k : ∀ T : Multiset (Cl x), FF T {ch 1} s = T.count a := fun T => by
        rw [FF, Multiset.map_singleton, dualClass_trivialChar₂, classScalarProduct_comm, scalarProduct_singleton_left, ← u, Multiset.count_map_eq_count' _ _ (tw_inj _)]
      rw [← k, ← k, F]
    · rfl
  rw [← split T, ← split T₁, multisetGamma_add_left, multisetGamma_add_left, U] at e
  exact mono_sc c0 d0 (MeromorphicEq.cancel_left (meromorphic_gamM_of_cuspidal G (cuspidal_filter t₁ IsUnramifiedCharacterClass₂) o) (e.mono fun s k => by
    linear_combination k)) p
theorem ex_F (g : ℂ → ℂ) : ∃ F, ∀ T, AllCuspidal T → (∃ c z : ℂ, MeromorphicEq (multisetGammaFactor T {ch 1} ψ) fun s => c * g (s + z)) →
    Mono x (multisetGammaFactor (nr T) {ch 1} ψ) F := by
  have o := allCuspidal_singleton (cu1 (x := x))
  by_cases h : ∃ T, AllCuspidal T ∧ ∃ c z : ℂ, MeromorphicEq (multisetGammaFactor T {ch 1} ψ) fun s => c * g (s + z)
  swap
  · exact ⟨0, fun T a b => absurd ⟨T, a, b⟩ h⟩
  obtain ⟨T₀, t₀, c₀, z₀, e₀⟩ := h
  have ne : ∀ {T : Multiset (Cl x)} {c z : ℂ}, AllCuspidal T → (MeromorphicEq (multisetGammaFactor T {ch 1} ψ) fun s => c * g (s + z)) → c ≠ 0 :=
    fun t e c0 => (isMeromorphicNowhereLocallyZero_iff.1 ((meromorphic_gamM_of_cuspidal G t o).congr e) 0).2.exists.elim fun s k => k (by rw [c0, zero_mul])
  obtain ⟨F, hF⟩ := (D x ψ _ _ G (cuspidal_normalisation t₀) o).2.2.1 (twistDualCount_trivial_eq_zero_of_le_nr (T := T₀) le_rfl)
  refine ⟨F, fun T t ⟨c, z, e⟩ => nr_mono G D t (t₀.tw (nu_cont (z - z₀))) (ne t₀ e₀) (ne t e) ?_ ?_⟩
  · rw [multisetGamma_twist_absValuePow G _ t₀ o]
    exact (e.and (e₀.shift (z - z₀))).mono fun s k => by
      have := k.2; simp only [add_assoc, sub_add_cancel] at this; simp only [k.1, this]; ring
  · rw [show nr (T₀.map (tw (nu x (z - z₀)))) = (nr T₀).map (tw (nu x (z - z₀))) from (Multiset.filter_map _ _ _).trans
      (congrArg _ (Multiset.filter_congr fun a _ => not_congr (unramified_twist_iff₂ _))), multisetGamma_twist_absValuePow G _ (cuspidal_normalisation t₀) o]
    exact mono_sh hF _
variable (H : LevelBoundedByConductor) {l : Cl x} {fl : ℤ} (cl' : Cu l) (dl : dm l = 1) (ml : Mono x (multisetGammaFactor {l} {ch 1} ψ) fl)
include H cl' dl ml
theorem part1 (c : AllCuspidal S) (c₀ : AllCuspidal S₀) (e : rk S = rk S₀) (e' : ccM S = ccM S₀) (M : ℕ) (F : ℤ) : ∀ᶠ μ in LargeEvenConductorFilter x, ∀ T, AllCuspidal T →
    rk T ≤ M → Mono x (multisetGammaFactor (nr T) {ch 1} ψ) F → TwistedGammaEq ψ S S₀ μ T := by
  have u := cuspidal_replicate cl' (rk S + 1)
  have o := allCuspidal_singleton (cu1 (x := x))
  have A : ∀ j ∈ Finset.range (M + 1), ∀ᶠ μ in LargeEvenConductorFilter x, ∀ R, AllCuspidal R → rk R = j → Mono x (multisetGammaFactor R {ch 1} ψ) F →
      TwistedGammaEq ψ S S₀ μ (R + Multiset.replicate (rk S + 1) l) := fun j _ => by
    obtain ⟨k, hk⟩ := ((hasRankAndLevel_of_monomial_gamma G H (m := j + (rk S + 1)) (by omega)).1 (F + (rk S + 1 : ℕ) * fl)).exists
    exact (padded G c c₀ e e' (m := j + (rk S + 1)) (by omega) (by omega) k).mono fun μ p R r a b => p _
      (hk _ (r.add u) (by rw [rk_add, rkR dl, a]) (by rw [multisetGamma_add_left]; exact mono_mul b (mono_rep ml _)))
  filter_upwards [(eventually_all_finset _).2 A, fixed G c c₀ e e' u, fixed G c c₀ e e' o, eventually_continuous_char] with μ p q w k T t r m
  have a := (p _ (Finset.mem_range.2 (Nat.lt_succ_of_le ((rk_le nr_le).trans r))) (nr T) (cuspidal_normalisation t) rfl
    m).cancel G c₀ u k q
  have b : ∀ U : Multiset (Cl x), (∀ a ∈ U, IsUnramifiedCharacterClass₂ a) → TwistedGammaEq ψ S S₀ μ U := fun U => by
    induction U using Multiset.induction_on with
    | empty => exact fun _ => .of_eq fun s => by simp [multisetGammaFactor]
    | cons a U ih =>
      intro h
      obtain ⟨z, rfl⟩ := (h a (by simp)).eq
      rw [TwistedGammaEq, multisetGamma_cons_right, multisetGamma_cons_right, ← Multiset.map_singleton, ← multisetGamma_map_twist_comm G (nu_cont z) (c.tw k) o,
        ← multisetGamma_map_twist_comm G (nu_cont z) (c₀.tw k) o, multisetGamma_twist_absValuePow G z (c.tw k) o, multisetGamma_twist_absValuePow G z (c₀.tw k) o]
      exact (MeromorphicEq.shift w z).mul (ih fun b m => h b (by simp [m]))
  rw [TwistedGammaEq, ← split T, multisetGamma_add_right, multisetGamma_add_right]
  exact MeromorphicEq.mul (b _ fun a m => (Multiset.mem_filter.1 m).2) a
theorem cond_bd (M : ℕ) (F : ℤ) : ∃ K, ∀ T (χ : Chr x), AllCuspidal T → rk T ≤ M → Mono x (multisetGammaFactor (nr T) {ch 1} ψ) F → Continuous χ → ch χ ∈ T →
    cond x χ ≤ K := by
  have o := allCuspidal_singleton (cu1 (x := x))
  choose f₀ h₀ using fun j : ℕ => (hasRankAndLevel_of_monomial_gamma G H (m := j + 1) j.succ_pos).2
  obtain ⟨B, hB⟩ := (Finset.range (M + 1)).finite_toSet.image f₀ |>.bddBelow
  obtain ⟨k, hk⟩ := ((eventually_all_finset (Finset.Icc (f₀ 0) (F + fl - B))).2 fun f _ =>
    (hasRankAndLevel_of_monomial_gamma G H (m := 1) one_pos).1 f).exists
  refine ⟨k + 1, fun T χ t r m c a => ?_⟩
  by_cases u : IsUnramifiedCharacterClass₂ (ch χ)
  · obtain ⟨z, e⟩ := u.eq
    rw [twist_charClass] at e
    rw [charClass_injective e, mul_comm (nu x z), E.conductor_mul_normQuasicharacter]
    exact (ClassFieldsTheory.H.cond_le (m := 0) fun _ _ _ => rfl).trans (Nat.zero_le _)
  obtain ⟨R, e⟩ := Multiset.exists_cons_of_mem (show ch χ ∈ nr T from Multiset.mem_filter.2 ⟨a, u⟩)
  have l1 : R ≤ nr T := e ▸ Multiset.le_cons_self _ _
  have cR : AllCuspidal R := fun b m => cuspidal_normalisation t b (Multiset.mem_of_le l1 m)
  obtain ⟨f, p⟩ := (D x ψ _ _ G (allCuspidal_singleton (cuspidal_charClass c)) o).2.2.1 (twistDualCount_trivial_eq_zero_of_le_nr (T := T) (by rw [e]; simp))
  obtain ⟨f', p'⟩ := (D x ψ _ _ G cR o).2.2.1 (twistDualCount_trivial_eq_zero_of_le_nr l1)
  have s : F = f + f' := mono_uniq m (by rw [e, multisetGamma_cons_left]; exact mono_mul p p')
  have b1 := h₀ 0 _ _ (allCuspidal_singleton (cuspidal_charClass c)) (by rw [rk_one, dim_charClass c]) p
  have b2 := h₀ (rk R) (R + {l}) _ (cR.add (allCuspidal_singleton cl')) (by rw [rk_add, rk_one, dl]) (by
    rw [multisetGamma_add_left]; exact mono_mul p' ml)
  have b3 := hB ⟨rk R, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le
    ((rk_le (l1.trans nr_le)).trans r))), rfl⟩
  have := (hk f (Finset.mem_Icc.2 ⟨b1, by omega⟩) _ (allCuspidal_singleton (cuspidal_charClass c)) (by rw [rk_one, dim_charClass c]) p).cc
  rwa [multisetCentralChar_singleton, centralChar_charClass c] at this
end BaseChangeAndInduction.GammaStabilityLargeConductor
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory _root_.BaseChangeAndInduction.GammaStabilityLargeConductor
open LocalHarmonicAnalysis.LinkedSegments (dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
theorem uniformPairGammaStability_of_levelBounded (H : LevelBoundedByConductor) (D : DivLoc) : UniformPairGammaStability := fun x ψ S S₀ M g G c c₀ e e' => by
  have o := allCuspidal_singleton (cu1 (x := x))
  obtain ⟨N, hN⟩ := (D x ψ _ _ G o o).2.2.2
  by_cases h : ∃ l : Chr x, Continuous l ∧ N ≤ cond x l
  swap
  · exact ⟨N, fun μ a _ b => absurd ⟨μ, a, b⟩ h⟩
  obtain ⟨l, l1, l2⟩ := h
  have cl' := cu1.tw l1
  have dl := (rank_class_twist l1 _).trans (dm1 (x := x))
  obtain ⟨fl, ml⟩ := (D x ψ _ _ G (allCuspidal_singleton cl') o).2.2.1 (hN l l1 l2)
  obtain ⟨F, hF⟩ := ex_F G D g
  obtain ⟨K, hK⟩ := cond_bd G D H cl' dl ml M F
  have k := continuous_multisetCentralChar c
  have c' : AllCuspidal ({ch (ccM S)} + Multiset.replicate (rk S) (ch 1)) := (allCuspidal_singleton (cuspidal_charClass k)).add (cuspidal_replicate cu1 _)
  refine ev_iff.1 ?_
  filter_upwards [part1 G D H cl' dl ml c c₀ e e' M F, part1 G D H cl' dl ml (c.add o) c'
    (by rw [rk_add, rk_add, rkR dm1, rk_one, rk_one, dm1, dim_charClass k, add_comm]) (by
      rw [multisetCentralChar_add, multisetCentralChar_add, multisetCentralChar_singleton, multisetCentralChar_singleton, centralChar_charClass k, centralChar_charClass continuous_const, ccM.eq_1 (Multiset.replicate _ _),
        Multiset.map_replicate, centralChar_charClass continuous_const, Multiset.prod_replicate]
      exact congrArg _ (MonoidHom.ext fun _ => by simp)) M F,
    eventually_continuous_char, ev_ge (K + 1), ev_ge (cond x (ccM S) + 1)] with μ p q cμ b1 b2 T t r a
  refine ⟨p T t r (hF T t a), fun s => ?_⟩
  have := congrFun (twistDualCount_eq_of_gamma_order_eq G D ((c.add o).tw cμ) t (c'.tw cμ) t (q T t r (hF T t a)).order) s
  have z : ∀ η : Chr x, Continuous η → cond x η < cond x μ → ∀ b ∈ T, tw (nu x s) (tw μ (ch η)) ≠ mirrorClass b := fun η k l b m e => by
    rw [twist_charClass, twist_charClass] at e
    have := hK T _ t r (hF T t a) ((nu_cont s).mul (cμ.mul k) : Continuous (nu x s * (μ * η))).inv (by
      rw [show ch _ = mirrorClass (mirrorClass b) from (classDual_character _).symm.trans (congrArg mirrorClass e), mirrorClass_mirrorClass]; exact m)
    rw [show cond x _ = cond x (nu x s * (μ * η)) from ClassFieldsTheory.H.cond_inv, mul_comm (nu x s), E.conductor_mul_normQuasicharacter, mul_comm μ,
      ClassFieldsTheory.H.cond_mul cμ k l] at this
    omega
  rw [(twistDualCount_eq_zero_iff (S := Multiset.map _ (_ + Multiset.replicate _ _))).2 (Multiset.forall_mem_map_iff.2 fun a m => by
    rcases Multiset.mem_add.1 m with m | m
    · rw [Multiset.mem_singleton.1 m]; exact z _ k (by omega)
    · rw [Multiset.eq_of_mem_replicate m]
      exact z _ continuous_const ((ClassFieldsTheory.H.cond_le (m := 0) fun _ _ _ => rfl).trans_lt (by omega))),
    Multiset.map_add, twistDualCount_add_left] at this
  omega
end BaseChangeAndInduction
end
end
