import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.LeastEigenvalueStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.SharpBoundTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Least.LeastEigenvalueGoodField
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.MainTheorems₃ GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Least.Artin GeneralLinearForms.Least.Conj GeneralLinearForms.Least.Free

theorem gq [Footing] : GoodField ℚ := Footing.fields.1.2.2.1
theorem lp [Footing] : Main.Laplace := Footing.fields.1.2.1.1
section
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] {d : ℕ} (t : GoodField K)
include t
theorem glob [Footing] : Fields.GlobalAt K := (Footing.fields.1.2.2.2.2 K t).1
theorem loc [Footing] : ∃ R A, GoodFieldModel.LocalAt K R A ∧ Fields.AddedAt K := Footing.fields.2.imp fun _ h => h.imp fun _ h => h.2 K t
variable [AdeleTopologyProperties K] {m : ℕ} {F : CuspEigenformOfRank K m} {𝔠 : Pl K →₀ ℕ} {β : Sys K} {w : Pl K → ℂ}
theorem full_lr [Footing] (h : Full F 𝔠 β w) : β = Local.lr (LanglandsGroupStatements.FunctorialLifts₂.sat F.f) ∧ (∀ v, (EpsilonFactors₂.epsilonExponentAndRootNumber v F.f).1 = 𝔠 v) ∧
    ∀ μ N ε, EpsilonFactors₂.HasFunctionalEquation q β μ N ε → N = ((discr K).natAbs ^ (m + 1) * 𝔠.prod fun v x => Ideal.absNorm v.asIdeal ^ x : ℕ) := by
  obtain ⟨R, A, l, ad⟩ := loc t
  obtain ⟨𝔠', h', x⟩ := MainStatements₂.Level.full l.constants.1 m F
  obtain ⟨rfl, rfl, -⟩ := full_eq h h' (same_refl F)
  obtain ⟨a, ha, -, z⟩ := ad.conductors R l.parameters.1 _ _ (EpsilonFactors₂.Loc.has F.eigen)
  obtain rfl : a = 𝔠 := Finsupp.ext fun v => Int.ofNat_inj.1 (by rw [← ha, ← x]; exact Fin.sum_univ_one _)
  exact ⟨rfl, x, fun μ N ε y => by simpa [RealIsobaricSum.rank] using z μ N ε y⟩

theorem has [Footing] (h : Full F 𝔠 β w) {γ : Sys K} (e : β =ᶠ[cofinite] γ) : Has ⟨1, fun _ => F.f, 0⟩ γ ∧ lr γ = β := by
  have s := ((full_sat h).and e).mono fun v x => x.2 ▸ x.1
  refine ⟨⟨fun _ => rfl, s.mono fun v x => ⟨fun _ => _, fun _ => x, by simp⟩⟩, .trans ?_ (full_lr t h).1.symm⟩
  exact (glob t).systems.congr _ _ (s.mono fun v x => satake_uniqueness K F.f v _ _ x (FunctorialLifts₂.HasSatakeParameterAt.sat ⟨_, x⟩))


theorem isArtin' [Footing] [IsGalois ℚ E] (r : Gal(E/K) →* GL (Fin d) ℂ) (u : Gal(E/K) →* UnitaryMatrixGroup₂ d) (tr : ∀ σ, (u σ).val.trace = (r σ).val.trace)
    {Z : RealIsobaricSum K} (h : Has Z β) (eq : lr β = β) {a : Pl K → ℕ} (ha : ∀ v, EpsilonFactors₂.cond Z v = a v) (fit : ∀ᶠ v in cofinite, Fits u v (β v)) :
    MainStatements₂.Least2.IsArtin (fun σ => (r σ).val) a β := fun Q => by
  have := IsGalois.tower_top_of_isGalois ℚ K E
  obtain ⟨R, A, pa, -⟩ := loc t
  have api := (glob t).systems
  obtain ⟨Y, γ, T, hY, -, s, fa, c, -⟩ := pa.artin.1 E _ u
  obtain ⟨wa, x⟩ := api.sat Y γ hY
  have e : β =ᶠ[cofinite] γ := (hY.2.and fit).mono fun v k => (x v _ ((s v _).2 k.2)).symm.trans (x v _ k.1)
  have hF : Has Z γ := ⟨h.1, (h.2.and e).mono fun v k => k.2 ▸ k.1⟩
  obtain rfl : lr γ = β := (api.congr _ _ e).symm.trans eq
  simp only [tr] at fa c
  have ro := fun g => roots_eq r (one_pos.trans (AsaiFrobeniusLemmas.one_lt _)) (fun z => by
    obtain ⟨_, _, -, -, po⟩ := api.ex γ wa (Q.under (𝓞 K))
    simpa [z] using po 0) (fa Q) (g := g)
  refine ⟨Rat.cast_injective (α := ℝ) ?_, ro⟩
  obtain ⟨W⟩ := MainStatements₂.GoodField₂.s_stage
  obtain ⟨p, e, he⟩ := (W.liftingCondition.named E).1 Q
  obtain ⟨g, hg⟩ := (s_fr K E).ex Q
  obtain ⟨_, k⟩ := ro g hg
  have a := (pa.constants.2.2.2 R pa.parameters.1 _ γ hF p (e.comp (algebraMap K E)) (Q.under (𝓞 K)) fun x => he _).2
  rw [ha, EpsilonFactors₂.artin, c.1 p e 1 1 fun _ => (one_smul _ _).symm, ← k, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    LinearMap.charpoly_natDegree] at a
  change ((exponent r Q : ℚ) : ℝ) = _
  rw [← s_lower K E _ r p e Q _ he (c.1 p e)]
  simp at a ⊢
  linarith

theorem isArtin [Footing] [IsGalois ℚ E] (r : Gal(E/K) →* GL (Fin (m + 1)) ℂ) (u : Gal(E/K) →* UnitaryMatrixGroup₂ (m + 1)) (tr : ∀ σ, (u σ).val.trace = (r σ).val.trace)
    (h : Full F 𝔠 β w) (fit : ∀ᶠ v in cofinite, Fits u v (β v)) : IsArtin r 𝔠 β :=
  isArtin' t r u tr (has t h .rfl).1 (has t h .rfl).2 (fun v => by rw [EpsilonFactors₂.cond, Fin.sum_univ_one, (full_lr t h).2.1]) fit

theorem zero [Footing] (m : ℕ) : ZeroAtLevel K m := by
  obtain ⟨R, A, pa, -⟩ := loc t
  refine ⟨fun F z => ?_, fun E _ _ _ _ r irr => ?_⟩
  · obtain ⟨S, hS⟩ := par F
    obtain ⟨r, fin, irr, po, -⟩ := pa.artin.2.1 F.f S _ hS z
    obtain ⟨M, _, _, u, P, -, hu, fit⟩ := MaassForms₂.factor' r fin 0
    obtain ⟨E, _, _, _, _⟩ := exists_normal M
    let := ((algebraMap M E).comp (algebraMap K M)).toAlgebra
    have : IsScalarTower K M E := .of_algebraMap_eq' rfl
    have := IsGalois.tower_top_of_isGalois ℚ K E
    obtain ⟨𝔠, β, w, h⟩ := Newforms.noPremise K m F
    refine ⟨E, _, ‹_›, ‹_›, ‹_›, Unitary.toUnits.comp (u.comp (AlgEquiv.restrictNormalHom M)), irr_conj P irr fun σ => ?_, 𝔠, β, w, h,
      LeastEigenvalueGoodField.isArtin t _ _ (fun _ => rfl) h (((full_sat h).and fit).mono fun v x => fits_comp (x.2 _ (po v _ x.1)))⟩
    obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective E (AlgEquiv.restrictNormalHom M σ)
    exact ⟨g, Units.ext ((congrArg (fun x => (u x).val) hg).trans (hu σ))⟩
  · have := IsGalois.tower_top_of_isGalois ℚ K E
    obtain ⟨u, P, hu⟩ := exists_unitary r
    obtain ⟨⟨_, f, x⟩, γ, T, ⟨un, hY⟩, rk, s, -, -, L0, -, one⟩ := pa.artin.1 E _ u
    obtain rfl := (one (irr_conj P irr fun g => ⟨g, Units.ext (hu g)⟩)).1 m.succ_pos
    obtain ⟨⟨_, _, φ, cu⟩, n, ei, sa, inf⟩ := s_ExactTransfers_St_rep K (f 0)
    obtain rfl := n.trans ((Fin.sum_univ_one _).symm.trans rk)
    let F : CuspEigenformOfRank K m := ⟨φ, cu, ei⟩
    have sγ : ∀ᶠ v in cofinite, Sat v F.φ (γ v) := hY.mono fun v ⟨b, hb, e⟩ => sa v _ (by simpa [e, show x 0 = 0 from un 0] using hb 0)
    obtain ⟨L, hL, k⟩ := (exact_transfers_aux_one K).2.2.2.1 F.f γ sγ
    obtain rfl := (exact_transfers_aux_one K).1 _ _ _ _ hL L0 .rfl
    obtain ⟨𝔠, β, w, h⟩ := Newforms.noPremise K m F
    refine ⟨F, fun τ => (inf τ).1.elim fun l y => by rwa [k τ l y] at y, 𝔠, β, w, h, LeastEigenvalueGoodField.isArtin t r u (fun σ => hu σ ▸ trace_units_conj _ _) h ?_⟩
    filter_upwards [full_sat h, sγ, hY] with v a b c using satake_uniqueness K F.f v _ _ b a ▸ (s v _).1 c

end

section
variable [AdeleTopologyProperties ℚ] {m : ℕ} {F : CuspEigenformOfRank ℚ m} (X : Setup F)
theorem b_lr [Footing] : X.b = Local.lr (LanglandsGroupStatements.FunctorialLifts₂.sat F.f) := (full_lr gq X.full.choose_spec).1
theorem cond [Footing] {μ N ε} (h : EpsilonFactors₂.HasFunctionalEquation q X.b μ N ε) : N = X.f := by
  simpa [X.f_eq, nm, Rat.numberField_discr] using (full_lr gq X.full.choose_spec).2.2 μ N ε h

open Complex GeneralLinearForms.Link GeneralLinearForms.EpsilonFactors₂ in
theorem shift [Footing] (im : ∀ z ∈ X.l, z.re = 0) (μ N ε) (h : EpsilonFactors₂.HasFunctionalEquation q X.b μ N ε) : μ = (X.L : Multiset CharacterEntry).map fun x => ((x.1 % 2 : ℤ) : ℂ) + x.2 := by
  have an := glob gq
  have b := base_of (Link.G.ur an.ramanujan.1) an.riemann.2.1
  have lc := s_eps ℚ b
  obtain ⟨d, hd, d0⟩ := lc.dif
  obtain ⟨S, hS⟩ := par F
  have im (x) (hx : x ∈ (X.L : Multiset CharacterEntry)) : x.2.re = 0 := im _ (Multiset.mem_map_of_mem _ hx)
  obtain ⟨k, hk⟩ := ratio _ im
  refine shifts (S := S ∪ (eventually_cofinite.1 d0).toFinset) (k := k) b.2.1 lc (fun v hv => hS v fun x => hv (Finset.mem_union_left _ x)) hd
    (fun v hv => by_contra fun x => hv (Finset.mem_union_right _ (by simpa))) X.sd X.isL (fun z hz => ?_) ?_ (b_lr X ▸ h)
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    rw [add_re, im x hx, intCast_re, add_zero]
    exact_mod_cast Int.emod_nonneg _ two_ne_zero
  · rwa [Finset.sum_eq_single X.τ (fun τ _ x => (x (tau_eq _ _)).elim) (by simp)]

theorem whole [Footing] (hm : 0 < m) : ∃ μ ε Λ, EpsilonFactors₂.HasFunctionalEquation q X.b μ X.f ε ∧ ClassicalNewforms.Complete X.β μ X.f ε Λ ∧
    (∀ s, Λ s = 0 → s.re = 1 / 2) ∧ ∀ τ l, HasInfinitesimalCharacter τ F.φ l → Link.Artin.Match l μ := by
  obtain ⟨S, hS⟩ := par F
  obtain ⟨L, T, -, hL, ⟨b, μ, N, ε, Λ, h1, h2, h3, h4, h5, h6, h7, h8⟩, -, hT, -⟩ := (glob gq).riemann.2.2.1 F.f S _ hS
  obtain rfl : T = 0 := hT.resolve_right fun ⟨_, _, x, _⟩ => hm.ne' (Nat.succ_injective x)
  rw [← b_lr X] at b h8
  have r := full_roots X.full.choose_spec
  have e : EpsilonFactors₂.HasFunctionalEquation q X.b μ N ε := ⟨⟨m + 1, fun v => ⟨(r v).2.1, fun z hz => ⟨fun x => (r v).1 (x ▸ hz), b v z hz⟩⟩⟩, h2, h3, h4, 0, Λ, h5, h6, fun s hs => h8 s (by linarith)⟩
  obtain rfl := cond X e
  refine ⟨μ, ε, Λ, e, ⟨h5, h6, fun s hs => (euler_iff X.beta_eq_at_placeOfPrime ..).2 (h8 s (by linarith))⟩, h7, fun τ l h => ?_⟩
  rwa [Finset.sum_eq_single τ (fun τ _ x => (x (tau_eq _ _)).elim) (by simp), ← (hL τ).2 l h] at h1

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {r : Gal(E/ℚ) →* GL (Fin (m + 1)) ℂ} in
theorem trace_conj [Footing] (l0 : X.l = Multiset.replicate (m + 1) 0) (a : IsArtin r X.𝔠 X.b) :
    ClassicalNewforms.AtInfinity r (X.L.map fun x => (-1 : ℂ) ^ x.1).sum := fun τ σ hσ => by
  obtain ⟨R, A, pa, -⟩ := loc gq
  obtain ⟨u, P, hu⟩ := Artin.exists_unitary r
  obtain ⟨Y, γ, T, hY, -, s, -, c, -, ⟨b, -⟩, -⟩ := pa.artin.1 E _ u
  obtain ⟨wa, x⟩ := (glob gq).systems.sat Y γ hY
  obtain ⟨-, e⟩ := LeastEigenvalueGoodField.has gq X.full.choose_spec (γ := γ) ((hY.2.and (roots_ae a)).mono fun v k => (x v _ ((s v _).2 fun Q hQ g =>
    ⟨fun y => by rw [(k.2 Q hQ g).1 y, map_one], fun y => by
      rw [hu, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left, (k.2 Q hQ g).2 y]⟩)).symm.trans (x v _ k.1))
  obtain ⟨μ, sh, h2, T, N, ε, Λ, h3, h4, h5, h6, -, h8⟩ := pa.parameters.2.2.2.gamma γ wa
  rw [e] at b h8
  have ro := full_roots X.full.choose_spec
  have z : ∀ z ∈ X.l, z = 0 := fun z hz => Multiset.eq_of_mem_replicate (l0 ▸ hz)
  rw [shift X (fun y hy => by simp [z y hy]) μ N ε
    ⟨⟨m + 1, fun v => ⟨(ro v).2.1, fun z hz => ⟨fun x => (ro v).1 (x ▸ hz), b v z hz⟩⟩⟩, h2, h3, h4, T, Λ, h5, h6, fun s hs => h8 s (by linarith)⟩,
    Multiset.map_congr rfl fun y hy => by rw [z _ (Multiset.mem_map_of_mem _ hy), add_zero],
    Finset.sum_eq_single (τ.comp (algebraMap ℚ E)) (fun _ _ x => (x (tau_eq _ _)).elim) (by simp)] at sh
  let j : RealWeilGroup := ⟨⟨⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, by ext <;> simp, by ext <;> simp⟩, .inr ⟨rfl, rfl⟩⟩
  have o : Outer j := (Weil.outer_iff _).2 ⟨rfl, rfl⟩
  have : A _ γ j = (u σ).val.trace := c.2 τ j σ fun y => by rw [ac, ite_eq_left o, hσ]
  rw [sh.unique (hasShifts _), hu, Units.val_mul, Units.val_mul, trace_units_conj] at this
  simpa only [ite_eq_left o] using this.symm
end

theorem lap [Footing] (m N : ℕ) (φ : GL (Fin (m + 1)) ℝ → ℂ) : LapFn N (bottom m) φ ↔ MaassFn N (Multiset.replicate (m + 1) 0) φ :=
  ⟨least lp, fun ⟨a, b, c, d⟩ => ⟨a, b, c, by simpa [laplaceEigenvalue, bottom] using s_LaplaceEigenvalues_St_omI _ φ _ d⟩⟩

theorem bottomAt [Footing] (m : ℕ) (hm : 0 < m) : BottomAtLevel m := by
  have h6 := newform
  have h11 := systems
  have := s_Ra_adelesLocallyCompact ℚ
  have Z := zero gq m
  refine ⟨fun N χ => Set.ext fun φ => or_congr_right ?_, fun x => ⟨fun h => ?_, fun ⟨E, _, _, _, r, irr, a, c⟩ => ?_⟩, fun E _ _ _ r e irr c => ?_⟩
  · rw [lap, IsMaassCuspFormGammaZero, and_iff_right hm]
  · obtain ⟨F, X, ⟨-, l0, -, f, β, p⟩, i⟩ := (h11.2 m hm _ x).1 h
    obtain ⟨E, _, _, al, _, r, irr, _, _, _, fu, a⟩ := Z.toArtin F i
    obtain rfl : al = DivisionRing.toRatAlgebra := Subsingleton.elim ..
    have c := LeastEigenvalueGoodField.trace_conj X l0 (classical X fu a).1
    rw [(sum_iff x.le _).2 (X.parity.1 p), X.length] at c
    exact ⟨E, _, ‹_›, ‹_›, r, irr, f ▸ β ▸ (classical X fu a).2, c⟩
  all_goals
    obtain ⟨F, i, _, _, _, fu, a'⟩ := Z.ofArtin E r irr
    obtain ⟨X⟩ := setup F
    obtain ⟨a₁, a₂⟩ := classical X fu a'
  · have l0 := (X.inf_eq (same_refl F) (i X.τ)).symm
    have p := X.parity.2 ((sum_iff x.le _).1 (X.length ▸ atInfinity_eq (LeastEigenvalueGoodField.trace_conj X l0 a₁) c))
    have e (p : ℕ) (hp : p.Prime) := isArtin_eq a₂ a ⟨p, hp⟩
    refine (h11.2 m hm _ x).2 F X ⟨((h6.2 m F X hm).2 _ p).1 fun z hz => by simp [Multiset.eq_of_mem_replicate (l0 ▸ hz)], l0, by simp,
      Nat.eq_of_factorization_eq X.names.1.ne' x.pos.ne' fun p => ?_, funext fun p => ?_, p⟩ <;> by_cases hp : p.Prime
    exacts [Nat.cast_injective (e p hp).1, by simp [Nat.factorization_eq_zero_of_not_prime _ hp], (e p hp).2, by rw [X.names.2.1 p hp, x.off p hp]]
  · exact ⟨⟨X.f, e % 2, X.β, X.names.1, by omega, X.names.2.1⟩, a₂, by rwa [← neg_one_pow_eq_pow_mod_two, Nat.cast_succ]⟩

theorem strict [Footing] : Strict := fun m hm N sq c φ hφ φ0 => by
  obtain ⟨y, rfl, le⟩ := (lp ..).2 c (hφ.resolve_left φ0).1
  refine ⟨y, rfl, lt_of_le_of_ne (by simpa [bottom] using le) ?_⟩
  rintro rfl
  have B := bottomAt m hm
  obtain ⟨U, S, hU, -, hS, e, -⟩ := systems.1 m hm N sq.ne_zero 1 (.replicate (m + 1) 0)
  obtain ⟨x, hx⟩ : S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun z => φ0 (by rw [B.space, ← hU, e, z] at hφ; simpa using hφ)
  obtain ⟨sy, dv, dt⟩ := (hS x).1 hx
  obtain ⟨E, _, _, _, r, irr, a, -⟩ := (B.system x).1 sy
  rw [← Conj.isArtin_iff (𝔠 := idealOfNat x.f) (b := fun v => x.β (pl.symm v)) fun p => by simp [idl_pl_eq_factorization]] at a
  have d1 : (GeneralLinearGroup.det.comp r).ker = ⊤ := eq_top _ (by
    filter_upwards [Conj.roots_ae a, ae_iff.1 dt, ae_iff.1 ((eventually_gt_atTop N).mono fun p l hp => hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt sq.ne_zero.pos l))] with v h1 h2 h3
    obtain ⟨Q, rfl⟩ := (s_fr ℚ E).onto v
    obtain ⟨g, hg⟩ := (s_fr ℚ E).ex Q
    refine ⟨g, Units.ext (?_ : (r g).val.det = 1), Q.asIdeal, Q.isPrime, ⟨rfl⟩, hg⟩
    rw [det_eq_prod_roots_charpoly, (h1 Q rfl g).2 hg, h2, MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).2 h3)])
  have one (σ) : r σ = 1 := mem_of_inertia r.ker (fun Q g hg => Units.ext (eq_one (Nat.card_pos (α := Gal(E/ℚ))).ne'
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]) (congrArg Units.val (d1.ge (Subgroup.mem_top g))) (by
      have := le_exponent r Q
      obtain ⟨p, e⟩ := pl.surjective (Q.under (𝓞 ℚ))
      rw [(a Q).1, ← e, idl_pl_eq_factorization, sub_le_iff_le_add'] at this
      exact (show _ ≤ _ + _ by exact_mod_cast this).trans (add_le_add (Submodule.finrank_mono (iInf₂_le g hg)) ((sq.squarefree_of_dvd dv).natFactorization_le_one p))))) σ
  rcases irr (ℂ ∙ Pi.single 0 1) (fun g x m => by simpa [one] using m) with b | b
  · simp at b
  · obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 (b ▸ Submodule.mem_top (x := 1))
    simpa [hm.ne'] using congrFun e (Fin.last m)

theorem ofShifts [Footing] : OfShifts := fun m hm F l N ε e he im z h => by
  have := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨X⟩ := setup F
  obtain ⟨⟨n, _, φ, cu⟩, rfl : n = m + 1, eg, sat, inf⟩ := s_ExactTransfers_St_rep ℚ F.f
  have s : Same F.f (CuspEigenformOfRank.f ⟨φ, cu, eg⟩) := F.eigen.mono fun v ⟨a, x⟩ => ⟨a, x, sat v a x⟩
  obtain ⟨l', i⟩ := (inf X.τ).1
  obtain ⟨μ, ε', -, y, -, -, mt⟩ := LeastEigenvalueGoodField.whole (X.move s) hm
  obtain ⟨R, _, hR, -⟩ := loc gq
  obtain ⟨_, -, -, _, _, u, -⟩ := hR.conductor R hR.parameters.1 _ _ (EpsilonFactors₂.EpsQ.has F.eigen)
  rw [← b_lr X] at u h ⊢
  obtain rfl := ((u ..).1 y).1.trans ((u ..).1 h).1.symm
  obtain rfl : l = X.l := Eq.trans (LanglandsGroupStatements.sh_unique <| Eq.trans (by
    have c (z) (hz : z ∈ l) : (starRingEnd ℂ) z = -z := Complex.ext (by simp [im z hz]) (by simp)
    rw [Multiset.map_map, Multiset.map_map]
    interval_cases e
    · rw [add_comm]; congr 1 <;> exact Multiset.map_congr rfl fun z hz => by simp [c z hz, sub_eq_add_neg]
    · congr 1 <;> exact Multiset.map_congr rfl fun z hz => by simp [c z hz]; ring) (mt _ _ i).symm) (X.inf_eq s i)
  have p : Parity (m + 1) X.L e := X.parity.2 fun x hx => by
    obtain ⟨y, hy, c⟩ := Multiset.mem_map.1 (shift X im _ _ _ h ▸ Multiset.mem_map_of_mem (fun x : ℤ × ℂ => ((x.1 % 2 : ℤ) : ℂ) + x.2) hx)
    have := congrArg Complex.re c
    rw [Complex.add_re, Complex.add_re, im y hy, im _ (Multiset.mem_map_of_mem _ hx), Complex.intCast_re, Complex.natCast_re] at this
    exact_mod_cast (add_right_cancel this).symm
  exact ⟨⟨X.f, e, X.β, X.names.1, he, X.names.2.1⟩, (systems.2 m hm _ _).2 F X ⟨((newform.2 m F X hm).2 e p).1 im, rfl, z, rfl, rfl, p⟩, (cond X h).symm, rfl, fun p v x => (X.names.2.2 p v x).2⟩

open GeneralLinearForms.Examples₂ in
theorem attained [Footing] : Examples₂.Attained := fun m hm => by
  have l6 := newform
  have l8 := s_sa
  have l9 := characterParityCorrespondence_of newform
  have l11 := systems
  have := s_Ra_adelesLocallyCompact ℚ
  have B := bottomAt m hm
  obtain ⟨E, _, _, _, r, ir, re⟩ := s_field (m + 1) m.succ_pos
  obtain ⟨x, hx⟩ := B.data E r 0 ir fun τ c hc => by
    have : c = 1 := AlgEquiv.ext fun y => τ.injective ((hc y).trans (DFunLike.congr_fun (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ)) y))
    simp [this]
  have S := (B.system x).2 ⟨E, _, _, ‹_›, r, ir, hx⟩
  obtain ⟨F, X, ⟨sp, l, s0, f, β, pa⟩, -⟩ := (l11.2 m hm _ x).1 S
  obtain ⟨χ, d⟩ := S.char
  have n0 := x.pos.ne'
  have dv : X.f ∣ x.f := f ▸ dvd_rfl
  obtain ⟨Φ, hΦ, ne⟩ : ∃ Φ ∈ X.V x.f, Φ ≠ 0 := by
    by_contra! h
    have := (((l6.2 m F X hm).2 _ pa).2 sp _ n0).1 dv
    rw [f, Nat.div_self x.pos, (classical_hecke_aux_three.2.2.2 _).1, Set.finrank, Submodule.span_eq_bot.2 h, finrank_bot] at this
    exact zero_ne_one this
  obtain ⟨M, -, hM⟩ := (s_TwistsAndSmoothing_St_lvN ℚ _ n0).1
  obtain ⟨a, pc, -⟩ := (l9.2 m F X hm sp (l ▸ s0) _ n0 dv).2.2 Φ hΦ
  replace a := l ▸ a M hM
  replace pc := (pc ne χ).2 (β ▸ d)
  have lc : ClassicalHecke.IsLevelFunctionWithCharacter χ M Φ := ⟨n0, hM, a.cu.1, a.lev, pc⟩
  have ma := ((l9.1 m hm _ n0 χ M _ X.er _ hM (Multiset.card_replicate ..)).1.mapsTo ⟨a, pc⟩).resolve_left fun z => ne ((l8 m hm _ χ M _ X.er Φ lc).2 a.cont z)
  refine ⟨_, χ, _, ma, ⟨m.succ_pos, n0, ma.2.1.2.2.1, ?_⟩, fun p hp nd => ?_⟩
  · simpa [laplaceEigenvalue] using s_LaplaceEigenvalues_St_omI _ _ _ ma.2.1.2.2.2
  · obtain ⟨v, hv⟩ := s_ClassicalHecke_St_q3a.1 p hp
    obtain ⟨w, fu⟩ := X.full
    obtain ⟨c0, b⟩ := X.names.2.2 p v hv
    have z : X.𝔠 v = 0 := by rw [← c0, f, Nat.factorization_eq_zero_of_not_dvd nd]
    have fx := hΦ.2.2 p v hv
    rw [← f, c0] at fx
    have sat : Sat v Φ (X.b v) := ((fu.place v).hecke Φ (hΦ.1.resolve_left ne) fx).1 z
    exact ⟨_, fun j => ⟨pow_ne_zero _ hp.ne_zero, Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 nd), hecke_eigen_sy χ (pow_ne_zero _ hp.ne_zero)
      (hecke_prime_power_satake_action m _ χ _ X.er M Φ p j v _ lc hp hv nd sat (by rw [← b, β]; exact (S.roots p hp).1))⟩⟩

end GeneralLinearForms.Least.LeastEigenvalueGoodField
