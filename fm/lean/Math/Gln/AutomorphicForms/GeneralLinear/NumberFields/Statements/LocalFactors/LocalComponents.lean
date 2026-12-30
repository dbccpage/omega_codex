import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.SolubleTowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Kronecker Topology
open QuaternionForms (WeilGroup)

noncomputable section
namespace GeneralLinearForms.Pairs.LocalComponents₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top Models Injective Local.Uniq
open Locality (bar bar_eigen kronParam kron_trace roots_le eq_of_means)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GoodFieldModel (IsRecAt GoodField)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

theorem pair' (ur : Main.Unramified K) {R : Family} (i : IsRecAt K R) (l : LiftsRec K R) {s : ℕ} (f : Fin s → Form K) (hf : ∀ a, Eigen (f a)) (a b : Fin s) {p : Nat.Primes} {t : K →+* PadicAlgCl p}
    (pl : PlaceOf t v) : ∃ F, HasArtinLFactor t v F (lr (product (f a) (bar (f b))) v) ∧ ∀ g ∈ CompletionLanglandsSubgroup t, F g = R t (FunctorialLifts₂.sat (f a)) g * conj (R t (FunctorialLifts₂.sat (f b)) g) := by
  obtain ⟨Y, γ, hY, lf, H⟩ := l s f hf _ (kronParam (fun a => (f a).n) a b)
  obtain ⟨l, H⟩ := H p t
  have has : Has Y (product (f a) (bar (f b))) := ⟨hY.1, (eventually_all.2 hf).mono fun u m => by
    have S := fun c => FunctorialLifts₂.HasSatakeParameterAt.sat (m c)
    choose U hU using fun c => uni_ex _ (S c).1 (ur _ u _ (S c))
    have S' := Proofs₂.ConjugateCuspForms.sat_conj u _ _ (S b)
    rw [product, satake_uniqueness K (bar (f b)) u _ _ (FunctorialLifts₂.HasSatakeParameterAt.sat ⟨_, S'⟩) S', Twisted.AsaiLift.roots_eq (kronParam (fun a => (f a).n) a b U) (b := ten _ _) (fun z => ?_) fun j _ => ?_]
    · exact lf u U fun c => (hU c).symm ▸ S c
    · obtain ⟨x, hx, y, hy, e⟩ := Proofs₂.PairGroupingShift.mem_multisetTensor_iff.1 z
      simpa [ur _ u _ (S a) x hx, ur (bar (f b)) u _ S' y hy] using congrArg norm e
    · rw [← map_pow, ten, FunctorialLifts₂.powerSum_tensor₅, FunctorialLifts₂.ps_conj, ← hU, ← hU, FunctorialLifts₂.ps, FunctorialLifts₂.ps, uni_pow, uni_pow]
      exact kron_trace _ _⟩
  refine ⟨R t γ, ?_, fun g hg => ?_⟩
  · rw [(free K).2.sum _ _ v has, ← (free K).2.sum _ _ v hY]
    exact i.factor p t v γ ((s_lr K ur).sat Y γ hY).1 pl
  · exact (H ⟨g, hg⟩).2.trans ((kron_trace _ _).trans (congrArg₂ (· * conj ·) ((H ⟨g, hg⟩).1 a) ((H ⟨g, hg⟩).1 b)).symm)
theorem pair (ur : Main.Unramified K) {R : Family} (i : IsRecAt K R) (l : LiftsRec K R) {f f' : Form K} (hf : Eigen f) (hf' : Eigen f') {p : Nat.Primes} {t : K →+* PadicAlgCl p}
    (pl : PlaceOf t v) : ∃ F, HasArtinLFactor t v F (lr (product f (bar f')) v) ∧ ∀ g ∈ CompletionLanglandsSubgroup t, F g = R t (FunctorialLifts₂.sat f) g * conj (R t (FunctorialLifts₂.sat f') g) :=
  pair' ur i l ![f, f'] (Fin.forall_fin_two.2 ⟨hf, hf'⟩) 0 1 pl

variable [AdeleTopologyProperties K] (P : Premises K) {R : Family} (i : IsRecAt K R) (l : LiftsRec K R)
include P i l
theorem locality : Locality K R := fun n hn φ φ' hφ hφ' v V _ _ π j j' c c' p t pl g hg => by
  have dg := s_degrees K
  have ur := P.2.2.2.1.1.1
  have e := (s_model K _ v _ _ _ c).1
  have e' := (s_model K _ v _ _ _ c').1
  obtain ⟨dv, g₀, h₀, d₀⟩ := dg p t v pl
  obtain ⟨L, hL⟩ := exists_standard' K
  refine congrFun (s_pos p (CompletionLanglandsSubgroup t) _ _ _ _ (i.char p t _ _ (EpsilonFactors₂.Loc.has e)) (i.char p t _ _ (EpsilonFactors₂.Loc.has e')) ⟨g₀, h₀, d₀ ▸ Nat.cast_pos.2 (degree_pos v)⟩ fun ⟨g, hg⟩ k => ?_) ⟨g, hg⟩
  have ι : Continuous fun τ : WeilGroup.inertia p => ((τ.1, 1) : LG p) := continuous_subtype_val.prodMk continuous_const
  have cont : ∀ {f : Form K}, Eigen f → ContinuousOn (fun τ : WeilGroup.inertia p => R t (FunctorialLifts₂.sat f) (g * (τ.1, 1))) {τ | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} := fun {f} e => by
    obtain ⟨ρ, c, -, h'⟩ := i.char p t _ _ (EpsilonFactors₂.Loc.has e)
    have : ContinuousOn (R t (FunctorialLifts₂.sat f)) (CompletionLanglandsSubgroup t) := continuousOn_iff_continuous_domRestrict.2 (c.matrix_trace.congr h')
    exact this.comp (continuous_const.mul ι).continuousOn fun τ h => mul_mem hg h
  obtain ⟨r, hr⟩ := dv g hg
  lift r to ℕ+ using (mul_pos_iff_of_pos_left (Nat.cast_pos.2 (degree_pos v))).1 (hr ▸ k)
  have hS : IsClopen {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} := IsClopen.preimage ⟨(CompletionLanglandsSubgroup t).isClosed_of_isOpen (isOpen_embeddingStabilizer t), isOpen_embeddingStabilizer t⟩ ι
  have avg : ∀ {f f' : Form K}, Eigen f → Eigen f' → ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, R t (FunctorialLifts₂.sat f) (g * (τ.1, 1)) * conj (R t (FunctorialLifts₂.sat f') (g * (τ.1, 1))) ∂Measure.haar =
      ((lr (product f (bar f')) v).map (sp (q v) r g.2)).sum := fun a b => by
    obtain ⟨F, h1, h2⟩ := pair ur i l a b pl
    exact (setAverage_congr_fun hS.2.measurableSet (.of_forall fun τ h => h2 _ (mul_mem hg h))).symm.trans (h1.2 g hg r hr)
  have same : ∀ f' : Form K, f'.n ≤ n → Eigen f' → lr (product ⟨n, hn, φ, hφ⟩ f') v = lr (product ⟨n, hn, φ', hφ'⟩ f') v := fun f' le a => by
    obtain ⟨ξ, hξ⟩ := (free K).1.ne f' a
    obtain ⟨V', -, π', d⟩ := (free K).1.ex f' v ξ hξ
    obtain ⟨_, h1⟩ := Locality.factors (Pairs.factors K P) (L v) (hL v) le c d
    obtain ⟨_, h2⟩ := Locality.factors (Pairs.factors K P) (L v) (hL v) le c' d
    exact le_antisymm (roots_le h1 h2 (Twisted.AsaiLift.lr_ne _ _)) (roots_le h2 h1 (Twisted.AsaiLift.lr_ne _ _))
  simpa [← Prod.one_eq_mk] using eq_of_means _ hS (cont e) (cont e') (by rw [avg e e, avg e' e, same _ le_rfl (bar_eigen e)]) (by rw [avg e e', avg e' e', same _ le_rfl (bar_eigen e')])
    (x := 1) (CompletionLanglandsSubgroup t).one_mem

theorem injectivity : Injectivity K R := fun n hn φ φ' hφ hφ' v V V' _ _ _ _ π π' j j' p t c c' pl hR => by
  beta_reduce at hR
  have dg := s_degrees K
  have h23 := s_invariant K
  have h24 := s_rootsUnique K
  have ur := P.2.2.2.1.1.1
  have e := (s_model K _ v _ _ _ c).1
  have e' := (s_model K _ v _ _ _ c').1
  obtain ⟨L, hL⟩ := exists_standard' K
  obtain ⟨_, H⟩ := Locality.factors (Pairs.factors K P) (L v) (hL v) (by exact le_refl n) c (component c' e')
  obtain ⟨_, H1⟩ := Locality.factors (Pairs.factors K P) (L v) (hL v) (by exact le_refl n) c (component c e)
  obtain ⟨_, H2⟩ := Locality.factors (Pairs.factors K P) (L v) (hL v) (by exact le_refl n) c' (component c' e')
  obtain ⟨F, f, g⟩ := pair ur i l e e' pl
  obtain ⟨F1, f1, g1⟩ := pair ur i l e e pl
  obtain ⟨F2, f2, g2⟩ := pair ur i l e' e' pl
  rw [h24 dg p t v _ _ _ _ pl (fun x hx => by rw [g x hx, g1 x hx, ← hR x hx]) f1 f] at H1
  rw [h24 dg p t v _ _ _ _ pl (fun x hx => by rw [g x hx, g2 x hx, ← hR x hx]) f2 f] at H2
  generalize lr _ v = β at H H1 H2
  generalize L v = L at H H1 H2
  obtain ⟨F, ⟨⟨_, W', Φ⟩, ⟨⟨Λ, x₀, hΛ, rfl⟩, hW, T⟩, r⟩, F0⟩ : ∃ F ∈ {F | ∃ d ∈ rankinSelbergData (whittakerModel π L.ψ) (whittakerModel (conjRep π') L.ψ⁻¹), IsRatio L.μ L.ϖ n β (d.left le_rfl) F}, F 0 ≠ 0 := by
    by_contra! h
    exact one_ne_zero (α := ℂ) (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ℂ => ℂ) 0)) |>.2 h (H.left.ge Locality.one_mem) :)
  obtain ⟨_, ⟨Λ', y₀, hΛ', rfl⟩, rfl⟩ := (mem_conj L).1 hW
  have w := whittaker c hΛ
  have w' := whittaker c' hΛ'
  have ex x y := lims H hΛ hΛ' (w x).1 (w' y).1
  have T1 : Test (ballTruncatedRowCharacter L.ψ 1 (0 : Fin n → kv v) 0) := isLocallyConstant_hasCompactSupport_wave L _ _ _
  choose b hb using fun x y => ex x y _ T1
  have val x y Φ (T : Test Φ) a (h : Lim L β (prod (WeightedShifting.coef π Λ x) (WeightedShifting.coef π' Λ' y) Φ) a) : a = Φ 0 * b x y := by
    obtain ⟨d, hd⟩ := ex x y _ (T1.add T (-Φ 0))
    have := (hb x y).add h hd (-Φ 0) fun g => by simp only [prod]; ring
    rw [vanish h23 (w x).2 (w' y).2 (lims H1 hΛ hΛ (w x).1 (w x).1) (lims H2 hΛ' hΛ' (w' y).1 (w' y).1) (T1.add T _) (by simp [ballTruncatedRowCharacter]) hd] at this
    linear_combination -this
  have lin a x x' y : b (a • x + x') y = a * b x y + b x' y := (hb x y).add (hb x' y) (hb _ y) a fun g => by simp [prod, WeightedShifting.coef]; ring
  have b0 y : b 0 y = 0 := by simpa using lin 1 0 0 y
  refine equiv c c'.irr (s_model K _ v _ _ _ c').2.adm (fun y => ⟨⟨(b · y), fun x x' => by simpa using lin 1 x x' y⟩, fun a x => by simpa [b0] using lin a x 0 y⟩)
    (fun a y y' x => (hb x y).add (hb x y') (hb x _) _ fun g => by simp [prod, WeightedShifting.coef]; ring) (fun h y x => ?_) (y₀ := y₀) (x₀ := x₀) ?_
  · obtain ⟨d, hd⟩ := ex (π h x) (π' h y) _ (T1.move h)
    exact Eq.trans (by simpa [ballTruncatedRowCharacter] using (val _ _ _ (T1.move h) d hd).symm) ((hb x y).move h23 hd h fun g => by simp [prod, WeightedShifting.coef, lastRow_mul₂])
  · exact right_ne_zero_of_mul (val x₀ y₀ Φ T _ (of_ratio (smoothUnipotentInvariant_prod (w _).1 (w' _).1 T) (by rw [← left_eq]; exact r)) ▸ F0)

omit P i l in
theorem premises [Footing] (g : GoodField K) : Premises K := by
  obtain ⟨⟨-, -, -, -, h⟩, -⟩ := Footing.fields
  obtain ⟨G, M⟩ := h K g
  have b := EpsilonFactors₂.base_of (Link.G.ur G.ramanujan.1) G.riemann.2.1
  have e := EpsilonFactors₂.s_eps K b
  exact ⟨G.products.1, Link.G.t1 G.ramanujan.1, G.ramanujan.1, ⟨b, e, (EpsilonFactors₂.iwahoriConstants_holds K b e).2⟩, M.product.2.2, GodementJacquetLocalFactors.epsilon K e⟩

end GeneralLinearForms.Pairs.LocalComponents₂
