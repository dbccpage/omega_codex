import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.BoundedHolomorphicRing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.LocalRelations
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SpreadingIdentities
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.IntegralForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.AuxiliaryPrimes
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ : Z.Twist K} {σ : Type} [Fintype σ] {γ : Z.Coords K σ} {U : Set (Place p)} {fr : Frame t K} {i : Fin fr.n}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]
open Iwasawa Loc IsLocalRing System

theorem coords_refl [DecidableEq σ] (A : Type) [CommRing A] [PComplete p A] (i : σ) :
    coords (p := p) (ι := σ) A (.refl _) (of A (.ofAdd (Pi.single i 1))) = 1 + .X i := by
  refine .trans (congrArg _ (congrArg _ ?_)) (coords_of_basis (p := p) (ι := σ) (A := A) (.refl _) i)
  rfl

theorem exists_series (hT : IsLevel K T) (pt : IsPt T χ) (u : Z.UnrOut T γ) (x : Iwasawa W (Cl K.toSubgroup T)) : ∃ a : _ → Iwasawa W (Cl K.toSubgroup T),
    ∀ ξ : P.Chars p σ, ∑' m, ev T W χ (a m) * P.Disc.mon (𝕌 p) ξ m = ev T W (χ * ξ.comp γ) x := by
  classical
  have := zpFinite hT
  obtain ⟨q, hq⟩ := exists_coords u
  obtain ⟨ν, hν⟩ := PointsOnArcs.descend pt
  obtain ⟨E, E1, E2⟩ : ∃ E : Iwasawa W (Cl K.toSubgroup T × Multiplicative (σ → ℤ_[p])) ≃+* MvPowerSeries σ (Iwasawa W (Cl K.toSubgroup T)),
      (∀ c, E (push W (.inl _ _) c) = algebraMap _ _ c) ∧ ∀ i, E (of W (1, .ofAdd (Pi.single i 1))) = 1 + .X i :=
    ⟨(prodEquiv W _ _).toRingEquiv.trans (coords (p := p) (ι := σ) (Iwasawa W (Cl K.toSubgroup T)) (.refl _)).toRingEquiv,
      by simp [prodEquiv_push_inl], fun i => by simp [coords_refl]⟩
  refine ⟨fun m => (E (push W (.prod (.id _) q) x)).coeff m, fun ξ => ?_⟩
  let _ := (ev T W χ).toRingHom.toAlgebra
  obtain ⟨F, hF, le, -⟩ := PointsOnArcs.exists_pt W (ν.coprod ξ) fun ⟨g, v⟩ => by
    obtain ⟨g, rfl⟩ : ∃ x, toCl _ T x = g := Quot.exists_rep g
    have a := pt.pro g; have b := SpreadingBranches.near ξ v
    rw [show (ν.coprod ξ (toCl _ T g, v)).1 - 1 = ((χ g).1 - 1) * ((ξ v).1 - 1) + (((χ g).1 - 1) + ((ξ v).1 - 1)) by simp [hν]; ring]
    have add {a b : Qp p} (h : ‖a‖ < 1) (k : ‖b‖ < 1) := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt h k)
    exact add (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) a b.le) (add a b)
  let f : MvPowerSeries σ (Iwasawa W (Cl K.toSubgroup T)) →ₐ[Iwasawa W (Cl K.toSubgroup T)] 𝕌 p := ⟨F.toRingHom.comp E.symm.toRingHom, fun c =>
    (congrArg F (E.symm_apply_eq.2 (E1 c).symm)).trans (DFunLike.congr_fun (pt.eq_ev hT (F.comp (push W (.inl _ _))) fun g => by simp [hF, up, hν]) c)⟩
  have hf (x) : f (E x) = F x := congrArg F (E.symm_apply_apply x)
  have X (i) : f (.X i) = algebraMap _ _ (P.coord ξ i) := by
    rw [← sub_eq_of_eq_add' (E2 i), map_sub, hf, hF, P.coord]; simp; congr!
  refine Eq.trans (tsum_congr fun m => ?_) ((SpreadingBranches.hasSum_any f (fun _ => le _) (by simp [X, P.Disc.coord_lt]) _).tsum_eq.trans ((hf _).trans
    (DFunLike.congr_fun ((isPt_tw hT pt u ξ).eq_ev hT (F.comp (push W (.prod (.id _) q))) fun g => by simp [hF, up, hν, hq]) x)))
  rw [MvPowerSeries.monomial_eq', map_mul]
  exact congrArg₂ _ (f.commutes _).symm (by simp [X, P.Disc.mon])

def toBoundedFunctions (hT : IsLevel K T) : Iwasawa W (Cl K.toSubgroup T) →+* boundedHolomorphicSubalgebra₂ K T :=
  (RingHom.pi fun χ => (ev T W χ).toRingHom).codRestrict _ fun x χ pt σ _ _ u => (exists_series hT pt u x).elim fun a h =>
    ⟨fun m => ev T W χ (a m), ⟨1, fun _ => pt.norm_le hT _⟩, fun ξ => (h ξ).symm.trans (P.Disc.ev_eq (fun m => ev T W χ (a m)) ξ).symm⟩

theorem exists_algebraic_evaluation (hT : IsLevel K T) (pt : IsPt T χ) : ∃ y : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →ₐ[ℤ_[p]] Qp p, (∀ x, emb (y x) = ev T ℤ_[p] χ x) ∧
    ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ x, y x ∈ E := by
  have := zpFinite hT
  obtain ⟨ν, hν⟩ := PointsOnArcs.descend pt
  obtain ⟨s, d⟩ := IsFiniteZpModule.fg (G := Cl K.toSubgroup T)
  obtain ⟨E, fin, h⟩ : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ (Set.range fun g : s => (ν g).1) ⊆ E :=
    ⟨.adjoin _ (Set.range fun g : s => (ν g).1), IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, IntermediateField.subset_adjoin _ _⟩
  have mem (g) : (ν g).1 ∈ E := by
    have : FiniteDimensional ℚ_[p] E.toSubmodule := fin
    refine d.induction (P := fun g => (ν g).1 ∈ E) (fun g m => ?_) (E.toSubmodule.closed_of_finiteDimensional.preimage (Units.continuous_val.comp ν.continuous)) g
    exact Subgroup.closure_induction (fun g m => h ⟨⟨g, m⟩, rfl⟩) (by simp) (fun _ _ _ _ a b => by simpa using mul_mem a b) (by simp) m
  obtain ⟨f, hf, m, -⟩ := PointsOnArcs.exists_pt_mem ℤ_[p] ν (Quot.ind fun g => (congrArg (‖·.1 - 1‖) (hν g)).trans_lt (pt.pro g))
  obtain rfl := pt.eq_ev hT f fun g => by simp [hf, up, hν]
  choose y my e using show ∀ x, ∃ y ∈ E, emb y = ev T ℤ_[p] χ x from
    m ((E.toSubalgebra.restrictScalars ℤ_[p]).map ⟨emb, fun _ => rfl⟩) fun g => ⟨_, mem g, rfl⟩
  exact ⟨⟨.mk' ⟨⟨y, emb.injective (by simp [e])⟩, fun _ _ => emb.injective (by simp [e])⟩ fun _ _ => emb.injective (by simp [e]),
    fun a => emb.injective ((e _).trans (AlgHom.commutes _ a))⟩, e, E, fin, my⟩

variable (T χ) in
open Classical in
def evalAlgebraic : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →ₐ[ℤ_[p]] Qp p :=
  if h : IsLevel K T ∧ IsPt T χ then (exists_algebraic_evaluation h.1 h.2).choose else (Algebra.ofId _ _).comp (aug _ _)

theorem emb_evalAlgebraic (hT : IsLevel K T) (pt : IsPt T χ) (x) : emb (evalAlgebraic T χ x) = ev T ℤ_[p] χ x := by
  rw [evalAlgebraic, dif_pos ⟨hT, pt⟩]; exact (exists_algebraic_evaluation hT pt).choose_spec.1 x

theorem evalAlgebraic_of (hT : IsLevel K T) (pt : IsPt T χ) (g) : evalAlgebraic T χ (of _ (toCl _ T g)) = χ g := emb.injective ((emb_evalAlgebraic hT pt _).trans (pt.ev_of hT g))

theorem isIwasawa (hT : IsLevel K T) (pt : IsPt T χ) (u : Z.UnrOut T γ) (x) : P.IsIwasawa fun ξ : P.Chars p σ => evalAlgebraic T (χ * ξ.comp γ) x := by
  obtain ⟨y, e, E, fin, m⟩ := exists_algebraic_evaluation hT pt
  obtain ⟨a, h⟩ := exists_series hT pt u x
  obtain ⟨s, hs⟩ : ∃ s : MvPowerSeries σ (Qp p), ∀ m, s.coeff m = y (a m) := ⟨fun _ => _, fun _ => rfl⟩
  have b : P.Bdd s := ⟨1, fun m => by rw [hs, ← PointsOnArcs.norm_emb, e]; exact pt.norm_le hT _⟩
  replace m (n) : s.coeff n ∈ E := hs n ▸ m _
  refine ⟨s, E, fin, m, b, funext fun ξ => emb.injective (.trans ?_ (Spread.ev_map (Algebra.ofId (Qp p) (𝕌 p)) PointsOnArcs.norm_emb (.inr (Spread.summable_of_mem E m b ξ))))⟩
  rw [emb_evalAlgebraic hT (isPt_tw hT pt u ξ), ← h, P.Disc.ev_eq]; simp only [← e, ← hs]; rfl

def chain {m R : Type} [Fintype m] [CommRing R] (x : m → fr.H i) : (m → R) →ₗ[R] 𝔾 p →₀ R :=
  Fintype.linearCombination R fun k => .single (decAt B (fr.base i) (x k)) 1

open Demushkin in
theorem _root_.ArtinSoluble.Demushkin.exists_pres_both {G Λ : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [CA.IsCNL Λ] [Finite (ResidueField Λ)] {χ ε : G → Λ} {n}
    [CompactSpace G] (E : Euler χ ε n) (hε : ∀ g, χ g - ε g ∈ maximalIdeal Λ) :
    ∃ (x : Fin (n + 2) → G) (r : _ → Λ) (u : G → _ → Λ), (∀ i, u (x i) = Pi.single i 1) ∧
      Ideal.span (Set.range r) = Ideal.span (Set.range fun g => χ g - ε g) ∧
      (∀ (M : Type) [AddCommGroup M] [Module Λ M], (∀ m : M, ∀ a ∈ maximalIdeal Λ, ∃ j : ℕ, a ^ j • m = 0) → ∀ h : G → M, Demushkin.Coc χ h ↔ Sol x r u h) ∧
      ∀ (F : Type) [NormedField F] [IsUltrametricDist F] (φ : Λ →+* F), (∀ a, ‖φ a‖ ≤ 1) → (∀ a ∈ maximalIdeal Λ, ‖φ a‖ < 1) →
        ∀ h : G → F, ((∀ a b, h (a * b) = h a + φ (χ a) * h b) ∧ Continuous h) ↔
          ∑ i, φ (r i) * h (x i) = 0 ∧ ∀ g, h g = ∑ i, φ (u g i) * h (x i) := by
  obtain ⟨x, r, u, hu, hr, H⟩ := exists_pres E hε
  refine ⟨x, r, u, hu, hr, H, fun F _ _ φ h1 h2 h => ?_⟩
  let _ : Module Λ F := φ.toModule
  have hs (a : Λ) (y : F) : φ a * y = a • y := rfl
  let T (δ : {δ : ℝ // 0 < δ}) : Submodule Λ F :=
    { carrier := {y | ‖y‖ < δ}
      zero_mem' := by simpa using δ.2
      add_mem' := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
      smul_mem' := fun a y hy => (norm_mul_le_of_le (h1 a) le_rfl).trans_lt (by simpa using hy) }
  have hT (δ y z) : (T δ).mkQ y = (T δ).mkQ z ↔ dist y z < δ := by rw [dist_eq_norm]; exact Submodule.Quotient.eq _
  have he (y z : F) : y = z ↔ ∀ δ, (T δ).mkQ y = (T δ).mkQ z :=
    ⟨fun e _ => e ▸ rfl, fun e => eq_of_forall_dist_le fun δ hδ => ((hT ⟨δ, hδ⟩ _ _).1 (e _)).le⟩
  have hc : Continuous h ↔ ∀ δ, IsLocallyConstant fun g => (T δ).mkQ (h g) := by
    simp only [IsLocallyConstant.iff_eventually_eq, hT, Metric.continuous_iff']
    exact ⟨fun h δ g => h g δ δ.2, fun h g δ hδ => h ⟨δ, hδ⟩ g⟩
  have K (δ) := H (F ⧸ T δ) (fun m a ha => by
    obtain ⟨y, rfl⟩ := (T δ).mkQ_surjective m
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h2 a ha)).mul_const y) δ δ.2).exists
    exact ⟨j, by rwa [← hT, ← map_pow, hs, map_smul, zero_mul, map_zero] at hj⟩) fun g => (T δ).mkQ (h g)
  simp only [hs, he, hc, map_add, map_sum, map_smul, map_zero]
  exact ⟨fun c => have k δ := (K δ).1 ⟨fun a b => c.1 a b δ, c.2 δ⟩; ⟨fun δ => (k δ).1, fun g δ => (k δ).2 g⟩,
    fun s => have k δ := (K δ).2 ⟨s.1 δ, fun g => s.2 g δ⟩; ⟨fun a b δ => (k δ).1 a b, fun δ => (k δ).2⟩⟩

theorem exists_pres (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (hT : IsLevel K T) (hU : IsLevel K U) (k : T ⊆ U) (i) :
    ∃ (D : Pres T fr i) (D' : Pres U fr i), D'.x = D.x ∧ (∀ χ, IsPt T χ → ∀ a, ev U ℤ_[p] χ (D'.r a) = ev T ℤ_[p] χ (D.r a)) ∧
      Gal.CyclotomicPoints.IsRel (.ofChar (universalChar ℤ_[p] K.toSubgroup T)) (chain D.x D.r) := by
  classical
  have := zpFinite hU; have := zpFinite hT
  have ho := isOpen_H fr i
  have := P.PadicPeriodWeights.compactSpace ho
  have : Finite (ResidueField (Iwasawa ℤ_[p] (Cl K.toSubgroup U))) := .of_injective _ ((PadicInt.residueField (p := p)).injective.comp
    (ResidueField.map (Iwasawa.aug ℤ_[p] (Cl K.toSubgroup U) : Iwasawa ℤ_[p] (Cl K.toSubgroup U) →+* ℤ_[p])).injective)
  obtain ⟨κ, hκ⟩ : ∃ κ : fr.H i →ₜ* K.toSubgroup, ∀ g : fr.H i, inK _ (decAt B (fr.base i) g) = κ g :=
    ⟨⟨(Subgroup.inclusion inf_le_right).comp (toLoc fr i), (toLoc_cont fr i).subtype_val.subtype_mk _⟩, fun _ => inK_of_mem _⟩
  have pm := PComplete.mem_maximalIdeal p (Iwasawa ℤ_[p] (Cl K.toSubgroup U))
  have E : Demushkin.Euler (fun g => of ℤ_[p] (toCl _ U (κ g))) (fun g => algebraMap ℤ_[p] _ (eps p (decAt B (fr.base i) g))) (fr.H i).index := by
    convert LocEuler.euler_char pm ho ((of ℤ_[p]).comp ((toCl _ U).comp κ).toMonoidHom) fun j => ?_ using 2
    any_goals rfl
    · simp [decAt, B.eps_dec]
    obtain ⟨V, hV⟩ := adicCont_univChar (Cl K.toSubgroup U) _ (PComplete.mem_maximalIdeal p ℤ_[p]) j
    rw [Iwasawa.maximalIdeal_eq]
    exact (((map_continuous ((toCl _ U).comp κ)).tendsto' 1 1 (map_one _)).eventually_mem V.mem_nhds_one).mono fun g => hV _
  obtain ⟨x, r, u, hu, hr, tors, H⟩ := Demushkin.exists_pres_both E fun g => by
    rw [← sub_sub_sub_cancel_right _ _ 1]
    refine sub_mem (of_sub_one_mem (p := p) _) (Ideal.mem_of_dvd _ ?_ pm)
    simpa [dec] using map_dvd (algebraMap _ (Iwasawa ℤ_[p] (Cl K.toSubgroup U))) (mu _ ((H_eq fr i).le g.2))
  obtain ⟨u, rfl⟩ := Subtype.val_injective.surjective_comp_right u
  obtain ⟨D, rfl, rfl⟩ : ∃ D : Pres U fr i, D.x = x ∧ D.r = r := by
    refine ⟨⟨x, r, u, hu, by simpa only [hκ] using hr, fun χ pt y hy c => ?_⟩, rfl, rfl⟩
    refine Iff.trans ?_ ((H _ y (fun c => by rw [← PointsOnArcs.norm_emb, hy]; exact pt.norm_le hU c)
      (fun c n => by rw [← PointsOnArcs.norm_emb, hy]; exact pt.norm_lt hU n) fun g => c g).trans (and_congr .rfl Subtype.forall))
    have e (g) : y (of _ (toCl _ U g)) = χ g := emb.injective ((hy _).trans (pt.ev_of hU g))
    simp only [P.DeRhamPeriods₂.mem_cocycles_ofChar_iff, e, ← hκ, Subtype.forall, continuousOn_iff_continuous_restrict]; rfl
  obtain ⟨l, lo, lof, lev⟩ : ∃ l : Iwasawa ℤ_[p] (Cl K.toSubgroup U) →ₐ[ℤ_[p]] Iwasawa ℤ_[p] (Cl K.toSubgroup T), IsLocalHom l ∧
    (∀ g, l (of _ (toCl _ U g)) = of _ (toCl _ T g)) ∧ ∀ χ, IsPt T χ → ∀ a, ev T ℤ_[p] χ (l a) = ev U ℤ_[p] χ a :=
    ⟨push _ (Cl.map le_rfl k), inferInstance, fun g => by simp, fun χ pt a => DFunLike.congr_fun (Wt0.ev_comp pt hT hU k) a⟩
  refine ⟨⟨D.x, l ∘ D.r, fun g => l ∘ D.u g, fun k => funext fun j => by simp [D.u_x, Pi.single_apply], ?_, fun χ pt y hy =>
    D.iff χ ⟨pt.1.mono k, pt.2⟩ (y.comp l.toRingHom) fun a => (hy _).trans (lev χ pt a)⟩, D, rfl, fun χ pt a => (lev χ pt _).symm, fun M _ _ _ J h c => ?_⟩
  · simpa only [Ideal.map_span, ← Set.range_comp, Function.comp_def, map_sub, lof, l.commutes] using congrArg (Ideal.map l) D.span
  refine IsHausdorff.haus' (I := maximalIdeal (Iwasawa ℤ_[p] (Cl K.toSubgroup T))) _ fun n => ?_
  have co := isCont_iff_of_finite.1 c.cont n
  rw [ringJacobson_eq_maximalIdeal] at co
  generalize hN : maximalIdeal (Iwasawa ℤ_[p] (Cl K.toSubgroup T)) ^ n • (⊤ : Submodule (Iwasawa ℤ_[p] (Cl K.toSubgroup T)) M) = N
  let _ := Module.compHom (M ⧸ N) l.toRingHom
  refine Eq.trans ?_ ((tors (M ⧸ N) (N.mkQ_surjective.forall.2 fun m a ha => ⟨n, (Submodule.Quotient.mk_eq_zero N (x := l (a ^ n) • m)).2 ?_⟩)
    fun g => N.mkQ (h (κ g) ())).1 ⟨fun a b => ?_, (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_⟩).1
  · change N.mkQ _ = _
    simp only [chain, Fintype.linearCombination_apply, map_sum, map_smul, Finsupp.linearCombination_single, one_smul, hκ]; rfl
  · rw [← hN, map_pow]; exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (by exact mt (lo.1 a) ha) n) trivial
  · change _ = _ + l _ • N.mkQ _
    simp only [map_mul, c.mul, Gal.ArtinFormalism.tensor_one, lof, ValuationRingPoints.univ_apply]; rfl
  · exact ((κ.continuous.tendsto g).eventually (co _)).mono fun x m => (Submodule.Quotient.eq N).2
      (hN ▸ Submodule.smul_top_le_comap_smul_top _ (LinearMap.proj ()) m)

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
