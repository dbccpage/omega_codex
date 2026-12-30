import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes)
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
open scoped Classical
namespace ArtinSoluble.X.CyclicBaseChange₂.Tr
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ} {c : ℝ}
  {S T N : Finset (Pl F)} {J J' : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} {v : T} {t : SimpleSupercuspidalType v.1 n}

theorem exists_test {α β : Type} {X : Set α} (h : X.Finite) (Q : α → β → Prop) : ∃ W : Finset β, ∀ x ∈ X, (∀ u ∈ W, Q x u) → ∀ u, Q x u := by
  refine Eventually.exists (f := atTop) (h.eventually_all.2 fun x _ => ?_)
  obtain k | ⟨u, k⟩ := forall_or_exists_not (Q x)
  exacts [.of_forall fun _ _ => k, (eventually_ge_atTop {u}).mono fun W le h => (k (h u (le (by simp)))).elim]

theorem exists_deeper (co : ∀ u, IsCompactOpenSubgroup₄ (J u)) {u} {O : Set (GLv (Fin n) u)} (h : O ∈ 𝓝 1) :
    ∃ J' ≤ J, (∀ u, IsCompactOpenSubgroup₄ (J' u)) ∧ (∀ x ≠ u, J' x = J x) ∧ ∀ g ∈ J' u, g ∈ O := by
  obtain ⟨U, o, k, s⟩ := lGrp_GLv _ (inter_mem h ((co u).1.mem_nhds (one_mem _)))
  exact ⟨Function.update J u U, update_le_self_iff.2 fun _ m => (s m).2, (Function.forall_update_iff J fun _ => IsCompactOpenSubgroup₄).2 ⟨⟨o, k⟩, fun _ _ => co _⟩,
    fun x n => Function.update_of_ne n .., fun g m => (s (by simpa using m)).1⟩

theorem wF_inj (dj : Disjoint T N) : Function.Injective (wF T N) :=
  Subtype.val_injective.sumElim Subtype.val_injective fun a b => Finset.disjoint_iff_ne.1 dj _ a.2 _ b.2

theorem lcc_fF_of_forall (hn : 0 < n) (co : ∀ u, IsCompactOpenSubgroup₄ (J u)) (z) {f : ∀ u : N, GLv (Fin n) u.1 → ℂ} (h : ∀ u, IsLocallyConstantCompactSupport₂ (f u)) : ∀ i, IsLocallyConstantCompactSupport₂ (fF J v t z f i)
  | .inl u => lcc_fT hn co z u
  | .inr u => h u

theorem hasTrace_term_baseField (s : L2Setting F n c) (hn : 0 < n) (hc : 0 < c) (dj : Disjoint T N) (co : ∀ u, IsCompactOpenSubgroup₄ (J u)) (co' : ∀ u, IsCompactOpenSubgroup₄ (J' u)) {A} (hA : TensorTestFunction.T4 (mI F n) A) (u : N)
    {τ : Cusp F (Fin n)} (hτ : Triv c τ) {l} (hl : t.In (τ.loc v.1) l) : ∃ a : ℂ, ∀ z f, IsAdmissibleLocalChoice {u} (fun u : N => J' u.1) (fun u => doubleCosetIndicator₄ (J u.1) 1) f →
      HasTr (s.p τ * s.R (ProductTestFunction₃ (wF T N) A (fF J v t z f)) * s.p τ) (l ^ z * (a * trR (mv n _) (τ.loc u.1) (f u))) := by
  obtain ⟨adm, k⟩ := side F n c s hn hc _ _ A (wF_inj dj) hA
  obtain ⟨-, sc, k⟩ := k τ hτ
  obtain ⟨a, h⟩ := k {.inr u} (fun i => J' _) 1 (fF J v t 0 fun u => doubleCosetIndicator₄ (J u.1) 1) (fun _ _ => ⟨co' _, fun _ _ _ => .one_left _⟩)
    fun f l e => trc s hn hc (adm f l ⟨.inl v, by rw [e _ (by simp)]; exact cuspLoc_fT hn 0⟩) 1
  refine ⟨a, fun z f cf => ?_⟩
  have := tr_smul (h (fF J v t 0 f) (lcc_fF_of_forall hn co 0 cf.1) (Sum.forall.2 ⟨fun _ _ => rfl, fun x n => cf.2.1 x (by simpa using n)⟩)
    fun i m => by obtain rfl := Finset.mem_singleton.1 m; exact cf.2.2 u (by simp)) (l ^ z)
  rw [one_mul, Finset.prod_singleton, mul_assoc] at this
  rw [mul_assoc, sc _ (fF J v t 0 f) (Sum.elim (fun u => if u = v then l ^ z else 1) 1) fun i => ⟨lcc_fF_of_forall hn co z cf.1 i, lcc_fF_of_forall hn co 0 cf.1 i, ?_⟩, mul_smul_comm]
  · simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Finset.prod_const_one, mul_one, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    exact this
  · obtain u | u := i
    exacts [opR_fT_eq_smul_opR_fT_zero hn (fun u => τ.loc u.1) (good s hn hc hτ _) hl z u, (one_smul _ _).symm]

theorem operator_vanishes_baseField (s : L2Setting F n c) (hn : 0 < n) (hc : 0 < c) (dj : Disjoint T N) (sub : S ⊆ T ∪ N) {ρ Φ V} (lv : Lev σ m ρ t S J Φ V) (le : J' ≤ J) {A}
    (hA : TensorTestFunction.T4 (mI F n) A) {τ : Cusp F (Fin n)} (hτ : Triv c τ) (iso : ∀ u : T, u ≠ v → IsIsomorphicRep (ρ u.1) (τ.loc u.1)) (no : ¬ ∀ u, Fixes (τ.loc u) (J' u))
    (z) {f : ∀ u : N, GLv (Fin n) u.1 → ℂ} (lcc : ∀ u, IsLocallyConstantCompactSupport₂ (f u)) (bi : ∀ u : N, BiInv (J' u.1) (f u)) : ∀ y ∈ s.Z τ, s.R (ProductTestFunction₃ (wF T N) A (fF J v t z f)) y = 0 := by
  have g := good s hn hc hτ
  refine ((side F n c s hn hc _ _ A (wF_inj dj) hA).2 τ hτ).1 _ (lcc_fF_of_forall hn lv.co z lcc) ?_
  obtain x | ⟨l, hl⟩ := em' (∃ l, t.In (τ.loc v) l)
  · exact .inl ⟨.inl v, opR_fT_eq_zero_of_not_exists hn (g _) x z⟩
  obtain ⟨u, hu⟩ := not_forall.1 no
  by_cases hN : u ∈ N
  · exact .inl ⟨.inr ⟨u, hN⟩, op_zero lGrp_GLv _ (g _) (lcc ⟨u, hN⟩) (bi ⟨u, hN⟩) hu⟩
  replace hu := mt (fix_le (le u)) hu
  have hT : u ∉ T := fun hT => hu <| by
    obtain rfl | y := eq_or_ne ⟨u, hT⟩ v
    exacts [lv.ty _ _ hl, fix_iso (iso _ y) (lv.fix u)]
  refine .inr ⟨u, ?_, by rwa [lv.K u fun x => by simpa [hT, hN] using sub x] at hu⟩
  rintro ⟨a | a, rfl⟩
  exacts [hT a.2, hN a.2]

theorem operator_vanishes_extensionField (s : L2Setting L n c) (hn : 0 < n) (hc : 0 < c) (b : BaseChangeDecomposition σ m n T N) (sub : S ⊆ T ∪ N) {ρ Φ V V'} (lv : Lev σ m ρ t S J Φ V) (le : V' ≤ V)
    (l1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι) (hw : Function.Injective (placesAboveIndexed b)) (rg : ∀ x, x ∈ Set.range (placesAboveIndexed b) ↔ x ∈ b.SL)
    {A} (hA : TensorTestFunction.T4 (mI L n) A) {P : Cusp L (Fin n)} (hP : Triv c P) (iso : ∀ k (u : T), u ≠ v → IsIsomorphicRep (ρ u.1) (pb (P.loc (b.wT u k)) (b.ιT u k)))
    (no : ¬ ∀ x, Fixes (P.loc x) (V' x)) (κ) {f : ∀ u : N, GLv (Fin n) (b.w u) → ℂ} (lcc : ∀ u, IsLocallyConstantCompactSupport₂ (f u)) (bi : ∀ u, BiInv (V' (b.w u)) (f u)) :
    ∀ y ∈ s.Z P, s.R (ProductTestFunction₃ (placesAboveIndexed b) A (fL b J v t κ f)) y = 0 := by
  have g := good s hn hc hP
  have LT := fun u k => loct_holds₂ F L n _ _ (b.ιT u k) (b.ιT_ext u k).2.1
  refine ((side L n c s hn hc _ _ A hw hA).2 P hP).1 _ (Sum.forall.2 ⟨fun p => ((LT p.2 p.1).1 _).1 (lcc_fT hn lv.co _ _), lcc⟩) ?_
  obtain ⟨k, hk⟩ | x3 := (forall_or_exists_not fun k => ∃ l, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) l).symm
  · obtain ⟨g', r, hr⟩ := (LT v k).2.2.2 _ (g _)
    exact .inl ⟨.inl (k, v), (hr _ (lcc_fT hn lv.co _ _)).trans (by rw [opR_fT_eq_zero_of_not_exists hn g' hk, smul_zero]; rfl)⟩
  obtain ⟨x, hx⟩ := not_forall.1 no
  have hV := mt (fix_le (le x)) hx
  obtain ⟨⟨k, u⟩ | u, rfl⟩ | hr := em (x ∈ Set.range (placesAboveIndexed b))
  · refine (hV (?_ : Fixes _ (V (b.wT u k)))).elim
    rw [lv.sp u.1 _ (b.ιT u k) (b.ιT_ext u k).1 (b.ιT_ext u k).2.1]
    obtain rfl | y := eq_or_ne u v
    exacts [fixes_map_of_fixes_pullback (lv.ty _ _ (x3 k).choose_spec), fixes_map_of_fixes_pullback (fix_iso (iso k u y) (lv.fix u))]
  · exact .inl ⟨.inr u, op_zero lGrp_GLv _ (g _) (lcc u) (bi u) hx⟩
  obtain ⟨u, ι, e⟩ := l1 x
  exact .inr ⟨x, hr, by rwa [lv.LevelEqIntegralSubgroup u (fun y => hr ((rg x).2 ((b.SL_iff u x ι e).2 (sub y)))) x ι e] at hV⟩

end ArtinSoluble.X.CyclicBaseChange₂.Tr
