import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Matrix
section
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω}
theorem exists_ringHom_extending_generic_limit (hP : RationalPointProperties) (tb : IsTranscendenceBasis k t) {K : Type} [Field K] (μ : (ℕ → k) →+* K) (U : Ultrafilter ℕ) (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0)
    (x : ℕ → RationalPoints₂ k t) (hx : ∀ f : MvPolynomial (Fin d) k, f ≠ 0 → ∀ᶠ l in U, eval (tx (x l)) f ≠ 0) : ∃ ξ : Ω →+* K, ∀ a : CoordinateIntegralClosure k t, ξ a.1 = μ fun l => x l a := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hP k d Ω t tb
  let g : CoordinateIntegralClosure k t →+* K := μ.comp (RingHom.pi fun l => (x l : CoordinateIntegralClosure k t →+* k))
  have gi : Function.Injective g := (injective_iff_map_eq_zero g).2 fun a ha => by
    by_contra o
    obtain ⟨f, f0, hf⟩ := h4 a o
    obtain ⟨l, u, v⟩ := (((hU _).1 ha).and (hx f f0)).exists
    exact v (hf _ u)
  have : IsFractionRing (CoordinateIntegralClosure k t) Ω := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨f, f0, hf⟩ := h5 z
    have e : (aeval (tA k t) f).1 = aeval t f := by
      have := comp_aeval_apply (f := tA k t) (CoordinateIntegralClosure k t).val f
      exact this
    refine ⟨⟨_, hf⟩, aeval (tA k t) f, ?_⟩
    have n : aeval t f ≠ 0 := fun o => f0 (algebraicIndependent_iff.1 tb.1 f o)
    show z = aeval t f * z / (aeval (tA k t) f).1
    rw [e, mul_div_cancel_left₀ _ n]
  exact ⟨IsFractionRing.lift gi, fun a => IsFractionRing.lift_algebraMap gi a⟩
theorem span_range_le_of_sp_eq_off_set (hS : SmallSetProperties) (hQ : SpanOffSmallSet) (tb : IsTranscendenceBasis k t) {n : Type} [Fintype n] {m m' : ℕ} (v : Fin m → n → CoordinateIntegralClosure k t) (w : Fin m' → n → CoordinateIntegralClosure k t)
    (Z : Set (Fin d → k)) (hZ : IsSmallSet d Z) (h : ∀ x, tx x ∉ Z → sp w x = sp v x) :
    Submodule.span Ω (Set.range fun a i => (w a i).1) ≤ Submodule.span Ω (Set.range fun a i => (v a i).1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  refine hQ k d Ω t tb n m v (w a) ((hS k d).2.1 _ _ ?_ hZ)
  rintro _ ⟨x, hx, rfl⟩
  by_contra o
  exact hx ((h x o).le (Submodule.subset_span ⟨a, rfl⟩))
theorem sl_union_of_sml (hS : SmallSetProperties) {Z Z' : Set (Fin d → k)} (h : IsSmallSet d Z) (h' : IsSmallSet d Z') : IsSmallSet d (Z ∪ Z') := by
  rw [Set.union_eq_iUnion]
  exact (hS k d).2.2.1 Bool _ fun b => by cases b <;> assumption
theorem exists_mv_preimage_point (hP : RationalPointProperties) (tb : IsTranscendenceBasis k t) (s : Ω ≃+* Ω) (σ : k ≃+* k) (h1 : ∀ i, s (t i) = t i) (h2 : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c))
    (y : RationalPoints₂ k t) : ∃ x, MovesPointTo₃ s σ x y ∧ tx x = σ.symm ∘ tx y := by
  obtain ⟨x, hx, -⟩ := ((hP k d Ω t tb).2.1 s.symm σ.symm (fun i => by rw [RingEquiv.symm_apply_eq, h1]) fun c => by
    rw [RingEquiv.symm_apply_eq, h2, RingEquiv.apply_symm_apply]).2 y
  refine ⟨x, fun a b e => ?_, funext fun i => hx _ _ ((RingEquiv.eq_symm_apply _).2 (h1 i))⟩
  rw [hx b a (by rw [e, RingEquiv.symm_apply_apply]), RingEquiv.apply_symm_apply]
end
theorem m_genericPointStatement : SmallSetProperties → RationalPointProperties → GenericSequenceInNonSmallSet → SpanOffSmallSet → GenericPointStatement := by
  intro hS hP hQ hU p _ Ω E _ _ _ d t π σ G _ _ κ' h R ρ F tb hπ hl N hN
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1
    (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  obtain ⟨-, s2, s3, -, s5⟩ := hS (Qb p) d
  have ch : ∀ (l n : ℕ) (κ : MulAut (G l)), ∃ (m : ℕ) (w : Fin m → GridLabelling (G l) (h l) (R l) n → CoordinateIntegralClosure (Qb p) t) (Z : Set (Fin d → Qb p)), IsSmallSet d Z ∧
      ∀ (m' : ℕ) (v : Fin m' → _) Z', IsSmallSet d Z' → (∀ x, tx x ∉ Z' → GridRelations (h l) (R l) (fun q => ρ x l (κ q)) (F x l) n = sp v x) →
        ∀ x, tx x ∉ Z → GridRelations (h l) (R l) (fun q => ρ x l (κ q)) (F x l) n = sp w x := fun l n κ => by
    by_cases o : ∃ (m' : ℕ) (v : Fin m' → _) (Z' : _), IsSmallSet d Z' ∧ ∀ x, tx x ∉ Z' → GridRelations (h l) (R l) (fun q => ρ x l (κ q)) (F x l) n = sp v x
    · obtain ⟨m, v, Z, a, b⟩ := o
      exact ⟨m, v, Z, a, fun _ _ _ _ _ => b⟩
    · obtain ⟨m, v, a⟩ := ((hl l).2.2 n).1
      exact ⟨m, v, _, a, fun m' v' Z' a b => absurd ⟨m', v', Z', a, b⟩ o⟩
  choose m w Z hZ hw using ch
  have w1 : ∀ l n x, tx x ∉ Z l n 1 → GridRelations (h l) (R l) (ρ x l) (F x l) n = sp (w l n 1) x := fun l n => by
    obtain ⟨m, v, a⟩ := ((hl l).2.2 n).1
    exact hw l n 1 m v _ a fun x o => not_not.1 fun o' => o ⟨x, o', rfl⟩
  have z0 := s3 (Σ l : ℕ, ℕ × MulAut (G l)) (fun i => Z i.1 i.2.1 i.2.2) fun i => hZ _ _ _
  obtain ⟨y, hy⟩ := hQ (Qb p) d (tx '' N \ ⋃ i : Σ l : ℕ, ℕ × MulAut (G l), Z i.1 i.2.1 i.2.2) fun o =>
    hN (s2 _ _ (Set.subset_sdiff_union _ _) (sl_union_of_sml hS o z0))
  choose x xN xy using fun i => (y i).2.1
  have xZ : ∀ i l n κ, tx (x i) ∉ Z l n κ := fun i l n κ o => (y i).2.2 (Set.mem_iUnion.2 ⟨⟨l, n, κ⟩, xy i ▸ o⟩)
  obtain ⟨⟨K, iK, μ, hμ⟩, -⟩ := upw_holds (Qb p) (G 0) (h 0) (R 0) (hl 0).1
  obtain ⟨hK0, hK1, hK2, U, hk, -⟩ := (upw_holds (Qb p) (G 0) (h 0) (R 0) (hl 0).1).2 K μ hμ
  obtain ⟨ξ, hξ⟩ := exists_ringHom_extending_generic_limit hP tb μ U hk x fun f f0 => gen_le hμ hk (by
    rw [Nat.cofinite_eq_atTop]; simp only [xy]; exact hy f f0)
  have hu := fun l => ((upw_holds (Qb p) (G l) (h l) (R l) (hl l).1).2 K μ hμ).2.2.2
  choose U' hk' hu using hu
  obtain rfl : U' = fun _ => U := funext fun l => ultrafilter_eq_of_ker_eq μ (hk' l) hk
  choose ρ' F' ul fo fx _ using fun l => hu l (fun i => ρ (x i) l) (fun i => F (x i) l) (Eventually.of_forall fun i => (hl l).2.1 _)
  have key : ∀ l n (κ : MulAut (G l)), (∀ x, tx x ∉ Z l n κ → GridRelations (h l) (R l) (fun q => ρ x l (κ q)) (F x l) n = sp (w l n κ) x) →
      GridRelations (h l) (R l) (fun q => ρ' l (κ q)) (F' l) n = Submodule.span K (Set.range fun b i => ξ (w l n κ b i).1) := fun l n κ o => by
    obtain ⟨ρ1, F1, u1, -, -, u2⟩ := hu l (fun i => (ρ (x i) l).comp κ.toMonoidHom) (fun i => F (x i) l) (Eventually.of_forall fun i => (hl l).2.1 _)
    have e1 : (fun q => ρ' l (κ q)) = ρ1 := funext fun q => Matrix.ext fun i j => ((ul l).1 _ i j).trans (u1.1 q i j).symm
    have e2 : F' l = F1 := MvPolynomial.ext _ _ fun d => ((ul l).2 d).trans (u1.2 d).symm
    rw [e1, e2]
    simp only [hξ]
    exact eq_span_of_eventually_eq_span hμ.1 hk (u2 n) (fun i b j => x i (w l n κ b j)) (Eventually.of_forall fun i => o _ (xZ i l n κ))
  have j1 : ∀ l n, GridRelations (h l) (R l) (ρ' l) (F' l) n = _ := fun l n => key l n 1 (w1 l n)
  refine ⟨fun i => ⟨x i, xN i⟩, K, iK, hK0, hK1, μ, U, ξ, ρ', F', hμ.1, hk, hK2 p ⟨RingHom.id _⟩, fun l => ⟨ul l, fo l, fx l, fun n => ?_⟩, fun e => ?_⟩
  · unfold IsDefinedOverRange
    rw [j1]
    refine Submodule.span_mono ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨Submodule.subset_span ⟨b, rfl⟩, fun i => ⟨_, rfl⟩⟩
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_extending_of_isAlgClosed ξ (π e)
  refine ⟨τ, hτ, fun l => orb_holds₂ K (G l) (h l) (R l) (hl l).1 (((τ.mapMatrix : Matrix (Fin (h l)) (Fin (h l)) K ≃+* _) : _ →* _).comp (ρ' l))
    ((ρ' l).comp (κ' l e).toMonoidHom) (map (τ : K →+* K) (F' l)) (F' l) (fo_map_ringEquiv τ (fo l)) (fo l) fun n => ?_⟩
  have st := ((hP (Qb p) d Ω t tb).2.1 (π e) (σ e) (hπ e).1 (hπ e).2).1
  let v : Fin (m l n 1) → GridLabelling (G l) (h l) (R l) n → CoordinateIntegralClosure (Qb p) t := fun b i => ⟨π e (w l n 1 b i).1, st _ (w l n 1 b i).2⟩
  have z1 := s5 (σ e).symm.toEquiv _ (hZ l n 1)
  have hv : ∀ y : RationalPoints₂ (Qb p) t, tx y ∉ {y : Fin d → Qb p | (σ e).symm.toEquiv ∘ y ∈ Z l n 1} → GridRelations (h l) (R l) (fun q => ρ y l (κ' l e q)) (F y l) n = sp v y := fun y o => by
    obtain ⟨x, mv, ex⟩ := exists_mv_preimage_point hP tb (π e) (σ e) (hπ e).1 (hπ e).2 y
    refine (((hl l).2.2 n).2 e x y mv).symm.trans (((tower_gridRelationsBaseChange (Qb p) (G l) (h l) (R l) (hl l).1 (Fin (h l)) _ _ n).1 _ (σ e : Qb p →+* Qb p)).trans ?_)
    rw [w1 l n x (by rw [ex]; exact o), sp, gen_span, sp]
    congr 2; funext b i
    exact (mv _ _ rfl).symm
  have hw' := hw l n _ _ v _ z1 hv
  have z2 := sl_union_of_sml hS z1 (hZ l n (κ' l e))
  have es := le_antisymm (span_range_le_of_sp_eq_off_set hS hU tb (w l n (κ' l e)) v _ z2 fun y o => (hv y fun a => o (.inl a)).symm.trans (hw' y fun a => o (.inr a)))
    (span_range_le_of_sp_eq_off_set hS hU tb v (w l n (κ' l e)) _ z2 fun y o => (hw' y fun a => o (.inr a)).symm.trans (hv y fun a => o (.inl a)))
  refine ((tower_gridRelationsBaseChange K (G l) (h l) (R l) (hl l).1 (Fin (h l)) (ρ' l) (F' l) n).1 K (τ : K →+* K)).trans (Eq.trans ?_ (key l n _ hw').symm)
  rw [j1, gen_span, ← gen_span ξ, ← es, gen_span]
  congr 2; funext b i
  exact hτ _
end ProPGrothendieck.SurfaceActionLimitTower.M
