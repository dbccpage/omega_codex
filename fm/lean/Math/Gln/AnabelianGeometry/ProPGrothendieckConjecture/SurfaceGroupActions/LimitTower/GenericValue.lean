import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Metric ProPGrothendieck.SurfaceActionLimitTower.A Classical
open scoped Pointwise IntermediateField Matrix
section
variable {k K n A : Type} [Field k] [Field K]
theorem gen_span (x : k →+* K) (w : A → n → k) :
    Submodule.span K ((x ∘ ·) '' (Submodule.span k (Set.range w) : Set (n → k))) = Submodule.span K (Set.range fun a i => x (w a i)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨u, hu, rfl⟩
    show x ∘ u ∈ Submodule.span K _
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨a, rfl⟩ := hu; exact Submodule.subset_span ⟨a, rfl⟩
    | zero => exact (show x ∘ (0 : n → k) = 0 by ext; simp) ▸ zero_mem _
    | add u v _ _ a b => exact (show x ∘ (u + v) = x ∘ u + x ∘ v by ext; simp) ▸ add_mem a b
    | smul c u _ a => exact (show x ∘ (c • u) = x c • (x ∘ u) by ext; simp) ▸ Submodule.smul_mem _ _ a
  · rintro _ ⟨a, rfl⟩; exact ⟨w a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩
theorem gen_desc (x : k →+* K) (S : Submodule k (n → k)) (u : n → k) (h : x ∘ u ∈ Submodule.span K ((x ∘ ·) '' (S : Set (n → k)))) : u ∈ S := by
  let _ := x.toAlgebra
  obtain ⟨L, hL⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 x.injective)
  have l1 : L 1 = 1 := by simpa using LinearMap.congr_fun hL 1
  have lm : ∀ c d, L (c * x d) = L c * d := fun c d => by
    rw [mul_comm, show x d * c = d • c from rfl, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ y ∈ Submodule.span K ((x ∘ ·) '' (S : Set (n → k))), ∀ c : K, (fun i => L (c * y i)) ∈ S := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      intro c
      exact (show (fun i => L (c * (x ∘ v) i)) = L c • v by ext i; simp [lm]) ▸ S.smul_mem _ hv
    | zero => intro c; exact (show (fun i => L (c * (0 : n → K) i)) = 0 by ext i; simp) ▸ zero_mem _
    | add u v _ _ a b =>
      intro c
      exact (show (fun i => L (c * (u + v) i)) = (fun i => L (c * u i)) + fun i => L (c * v i) by ext i; simp [mul_add]) ▸ add_mem (a c) (b c)
    | smul d u _ a => intro c; simpa [mul_assoc] using a (c * d)
  have := key _ h 1
  simp only [Function.comp, lm, l1] at this
  simpa using this
theorem gen_inj (x : k →+* K) {S T : Submodule k (n → k)}
    (h : Submodule.span K ((x ∘ ·) '' (S : Set (n → k))) = Submodule.span K ((x ∘ ·) '' (T : Set (n → k)))) : S = T :=
  le_antisymm (fun u m => gen_desc x T u (h ▸ Submodule.subset_span ⟨u, m, rfl⟩)) fun u m => gen_desc x S u (h ▸ Submodule.subset_span ⟨u, m, rfl⟩)
theorem eq_span_of_eventually_eq_span [Fintype A] {μ : (ℕ → k) →+* K} {U : Ultrafilter ℕ} (s : Function.Surjective μ) (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0)
    {J : ℕ → Submodule k (n → k)} {J' : Submodule K (n → K)} (h : ∀ v : ℕ → n → k, (fun a => μ (v · a)) ∈ J' ↔ ∀ᶠ l in U, v l ∈ J l)
    (w : ℕ → A → n → k) (hw : ∀ᶠ l in U, J l = Submodule.span k (Set.range (w l))) :
    J' = Submodule.span K (Set.range fun a i => μ fun l => w l a i) := by
  refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
  · choose u hu using fun i => s (y i)
    have e : y = fun a => μ ((fun l i => u i l) · a) := funext fun i => (hu i).symm
    have := (h _).1 (e ▸ hy)
    have ex : ∀ l, ∃ c : A → k, ((fun i => u i l) ∈ J l ∧ J l = Submodule.span k (Set.range (w l))) → ∑ a, c a • w l a = fun i => u i l := fun l => by
      by_cases o : (fun i => u i l) ∈ J l ∧ J l = Submodule.span k (Set.range (w l))
      · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (o.2 ▸ o.1)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun o' => absurd o' o⟩
    choose c hc using ex
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun a => μ fun l => c l a, funext fun i => ?_⟩
    rw [← hu, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, ← map_mul, ← map_sum]
    rw [← sub_eq_zero, ← map_sub, hU]
    filter_upwards [this, hw] with l a b
    have := congrFun (hc l ⟨a, b⟩) i
    simpa [Finset.sum_apply, sub_eq_zero] using this
  · rintro _ ⟨a, rfl⟩
    refine (h fun l => w l a).2 ?_
    filter_upwards [hw] with l b
    exact b ▸ Submodule.subset_span ⟨a, rfl⟩
theorem gen_cg {μ : (ℕ → k) →+* K} (h : Up μ) {f g : ℕ → k} (e : ∀ᶠ l in cofinite, f l = g l) : μ f = μ g := by
  rw [← sub_eq_zero, ← map_sub]
  exact h.2 _ ((eventually_cofinite.1 e).subset fun l o => by simpa [sub_eq_zero] using o)
theorem gen_le {μ : (ℕ → k) →+* K} (h : Up μ) {U : Ultrafilter ℕ} (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) : (U : Filter ℕ) ≤ cofinite := fun S o => by
  have : μ (fun l => if l ∈ S then 0 else 1) = μ 0 := gen_cg h (mem_of_superset o fun l m => by simp [m])
  rw [map_zero, hU] at this
  exact mem_of_superset this fun l m => by simpa using m
end
section
variable {k Ω C : Type} [Field k] [Field Ω] [Algebra k Ω] [NormedField C] (ι : k →+* C) {V : ValuationSubring Ω}
variable (k) in
def genV (f : Ω) (V : ValuationSubring Ω) : k := if h : ∃ c : k, V.valuation (f - algebraMap k Ω c) < 1 then h.choose else 0
theorem vl_eq_map_genV (f : Ω) (V : ValuationSubring Ω) : vl ι f V = ι (genV k f V) := by
  unfold vl genV; split_ifs <;> simp
theorem gen_lt (s : RingAut Ω) (V : ValuationSubring Ω) (x : Ω) : (s⁻¹ • V).valuation x < 1 ↔ V.valuation (s x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, RingAut.smul_def, map_inv₀, map_eq_zero]
theorem gen_mem (s : RingAut Ω) (V : ValuationSubring Ω) (x : Ω) : x ∈ s⁻¹ • V ↔ s x ∈ V := by
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, RingAut.smul_def]
variable [IsAlgClosed k] {s : RingAut Ω} {σ : k ≃+* k}
theorem pl_inv_smul_of_semilinear (e : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) (h : IsPlaceTrivialOnConstants k V) : IsPlaceTrivialOnConstants k (s⁻¹ • V) :=
  place_of_ne_top_of_isAlgClosed (fun o => h.1 (top_unique fun z _ => by
    have := (gen_mem s V (s.symm z)).1 (o ▸ ValuationSubring.mem_top _); simpa using this)) fun c => by rw [gen_mem, e]; exact place_algebraMap_mem h _
variable (t : Ω) [Algebra.IsAlgebraic k⟮t⟯ Ω]
include ι t
theorem gen_mv (e : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) (h : IsPlaceTrivialOnConstants k V) {f : Ω} (m : f ∈ s⁻¹ • V) : genV k (s f) V = σ (genV k f (s⁻¹ • V)) := by
  obtain ⟨c, a⟩ := place_exists_residue t (pl_inv_smul_of_semilinear e h) m
  have b := ι.injective ((vl_eq_map_genV ι _ _).symm.trans (placeValue_eq_of_valuation_sub_lt_one₃ ι (pl_inv_smul_of_semilinear e h) a))
  rw [gen_lt, map_sub, e] at a
  rw [b]; exact ι.injective ((vl_eq_map_genV ι _ _).symm.trans (placeValue_eq_of_valuation_sub_lt_one₃ ι h a))
theorem gen_pole (f : Ω) : ∃ Z : Finset C, ∀ V ∈ PlacesOffFiniteSet ι t Z, f ∈ V := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set Ω)) Ω := IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  obtain ⟨⟨d, hd⟩, d0, hi⟩ := (this.isAlgebraic f).exists_integral_multiple
  have hd' := hd
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hd'
  obtain ⟨q, rfl⟩ := hd'
  have q0 : q ≠ 0 := by rintro rfl; exact d0 (Subtype.ext (by simp))
  refine ⟨(q.map ι).roots.toFinset, fun V ⟨h, a, b⟩ => ?_⟩
  have hs : ∀ y : Algebra.adjoin k ({t} : Set Ω), algebraMap _ Ω y ∈ V := fun ⟨y, hy⟩ => by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨r, rfl⟩ := hy
    exact place_aeval_mem h a r
  have hj := hi.map_of_comp_eq ((algebraMap _ Ω).codRestrict V hs) (RingHom.id Ω) (by ext; rfl)
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hj
  have n : vl ι (Polynomial.aeval t q) V ≠ 0 := by
    rw [placeValue_aeval₂ ι t h a]; intro o
    exact b (Multiset.mem_toFinset.2 ((Polynomial.mem_roots (Polynomial.map_ne_zero q0)).2 o))
  have n' : Polynomial.aeval t q ≠ 0 := fun o => d0 (Subtype.ext o)
  have := mul_mem (placeValue_inv₃ ι t h (place_aeval_mem h a q) n).1 w.2
  have e : (w : Ω) = Polynomial.aeval t q * f := hw
  rwa [e, inv_mul_cancel_left₀ n'] at this
omit [IsAlgClosed k] [Algebra.IsAlgebraic k⟮t⟯ Ω] in
theorem gen_ev {V : ℕ → ValuationSubring Ω} (a : ∀ l, IsPlaceTrivialOnConstants k (V l) ∧ t ∈ V l) (i : Function.Injective fun l => vl ι t (V l)) (Z : Finset C) :
    ∀ᶠ l in cofinite, V l ∈ PlacesOffFiniteSet ι t Z :=
  (i.tendsto_cofinite.eventually Z.eventually_cofinite_notMem).mono fun l o => ⟨(a l).1, (a l).2, o⟩
end
theorem gen_of : ProPGrothendieck.SurfaceActionLimitTower.A.SubspaceFamilyIsAlgebraic → GridRelationsBaseChange → UltrapowerProperties → GenericPointStatement₃ := by
  intro hR hJ hU p _ C _ _ _ _ _ hp k Ω _ _ _ _ ι t _ _ B dn tr K _ μ V up hV inj
  have : CharZero k := ι.charZero
  have a : ∀ l, IsPlaceTrivialOnConstants k (V l) ∧ t ∈ V l := fun l => ⟨(hV l).1, (hV l).2.1⟩
  have fin : ∀ f, ∀ᶠ l in cofinite, f ∈ V l := fun f => by
    obtain ⟨Z, hZ⟩ := gen_pole ι t f
    exact (gen_ev ι t a inj Z).mono fun l o => hZ _ o
  let x : Ω →+* K :=
    { toFun := fun f => μ fun l => genV k f (V l)
      map_one' := (congrArg μ (funext fun l => ι.injective (by rw [← vl_eq_map_genV, placeValue_one₄ ι (a l).1]; simp))).trans μ.map_one
      map_zero' := (congrArg μ (funext fun l => ι.injective (by rw [← vl_eq_map_genV, placeValue_zero₂ ι (a l).1]; simp))).trans μ.map_zero
      map_add' := fun f g => by
        rw [← map_add]; refine gen_cg up ?_
        filter_upwards [fin f, fin g] with l u v
        exact ι.injective (by rw [Pi.add_apply, map_add, ← vl_eq_map_genV, ← vl_eq_map_genV, ← vl_eq_map_genV, placeValue_add₃ ι t (a l).1 u v])
      map_mul' := fun f g => by
        rw [← map_mul]; refine gen_cg up ?_
        filter_upwards [fin f, fin g] with l u v
        exact ι.injective (by rw [Pi.mul_apply, map_mul, ← vl_eq_map_genV, ← vl_eq_map_genV, ← vl_eq_map_genV, placeValue_mul₅ ι t (a l).1 u v]) }
  refine ⟨x, fun G _ _ h R B' ρ F ρ' F' h2 fo ul _ hc n => ?_⟩
  obtain ⟨_, _, -, U, hk, hu⟩ := (hU k G h R h2).2 K μ up
  have le := gen_le up hk
  obtain ⟨c, c0, c1, c2⟩ := hc n _ rfl
  obtain ⟨Z, m, v, hv⟩ := hR p C hp k Ω ι t B' dn tr _ _ c c0 c1 c2
  have sub : ∀ W ∈ PlacesOffFiniteSet ι t (B' ∪ Z), W ∈ PlacesOffFiniteSet ι t B' := fun W o => ⟨o.1, o.2.1, fun e => o.2.2 (Finset.mem_union_left _ e)⟩
  have sp : ∀ W ∈ PlacesOffFiniteSet ι t (B' ∪ Z), GridRelations h R (ρ W) (F W) n = Submodule.span k (Set.range fun b i => genV k (v b i) W) := fun W o => by
    have e := (hJ k G h R h2 (Fin h) (ρ W) (F W) n).1 C ι
    refine gen_inj ι ?_
    rw [gen_span, ← e]
    simp only [← vl_eq_map_genV]
    refine (hv W o).2 ?_
    simp only [e]
    refine Submodule.span_mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨Submodule.subset_span ⟨u, hu, rfl⟩, fun i => ⟨u i, rfl⟩⟩
  have ev : ∀ᶠ l in U, V l ∈ PlacesOffFiniteSet ι t (B' ∪ Z) := le (gen_ev ι t a inj _)
  have key : ∀ (κ : MulAut G) (y : ℕ → GridLabelling G h R n → k), (fun b => μ (y · b)) ∈ GridRelations h R (fun q => ρ' (κ q)) F' n ↔
      ∀ᶠ l in U, y l ∈ GridRelations h R (fun q => ρ (V l) (κ q)) (F (V l)) n := fun κ => by
    obtain ⟨ρ1, F1, u1, -, -, u2⟩ := hu (fun l => (ρ (V l)).comp κ.toMonoidHom) (F ∘ V) (ev.mono fun l o => fo _ (sub _ o))
    have e1 : (fun q => ρ' (κ q)) = ρ1 := funext fun q => Matrix.ext fun i j => (ul.1 _ i j).trans (u1.1 q i j).symm
    have e2 : F' = F1 := MvPolynomial.ext _ _ fun d => (ul.2 d).trans (u1.2 d).symm
    rw [e1, e2]; exact u2 n
  have j1 : GridRelations h R ρ' F' n = Submodule.span K (Set.range fun b i => x (v b i)) :=
    eq_span_of_eventually_eq_span up.1 hk (key 1) (fun l b i => genV k (v b i) (V l)) (ev.mono fun l o => sp _ o)
  refine ⟨?_, fun s σ κ τ st sc tx hs => ?_⟩
  · unfold IsDefinedOverRange
    rw [j1]
    refine Submodule.span_mono ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨Submodule.subset_span ⟨b, rfl⟩, fun i => ⟨_, rfl⟩⟩
  have a' : ∀ l, IsPlaceTrivialOnConstants k (s⁻¹ • V l) ∧ t ∈ s⁻¹ • V l := fun l => ⟨pl_inv_smul_of_semilinear sc (a l).1, by rw [gen_mem, st]; exact (a l).2⟩
  have inj' : Function.Injective fun l => vl ι t (s⁻¹ • V l) := fun l l' e => inj (by
    have e1 := gen_mv ι t sc (a l).1 (a' l).2
    have e2 := gen_mv ι t sc (a l').1 (a' l').2
    simp only [vl_eq_map_genV] at e ⊢
    rw [st] at e1 e2
    rw [e1, e2, ι.injective e])
  have ev' : ∀ᶠ l in U, s⁻¹ • V l ∈ PlacesOffFiniteSet ι t (B' ∪ Z) := le (gen_ev ι t a' inj' _)
  refine ((hJ K G h R h2 (Fin h) ρ' F' n).1 K (τ : K →+* K)).trans ?_
  rw [j1, gen_span]
  refine Eq.trans ?_ (eq_span_of_eventually_eq_span up.1 hk (key κ) (fun l b i => genV k (s (v b i)) (V l)) ?_).symm
  · congr 2; funext b i; exact tx _
  filter_upwards [ev, ev'] with l o o'
  have e := hs _ (sub _ o') (by rw [smul_inv_smul]; exact sub _ o)
  rw [smul_inv_smul] at e
  refine e.symm.trans (((hJ k G h R h2 (Fin h) _ _ n).1 k (σ : k →+* k)).trans ?_)
  rw [sp _ o', gen_span]
  congr 2; funext b i
  exact (gen_mv ι t sc (a l).1 ((hv _ o').1 b i)).symm
end ProPGrothendieck.SurfaceActionLimitTower.C
