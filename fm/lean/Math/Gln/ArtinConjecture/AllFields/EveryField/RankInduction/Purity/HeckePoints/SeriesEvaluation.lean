import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.UltrapowerPolydisc
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.HeckePoints₂
open ArtinSoluble.CA IsLocalRing SerAux Filter
variable {O σ τ ρ A k : Type} [CommRing O] [IsCNL O] [CommRing A] [Field k]

def IsIntegralNonunit (g : A →+* k) (x : k) : Prop := g.IsIntegralElem x ∧ ∀ y, g.IsIntegralElem y → x * y ≠ 1

theorem exists_closure [IsLocalRing A] (g : A →+* k) : ∃ (Z κ : Type) (_ : CommRing Z) (_ : Field κ) (i : Z →+* k) (j : A →+* Z) (r : Z →+* κ),
    Function.Injective i ∧ i.comp j = g ∧ (∀ m ∈ maximalIdeal A, r (j m) = 0) ∧ (∀ z, r z = 0 → IsIntegralNonunit g (i z)) ∧ ∀ x, g.IsIntegralElem x → ∃ z, i z = x := by
  algebraize [g]
  obtain ⟨M, h⟩ := Ideal.exists_maximal (integralClosure A k)
  exact ⟨integralClosure A k, _, _, Ideal.Quotient.field M, algebraMap _ _, algebraMap _ _, Ideal.Quotient.mk M, Subtype.val_injective, rfl,
    fun m h => Ideal.Quotient.eq_zero_iff_mem.2 ((eq_maximalIdeal (M.isMaximal_under_of_isIntegral_of_isMaximal (R := A))).ge h),
    fun z e => ⟨z.2, fun y i u => h.ne_top (M.eq_top_of_isUnit_mem (Ideal.Quotient.eq_zero_iff_mem.1 e) (.of_mul_eq_one ⟨y, i⟩ (Subtype.ext u)))⟩, fun x h => ⟨⟨x, h⟩, rfl⟩⟩

theorem small_map_of_mem_maximalIdeal₂ [IsLocalRing A] (g : A →+* k) {m} (h : m ∈ maximalIdeal A) : IsIntegralNonunit g (g m) := by
  obtain ⟨Z, κ, _, _, i, j, r, -, rfl, a, b, -⟩ := exists_closure g
  exact b _ (a m h)

theorem factors (φ : Ser O ρ →ₐ[O] Ser O σ) (t) : ∀ᶠ s in atTop, ∀ y, inc O s (res O s (φ (inc O t y))) = φ (inc O t y) :=
  have := AnalyticLocalRing.sep O (B := Ser O σ)
  (eventually_all.2 fun i : t => inc_res (φ (inc O t (.X i)))).mono fun s h => DFunLike.congr_fun
    (alg_ext (maximalIdeal _) (G := (inc O s).comp ((res O s).comp (φ.comp (inc O t)))) (Ser.inc_X_mem φ t) fun i => (h i).symm).symm

section
variable [Algebra O k] (g : Ser O σ →ₐ[O] k) (l : Filter (Subalgebra O k))

theorem exists_finite_subring_integralElem [Algebra O A] [IsCNL A] (h : A →ₐ[O] k) (t : Finset k) : ∃ B : Subalgebra O k, IsCNL B ∧ (∀ a, h a ∈ B) ∧
    (∀ x ∈ t, h.IsIntegralElem x → x ∈ B) ∧ (∀ x ∈ B, h.IsIntegralElem x) ∧ ∃ u : A →+* B, u.Finite ∧ ∀ y, u y = h y := by
  algebraize [h.toRingHom]
  let B := Algebra.adjoin A {x ∈ (t : Set k) | IsIntegral A x}
  have : Module.Finite A B := Algebra.finite_adjoin_of_finite_of_isIntegral (t.finite_toSet.sep _) fun _ => And.right
  have fin := RingHom.finite_algebraMap.2 this
  have cnl := isCNL_of_finite_of_isDomain (algebraMap A B) fin
  exact ⟨B.restrictScalars O, cnl, B.algebraMap_mem,
    fun x a b => Algebra.subset_adjoin (R := A) ⟨a, b⟩, fun x m => Algebra.adjoin_le (S := integralClosure A k) (fun _ => And.right) m,
    algebraMap A B, fin, fun _ => rfl⟩

def Tm : Prop := ∀ s, ∀ᶠ B in l, ∀ y, g (inc O s y) ∈ B

structure Cov : Prop where
  tm : Tm g l
  mem : ∀ x, g.IsIntegralElem x → ∀ᶠ B in l, x ∈ B
  cnl : ∃ᶠ B : Subalgebra O k in l, IsCNL B ∧ (∀ x : B, IsIntegralNonunit g.toRingHom x → ¬ IsUnit x) ∧
    ∃ (s : _) (u : _ →+* B), u.Finite ∧ ∀ y, u y = g (inc O s y)

theorem exists_cov : ∃ l, Cov g l := by
  choose B a b c d f using fun i : Finset σ × Finset k => exists_finite_subring_integralElem (g.comp (inc O i.1)) i.2
  refine ⟨map B (atTop ×ˢ atTop), fun s => eventually_map.2 (((factors (.id O _) s).prod_inl _).mono fun i h y => ?_), fun x ⟨P, m, e⟩ => eventually_map.2 ?_,
    frequently_map.2 (.of_forall fun i => ⟨a i, fun x s u => ?_, _, f i⟩)⟩
  · exact Set.mem_of_eq_of_mem (s := (B i : Set k)) (congrArg g (h y)).symm (b i _)
  · refine ((P.support.eventually_all.2 fun n _ => inc_res (P.coeff n)).prod_mk (ev_mem x)).mono fun i h => c i x h.2 ⟨P.map (res O i.1).toRingHom, m.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← e, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum]
    exact Finset.sum_congr rfl fun n k => congrArg (g · * _) (h.1 n k)
  · obtain ⟨y, e⟩ := u.exists_right_inv
    obtain ⟨P, m, z⟩ := d i y y.2
    exact s.2 y ⟨P.map (inc O i.1).toRingHom, m.map _, (Polynomial.eval₂_map ..).trans z⟩ (congrArg Subtype.val e)

variable {g l}

theorem Tm.comp (h : Tm g l) (φ : Ser O ρ →ₐ[O] Ser O σ) : Tm (g.comp φ) l := fun t =>
  (factors φ t).exists.elim fun s e => (h s).mono fun B m y => by rw [AlgHom.comp_apply, ← e]; exact m _

variable (c : Cov g l)
include c

theorem Cov.ext_fin [Finite ρ] {F G : MvPowerSeries ρ O →ₐ[O] k} (a : ∀ᶠ B in l, ∀ y, F y ∈ B) (b : ∀ᶠ B in l, ∀ y, G y ∈ B) (s : ∀ i, IsIntegralNonunit g.toRingHom (F (.X i)))
    (e : ∀ i, F (.X i) = G (.X i)) (y) : F y = G y := by
  obtain ⟨B, ⟨_, u, -⟩, a, b⟩ := (c.cnl.and_eventually (a.and b)).exists
  exact congrArg Subtype.val (DFunLike.congr_fun (alg_ext (maximalIdeal B) (F := F.codRestrict B a) (G := G.codRestrict B b) (fun i => u _ (s i)) fun i => Subtype.ext (e i)) y)

theorem Cov.ext {F G : Ser O ρ →ₐ[O] k} (a : Tm F l) (b : Tm G l) (s : ∀ i, IsIntegralNonunit g.toRingHom (F (Ser.X O i))) (e : ∀ i, F (Ser.X O i) = G (Ser.X O i)) (y) : F y = G y := by
  obtain ⟨t, y, rfl⟩ := exists_inc y
  exact c.ext_fin (F := F.comp (inc O t)) (G := G.comp (inc O t)) (a t) (b t) (fun i => by rw [AlgHom.comp_apply, inc_X]; exact s _) (by simp [e]) y

theorem Cov.finite {A' : Type} [CommRing A'] {u : A →+* A'} (fin : u.Finite) (ι : A →+* Ser O σ) (f : A' →+* k) (e : ∀ y, f (u y) = g (ι y)) (h : ∀ᶠ B in l, ∀ y, g (ι y) ∈ B) :
    ∀ᶠ B in l, ∀ y, f y ∈ B := by
  have int (y) : g.IsIntegralElem (f y) := by
    obtain ⟨P, m, z⟩ := fin.to_isIntegral y
    exact ⟨P.map ι, m.map _, by rw [Polynomial.eval₂_map, ← show f.comp u = g.toRingHom.comp ι from RingHom.ext e, ← Polynomial.hom_eval₂, z, map_zero]⟩
  algebraize [u]
  obtain ⟨n, t, sp⟩ := Module.Finite.exists_fin (R := A) (M := A')
  filter_upwards [h, eventually_all.2 fun i => c.mem _ (int (t i))] with B a b y
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (sp.ge (Submodule.mem_top (x := y)))
  rw [map_sum]
  exact sum_mem fun i _ => by rw [show x i • t i = u (x i) * t i from rfl, map_mul, e]; exact mul_mem (a _) (b i)

theorem Cov.ex {a : τ → k} (sm : ∀ i, IsIntegralNonunit g.toRingHom (a i)) : ∃ G : Ser O τ →ₐ[O] k, Tm G l ∧ ∀ i, G (Ser.X O i) = a i := by
  have (s : Finset τ) : ∃ F : MvPowerSeries s O →ₐ[O] k, (∀ᶠ B in l, ∀ y, F y ∈ B) ∧ ∀ i, F (.X i) = a i := by
    obtain ⟨B, ⟨_, un, t, u, fin, e⟩, m⟩ := (c.cnl.and_eventually (eventually_all.2 fun i : s => c.mem _ (sm i).1)).exists
    have : IsLocalHom (algebraMap O B) := ⟨fun x h => by_contra fun n => un _ (by simpa using small_map_of_mem_maximalIdeal₂ g.toRingHom (m := algebraMap O _ x) (mt ((AnalyticLocalRing.loc (B := Ser O σ)).1 x) n)) h⟩
    obtain ⟨F, h⟩ := AnalyticLocalRing.ex (O := O) (B := B) (fun i : s => ⟨a i, m i⟩) fun i => un _ (sm i)
    obtain ⟨E, k⟩ := Ser.exists_equiv (O := O) (σ := s)
    exact ⟨B.val.comp (F.comp E.symm.toAlgHom), (c.finite fin (inc O t).toRingHom B.val.toRingHom e (c.tm t)).mono fun _ h _ => h _, by simp [← k, h]⟩
  choose F tm FX using this
  have key (s y) : ∀ᶠ t in atTop, F t (res O t (inc O s y)) = F s y := (eventually_ge_atTop s).mono fun t le => .symm <|
    c.ext_fin (G := (F t).comp ((res O t).comp (inc O s))) (tm s) ((tm t).mono fun _ h _ => h _) (fun i => FX s i ▸ sm i) (fun i => by simp [FX, res_X (le i.2)]) y
  have (r : Ser O τ) : ∃ x, ∀ᶠ t in atTop, F t (res O t r) = x := by obtain ⟨s, y, rfl⟩ := exists_inc r; exact ⟨_, key s y⟩
  choose G hG using this
  have e (s y) : G (inc O s y) = F s y := ((hG _).and (key s y)).exists.elim fun _ h => h.1.symm.trans h.2
  have two (x y) : G (x * y) = G x * G y ∧ G (x + y) = G x + G y := by
    obtain ⟨s, a, b⟩ := ((inc_res x).and (inc_res y)).exists
    rw [← a, ← b, ← map_mul, ← map_add, e, e, e, e]; exact ⟨map_mul .., map_add ..⟩
  refine ⟨⟨.mk' ⟨⟨G, by simpa using e ∅ 1⟩, (two · · |>.1)⟩ (two · · |>.2), fun x => show G _ = _ by simpa using e ∅ (algebraMap O _ x)⟩,
    fun s => (tm s).mono fun B h y => show G _ ∈ B from e s y ▸ h y, fun i => show G _ = _ by simpa [FX] using e {i} (.X ⟨i, by simp⟩)⟩
end

theorem exists_extend (g : Ser O σ →+* k) {a : τ → k} (sm : ∀ i, IsIntegralNonunit g (a i)) [Finite ρ] (ι : Ser O ρ →ₐ[O] Ser O σ) {u : Ser O ρ →+* A} (fin : u.Finite) (f : A →+* k)
    (e : ∀ y, f (u y) = g (ι y)) : ∃ G : Ser O τ →+* k, (∀ i, G (Ser.X O i) = a i) ∧
      (∀ φ : Ser O σ →ₐ[O] Ser O τ, (∀ i, G (φ (Ser.X O i)) = g (Ser.X O i)) → G.comp φ.toRingHom = g) ∧
      ∀ {ρ'} (φ : Ser O ρ' →ₐ[O] Ser O τ) (v : Ser O ρ' →+* A), (∀ x, v (algebraMap O _ x) = u (algebraMap O _ x)) → (∀ i, IsIntegralNonunit g (G (φ (Ser.X O i)))) →
        (∀ i, G (φ (Ser.X O i)) = f (v (Ser.X O i))) → ∀ y, G (φ y) = f (v y) := by
  obtain ⟨_, g, rfl⟩ : ∃ (_ : Algebra O k) (g' : Ser O σ →ₐ[O] k), g'.toRingHom = g := letI := (g.comp (algebraMap O _)).toAlgebra; ⟨this, ⟨g, fun _ => rfl⟩, rfl⟩
  obtain ⟨l, c⟩ := exists_cov g
  obtain ⟨G, t, GX⟩ := c.ex sm
  have := Fintype.ofFinite ρ
  have tf := c.finite fin ι.toRingHom f e ((c.tm.comp ι .univ).mono fun B h y => by
    obtain ⟨s, k⟩ := eventually_atTop.1 (inc_res y)
    rw [← k _ s.subset_univ]; exact h _)
  exact ⟨G.toRingHom, GX, fun φ h => RingHom.ext fun y => (c.ext c.tm (t.comp φ) (fun i => small_map_of_mem_maximalIdeal₂ g.toRingHom (Ser.X_mem i)) (fun i => (h i).symm) y).symm,
    fun φ v h => c.ext (G := ⟨f.comp v, fun x => (congrArg f (h x)).trans ((e _).trans ((g.comp ι).commutes x))⟩) (t.comp φ) fun _ => tf.mono fun _ h _ => h _⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.HeckePoints₂
