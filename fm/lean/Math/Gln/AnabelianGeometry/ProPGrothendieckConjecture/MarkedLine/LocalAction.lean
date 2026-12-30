import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem lo_lin (e : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p]) (c : Continuous e) (t : ℤ_[p]) : (e (.ofAdd t)).toAdd = t * (e (.ofAdd 1)).toAdd := by
  refine PadicInt.denseRange_intCast.induction_on t (isClosed_eq (continuous_toAdd.comp (c.comp continuous_ofAdd)) (by fun_prop)) fun m => ?_
  rw [← zsmul_eq_mul, ← toAdd_zpow, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {M : IntermediateField k Ω}
theorem lo_nu (C) (l : Ge M →* Multiplicative ℤ_[p]) (c : Continuous l) (h : ∀ V, IsPlaceTrivialOnConstants k V → V.comap (algebraMap M Ω) ∉ C → ∀ s : Ge M, FinitelyGeneratedFields.In V s.1 → l s = 1) : MaxProPUnramifiedKernel M C p ≤ l.ker := by
  intro s o
  refine Multiplicative.toAdd.injective (PadicInt.ext_of_toZModPow.1 fun m => ?_)
  let f := (PadicInt.toZModPow (p := p) m).toAddMonoidHom.toMultiplicative.comp l
  have : s ∈ f.ker := Subgroup.mem_sInf.1 o _ ⟨inferInstance, ((FinitelyGeneratedFields.ab_lc p m).comp_continuous (continuous_toAdd.comp c)).isOpen_fiber 0, exists_eq_pow_of_dvd_prime_pow (e := m) Fact.out (by
    rw [Subgroup.index_ker]; simpa using Subgroup.card_subgroup_dvd_card f.range), fun V a b t u => by simp [f, h V a b t u]⟩
  simpa [f] using this
theorem lo_mul [IsAlgClosed Ω] {ζ : ℕ → Ω} (h : ∀ m (a b : ℤ_[p]), ζ m ^ (PadicInt.toZModPow m (a + b)).val = ζ m ^ (PadicInt.toZModPow m a).val * ζ m ^ (PadicInt.toZModPow m b).val)
    {s : Ω ≃ₐ[M] Ω} {a b : ℤ_[p]} {f g : Ω} (o : g ≠ 0) (u : MovesRootsByKummerValue p ζ a s (f / g)) (v : MovesRootsByKummerValue p ζ b s g) : MovesRootsByKummerValue p ζ (a + b) s f := fun m r e => by
  obtain ⟨w, d⟩ := IsAlgClosed.exists_pow_nat_eq g (pow_pos (Fact.out : p.Prime).pos m)
  have : w ≠ 0 := by rintro rfl; exact o (by rw [← d, zero_pow (pow_pos (Fact.out : p.Prime).pos m).ne'])
  rw [← div_mul_cancel₀ r this, map_mul, u m _ (by rw [div_pow, e, d]), v m _ d, h]; ring
omit [Fact p.Prime] in
theorem lo_ac {Q : Type} [Group Q] (h : Ge M →* Q) (hs : Function.Surjective h) {C} (hk : h.ker = MaxProPUnramifiedKernel M C p) (s : Ω ≃ₐ[M] Ω) :
    ∃ d : Q → Q, ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → h v = d (h u) := by
  have := Ge_normal₃ M
  refine ⟨fun y => h (MulAut.conjNormal s (Function.surjInv hs y)), fun u v e => ?_⟩
  obtain ⟨w, m, o⟩ := (normal_map_Nu M C p).1 _ ⟨u * (Function.surjInv hs (h u))⁻¹, hk ▸ (by simp [Function.surjInv_eq hs] : _ ∈ h.ker), rfl⟩ s
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, show v * _ = w from Subtype.ext (.trans (by simp [e, mul_assoc]) o.symm)]
  exact hk.ge m
theorem lo_le {V : ValuationSubring Ω} (h : IsPlaceTrivialOnConstants k V) {z : M} {a b : k} (o : ¬ (V.comap (algebraMap M Ω)).valuation (z - algebraMap k M b) < 1) :
    V.valuation (z - algebraMap k Ω a) ≤ V.valuation (z - algebraMap k Ω b) := by
  have : 1 ≤ V.valuation (z - algebraMap k Ω b) := not_lt.1 fun u => o (by
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at u ⊢
    simpa [ValuationSubring.mem_comap, Subtype.ext_iff] using u)
  simpa using V.valuation.map_add_le le_rfl (((hasValueAtPlace_algebraMap_const (b - a)).le h).trans this)
theorem lo_of : PW → MarksGenerate → CompatibleRootsOfUnityExist₃ → KummerCharactersInertiaOnLine → G1 → MarkedLineActionCharacterization := by
  intro pw _ ru ti g1 p _ Q _ _ _ _ _ _ n x mk hP k κ _ _ _ _ _ R a
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k _).injective
  constructor
  · rintro ⟨inj, Ω, _, _, _, M, z, θ, h, gen, tr, _, hc, hs, hk, can, act⟩
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k _).injective
    obtain ⟨⟨ζ, ep⟩, r⟩ := ru p κ
    have eq := ep.map θ.toRingHom
    obtain ⟨t1, -, t3⟩ := ti p k Ω M z _ gen tr eq
    choose V pl vl im using can
    choose s hi hx using fun i => (im i).ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
    have z0 : ∀ i, (z : Ω) - algebraMap k Ω (a i) ≠ 0 := fun i e => tr (by rw [show z = algebraMap k M (a i) from Subtype.ext (sub_eq_zero.1 e)]; exact isAlgebraic_algebraMap _)
    have fx : ∀ i (u : Ge M), u.1 ((z : Ω) - algebraMap k Ω (a i)) = z - algebraMap k Ω (a i) := fun i u => u.1.commutes (z - algebraMap k M (a i))
    choose l lc lk lu using fun i => t1 _ (z0 i) (fx i)
    have pr : ∀ i, l i (List.ofFn s).prod = l i (s i) := fun i => by
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
      exact Finset.prod_eq_single i (fun m _ o => lu i _ (pl m) ((HasValueAtPlace₄.sub (vl m) (hasValueAtPlace_algebraMap_const (a i))).one (pl m) (sub_ne_zero.2 (inj.ne o))) _ (hi m)) (by simp)
    have te : ∀ i j, l i (s i) = l j (s j) := fun i j => by
      obtain ⟨L, c, u, v⟩ := t1 _ (div_ne_zero (z0 i) (z0 j)) fun u => by rw [map_div₀, fx, fx]
      have e : L (List.ofFn s).prod = 1 := lo_nu _ L c (fun W o w y => v W o (by
        rw [map_div₀, (lo_le o fun e => w ⟨j, e⟩).antisymm (lo_le o fun e => w ⟨i, e⟩), div_self ((map_ne_zero _).2 (z0 j))]) y)
        (hk.le (show h _ = 1 by rw [map_list_prod, List.map_ofFn, show h ∘ s = x from funext hx, mk.2.1]))
      have := (lk i (List.ofFn s).prod _).1 (lo_mul (fun m a b => (((ru p Ω).2 _ eq).2.1 m a b).1) (z0 j) ((u _ _).2 rfl) ((lk j _ _).2 rfl))
      rw [e, pr, pr] at this
      exact Multiplicative.toAdd.injective (by simpa using this.symm)
    have n3 := mk.1
    obtain ⟨i, j, ij⟩ : ∃ i j : Fin n, i ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
    obtain ⟨-, g, w⟩ := (t3 _ (isAlgebraic_algebraMap (a i))).2 _ (pl i) (vl i)
    obtain ⟨u, ui, uk⟩ := g 1
    obtain ⟨e, ec, -, e2⟩ := w Q hP h hc u (s i) _ ui (hi i) uk ((lk i _ _).2 rfl)
    obtain ⟨L, Lc, Lx⟩ := ((g1 p Q n x mk hP).2.1 i j).exists
    have un := lo_lin (L.comp e) (Lc.comp ec) (l i (s i)).toAdd
    rw [L.comp_apply, e2, hx, Lx, if_pos rfl, if_neg ij, sub_zero] at un
    refine ⟨_, ⟨Ω, M, z, θ, h, ((r ζ ep).2.2.2.1 _).2 (.of_mul_eq_one _ un.symm), inj, gen, tr, hc, hs, hk, fun m => ⟨V m, s m, pl m, vl m, hi m, hx m, fun b y o => ?_⟩⟩, ?_⟩
    · rw [map_pow, te i m]; exact (lk m _ _).2 rfl b y o
    rintro σ c d o ⟨t, t1, t2⟩
    obtain ⟨q, b⟩ := act t σ c t1 o
    exact ⟨q, hs.forall.2 fun y => (t2 y ⟨_, (Ge_normal₃ M).1 _ y.2 t⟩ rfl).symm.trans (b y _ rfl)⟩
  rintro ⟨ζ, T, act⟩
  have : CharZero T.Ω := charZero_of_injective_algebraMap (algebraMap k _).injective
  refine ⟨T.inj, T.Ω, _, _, inferInstance, T.M, T.z, T.θ, T.h, T.gen, T.tr, T.ag, T.hc, T.hs, T.hk, fun i => ?_, fun s σ c o r => ?_⟩
  · obtain ⟨V, s, pl, vl, si, hx, kz⟩ := T.can i
    have eq := T.ep.map T.θ.toRingHom
    obtain ⟨t1, -, t3⟩ := ti p k _ _ T.z _ T.gen T.tr eq
    obtain ⟨-, g, w⟩ := (t3 _ (isAlgebraic_algebraMap (a i))).2 _ pl vl
    obtain ⟨f, -, f1, f2⟩ := pw p Q hP
    have b := fun u t o c => (f1 _ _ _).1 (hx ▸ w Q hP T.h T.hc s u t si o (fun m r e => by rw [((ru p _).2 _ eq).1]; exact kz m r e) c)
    obtain ⟨l, -, lk, -⟩ := t1 (T.z - algebraMap k _ (a i)) (fun e => T.tr (by rw [show T.z = algebraMap k _ (a i) from Subtype.ext (sub_eq_zero.1 e)]; exact isAlgebraic_algebraMap _))
      fun u => u.1.commutes (T.z - algebraMap k T.M (a i))
    refine ⟨V, pl, vl, .trans (Set.Subset.antisymm ?_ ?_) (f2 _).1⟩
    · rintro _ ⟨u, o, rfl⟩
      exact ⟨_, (b u _ o ((lk _ _).2 rfl)).symm⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, o, c⟩ := g t
    exact ⟨u, o, b u t o c⟩
  obtain ⟨d, e⟩ := lo_ac T.h T.hs T.hk s
  obtain ⟨q, b⟩ := act σ c d r ⟨s, o, e⟩
  exact ⟨q, fun u v y => (e u v y).trans (b _)⟩
end ProPGrothendieck.MarkedLine
