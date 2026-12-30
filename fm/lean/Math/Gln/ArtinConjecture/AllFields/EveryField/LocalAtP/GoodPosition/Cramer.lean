import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.FarTwists
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.DevissageCocycles
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.CramerRule
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.TensorMaps
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
namespace Cramer
open LinearDevissage

section
variable {R A : Type} [NormedCommRing R] [Algebra (Unr p) R] [Blk.Coef p R] [NormedCommRing A] [Algebra (Unr p) A] [Blk.Coef p A]
  {ρ : ContinuousWeilRep K R n} {ρ' : ContinuousWeilRep K A n} {f : R →+* A} (M : Blk.Model ρ) (h : Blk.Over f ρ ρ')

def gr : Submodule A ((Fin M.b → A) × Coh ρ') := LinearMap.range ((Submodule.subtype _).prod (M.κ h))

variable {M h} in
theorem mem_gr {x y} : (x, y) ∈ gr M h ↔ ∃ z, Subtype.val z = x ∧ M.κ h z = y := exists_congr fun _ => Prod.ext_iff

theorem graph : Cramer.Graph (M.d₀.map f) (gr M h) := fun x y m => by obtain ⟨z, rfl, rfl⟩ := mem_gr.1 m; exact M.κ_eq_zero h z
theorem gr_surj (y) : ∃ x, (x, y) ∈ gr M h := have ⟨z, e⟩ := M.surj h y; ⟨_, mem_gr.2 ⟨z, rfl, e⟩⟩

theorem gr_map {x c} (k : c ∈ Z1 ρ) (m : (x, cls ρ c) ∈ gr M (.refl ρ)) : (f ∘ x, cls ρ' fun w i => Per.map h.hom (c w i)) ∈ gr M h := by
  obtain ⟨z, rfl, e⟩ := mem_gr.1 m
  rw [← h.map_cls k, ← e]
  exact mem_gr.2 ⟨⟨f ∘ z.1, funext fun i => (f.map_mulVec M.d₁ z.1 i).symm.trans ((congrArg f (congrFun z.2 i)).trans f.map_zero)⟩, rfl,
    (M.map_κ (.refl ρ) h h rfl _ _ fun _ => rfl).symm⟩

include h in
theorem d_inj (i : Function.Injective (cob ρ')) : Function.Injective (M.d₀.map f).mulVec := by
  obtain ⟨e⟩ := M.h0 h
  have := Submodule.subsingleton_iff_eq_bot.2 (LinearMap.ker_eq_bot_of_injective i)
  exact LinearMap.ker_eq_bot.1 (Submodule.subsingleton_iff_eq_bot.1 e.subsingleton)
end

variable [HasQuad K] {t : Bool} {G : Germ K C t} {U : ContinuousWeilRep K C n} {o : ℕ}
open PowerSeries (constantCoeff)

theorem lead_gr (M : Blk.Model (G.rep U)) {c v} (l : G.Lead U o c v) : ∃ (x : _) (u : Fin M.b → PowerSeries C), (x, cls _ c) ∈ gr M (.refl _) ∧
    (∀ i, G.jet (x i) = PowerSeries.X ^ o * u i) ∧ (constantCoeff ∘ u, cls U v) ∈ gr M (over_centre U G) := by
  refine lead_ind l ?_ ?_
  · rintro r ⟨q, e⟩ y m
    obtain ⟨x, hx⟩ := gr_surj M (.refl _) (cls _ y)
    refine ⟨r • x, fun i => q * G.jet (x i), by rw [cls_smul _ m]; exact Submodule.smul_mem _ r hx, by simp [e, mul_assoc], ?_⟩
    rw [cls_smul (c := G.ev G.centre y) _ ((over_centre U G).mem m),
      show (constantCoeff ∘ fun i => q * G.jet (x i)) = (G.jet r).coeff o • fun i => constantCoeff (G.jet (x i)) by
        ext; simp [e, PowerSeries.coeff_X_pow_mul']]
    exact Submodule.smul_mem _ ((G.jet r).coeff o) (gr_map M (over_centre U G) m hx)
  · rintro c v c' v' l l' ⟨x, u, a, b, d⟩ ⟨x', u', a', b', d'⟩
    rw [cls_add (lead_mem l).1 (lead_mem l').1, cls_add (lead_mem l).2 (lead_mem l').2]
    exact ⟨x + x', u + u', Submodule.add_mem _ a a', by simp [b, b', mul_add], by rw [map_comp_add]; exact Submodule.add_mem _ d d'⟩

theorem spans (hp : p ≠ 2) (a : IsAlg U) (h0 : Function.Injective (cob U)) (card : Fintype.card ι = (cmType K t).card * Fintype.card n)
    {c : ι → _} {v : ι → _} (ps : ∀ j, G.InPos U (c j)) (l : ∀ j, G.Lead U o (c j) (v j)) (li : LinearIndependent C fun j => cls U (v j))
    {z} (hz : G.InPos U z) : (∃ s : ι → C, ∑ j, s j • cls U (v j) = cls U (G.ev G.centre z)) ∧
      (o = 0 → ∃ r, G.centre r ≠ 0 ∧ ∃ (s : ι → G.R) (x : _), cob (G.rep U) x + ∑ j, s j • c j = r • z) := by
  obtain ⟨M⟩ := Blk.nonempty_model hp (G.rep U)
  choose x u hx e hu using fun j => lead_gr M (l j)
  obtain ⟨y, hy⟩ := gr_surj M (.refl _) (cls _ z)
  have g := graph M (over_centre U G)
  refine (main G.jet (A := cols M.d₀ x) (B := cols (M.d₀.map G.jet) u) (z := y) (Sum.elim 0 fun _ => o) ?_ ?_ (fun f : G.far => f.1.toRingHom)
    (fun r h => G.dense r fun f m => h ⟨f, m⟩) ?_).imp ?_ ?_
  · rintro i (j | j) <;> simp [cols, e]
  · rw [cols_map]; exact g.injective hu (d_inj M (over_centre U G) h0) li
  · rintro ⟨f, far⟩; rw [cols_map]; intro i
    have g := graph M (over_fib U G f)
    have m (j) := gr_map M (over_fib U G f) (ps j).1 (hx j)
    refine (g.span_iff m (gr_map M _ hz.1 hy)).1 ((Submodule.mem_span_range_iff_exists_fun C).1 ?_)
    have r : Module.rank C (pos (G.fib U f) 0 t) = _ := a.rank_pos hp (G.isFar f far)
    have := Module.finite_of_rank_eq_nat r
    exact (Submodule.eq_of_le_of_finrank_eq (S₂ := pos (G.fib U f) 0 t) (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (ps j).2 f far))
      ((finrank_span_eq_card (g.indep m i)).trans (card.trans (Module.finrank_eq_of_rank_eq r).symm))).ge (hz.2 f far)
  · rw [cols_map]; exact (g.span_iff hu (gr_map M _ hz.1 hy)).2
  · rintro h rfl
    obtain ⟨r, ne, h⟩ := h (by ext (j | j) <;> rfl)
    obtain ⟨s, hs⟩ := ((graph M (.refl _)).span_iff hx (z := r • y) (v := r • cls _ z) (Submodule.smul_mem _ r hy)).2 h
    have m (j) := Submodule.smul_mem _ (s j) (ps j).1
    refine ⟨r, ne, s, ((cls_eq_iff (Submodule.smul_mem _ r hz.1) (Submodule.sum_mem _ fun j _ => m j)).1 ?_).imp fun _ => add_eq_of_eq_sub⟩
    simp only [Pull.cls_sum m, cls_smul _ hz.1, cls_smul _ (ps _).1, hs]

variable [Module.Finite C S] [IsLocalRing S] {D : Def K C S ν} {b : Module.Basis ι C S} (μ : S →ₐ[C] Matrix n n C) {δ : Kˣ →ₜ* Cˣ}

def tens (v : Z1 (twist (D.on (Algebra.leftMulMatrix b)) δ)) : (n → C) →ₗ[C] Coh (twist (D.on μ) δ) where
  toFun m := cls _ (app (tensorRightMap₂ ν b μ m) v.1)
  map_add' x y := by
    rw [← cls_add (((devHom_ten_leftMulMatrix D b μ x).twist δ).mem v.2) (((devHom_ten_leftMulMatrix D b μ y).twist δ).mem v.2)]
    congr 1; ext w i; simp [app, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    rw [← cls_smul _ (((devHom_ten_leftMulMatrix D b μ x).twist δ).mem v.2)]
    congr 1; ext w i; simp [app, mul_smul, Finset.smul_sum]

section
variable {μ} {μ' : S →ₐ[C] Matrix n' n' C} {x : n → C} {y : Matrix n' n C} {J : Type} [Fintype J]
  {v : J → Z1 (twist (D.on (Algebra.leftMulMatrix b)) δ)}

theorem sum_tens (s : J × n → C) : ∑ j : J × n, s j • tens μ (v j.1) (Pi.single j.2 1) = ∑ j, tens μ (v j) fun i => s (j, i) := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← map_smul, ← map_sum]; congr 1; ext i; simp [Pi.single_apply]

theorem on_inj (h0 : Function.Injective (cob (twist D.res δ))) : Function.Injective (cob (twist (D.on μ) δ)) := by
  induction e : Fintype.card n generalizing n with
  | zero => have := Fintype.card_eq_zero_iff.1 e; exact Function.injective_of_subsingleton _
  | succ k ih => obtain ⟨μ', x, y, s⟩ := exists_small D.r μ e; exact LinearDevissage.cob_injective (s.isShortExactSequence_of_small.twist δ) h0 (ih (by simp))

theorem step (s : Small D.r μ μ' x y) (h0 : Function.Injective (cob (twist D.res δ)))
    (ih : ∀ m : J → n' → C, ∑ j, tens μ' (v j) (m j) = 0 → ∀ j, m j = 0) {m : J → n → C} {z}
    (e : ∑ j, tens μ (v j) (m j) = (LinearDevissage.fst (s.isShortExactSequence_of_small.twist δ)).per.mul z) :
    ∃ a : J → C, (∀ j, a j • x = m j) ∧ ∑ j, cls _ (app (a j • D.red b) (v j).1) = z := by
  have q := s.isShortExactSequence_of_small.twist δ
  have h := ih (y *ᵥ m ·) (by
    rw [← (Pull.exact (LinearDevissage.fst q).per (LinearDevissage.snd q).per q.inj q.exact q.surj).apply_apply_eq_zero z, ← e, map_sum]
    refine Finset.sum_congr rfl fun j _ => .trans ?_ ((LinearDevissage.snd q).cls (((devHom_ten_leftMulMatrix D b μ (m j)).twist δ).mem (v j).2)).symm
    rw [LinearDevissage.app_app, prj_mul_ten b s]; rfl)
  choose a ha using fun j => (s.exact _).1 (h j)
  refine ⟨a, ha, LinearDevissage.mul_injective q (on_inj h0) ?_⟩
  rw [← e, map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [(LinearDevissage.fst q).cls (((hom_red D b _).twist δ).mem (v j).2), LinearDevissage.app_app, ← tensorRightMap_smul b s, ha]; rfl

theorem tens_inj (h0 : Function.Injective (cob (twist D.res δ))) (li : LinearIndependent C fun j => cls (twist D.res δ) (app (D.red b) (v j).1))
    (m : J → n → C) (h : ∑ j, tens μ (v j) (m j) = 0) : ∀ j, m j = 0 := by
  induction e : Fintype.card n generalizing n with
  | zero => have := Fintype.card_eq_zero_iff.1 e; exact fun _ => Subsingleton.elim _ _
  | succ k ih =>
    obtain ⟨μ', x, y, s⟩ := exists_small D.r μ e
    obtain ⟨a, ha, z⟩ := step s h0 (fun m h => ih m h (by simp)) (h.trans (map_zero _).symm)
    intro j
    rw [← ha, Fintype.linearIndependent_iff.1 li a (.trans (Finset.sum_congr rfl fun j _ => ?_) z), zero_smul]
    rw [← cls_smul _ (by simpa only [one_smul] using ((hom_red D b 1).twist δ).mem (v j).2)]
    congr 1; ext w i; simp [app, mul_smul, Finset.smul_sum]
end

theorem good (hp : p ≠ 2) (a : IsAlg D.res) {k} (ty : OfType δ k) (h0 : Function.Injective (cob (twist D.res δ))) {c : cmType K t × ν → _}
    (v : cmType K t × ν → Z1 (twist (D.on (Algebra.leftMulMatrix b)) δ))
    (h : ∀ j, G.InPos (twist (D.on (Algebra.leftMulMatrix b)) δ) (c j) ∧ G.Lead (twist (D.on (Algebra.leftMulMatrix b)) δ) o (c j) (v j).1)
    (li : LinearIndependent C fun j => cls (twist D.res δ) (app (D.red b) (v j).1)) {z} (hz : G.InPos (twist (D.on μ) δ) z) :
    (∃ m : _ → n → C, ∑ j, tens μ (v j) (m j) = cls _ (G.ev G.centre z)) ∧ (o = 0 → ∃ r, G.centre r ≠ 0 ∧
      ∃ (s : (cmType K t × ν) × n → G.R) (x : _), cob (G.rep (twist (D.on μ) δ)) x + ∑ j, s j • app (tensorRightMap₂ ν b μ (Pi.single j.2 1)) (c j.1) = r • z) := by
  classical
  have i : LinearIndependent C fun j : (cmType K t × ν) × n => tens μ (v j.1) (Pi.single j.2 1) :=
    Fintype.linearIndependent_iff.2 fun s e j => congrFun (tens_inj h0 li _ ((sum_tens s).symm.trans e) j.1) j.2
  obtain ⟨⟨s, e⟩, r⟩ := spans (ι := (cmType K t × ν) × n) hp (IsAlg.twist (Def.solv_on a μ) ty) (on_inj h0) (by simp [mul_assoc])
    (fun j => ((devHom_ten_leftMulMatrix D b μ (Pi.single j.2 1)).twist δ).inPos (h j.1).1) (fun j => ((devHom_ten_leftMulMatrix D b μ _).twist δ).lead (h j.1).2) i hz
  exact ⟨⟨_, (sum_tens s).symm.trans e⟩, r⟩

end Cramer
end ArtinAllFields.EF.LocalAtP
