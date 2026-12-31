import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.NormRelationExpansion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open Filter Expansion IsLocalRing Iwasawa
set_option linter.unusedSectionVars false

theorem form_mem {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (O : Subring R) {X Y : ι → R} (s : ι → R →+* R)
    (sO : ∀ i, ∀ a ∈ O, s i a ∈ O) (sX : ∀ i j, s i (X j) = if j = i then 0 else X j) (sY : ∀ i j, s i (Y j) = Y j)
    (dv : ∀ i a, X i ∣ a - s i a) (hX : ∀ i a, X i * a ∈ O → a ∈ O) (hY : ∀ i a, Y i * a ∈ O → a ∈ O)
    {𝔞 : Ideal R} (aX : ∀ i, X i ∈ 𝔞) (aY : ∀ i, Y i ∈ 𝔞) {c : Finset ι → R} (h : form c X Y ∈ O) :
    ∃ c', form c' X Y = form c X Y ∧ ∀ J, c' J ∈ O ∧ c' J - c J ∈ 𝔞 := by
  obtain ⟨fm, e⟩ : ∃ fm : Finset ι → (Finset ι → R) → R, ∀ I c, fm I c = ∑ J ∈ I.powerset, c J * ((∏ i ∈ J, X i) * ∏ i ∈ I \ J, Y i) :=
    ⟨_, fun _ _ => rfl⟩
  have u : ∀ c, Expansion.form c X Y = fm .univ c := fun c => by simp [e, Expansion.form, mono, Finset.compl_eq_univ_sdiff]
  suffices ∀ I c, fm I c ∈ O → ∃ c', fm I c' = fm I c ∧ ∀ J ⊆ I, c' J ∈ O ∧ c' J - c J ∈ 𝔞 by simpa [u] using this .univ c (u c ▸ h)
  intro I
  induction I using Finset.induction with
  | empty => exact fun c h => ⟨c, rfl, by simpa [e] using h⟩
  | insert i I n ih =>
    have nJ : ∀ J ∈ I.powerset, i ∉ J := fun J h m => n (Finset.mem_powerset.1 h m)
    have ins : ∀ c, fm (insert i I) c = Y i * fm I c + X i * fm I fun J => c (insert i J) := fun c => by
      simp only [e, Finset.sum_powerset_insert n, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun J h => ?_
      · rw [Finset.insert_sdiff_of_notMem _ (nJ J h), Finset.prod_insert (by simp [n])]; ring
      · rw [Finset.prod_insert (nJ J h), show insert i I \ insert i J = I \ J by grind]; ring
    intro c h
    choose q hq using fun J => dv i (c J)
    have sf : s i (fm I c) = fm I fun J => s i (c J) := by
      simp only [e, map_sum, map_mul, map_prod, sY]
      refine Finset.sum_congr rfl fun J h => ?_
      rw [Finset.prod_congr rfl fun j m => (sX i j).trans (if_neg (ne_of_mem_of_not_mem m (nJ J h)))]
    have m₁ : Y i * (fm I fun J => s i (c J)) ∈ O := by simpa [ins, sX, sY, sf] using sO i _ h
    have sp : fm (insert i I) c = Y i * (fm I fun J => s i (c J)) + X i * fm I fun J => c (insert i J) + Y i * q J := by
      rw [ins]; simp only [e, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun J _ => by linear_combination Y i * ((∏ i ∈ J, X i) * ∏ i ∈ I \ J, Y i) * hq J
    obtain ⟨b, eb, hb⟩ := ih _ (hY i _ m₁)
    obtain ⟨a, ea, ha⟩ := ih _ (hX i _ ((add_mem_cancel_left m₁).1 (sp ▸ h)))
    refine ⟨fun J => if i ∈ J then a (J.erase i) else b J, ?_, fun J l => ?_⟩
    · rw [ins, sp, ← eb, ← ea]; simp only [e]
      congr 2 <;> exact Finset.sum_congr rfl fun J h => by simp [nJ J h]
    by_cases m : i ∈ J <;> simp only [m, if_true, if_false]
    · refine (ha _ (Finset.subset_insert_iff.1 l)).imp_right fun k => ?_
      convert 𝔞.add_mem k (𝔞.mul_mem_right (q (J.erase i)) (aY i)) using 1
      rw [Finset.insert_erase m]; ring
    · refine (hb _ ((Finset.subset_insert_iff_of_notMem m).1 l)).imp_right fun k => ?_
      convert 𝔞.sub_mem k (𝔞.mul_mem_right (q J) (aX i)) using 1
      rw [← hq]; ring

variable {p : ℕ} [Fact p.Prime] {ι G Λ C : Type} [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G] [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] (E : Edge p G)

section
variable {τ : G} (a : G →ₜ* Multiplicative ℤ_[p]) (one : a τ = .ofAdd 1) (tame : ∀ d ∈ E.D, a d = 1)
include one tame

theorem exists_subst : ∃ (ε : _) (h : E.IsHom E ε), ε τ = 1 ∧ (∀ g, a g = 1 → ε g = g) ∧
    (∀ b, Iwasawa.of Λ τ - 1 ∣ b - push Λ ε b) ∧ ∀ r, (E.univ Λ τ).1 - 1 ∣ r - Edge.map h (.id Λ) r := by
  have := hG.isTopologicalGroup
  obtain ⟨z, e⟩ := (IsFiniteZpModule.subgroup (p := p) _ (Subgroup.closure {τ}).isClosed_topologicalClosure).exists_zpow
    ⟨τ, Subgroup.le_topologicalClosure _ (Subgroup.mem_closure_singleton_self _)⟩
  obtain ⟨ε, hε⟩ : ∃ ε : G →ₜ* G, ∀ g, ε g = g / z (a g) :=
    ⟨⟨.mk' (fun g => g / z (a g)) fun _ _ => by simp [mul_div_mul_comm], IsFiniteZpModule.continuous (p := p) _⟩, fun _ => rfl⟩
  have fix : ∀ g, a g = 1 → ε g = g := fun g h => by simp [hε, h]
  have k : ε τ = 1 := by simp [hε, one, e]
  have := hG.totallyDisconnectedSpace
  have kz (g) : ε (z g) = 1 := Subgroup.topologicalClosure_minimal _ (t := ε.toMonoidHom.ker)
    ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 k)) (isClosed_eq ε.continuous continuous_const) (z g).2
  have ee (g) : ε (ε g) = ε g := by conv_lhs => rw [hε g, map_div, kz, div_one]
  have ker : ∀ g, ε g = 1 → g ∈ (Subgroup.closure {τ}).topologicalClosure := fun g h => by rw [hε, div_eq_one] at h; rw [h]; exact (z _).2
  refine ⟨ε, ⟨fun d h => by rwa [fix d (tame d h)], fun d h => by rw [fix d (tame d h)]⟩, k, fix, fun b => ?_, Lead.dvd_sub_map _ ee ker⟩
  have m : b - push Λ ε b ∈ RingHom.ker (push Λ ε) := by
    rw [RingHom.mem_ker, map_sub, push_push, show ε.comp ε = ε from DFunLike.ext _ _ ee, sub_self]
  rw [ker_push] at m
  have := (augIdeal_topologicalClosure (A := Λ) {τ}).le (Ideal.span_mono (Set.image_mono ker) m)
  rwa [augIdeal, Set.image_singleton, Ideal.mem_span_singleton] at this

theorem primitive_tame : ((E.univ Λ τ).1 - 1).Primitive := by
  rintro ⟨n, h⟩
  have m : (Iwasawa.of Λ τ - 1) ^ n ∈ E.I Λ := (Bdry.algebraMap_mem_ideal (T := E.T Λ)).1 (by simpa using h)
  have := E.I_le (Λ := Λ) (J := RingHom.ker ((push (ResidueField Λ) a).toRingHom.comp (mapCoeff G (residue Λ))))
    (fun x h => by simp [(residue_eq_zero_iff x).2 h]) (fun d h _ => by simp [tame d h]) m
  simp only [RingHom.mem_ker, map_pow] at this
  have d : IsDomain (Iwasawa (ResidueField Λ) (Multiplicative ℤ_[p])) := 
    have : PComplete p (ResidueField Λ) := have := charP_residueField Λ (Fact.out : p.Prime); .of_charP
    Iwasawa.instIsDomain (p := p)
  have e : Iwasawa.of (ResidueField Λ) (a τ) = Iwasawa.of _ 1 := by simpa [sub_eq_zero] using eq_zero_of_pow_eq_zero this
  have i : Function.Injective (Iwasawa.of (ResidueField Λ) (G := Multiplicative ℤ_[p])) := Iwasawa.of_injective
  simpa [one] using i e

theorem isOver_of_mul (x : E.𝔸 Λ) (h : (((E.univ Λ τ).1 - 1) * x).IsOver) : x.IsOver := by
  obtain ⟨ε, hε, k, -, dv, -⟩ := exists_subst (Λ := Λ) E a one tame
  obtain ⟨c, h⟩ := h.eventually.exists
  refine ((Bdry.over_iff (c := c) (m := c)).2 fun n => ?_).isOver
  obtain ⟨b, m⟩ := Bdry.over_iff.1 h n
  obtain ⟨q, e⟩ := dv b
  have s := (Edge.extends_map (.id Λ) hε).mem_pow m
  replace s : algebraMap _ (E.𝔸 Λ) (push Λ ε b) ∈ E.𝕀 Λ ^ (n + 1) :=
    (Ideal.mul_unit_mem_iff_mem _ ((Bdry.isUnit_inv.map (Edge.map hε (.id Λ))).pow (c * n + c))).1 (by simpa [k] using s)
  have I : E.𝕀 Λ ^ (n + 1) = (maximalIdeal (Iwasawa Λ E.D₀) ^ (n + 1)).map ((algebraMap _ (E.𝔸 Λ)).comp (push Λ E.incl₀).toRingHom) := by
    rw [Ideal.map_pow, ← Ideal.map_map, ← Edge.I_eq_map (Λ := Λ) (E := E)]; rfl
  refine ⟨q, I.ge (E.mem_of_primitive_mul' _ (primitive_tame E a one tame) (I.le ?_))⟩
  convert Ideal.add_mem _ m (Ideal.mul_mem_right (Bdry.inv _ _ ^ (c * n + c)) _ s) using 1
  have := congrArg (algebraMap _ (E.𝔸 Λ)) e
  simp only [map_sub, map_mul, map_one] at this
  rw [Edge.coe_univ]; linear_combination Bdry.inv _ _ ^ (c * n + c) * this
end

theorem exists_over {τ φ : ι → G} (tame : ∀ k : ι ⊕ ι, ∃ a : G →ₜ* Multiplicative ℤ_[p],
      a (k.elim τ φ) = .ofAdd 1 ∧ (∀ j ≠ k, a (j.elim τ φ) = 1) ∧ ∀ d ∈ E.D, a d = 1)
    {Θ : E.𝔸 Λ} (h : Θ.IsOver) {c} (e : Θ = Expansion.form c (fun i => (E.univ Λ (τ i)).1 - 1) fun i => 1 - E.univ Λ (φ i))
    {R : Type} [CommRing R] (x : E.𝔸 Λ →+* R) (xτ : ∀ i, x (E.univ Λ (τ i)) = 1) (xφ : ∀ i, x (E.univ Λ (φ i)) = 1) :
    ∃ c', (Θ = Expansion.form c' (fun i => (E.univ Λ (τ i)).1 - 1) fun i => 1 - E.univ Λ (φ i)) ∧ ∀ J, (c' J).IsOver ∧ x (c' J) = x (c J) := by
  choose a one other tame using tame
  choose ε hε k fix _ dv using fun i => exists_subst (Λ := Λ) (τ := τ i) E _ (one (.inl i)) (tame _)
  subst e
  obtain ⟨c', e, m⟩ := form_mem (Bdry.dagger (E.I Λ) (E.T Λ)).toSubring (X := fun i => (E.univ Λ (τ i)).1 - 1) (Y := fun i => 1 - E.univ Λ (φ i))
    (fun i => Edge.map (hε i) (.id Λ)) (fun i _ => Edge.isOver_map _ _)
    (fun i j => by split_ifs with n; simp [n, k]; simp [fix i (τ j) (other _ (.inl j) (by simpa))])
    (fun i j => by simp [fix i (φ j) (other _ (.inr j) (by simp))]) dv (fun i => isOver_of_mul E _ (one (.inl i)) (tame _))
    (fun i x m => isOver_of_mul E _ (one (.inr i)) (tame _) x (by rw [← neg_sub, neg_mul]; exact Subring.neg_mem _ m))
    (𝔞 := RingHom.ker x) (fun i => by rw [RingHom.sub_mem_ker_iff, xτ, map_one]) (fun i => by rw [RingHom.sub_mem_ker_iff, xφ, map_one]) h
  exact ⟨c', e.symm, fun J => (m J).imp_right (RingHom.sub_mem_ker_iff x).1⟩

theorem val_form {A : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A]
    [IsUltrametricDist A] {j : Λ →+* A} (hj : IsPoint j) (τ φ : ι → G) {c : Finset ι → E.𝔸 Λ} (h : ∀ J, (c J).IsOver) : ∀ᶠ χ in E.near C,
    E.val j (Expansion.form c (fun i => (E.univ Λ (τ i)).1 - 1) fun i => 1 - E.univ Λ (φ i)) χ =
      Expansion.form (fun J => E.val j (c J) χ) (fun i => algebraMap C A (χ (τ i)) - 1) fun i => 1 - algebraMap C A (χ (φ i)) := by
  let m := mono (fun i => Iwasawa.of Λ (τ i) - 1) fun i => 1 - Iwasawa.of Λ (φ i)
  filter_upwards [E.val_sum hj .univ fun J _ => (h J).mul (Bdry.isOver_algebraMap (m J)),
    eventually_all.2 fun J => E.val_mul hj (h J) (Bdry.isOver_algebraMap (m J)), E.val_algebraMap hj] with χ a b c
  have v : ∀ g, hj.evHom χ (Iwasawa.of Λ g) = algebraMap C A (χ g) := fun g => ev_of j g χ
  simp only [b, c, show ∀ J, ev j (m J) χ = hj.evHom χ (m J) from fun _ => rfl] at a
  simpa only [m, mono, Expansion.form, map_mul, map_prod, map_sub, map_one, v, Edge.coe_univ] using a

end ArtinSoluble.L.Purity₂.Tr
