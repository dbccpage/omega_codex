import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.PrincipalSeriesModel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.WeightSteps

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂ GeneralLinearForms.Newforms Least.SphericalNewform
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GodementJacquet (ip)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry NormalisedPrincipalSeries)
namespace Weight
variable {n m k : ℕ}

def app {H H' : Type} (T : (H → ℂ) →ₗ[ℂ] H' → ℂ) : Fam H n k →ₗ[ℂ] Fam H' n k where
  toFun := (T.restrictScalars ℝ).compAlternatingMap
  map_add' _ _ := AlternatingMap.ext fun _ => T.map_add _ _
  map_smul' _ _ := AlternatingMap.ext fun _ => T.map_smul _ _
theorem sum_apply {H ι : Type} [Fintype ι] (Φ : ι → Fam H n k) (x) : (∑ i, Φ i) x = ∑ i, Φ i x :=
  map_sum (AddMonoidHom.mk' (fun Φ : Fam H n k => Φ x) fun _ _ => rfl) ..

theorem sort (L : List CharacterEntry) : ∃ L', L.Perm L' ∧ ∀ i < L.length, L'.getD i 0 ∈ L ∧ (Odd (L'.getD i 0).1 ↔ L.length ≤ i + L.countP fun x => Odd x.1) := by
  have p := (List.filter_append_perm (fun x : CharacterEntry => Odd x.1) L).symm.trans List.perm_append_comm
  have l := p.length_eq
  refine ⟨_, p, fun i hi => ⟨p.mem_iff.2 (by rw [List.getD_eq_getElem _ _ (l ▸ hi)]; exact List.getElem_mem _), ?_⟩⟩
  rw [List.getD_eq_getElem _ _ (l ▸ hi), List.getElem_append, List.countP_eq_length_filter]
  rw [List.length_append] at l
  split_ifs with h
  · exact iff_of_false (by simpa using (List.mem_filter.1 (List.getElem_mem h)).2) (by omega)
  · exact iff_of_true (of_decide_eq_true (List.mem_filter.1 (List.getElem_mem (l := L.filter fun x => Odd x.1) _)).2) (by omega)

variable [AdeleTopologyProperties ℚ] {F : CuspEigenformOfRank ℚ m} (X : Setup F)
def fm (k) (𝔫 : Pl ℚ →₀ ℕ) : Submodule ℂ (Fam (G ℚ (m + 1)) (m + 1) k) where
  carrier := {Φ | IsFam (infinitePlaceEmbedding _ X.er) Φ ∧ ∀ x, Φ x ∈ lev F 𝔫}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ => zero_mem _⟩
  add_mem' a b := ⟨fun o x g h => congrArg₂ (· + ·) (a.1 o x g h) (b.1 o x g h), fun x => add_mem (a.2 x) (b.2 x)⟩
  smul_mem' c _ a := ⟨fun o x g h => congrArg (c • ·) (a.1 o x g h), fun x => Submodule.smul_mem _ c (a.2 x)⟩
theorem forms_eq_classForms (𝔫) : Forms F k 𝔫 = fm X k 𝔫 :=
  Set.ext fun _ => and_congr ⟨fun h => h _ _, fun h _ e => X.j_eq e ▸ h⟩ (forall_congr' fun _ => mem_lev.symm)

theorem old (j) : ∃ ν : Fin (count m j) → G ℚ (m + 1) →₀ ℂ, ∀ k, Set.BijOn (fun θ : Fin (count m j) → _ => ∑ i, app (actLinearMap₄ (ν i)) (θ i)) {θ | ∀ i, θ i ∈ fm X k X.𝔠} (fm X k (X.𝔠 + j)) := by
  obtain ⟨ν, n, o⟩ := X.full.choose_spec.old j
  replace o := o _ (Base.stable F)
  have c (θ : Fin (count m j) → G ℚ (m + 1) → ℂ) (x g) : (∑ i, act (ν i) (θ i)) (g * infinitePlaceEmbedding _ X.er x) = (∑ i, act (ν i) fun g => θ i (g * infinitePlaceEmbedding _ X.er x)) g := by
    simp only [Finset.sum_apply, j_eq, act_mul_infiniteEmbedding fun y hy => (n _ y hy).1]
  have e (k) (θ : Fin (count m j) → Fam _ (m + 1) k) (x) : (∑ i, app (actLinearMap₄ (ν i)) (θ i)) x = ∑ i, act (ν i) (θ i x) := sum_apply ..
  refine ⟨ν, fun k => ⟨fun θ h => ⟨fun o x g u => ?_, fun x => e .. ▸ mem_lev.2 (o.1 fun i => mem_lev.1 ((h i).2 x))⟩, fun θ h θ' h' z => funext fun i => AlternatingMap.ext fun x =>
    congrFun (o.2.1 (fun i => mem_lev.1 ((h i).2 x)) (fun i => mem_lev.1 ((h' i).2 x)) ((e ..).symm.trans ((DFunLike.congr_fun z x).trans (e ..)))) i, fun Ψ h => ?_⟩⟩
  · simp only [e, c, fun i g => (h i).1 o x g u]
  let N := Submodule.pi Set.univ fun _ : Fin (count m j) => lev F X.𝔠
  obtain ⟨P, hP⟩ := ((∑ i, (actLinearMap₄ (ν i)).comp (.proj i)).domRestrict N).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun a b z =>
    Subtype.ext (o.2.1 (fun i => mem_lev.1 (a.2 i trivial)) (fun i => mem_lev.1 (b.2 i trivial)) (by simpa [actLinearMap₄] using z)))
  have r (x) : ∑ i, act (ν i) ((P (Ψ x)).1 i) = Ψ x := by
    obtain ⟨θ, a, b⟩ := o.2.2 (mem_lev.1 (h.2 x))
    rw [show P (Ψ x) = ⟨θ, fun i _ => mem_lev.2 (a i)⟩ by simpa [← b, actLinearMap₄] using LinearMap.congr_fun hP ⟨θ, fun i _ => mem_lev.2 (a i)⟩]; exact b
  have a (x i) := mem_lev.1 ((P (Ψ x)).2 i trivial)
  refine ⟨fun i => app (.proj i ∘ₗ N.subtype ∘ₗ P) Ψ, fun i => ⟨fun y x g u => congrFun (congrFun (o.2.1 (x₁ := fun i g => (P (Ψ x)).1 i (g * infinitePlaceEmbedding _ X.er y))
    (fun i => ⟨V_tr (a x i).1 _, j_eq X y ▸ level_translate_infiniteEmbedding (a x i).2 _⟩) (a _) (funext fun g => ?_)) i) g, fun x => mem_lev.2 (a x i)⟩, AlternatingMap.ext fun x => (e ..).trans (r x)⟩
  beta_reduce; rw [← c, r, r, h.1 y x g u]

def pr (Φ Ψ : Fam (G ℚ n) n k) : ℂ := ∑ I : Fin k → Fin n, ip (Φ fun a => Pi.single (I a) 1) (Ψ fun a => Pi.single (I a) 1)

variable {X} {L T} (M : Model X L T)
include M
theorem orth (h : St_mean) (m0 : 0 < m) {Ψ} (a : Ψ ∈ fm X k X.𝔠) (z : Ψ ≠ 0) : ∃ S : Fam _ (m + 1) k, (IsFam (MonoidHom.id _) S ∧ ∀ x, S x ∈ NormalisedPrincipalSeries L) ∧ pr (app T S) Ψ ≠ 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 z
  obtain ⟨s, hs, i⟩ := M.orth _ (a.2 y) hy
  obtain ⟨ν, hν⟩ := s_ArchimedeanRankinSelberg_existsUnitaryProbabilityMeasure ℝ (m + 1)
  obtain ⟨h1, h2⟩ := h m F X m0 ν k y hν
  obtain ⟨S, s1, s2⟩ := h1 L s hs
  obtain ⟨h2, h3⟩ := h2 _ (M.mem s hs).1.1
  have e (x) : app T S x = Least.mean ν (infinitePlaceEmbedding _ X.er) y (T s) x := by
    obtain ⟨u, u1, u2, u3⟩ := h2 x
    exact (M.mean s hs _ (s2 x).1 ν _ u u2 (congrFun u3) (congrFun (s2 x).2)).symm.trans u1
  refine ⟨S, ⟨s1, fun x => (s2 x).1⟩, ?_⟩
  simp only [pr, e, h3 _ Ψ ((forms_eq_classForms X _).ge a)]
  exact mul_ne_zero (Nat.cast_ne_zero.2 k.factorial_ne_zero) i

end Weight
open Weight
theorem s_weight (h17 : St_sort) (h18 : St_low) (h19 : St_mean) : St_weight := fun m F X m0 im => by
  obtain ⟨L, p, l⟩ := sort X.L
  obtain ⟨_, _, cs, md⟩ := X.mdl
  obtain ⟨T, M⟩ := model X cs (h17 m F X m0 im L _ p md)
  rw [X.length] at l
  obtain ⟨z, S, hS, ⟨x, hx⟩, u⟩ := h18 _ _ _ L X.sd (X.length ▸ List.countP_le_length) fun i hi => ⟨im _ (Multiset.mem_map_of_mem _ (l i hi).1), (l i hi).2⟩
  have a : app T S ∈ fm X _ X.𝔠 := ⟨fun o x g h => (M.tr _ (hS.2 x) o g).trans (congrFun (congrArg T (funext fun y => hS.1 o x y h)) g), fun x => (M.mem _ (hS.2 x)).1⟩
  have h0 : app T S ≠ 0 := fun z => M.ne _ (hS.2 x) hx (DFunLike.congr_fun z x)
  have one := line_of a h0 (pr (app T S)) (fun Ψ b z => by_contra fun n => by
    obtain ⟨S', s, i⟩ := orth M h19 m0 b n
    obtain ⟨c, rfl⟩ := u S' s
    exact i (by rw [← mul_zero c, ← z, map_smul, pr, pr, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => formsInner_smul_left c)) fun Ψ b c => by
      rw [pr, pr, pr, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => formsInner_sub_smul_right (a.2 _).1 (b.2 _).1 (a.2 _).1 c
  refine ⟨fun j => ?_, fun k 𝔫 Ψ b n => ?_⟩
  · obtain ⟨ν, o⟩ := old X j
    have sm (c : ℂ) := Submodule.smul_mem _ c a
    have li : LinearIndependent ℂ fun i => app (actLinearMap₄ (ν i)) (app T S) := Fintype.linearIndependent_iffₛ.2 fun b b' z i =>
      smul_left_injective ℂ h0 (congrFun ((o _).2.1 (fun i => sm (b i)) (fun i => sm (b' i)) (by simpa only [map_smul] using z)) i)
    rw [Set.finrank, forms_eq_classForms X, Submodule.span_eq, ← Fintype.card_fin (count m j), ← finrank_span_eq_card li]
    refine congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) (Submodule.ext fun Ψ => ?_)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun h => ?_, fun ⟨b, z⟩ => z ▸ by simpa only [map_smul, SetLike.mem_coe] using (o _).1 fun i => sm (b i)⟩
    obtain ⟨θ, t, rfl⟩ := (o _).2.2 h
    choose b z using fun i => one _ (t i)
    exact ⟨b, by simp only [z, map_smul]⟩
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 n
  obtain ⟨j, rfl⟩ := exists_add_of_le ((X.full.choose_spec.least _ (Base.stable F) ((Submodule.ne_bot_iff _).2 ⟨_, (b.2 y).1, hy⟩) _).1 ⟨_, (b.2 y).1, hy, (b.2 y).2⟩)
  obtain ⟨ν, o⟩ := old X j
  obtain ⟨θ, t, rfl⟩ := (o k).2.2 (forms_eq_classForms X _ ▸ b)
  refine ⟨by_contra fun e => n (Finset.sum_eq_zero fun i _ => ?_), le_self_add⟩
  rw [show θ i = 0 from by_contra fun n => let ⟨S, s, i⟩ := orth M h19 m0 (t i) n; i (by simp [z k e S s, pr, ip]), map_zero]

end GeneralLinearForms.Least
