import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.DiscreteSeriesSupports
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

namespace SegmentsLc
open BoundedParameterInverseRoots ParameterBijection JacquetInducedEmbedding JacquetExponents
open LanglandsClassification (geometric jacquet_pull faithful order_central exponent_ne)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}
  {n m m' k : ℕ} {h : m + m' = n} {π π' : Irr v n} {τ : Irr v m} {τ' : Irr v m'} {σ σ' : CompletionLanglandsSubgroup t → ℂ} {x y : ℝ} {S : Multiset (Σ d, Irr v d)} {c : ℂ}

variable (L τ τ') in
def Apart : Prop := ∀ i j c₁ c₂, i + j = m → 0 < j → τ.Exponent L i c₁ → τ'.Exponent L j c₂ → order v (τ.central L.ϖ) ≠ order v c₁ + order v c₂

theorem top' {π : Adm v n} {ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} (j : π.IsJacquet h τ τ' ℓ) (hf : ∀ y ≠ 0, ∃ g, ℓ (π.ρ g y) ≠ 0) (a : Apart L τ τ') {J : Type} [AddCommGroup J] [Module ℂ J]
    {l : π.V →ₗ[ℂ] J} (H : π.Eigenmap L m (τ.central L.ϖ) l) (y) (hy : ℓ y = 0) : l y = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => by_contra fun z => ?_
  obtain ⟨e, he⟩ := π.exists_level y
  obtain ⟨y', d, d'⟩ := vector (e := e) (E := π.fixed e ⊓ LinearMap.ker ℓ) (eigenmap_comp H f)
    (fun y i => ⟨i.1, π.T_fixed e L m y, (apply_T (eigenmap_of_jacquet L j) i.1).trans (smul_eq_zero_of_right _ i.2)⟩) ⟨y, ⟨he, hy⟩, z⟩
  obtain ⟨i, j, c₁, c₂, e, r, s, s', u⟩ := geometric j hf (by omega) d'
  exact a _ _ _ _ e (u rfl d.2) s s' r
theorem iso_of_apart (s : Apart L τ τ') (a : π.Embeds h τ τ') (b : π'.Embeds h τ τ') : π.Iso π' := by
  obtain ⟨⟨ℓ, z, j⟩, ℓ', z', j'⟩ := And.intro a b
  obtain ⟨⟨I, l, b⟩, A⟩ := s_induced L n m m' h τ τ'
  obtain ⟨f, d⟩ := (A I l b).frobenius _ ℓ j
  obtain ⟨f', d'⟩ := (A I l b).frobenius _ ℓ' j'
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 z
  let p := I.proj (Adm.mapSub f' ⊤)
  by_cases c : (p.comp f).toLinearMap = 0
  · obtain ⟨r, hr⟩ := exists_factor f'.toLinearMap .id ((injective_iff_map_eq_zero _).1
      (π'.injective (f'.isIntertwining _ _) fun i => z' (LinearMap.ext fun y => (d' y).symm.trans ((congrArg l congr($i y)).trans (map_zero l)))))
    have k y : f' (r (f y)) = f y := ((I.proj_eq_zero _).1 congr($c y)).elim fun y' i => i.2 ▸ congrArg f' (hr y')
    exact Irr.iso_of_ne_zero (f := r ∘ₗ f.toLinearMap) (fun g y => (congrArg r (show f _ = f' (π'.ρ g (r (f y))) by rw [f.isIntertwining, f'.isIntertwining, k])).trans (hr _))
      fun i => hy (by rw [← d, ← k, show r (f y) = 0 from congr($i y), map_zero, map_zero]; rfl)
  · obtain ⟨r, hr⟩ := exists_factor (p.comp f).toLinearMap ℓ fun y i => by rw [(injective_iff_map_eq_zero _).1 (π.injective ((p.comp f).isIntertwining _ _) c) y i, map_zero]
    obtain ⟨y', e⟩ := j'.surjective z' (ℓ y)
    have e' : p (f y) = p (f y - f' y') := by rw [map_sub, show p (f' y') = 0 from (I.proj_eq_zero _).2 ⟨y', trivial, rfl⟩, sub_zero]
    let S := Adm.comapSub p (Adm.mapSub (p.comp f) ⊤)
    have H := eigenmap_of_jacquet L j
    have k g u (w : S.toSubmodule) (i : p (f u) = p w) : (r ∘ₗ (p.comp (I.incl S)).toLinearMap) ((I.sub S).ρ g w) = ℓ (π.ρ g u) :=
      (congrArg r (show p (I.ρ g w) = p (f (π.ρ g u)) by rw [f.isIntertwining, p.isIntertwining, p.isIntertwining, i])).trans (hr _)
    have k' u (w : S.toSubmodule) (i : p (f u) = p w) : (r ∘ₗ (p.comp (I.incl S)).toLinearMap) w = ℓ u := (congrArg r i.symm).trans (hr _)
    refine absurd ((k' y ⟨_, y, trivial, e'⟩ e').symm.trans (top' (jacquet_pull (A I l b).value.1 (I.incl S)) (faithful b _ (I.incl_injective S)) s ⟨H.1, fun w => ?_⟩ _ ?_)) hy
    · obtain ⟨u, -, i⟩ := w.2
      simpa only [k _ u w i, k' u w i] using H.2 u
    · exact (map_sub l _ _).trans (by rw [d, d', e, sub_self])

omit [AdeleTopologyProperties K] in
theorem order_embeds (e : π.Embeds h τ τ') (z) : order v (π.central z) = order v (τ.central z) + order v (τ'.central z) := by
  rw [e.central, order_mul (τ.central_ne_zero z) (τ'.central_ne_zero z)]

omit [AdeleTopologyProperties K] in
theorem order_support (s : π.Support S) (z) (r : ℝ) (b : ∀ ρ ∈ S, 0 < r * (order v (ρ.2.central z) - ρ.1 * x)) : 0 < r * (order v (π.central z) - n * x) := by
  induction s with
  | cusp ρ => exact b ⟨_, ρ⟩ (Multiset.mem_singleton_self _)
  | step h π τ τ' S S' e _ _ i i' =>
    have := add_pos (i fun ρ m => b ρ (Multiset.mem_add.2 (.inl m))) (i' fun ρ m => b ρ (Multiset.mem_add.2 (.inr m)))
    rw [order_embeds e, ← h]
    push_cast
    linarith

variable (H : Ctx L R a ε par)
include H
theorem pure (i : Eff σ) (e : par π = nu x * σ) : π.Pure L x := (H.built.slopes n π x).1.2 (slopes_single.2 (by rwa [e, nu_neg_mul]))
theorem nu_inj (i : Irred σ) (i' : Irred σ') (e : nu x * σ = nu y * σ') : x = y ∧ σ = σ' := by
  obtain rfl : x = y := (slopes_mem (T := {y}) (φ := nu x * σ) (s_slopes H.set.place) (slopes_single.2 (by rw [nu_neg_mul]; exact i.1))
    fun z => Cuspidal.UnitaryCharacterTheory.ne_zero i (by rw [← nu_neg_mul x σ, z, mul_zero])).1 (slopes_single.2 (by rw [e, nu_neg_mul]; exact i'.1))
  exact ⟨rfl, by rw [← nu_neg_mul x σ, e, nu_neg_mul]⟩
theorem rank_eq (e : par π = par τ) : n = m := by
  exact_mod_cast (((s_slopes H.set.place).1 _ _).1 (H.built.bijection.parameter π)).1.symm.trans (e ▸ (((s_slopes H.set.place).1 _ _).1 (H.built.bijection.parameter τ)).1)
theorem exists_par (i : Irred σ) (x : ℝ) : ∃ (n : ℕ) (π : Irr v n), par π = nu x * σ := by
  obtain ⟨n, z, e⟩ := slopes_rank (φ := nu x * σ) (S := {x}) (s_slopes H.set.place) (slopes_single.2 (by rw [nu_neg_mul]; exact i.1))
    fun z => Cuspidal.UnitaryCharacterTheory.ne_zero i (by rw [← nu_neg_mul x σ, z, mul_zero])
  exact ⟨n, H.built.bijection.surjective _ z e⟩

theorem fill {σ₁ σ₂ : CompletionLanglandsSubgroup t → ℂ} {x₁ x₂ : ℝ} {k₁ k₂ : ℕ} (i : Irred σ) (i₁ : Irred σ₁) (i₂ : Irred σ₂) (e : seg σ₁ x₁ k₁ + seg σ₂ x₂ k₂ = seg σ x k) (l : x₂ < x₁) :
    σ₁ = σ ∧ σ₂ = σ ∧ k = k₁ + k₂ + 1 ∧ x₁ + k₁ / 2 = x + k / 2 ∧ x₂ - k₂ / 2 = x - k / 2 := by
  have c : k = k₁ + k₂ + 1 := by have := congrArg Multiset.card e; simp [seg] at this; omega
  have m {σ' : CompletionLanglandsSubgroup t → ℂ} {x' k'} (i' : Irred σ') (le : seg σ' x' k' ≤ seg σ x k) (j : ℕ) (hj : j ≤ k') : σ' = σ ∧ ∃ r ≤ k, x' + k' / 2 - j = x + k / 2 - (r : ℕ) := by
    obtain ⟨r, b, d⟩ := Multiset.mem_map.1 (Multiset.mem_of_le le (Multiset.mem_map_of_mem _ (Multiset.mem_range.2 (Nat.lt_succ_of_le hj))))
    exact ⟨(nu_inj H i i' d).2.symm, r, Nat.le_of_lt_succ (Multiset.mem_range.1 b), (nu_inj H i i' d).1.symm⟩
  obtain ⟨rfl, r₁, -, e₁⟩ := m i₁ (e ▸ Multiset.le_add_right ..) 0 k₁.zero_le
  obtain ⟨rfl, r₂, -, e₂⟩ := m i₂ (e ▸ Multiset.le_add_left ..) 0 k₂.zero_le
  obtain ⟨-, r, b, e₃⟩ := m i₂ (e ▸ Multiset.le_add_left ..) k₂ le_rfl
  push_cast at e₁ e₂
  have d := (Multiset.nodup_add.1 (e ▸ show (seg σ₂ x k).Nodup from (Multiset.nodup_range _).map fun j j' z => by simpa using (nu_inj H i i z).1)).2.2
  have d' (j j' : ℕ) (b : j ≤ k₁) (b' : j' ≤ k₂) : r₁ + j ≠ r₂ + j' := fun z => Multiset.disjoint_left.1 d (Multiset.mem_map_of_mem _ (Multiset.mem_range.2 (Nat.lt_succ_of_le b)))
    (Multiset.mem_map.2 ⟨j', Multiset.mem_range.2 (Nat.lt_succ_of_le b'), congrArg (fun y : ℝ => nu y * σ₂) (by
      have : (r₁ + j : ℝ) = r₂ + j' := by exact_mod_cast z
      linarith)⟩)
  have : r = r₂ + k₂ := by exact_mod_cast (by linarith : (r : ℝ) = r₂ + k₂)
  have : 2 * r₁ + k₁ < 2 * r₂ + k₂ := by exact_mod_cast (by linarith : (2 * r₁ + k₁ : ℝ) < 2 * r₂ + k₂)
  have := d' 0 (r₁ - r₂) k₁.zero_le
  have := fun z => d' (r₂ - r₁) 0 z k₂.zero_le
  obtain rfl : r₁ = 0 := by omega
  obtain rfl : r = k := by omega
  exact ⟨rfl, rfl, c, by linarith, by linarith⟩

variable (P : St_parts t)
include P
theorem of_decay (b : π.Pure L x) (d : ∀ j c, 0 < j → j < n → π.Exponent L j c → j * x < order v c) : ∃ σ k, Irred σ ∧ NoMonodromy σ ∧ par π = nu x * σ * sym k := by
  obtain ⟨π₀, tw⟩ := π.exists_twist (-x)
  obtain ⟨σ, k, i, u, e⟩ := (P.irred _).1 ((H.built.bijection.discrete π₀).1 (((s_decay L).discrete n π₀).2 ⟨by simpa using pure_twist tw b, fun j c z z' e => by
    obtain ⟨c', e', s⟩ := exponent_twist tw e
    simpa [s] using d j c' z z' e'⟩))
  exact ⟨σ, k, i, u, by rw [mul_assoc, ← e, H.built.bijection.twist _ _ _ tw, nu_mul_neg]⟩

variable (i : Irred σ) (u : NoMonodromy σ)
include i u
section
variable (e : par π = nu x * σ * sym k)
include e
theorem centre : order v (π.central L.ϖ) = n * x := order_central (pure H ((P.irred _).2 ⟨σ, k, i, u, rfl⟩).1 (e.trans (mul_assoc ..)))
theorem decay {j : ℕ} (z : 0 < j) (z' : j < n) (b : π.Exponent L j c) : j * x < order v c := by
  obtain ⟨π₀, tw⟩ := π.exists_twist (-x)
  obtain ⟨c', e', s⟩ := exponent_twist (twist_symm tw) b
  simpa [s] using (((s_decay L).discrete n π₀).1 ((H.built.bijection.discrete π₀).2 ((P.irred _).2 ⟨σ, k, i, u, by
    rw [H.built.bijection.twist _ _ _ tw, e, mul_assoc, nu_neg_mul]⟩))).2 j c' z z' e'
theorem length [Footing] (s : π.Supercuspidal) : k = 0 := by simpa [seg] using congrArg Multiset.card (support H P i u e (.cusp π s))
theorem blocks [Footing] (b : π.Embeds h τ τ') : (x + k / 2 < y → order v (τ.central L.ϖ) < m * y) ∧ (y < x - k / 2 → m' * y < order v (τ'.central L.ϖ)) := by
  obtain ⟨S, s⟩ := exists_support L τ
  obtain ⟨S', s'⟩ := exists_support L τ'
  have f ρ (r : ρ ∈ S + S') : ∃ j : ℕ, (j : ℝ) ≤ k ∧ (0 : ℝ) < ρ.1 ∧ order v (ρ.2.central L.ϖ) = ρ.1 * (x + k / 2 - j) := by
    obtain ⟨j, c, d⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (support H P i u e (.step h π τ τ' S S' b s s')).le (Multiset.mem_map_of_mem _ r))
    exact ⟨j, by exact_mod_cast Nat.le_of_lt_succ (Multiset.mem_range.1 c), by exact_mod_cast ρ.2.pos, order_central (pure H i.1 d.symm)⟩
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have := order_support (x := y) s L.ϖ (-1) fun ρ r => by
      obtain ⟨j, c, d, e⟩ := f ρ (Multiset.mem_add.2 (.inl r))
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      rw [e]; nlinarith
    linarith
  · have := order_support (x := y) s' L.ϖ 1 fun ρ r => by
      obtain ⟨j, c, d, e⟩ := f ρ (Multiset.mem_add.2 (.inr r))
      rw [e]; nlinarith
    linarith
end

theorem apart [Footing] (e : par τ = nu x * σ * sym k) (s : τ'.Supercuspidal) (b : τ'.Pure L y) (l : y < x - k / 2) : Apart L τ τ' := fun r j c₁ c₂ w z d d' => by
  obtain rfl : j = m' := (show j ≤ m' from d'.1).eq_or_lt.resolve_right fun z' => ((s_decay L).supercuspidal _ τ').1 s j c₂ z z' d'
  rw [(b _ _ d').2 rfl]
  rcases r.eq_zero_or_pos with rfl | z'
  · obtain rfl : j = m := by omega
    rw [(exponent_zero τ).1 d, order_one, centre H P i u e, zero_add]
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    exact (mul_lt_mul_of_pos_left (by linarith) (by exact_mod_cast z)).ne'
  · obtain ⟨α, β, f, g⟩ := s_jacquet L m r j w τ c₁ z' z d
    rw [order_embeds f, (exponent_top α).1 g]
    exact (add_lt_add_right ((blocks H P i u e f).2 l) _).ne'

theorem step [Footing] (e : par π = nu x * σ * sym (k + 1)) : ∃ (m m' : ℕ) (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m'), π.Embeds h τ τ' ∧
    par τ = nu (x + 1 / 2 : ℝ) * σ * sym k ∧ par τ' = nu (x - (k + 1) / 2 : ℝ) * σ := by
  have F : {p : ℕ × ℂ | 0 < p.1 ∧ p.1 < n ∧ π.Exponent L p.1 p.2}.Finite :=
    ((Set.finite_Iic n).prod ((Set.finite_Iic n).biUnion fun k _ => finite (L := L) π k)).subset fun p a => ⟨a.2.2.1, Set.mem_biUnion a.2.2.1 a.2.2⟩
  obtain ⟨⟨m, c⟩, ⟨pos, lt, b⟩, min⟩ := Set.exists_min_image _ (fun p => toLex (order v p.2 / p.1, p.1)) F (by_contra fun z =>
    (length H P i u e (((s_decay L).supercuspidal _ π).2 fun j c a b d => z ⟨(j, c), a, b, d⟩)).not_gt k.succ_pos)
  obtain ⟨y, hy⟩ : ∃ y, order v c / m = y := ⟨_, rfl⟩
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 pos
  have hc : order v c = m * y := hy ▸ (mul_div_cancel₀ _ m0.ne').symm
  have A j c' (z : 0 < j) (z' : j < n) (d : π.Exponent L j c') : j * y ≤ order v c' ∧ (j < m → j * y < order v c') := by
    rw [← le_div_iff₀' (Nat.cast_pos.2 z), ← lt_div_iff₀' (Nat.cast_pos.2 z), ← hy]
    exact (Prod.Lex.toLex_le_toLex.1 (min (j, c') ⟨z, z', d⟩)).elim (fun b => ⟨b.le, fun _ => b⟩) fun b => ⟨b.1.le, fun d => absurd b.2 d.not_ge⟩
  obtain ⟨m', h⟩ : ∃ m', m + m' = n := ⟨n - m, by dsimp at lt; omega⟩
  obtain ⟨τ, τ', em, d⟩ := s_jacquet L n m m' h π c pos (by dsimp at lt; omega) b
  have s := s_stages L n m m' h π τ τ' em
  have m1 : (0 : ℝ) < m' := Nat.cast_pos.2 τ'.pos
  have key {r} {α : Irr v r} {w : ℝ} (f : order v (α.central L.ϖ) = r * w) (g : ∀ j c, 0 < j → j < r → α.Exponent L j c → j * w < order v c) :=
    of_decay H P (π := α) (x := w) (fun j c d => by
      rcases (show j ≤ r from d.1).eq_or_lt with rfl | l
      · simp [(exponent_top α).1 d, f]
      · refine ⟨j.eq_zero_or_pos.elim (fun z => ?_) fun z => (g j c z l d).le, fun z => absurd z l.ne⟩
        subst z
        simp [(exponent_zero α).1 d, order_one]) g
  obtain ⟨y', hy'⟩ : ∃ y', order v (τ'.central L.ϖ) = m' * y' := ⟨_, (mul_div_cancel₀ _ m1.ne').symm⟩
  have l : y' < y := by
    have a := decay H P i u e pos lt b
    have a' := centre H P i u e
    rw [order_embeds em, ← (exponent_top τ).1 d, hy', hc, ← h] at a'
    rw [hc] at a
    have := lt_of_mul_lt_mul_left a m0.le
    push_cast at a'
    exact lt_of_mul_lt_mul_left (by nlinarith) m1.le
  have B j c' (z : 0 < j) (z' : j < m') (d' : τ'.Exponent L j c') : j * y ≤ order v c' := by
    simpa [order_mul (exponent_ne d) (exponent_ne d'), hc, add_mul] using (A _ _ (by omega) (by omega) (s.2 j c c' d d')).1
  obtain ⟨σ₁, k₁, i₁, u₁, e₁⟩ := key ((exponent_top τ).1 d ▸ hc) fun j c' z z' d' => (A j c' z (by omega) (s.1 j c' d')).2 z'
  obtain ⟨σ₂, k₂, i₂, u₂, e₂⟩ := key hy' fun j c' z z' d' => (mul_lt_mul_of_pos_left l (Nat.cast_pos.2 z)).trans_le (B j c' z z' d')
  obtain ⟨S, a⟩ := exists_support L τ
  obtain ⟨S', a'⟩ := exists_support L τ'
  obtain ⟨rfl, rfl, f, g, g'⟩ := fill H i i₁ i₂ (by
    rw [← support H P i₁ u₁ e₁ a, ← support H P i₂ u₂ e₂ a', ← support H P i u e (.step h π τ τ' S S' em a a')]; exact (Multiset.map_add ..).symm) l
  have f' : (k : ℝ) = k₁ + k₂ := by exact_mod_cast (by omega : k = k₁ + k₂)
  push_cast at g g'
  obtain rfl := length H P i u e₂ (((s_decay L).supercuspidal _ τ').2 fun j c' z z' d' => by
    obtain ⟨α, β, w, w'⟩ := s_jacquet L m' j (m' - j) (by omega) τ' c' z (by omega) d'
    have : (0 : ℝ) ≤ k₁ := k₁.cast_nonneg
    exact (B j c' z z' d').not_gt ((exponent_top α).1 w' ▸ (blocks H P i u e₂ w).1 (by linarith)))
  obtain rfl : k = k₁ := by omega
  refine ⟨m, m', h, τ, τ', em, by rw [e₁, show y = x + 1 / 2 by linarith], ?_⟩
  rw [e₂, show y' = x - (k + 1) / 2 by simpa using g']
  exact funext fun g => by simp [sym, QuaternionForms.spinChar_zero]

end SegmentsLc

end GeneralLinearForms.LocalBijection
