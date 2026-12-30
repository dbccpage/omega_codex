import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.JacquetEmbedding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.ExponentsInStages
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.InducedRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.GeometricLemma

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace LanglandsClassification
open JacquetInducedEmbedding JacquetExponents
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' k : ℕ} {L : Place v} {h : m + m' = n} {c : ℂ} {x : ℝ} {J : Type} [AddCommGroup J] [Module ℂ J]
  {τ σ : Irr v m} {τ' σ' : Irr v m'}
theorem exponent_ne {π : Adm v n} (e : π.Exponent L k c) : c ≠ 0 := e.2.elim fun _ a => a.elim fun _ a => a.1
theorem order_central (a : τ.Pure L x) : order v (τ.central L.ϖ) = m * x := (a _ _ ((exponent_top τ).2 rfl)).2 rfl
theorem above_le (a : τ.Above L x) (e : τ.Exponent L k c) : k * x ≤ order v c := k.eq_zero_or_pos.elim
  (fun z => by subst z; simp [(exponent_zero τ).1 e, order_one]) fun z => (a _ _ z e).le
section
variable {π I : Adm v n} {ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V}
theorem jacquet_pull (j : π.IsJacquet h τ τ' ℓ) (f : I.ρ.IntertwiningMap π.ρ) : I.IsJacquet h τ τ' (ℓ ∘ₗ f.toLinearMap) :=
  fun g a b y B => (congrArg ℓ (f.isIntertwining _ _ g y)).trans (j g a b _ B)
theorem faithful (j : π.IsInduced h τ τ' ℓ) (f : I.ρ.IntertwiningMap π.ρ) (hf : Function.Injective f) (y) (hy : y ≠ 0) : ∃ g, (ℓ ∘ₗ f.toLinearMap) (I.ρ g y) ≠ 0 :=
  not_forall.1 fun a => hy (hf (j.injOn trivial trivial (funext fun g => by simpa [f.isIntertwining] using a g)))
theorem pull_ne_zero [Nontrivial I.V] (j : π.IsInduced h τ τ' ℓ) (f : I.ρ.IntertwiningMap π.ρ) (hf : Function.Injective f) : ℓ ∘ₗ f.toLinearMap ≠ 0 :=
  (exists_ne 0).elim fun y hy => (faithful j f hf y hy).elim fun _ a => DFunLike.ne_iff.2 ⟨_, a⟩
variable [AdeleTopologyProperties K] (j : π.IsJacquet h τ τ' ℓ) (hf : ∀ y ≠ 0, ∃ g, ℓ (π.ρ g y) ≠ 0)
include j hf
theorem geometric {e y} (hk : k ≤ n) (a : π.Eigenvector L k c e y) :
    ∃ i j c₁ c₂, i + j = k ∧ order v c = order v c₁ + order v c₂ ∧ τ.Exponent L i c₁ ∧ τ'.Exponent L j c₂ ∧ (k = m → ℓ y = 0 → 0 < j) := by
  obtain ⟨⟨I, l, b⟩, A⟩ := s_induced L n m m' h τ τ'
  obtain ⟨f, d⟩ := (A I l b).frobenius π ℓ j
  obtain ⟨g, hg⟩ := hf y a.2.1
  obtain ⟨i, j, c₁, c₂, r, rfl, s, s', u⟩ := s_geometric L n m m' h I τ τ' l k c e (f y) b hk
    (a.map f.toLinearMap (f.isIntertwining _ _) fun z => hg (by rw [← d, f.isIntertwining, show f y = 0 from z, map_zero, map_zero]))
  exact ⟨i, j, c₁, c₂, r, order_mul (exponent_ne s) (exponent_ne s'), s, s', d y ▸ u⟩
theorem top (a : τ.Pure L x) (b : τ'.Above L x) {l : π.V →ₗ[ℂ] J} (H : π.Eigenmap L m c l) (hc : order v c = m * x) (y) (hy : ℓ y = 0) : l y = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => by_contra fun z => ?_
  obtain ⟨e, he⟩ := π.exists_level y
  obtain ⟨y', d, d'⟩ := vector (e := e) (E := π.fixed e ⊓ LinearMap.ker ℓ) (eigenmap_comp H f)
    (fun y i => ⟨i.1, π.T_fixed e L m y, (apply_T (eigenmap_of_jacquet L j) i.1).trans (smul_eq_zero_of_right _ i.2)⟩) ⟨y, ⟨he, hy⟩, z⟩
  obtain ⟨i, j, c₁, c₂, rfl, r, s, s', u⟩ := geometric j hf (by omega) d'
  have := (a _ _ s).1
  have := b _ _ (u rfl d.2) s'
  push_cast at hc
  linarith
end
variable [AdeleTopologyProperties K] {π π' : Irr v n}
theorem split (a : π.Embeds h τ τ') (e : π.Exponent L k c) : ∃ i j c₁ c₂, i + j = k ∧ order v c = order v c₁ + order v c₂ ∧ τ.Exponent L i c₁ ∧ τ'.Exponent L j c₂ := by
  obtain ⟨⟨ℓ, z, j⟩, hk, e, y, b⟩ := And.intro a e
  obtain ⟨i, j, c₁, c₂, r, s, u, u', -⟩ := geometric j (fun _ => π.exists_apply_ne z) hk b
  exact ⟨i, j, c₁, c₂, r, s, u, u'⟩
theorem slope {r : ℕ} (em : π.Embeds h τ τ') (a : ∀ k c, τ.Exponent L k c → k * x ≤ order v c ∧ (r < k → k * x < order v c)) (b : τ'.Above L x) (k c) (e : π.Exponent L k c) :
    k * x ≤ order v c ∧ (r < k → k * x < order v c) := by
  obtain ⟨i, j, c₁, c₂, rfl, s, u, u'⟩ := split em e
  rw [s, Nat.cast_add, add_mul]
  exact ⟨add_le_add (a _ _ u).1 (above_le b u'), fun z => j.eq_zero_or_pos.elim (fun z' => add_lt_add_of_lt_of_le ((a _ _ u).2 (by omega)) (above_le b u'))
    fun z' => add_lt_add_of_le_of_lt (a _ _ u).1 (b _ _ z' u')⟩
variable (h) in
theorem datum_of_exponent (pos : 0 < m) (pos' : 0 < m') (e : π.Exponent L m c) (hc : order v c = m * x) (a : ∀ k c, π.Exponent L k c → k * x ≤ order v c ∧ (m < k → k * x < order v c)) :
    ∃ τ τ', π.HasDatum L h x τ τ' := by
  obtain ⟨τ, τ', b, d⟩ := s_jacquet L n m m' h π c pos pos' e
  have s := s_stages L n m m' h π τ τ' b
  refine ⟨τ, τ', fun k c' i => ⟨(a _ _ (s.1 k c' i)).1, fun z => ?_⟩, fun k c' z i => ?_, b⟩
  · subst z
    rw [← hc, (exponent_top τ).1 i, (exponent_top τ).1 d]
  · simpa [order_mul (exponent_ne d) (exponent_ne i), hc, add_mul] using (a _ _ (s.2 k c c' d i)).2 (by omega)
variable (L π) in
theorem datum : ∃ x, π.Pure L x ∨ ∃ (m m' : ℕ) (h : m + m' = n) (τ : _) (τ' : _), π.HasDatum L h x τ τ' := by
  have F : {p : ℕ × ℂ | 0 < p.1 ∧ π.Exponent L p.1 p.2}.Finite :=
    ((Set.finite_Iic n).prod ((Set.finite_Iic n).biUnion fun k _ => finite (L := L) π k)).subset fun p a => ⟨a.2.1, Set.mem_biUnion a.2.1 a.2⟩
  obtain ⟨⟨m, c⟩, ⟨pos, e⟩, min⟩ := Set.exists_min_image _ (fun p => toLex (order v p.2 / p.1, OrderDual.toDual p.1)) F ⟨(n, _), π.pos, (exponent_top π).2 rfl⟩
  have hc : order v c = m * (order v c / m) := (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 pos.ne')).symm
  have a k c' (i : π.Exponent L k c') : k * (order v c / m) ≤ order v c' ∧ (m < k → k * (order v c / m) < order v c') := by
    rcases k.eq_zero_or_pos with rfl | z
    · simp [(exponent_zero π).1 i, order_one]
    · rw [← le_div_iff₀' (Nat.cast_pos.2 z), ← lt_div_iff₀' (Nat.cast_pos.2 z)]
      exact (Prod.Lex.toLex_le_toLex.1 (min (k, c') ⟨z, i⟩)).elim (fun b => ⟨b.le, fun _ => b⟩) fun b => ⟨b.1.le, fun d => absurd b.2 d.not_ge⟩
  refine ⟨_, (show m ≤ n from e.1).eq_or_lt.imp (fun z k c' i => ⟨(a k c' i).1, fun z' => ?_⟩) fun z => ⟨m, n - m, by omega, datum_of_exponent _ pos (by omega) e hc a⟩⟩
  subst z z'
  rw [← hc, (exponent_top π).1 i, ← (exponent_top π).1 e]
variable (h τ τ') in
theorem ex (L : Place v) : ∃ π : Irr v n, π.Embeds h τ τ' := by
  obtain ⟨⟨I, ℓ, b⟩, A⟩ := s_induced L n m m' h τ τ'
  have ⟨j, hs⟩ := (A I ℓ b).value
  have := nontrivial_tensor τ τ'
  obtain ⟨y, hy⟩ := exists_ne (0 : τ.V ⊗[ℂ] τ'.V)
  obtain ⟨e, -, he⟩ := exists_level_levi τ τ' (Level.nonempty v).some y
  obtain ⟨π, f, hf⟩ := IrreducibleSubquotients.sub I e (h ▸ Nat.add_pos_left τ.pos _) hs.nontrivial fun S hS => by
    have := I.nontrivial_sub S hS
    have j' := jacquet_pull j (I.incl S)
    obtain ⟨z, rfl⟩ := j'.surjective (pull_ne_zero b _ (I.incl_injective S)) y
    obtain ⟨z', d, d'⟩ := jacquet e (x := z) (eigenmap_of_jacquet L j') fun g hg => by
      obtain ⟨a, b, rfl⟩ := exists_bd h hg.2
      rw [j' _ _ _ _ (blocks_bd ..), he _ (bd_mem_grp.1 hg.1).1 _ (bd_mem_grp.1 hg.1).2]
    exact ⟨z', z'.2, fun i => hy (by rw [← d', show z' = 0 from Subtype.ext i, map_zero]), (I.fixed_sub S).1 d⟩
  exact ⟨π, _, pull_ne_zero b f hf, jacquet_pull j f⟩
theorem datum_unique (a : π.HasDatum L h x τ τ') (b : π.HasDatum L h x σ σ') : τ.Iso σ ∧ τ'.Iso σ' := by
  obtain ⟨⟨ℓ, z, j⟩, ℓ', z', j'⟩ := And.intro a.2.2 b.2.2
  obtain ⟨f, hf⟩ := exists_factor ℓ ℓ' (top j (fun _ => π.exists_apply_ne z) a.1 a.2.1 (eigenmap_of_jacquet L j') (order_central b.1))
  exact IrreducibleSubquotients.factors τ σ τ' σ' f (fun i => z' (LinearMap.ext fun y => by simp [← hf, i])) fun a b => LinearMap.ext ((j.surjective z).forall.2 fun y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← j _ _ _ _ (blocks_bd ..), hf, hf, j' _ _ _ _ (blocks_bd ..)])
theorem iso_of_datum (a : π.HasDatum L h x τ τ') (b : π'.Embeds h τ τ') : π.Iso π' := by
  obtain ⟨⟨ℓ, z, j⟩, ℓ', z', j'⟩ := And.intro a.2.2 b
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
    refine absurd ((k' y ⟨_, y, trivial, e'⟩ e').symm.trans (top (jacquet_pull (A I l b).value.1 (I.incl S)) (faithful b _ (I.incl_injective S)) a.1 a.2.1 ⟨H.1, fun w => ?_⟩ (order_central a.1) _ ?_)) hy
    · obtain ⟨u, -, i⟩ := w.2
      simpa only [k _ u w i, k' u w i] using H.2 u
    · exact (map_sub l _ _).trans (by rw [d, d', e, sub_self])
end LanglandsClassification
open LanglandsClassification

theorem s_langlands {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_langlands L :=
  { datum := fun _ => datum L
    slope := fun _ _ _ _ _ _ _ _ k c a => slope a.2.2 (fun _ _ e => ⟨(a.1 _ _ e).1, fun z => absurd e.1 z.not_ge⟩) a.2.1 k c
    top := fun _ _ _ _ π _ _ _ _ _ _ a j z => top j (fun _ => π.exists_apply_ne z) a.1 a.2.1
    ex := fun _ _ _ h _ τ τ' _ _ => ex h τ τ' L
    unique := fun _ _ _ _ _ _ _ _ _ _ _ a b => ⟨fun i => datum_unique a (b.congr i.symm (.refl _) (.refl _)), fun i => iso_of_datum a (b.2.2.congr (.refl _) i.1.symm i.2.symm)⟩ }

end GeneralLinearForms.LocalBijection
